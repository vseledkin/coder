import CloudKit
import Foundation

public enum MailboxError: Error, Equatable {
    case privateDatabaseRequired, invalidSignal, staleGeneration, conflict
    case signedOut, quotaExceeded, unavailable, retry(after: TimeInterval)
}

public enum Slot: String, Sendable {
    case offer, answer

    func id(for pair: UUID) -> CKRecord.ID {
        CKRecord.ID(recordName: "coder.v1.\(pair.uuidString.lowercased()).\(rawValue)")
    }
}

public struct Signal: Sendable, Equatable {
    public let generation: Int64
    public let expiresAt: Date
    public let payload: Data

    public init(generation: Int64, expiresAt: Date, payload: Data) {
        self.generation = generation
        self.expiresAt = expiresAt
        self.payload = payload
    }

    fileprivate func validate(at now: Date) throws {
        guard generation > 0, (1...Mailbox.maxBytes).contains(payload.count),
              expiresAt > now, expiresAt.timeIntervalSince(now) <= Mailbox.lifetime else {
            throw MailboxError.invalidSignal
        }
    }
}

public struct Mailbox: Sendable {
    public static let maxBytes = 65_536
    public static let lifetime: TimeInterval = 120
    static let recordType = "CoderSignalV1"

    private let storage: any Storage
    private let pair: UUID
    private let now: @Sendable () -> Date

    public init(pair: UUID, database: CKDatabase) throws {
        self.init(pair: pair, storage: try CloudStorage(database), now: { Date() })
    }

    init(pair: UUID, storage: any Storage, now: @escaping @Sendable () -> Date) {
        self.pair = pair
        self.storage = storage
        self.now = now
    }

    private func snapshot(_ slot: Slot) async throws -> (CKRecord, Signal)? {
        let id = slot.id(for: pair)
        guard let record = try await storage.fetch(id) else { return nil }
        guard record.recordID == id, record.recordType == Self.recordType,
              let generation: Int64 = record["generation"], generation > 0,
              let expiresAt: Date = record["expiresAt"], expiresAt.timeIntervalSince1970.isFinite,
              let payload: Data = record["payload"], payload.count <= Self.maxBytes else {
            throw MailboxError.invalidSignal
        }
        return (record, Signal(generation: generation, expiresAt: expiresAt, payload: payload))
    }

    public func publish(_ signal: Signal, to slot: Slot) async throws {
        try signal.validate(at: now())
        let record: CKRecord
        if let (existing, previous) = try await snapshot(slot) {
            guard signal.generation > previous.generation else { throw MailboxError.staleGeneration }
            record = existing
        } else {
            record = CKRecord(recordType: Self.recordType, recordID: slot.id(for: pair))
        }
        try signal.validate(at: now()) // Fetch may have outlasted the signal.
        record["generation"] = signal.generation
        record["expiresAt"] = signal.expiresAt
        record["payload"] = signal.payload
        try await storage.saveIfUnchanged(record)
    }

    public func read(_ slot: Slot, after generation: Int64 = 0) async throws -> Signal? {
        guard let (record, signal) = try await snapshot(slot) else { return nil }
        let instant = now()
        if signal.expiresAt <= instant {
            // Keep the generation floor. A concurrent replacement wins over cleanup.
            if !signal.payload.isEmpty {
                record["payload"] = Data()
                try await storage.saveIfUnchanged(record)
            }
            return nil
        }
        try signal.validate(at: instant)
        return signal.generation > generation ? signal : nil
    }

    /// Poll immediately and until a fresh generation arrives or the task is cancelled.
    public func next(_ slot: Slot, after generation: Int64 = 0) async throws -> Signal {
        try await poll(slot, after: generation, jitter: { Double.random(in: 0...1) }) {
            try await Task.sleep(for: .seconds($0))
        }
    }

    func poll(_ slot: Slot, after generation: Int64, jitter: @Sendable () -> Double,
              sleep: @Sendable (TimeInterval) async throws -> Void) async throws -> Signal {
        var backoff: TimeInterval = 10
        while true {
            try Task.checkCancellation()
            let delay: TimeInterval
            do {
                let value = try await read(slot, after: generation)
                try Task.checkCancellation()
                if let value { return value }
                backoff = 10
                delay = 10
            } catch MailboxError.retry(let minimum) {
                delay = max(backoff, minimum) + jitter() * backoff / 4
                backoff = min(120, backoff * 2)
            } catch MailboxError.conflict {
                delay = 1 // Re-read the winner without spinning on repeated conflicts.
            }
            try await sleep(delay)
        }
    }
}

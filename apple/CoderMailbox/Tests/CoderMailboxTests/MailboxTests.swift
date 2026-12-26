import CloudKit
import Foundation
import XCTest
@testable import CoderMailbox

private let pair = UUID(uuidString: "AAAAAAAA-0000-4000-8000-000000000001")!
private let instant = Date(timeIntervalSince1970: 1_700_000_000)

private func signal(_ generation: Int64, ttl: Double = 120, size: Int = 3) -> Signal {
    Signal(generation: generation, expiresAt: instant.addingTimeInterval(ttl),
           payload: Data(repeating: 0xff, count: size))
}

private actor FakeStorage: Storage {
    private var records: [CKRecord.ID: CKRecord] = [:]
    private var failures: [MailboxError] = []
    private var competingGeneration: Int64?
    private(set) var delays: [Double] = []

    func failReads(_ errors: [MailboxError]) { failures = errors }
    func race(with generation: Int64) { competingGeneration = generation }

    func fetch(_ id: CKRecord.ID) throws -> CKRecord? {
        if !failures.isEmpty { throw failures.removeFirst() }
        return records[id]?.copy() as? CKRecord
    }

    func saveIfUnchanged(_ record: CKRecord) throws {
        if let winner = competingGeneration {
            competingGeneration = nil
            let replacement = CKRecord(recordType: Mailbox.recordType, recordID: record.recordID)
            replacement["generation"] = winner
            replacement["expiresAt"] = instant.addingTimeInterval(200)
            replacement["payload"] = Data([42])
            records[record.recordID] = replacement
            throw MailboxError.conflict
        }
        records[record.recordID] = record
    }

    func pause(_ seconds: Double) throws -> Int {
        delays.append(seconds)
        guard delays.count <= 8 else { throw CancellationError() }
        return delays.count
    }
}

private func expect(_ expected: MailboxError, _ body: () async throws -> Void) async {
    do {
        try await body()
        XCTFail("Expected mailbox rejection")
    } catch {
        XCTAssertEqual(error as? MailboxError, expected)
    }
}

final class MailboxTests: XCTestCase {
    func testScopedNamesAndOpaqueRoundTrip() async throws {
        let storage = FakeStorage()
        let box = Mailbox(pair: pair, storage: storage, now: { instant })
        let other = UUID(uuidString: "AAAAAAAA-0000-4000-8000-000000000002")!
        let second = Mailbox(pair: other, storage: storage, now: { instant })
        XCTAssertEqual(Slot.offer.id(for: pair).recordName,
                       "coder.v1.aaaaaaaa-0000-4000-8000-000000000001.offer")
        let offer = signal(1, size: Mailbox.maxBytes)
        try await box.publish(offer, to: .offer)
        try await box.publish(signal(1), to: .answer)
        let received = try await box.read(.offer)
        let answer = try await box.read(.answer)
        let duplicate = try await box.read(.offer, after: 1)
        let unrelated = try await second.read(.offer)
        XCTAssertEqual(received, offer)
        XCTAssertEqual(answer, signal(1))
        XCTAssertNil(duplicate)
        XCTAssertNil(unrelated)
    }

    func testInvalidWritesAndUntrustedRead() async throws {
        let storage = FakeStorage()
        let box = Mailbox(pair: pair, storage: storage, now: { instant })
        for invalid in [signal(0), signal(-1), signal(1, ttl: 0), signal(1, ttl: 121),
                        signal(1, size: 0), signal(1, size: Mailbox.maxBytes + 1)] {
            await expect(.invalidSignal) { try await box.publish(invalid, to: .offer) }
        }
        let record = CKRecord(recordType: Mailbox.recordType, recordID: Slot.offer.id(for: pair))
        record["generation"] = Int64(1)
        record["expiresAt"] = instant.addingTimeInterval(121)
        record["payload"] = Data([1])
        try await storage.saveIfUnchanged(record)
        await expect(.invalidSignal) { _ = try await box.read(.offer) }
    }

    func testExpiryPreservesGenerationFloor() async throws {
        let storage = FakeStorage()
        let box = Mailbox(pair: pair, storage: storage, now: { instant })
        try await box.publish(signal(3, ttl: 1), to: .offer)
        let later = Mailbox(pair: pair, storage: storage, now: { instant.addingTimeInterval(1) })
        let expired = try await later.read(.offer)
        XCTAssertNil(expired)
        let record = try await storage.fetch(Slot.offer.id(for: pair))
        let payload: Data? = record?["payload"]
        XCTAssertEqual(payload, Data())
        for generation: Int64 in [2, 3] {
            await expect(.staleGeneration) { try await later.publish(signal(generation), to: .offer) }
        }
        try await later.publish(signal(4), to: .offer)
    }

    func testCompetingSaveWinsOverPublishAndCleanup() async throws {
        let storage = FakeStorage()
        let box = Mailbox(pair: pair, storage: storage, now: { instant })
        try await box.publish(signal(1), to: .answer)
        await storage.race(with: 3)
        await expect(.conflict) { try await box.publish(signal(2), to: .answer) }
        let later = Mailbox(pair: pair, storage: storage, now: { instant.addingTimeInterval(120) })
        let winner = try await later.read(.answer)
        XCTAssertEqual(winner?.generation, 3)
        try await box.publish(signal(1), to: .offer)
        await storage.race(with: 4)
        await expect(.conflict) { _ = try await later.read(.offer) }
        let replacement = try await later.read(.offer)
        XCTAssertEqual(replacement?.generation, 4)
    }

    func testMissedNotificationAndThrottle() async throws {
        let storage = FakeStorage()
        let box = Mailbox(pair: pair, storage: storage, now: { instant })
        await storage.failReads([.retry(after: 45), .retry(after: 0)])
        let value = try await box.poll(.offer, after: 0, jitter: { 0.4 }) { seconds in
            if try await storage.pause(seconds) == 3 {
                try await box.publish(signal(1), to: .offer)
            }
        }
        let delays = await storage.delays
        XCTAssertEqual(delays, [46, 22, 10])
        XCTAssertEqual(value, signal(1))
        await storage.failReads([.signedOut])
        await expect(.signedOut) { _ = try await box.next(.offer) }
    }
}

import CloudKit
import Foundation

protocol Storage: Sendable {
    // Return an independent snapshot, retaining the server change tag.
    func fetch(_ id: CKRecord.ID) async throws -> CKRecord?
    func saveIfUnchanged(_ record: CKRecord) async throws
}

struct CloudStorage: Storage {
    private let database: CKDatabase

    init(_ database: CKDatabase) throws {
        guard database.databaseScope == .private else { throw MailboxError.privateDatabaseRequired }
        self.database = database
    }

    func fetch(_ id: CKRecord.ID) async throws -> CKRecord? {
        do {
            return try await database.record(for: id)
        } catch let error as CKError where error.code == .unknownItem {
            return nil
        } catch {
            throw Self.failure(error, id: id)
        }
    }

    func saveIfUnchanged(_ record: CKRecord) async throws {
        let id = record.recordID
        do {
            let results = try await database.modifyRecords(
                saving: [record], deleting: [], savePolicy: .ifServerRecordUnchanged, atomically: false
            )
            guard let result = results.saveResults[id] else { throw MailboxError.unavailable }
            _ = try result.get()
        } catch {
            throw Self.failure(error, id: id)
        }
    }

    static func failure(_ error: any Error, id: CKRecord.ID) -> MailboxError {
        guard let outer = error as? CKError else { return .unavailable }
        let cause = outer.partialErrorsByItemID?[id] as? CKError ?? outer
        switch cause.code {
        case .serverRecordChanged, .unknownItem:
            return .conflict
        case .networkUnavailable, .networkFailure, .serviceUnavailable, .requestRateLimited,
             .zoneBusy, .serverResponseLost:
            return .retry(after: max(0, cause.retryAfterSeconds ?? 0, outer.retryAfterSeconds ?? 0))
        case .notAuthenticated: return .signedOut
        case .quotaExceeded: return .quotaExceeded
        default: return .unavailable
        }
    }
}

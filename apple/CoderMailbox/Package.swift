// swift-tools-version: 6.0
import PackageDescription

let package = Package(
    name: "CoderMailbox",
    platforms: [.macOS(.v14)],
    products: [.library(name: "CoderMailbox", targets: ["CoderMailbox"])],
    targets: [
        .target(name: "CoderMailbox"),
        .testTarget(name: "CoderMailboxTests", dependencies: ["CoderMailbox"]),
    ]
)

# Third-party notices

Coder is an independent Rust port of [Microsoft Freehand](https://github.com/microsoft/FreeHand).
The [Coder MIT license](LICENSE) covers Coder's own contributions. The following
materials retain their original notices. No affiliation or endorsement is implied.

| Source | Material used in Coder | Copyright and license |
| --- | --- | --- |
| [Microsoft Freehand](https://github.com/microsoft/FreeHand) | Rust adaptations of the agent, CLI, prompts, service presets and session formats | Microsoft Corporation · [MIT](LICENSE-Freehand) |
| [models.dev](https://github.com/anomalyco/models.dev) | Model capabilities and reasoning settings derived from Freehand's bundled catalog | 2025 models.dev · [MIT](LICENSE-models.dev) |
| [Pi (pi-mono)](https://github.com/earendil-works/pi) | Compaction rules, token estimates and summary prompts adapted through Freehand | 2026 Earendil Inc. · [MIT](LICENSE-pi-mono) |

See [Freehand's upstream notices](https://github.com/microsoft/FreeHand/blob/main/THIRD_PARTY_NOTICES.md)
for the original sources. Coder does not ship Freehand's web or desktop icon sets.

## Rust dependencies

The binary archives built with `make dist` include `DEPENDENCY_LICENSES.txt`.
It lists crates and versions for the target, their license texts and additional
notices supplied by the crates. Keep that file, this document and the four
`LICENSE*` files with redistributed builds. For a source checkout, `make licenses`
generates the reports under `target/dist/` from the locked dependencies.
Separately installed programs, SDKs and optional development tools retain their
own licenses.

## Syntax highlighting

[Syntect 5.3.0](https://github.com/trishume/syntect/blob/e4670846ecf16d8832db6c43d531bec466214e27/.gitmodules)
ships compiled syntax definitions and themes. Its upstream assets include:

- [Sublime Text Packages](https://github.com/sublimehq/Packages/blob/fa6b8629c95041bf262d4c1dab95c456a0530122/LICENSE):
  “Permission to copy, use, modify, sell and distribute this software is granted.
  This software is provided "as is" without express or implied warranty, and with
  no claim as to its suitability for any purpose.” The linked license notes
  exceptions for files with their own terms.
- [InspiredGitHub](https://github.com/sethlopezme/InspiredGitHub.tmtheme/blob/18ddb271179e118cfc2dd83abf88b915b7328a25/LICENSE) — Copyright (c) 2015 Seth Lopez.
- [Solarized](https://github.com/braver/Solarized/blob/bcd6234b4f5f96d3fd27db079268b5757053072a/LICENSE) — Copyright (c) 2016 Koen Lageveen.
- [Spacegray](https://github.com/kkga/spacegray/blob/2703e93f559e212ef3895edd10d861a4383ce93d/LICENSE) — Copyright (c) 2013 Gadzhi Kharkharov.

The three themes use the same MIT permission and warranty terms reproduced
in [LICENSE](LICENSE), with the copyright notices above.

## Apple platform bindings

On macOS, the `objc2` family provides Objective-C and framework bindings.
See [the project's license notes](https://github.com/madsmtm/objc2/blob/d7d2fa23ceaa5e6096c923b081040e5d81b3b9df/LICENSE.md)
for its licensing options and discussion of the Apple SDKs. Coder uses the MIT
option, including the [original notice](https://github.com/madsmtm/objc2/blob/4fc083f1c6d6784577e38b0ee8dbd344481e2fd2/LICENSE.txt)
for code by Steven Sheldon. SDKs are not bundled.

# Coder on iPhone — local development preview

[Guides](README.md) · [Native sessions](sessions.md) · [Tool permissions](agents.md)

This is a **local development build**, not an App Store release. Use a Mac
and an iPhone on the same trusted IPv4 LAN. Use the matching Swift app in the
separate `coder-ios` repository. Start with a non-sensitive test project. QR
scanning, Keychain access and real Wi-Fi still need device acceptance testing.

## Start and pair

1. Use a build of this branch with `serve` in `coder --help`. A previously
   installed Coder may not include it. Check that the Mac can run a normal
   conversation with your chosen [provider](authentication.md).
2. In a private terminal, from **any directory**, run `coder serve`. Keep
   this first terminal open. The launch directory is only a picker shortcut.
   Use `coder serve --bind LAN_IPV4` if a VPN or multiple adapters confuse
   automatic selection. The host listens on that interface, TCP port 43873,
   and uses dynamic UDP ports for WebRTC. Don't forward ports or expose the
   service to the Internet. No public STUN, TURN or CloudKit is used here.
3. An unpaired Mac immediately shows a **private QR invitation**. Don't
   photograph, share or log it. Each QR lasts five minutes and refreshes
   while pairing is open. A paired Mac starts on a redacted recent activity
   dashboard. Connection, session and turn events omit paths, chat contents
   and device identifiers. **Activity** shows the last 128 events with local
   timestamps. Scroll with **Up/Down** or **Page Up/Page Down**; **End**
   returns to live updates. The log sits beside or below the QR when space
   permits. Press **Esc** to dismiss the QR for the full log.

   Use **Left/Right** or **Tab** to select an action, then **Enter**, or use
   the shortcuts directly. There are no commands to type. Press **P** for a
   fresh QR or **Esc** to hide it and cancel the invitation. If the QR doesn't
   fit, enlarge the terminal or reduce its font size.
4. On the unlocked phone, open **Pair Mac**, grant camera and local network
   permissions, then scan the QR. An authenticated scan consumes the invitation
   and clears the QR. Compare the eight characters on both devices. If the
   request is unexpected or the characters differ, press **Esc** to deny it.
   Otherwise, enter the eight matching hex characters in the Mac verification
   dialog and press **Enter** within 45 seconds.

   The new phone replaces the previous one. The phone stores a reconnect key
   and endpoint in its device-only Keychain; the Mac stores the key in the
   login Keychain. Re-pair after an address change or if a device failed to
   save the pairing.
5. Open **+** and browse the Mac. To make a folder, tap **New Folder**
   (folder with a plus), check the parent, enter one name, then tap **Create**.
   The picker opens the new folder without starting a session. If disconnected
   during creation, refresh the parent before trying again. Check the selected
   folder and tap **Start Here**. A second `coder serve` for the same Coder home contributes a
   shortcut and exits; reconnect the phone to refresh **Launch**. An explicit
   `--workdir` changes only the shortcut. Additional invocations cannot change
   host permissions or model settings.

A paired phone can browse directory names and create folders wherever the
Mac user has permission, even with Bash disabled. It also has access to
all phone sessions for this Coder home and the Mac's configured model services.
Requests may incur charges. This isn't a sandbox. Bash is off by default.
`coder serve --allow-bash` explicitly allows **unsandboxed tools** as the Mac
user for this host. Folder selection does not grant project trust or turn tools
on. The phone shows tool names and state, not raw tool output, arguments,
private reasoning or diagnostic logs. Use the terminal to inspect changes.

## Work and resume

- Start several conversations and switch in **Sessions**. Up to four jobs
  run concurrently. Jobs in overlapping directories or one Git worktree
  serialize. Each turn uses a new isolated process with the selected cwd
  and the same native history. The session ID is reserved on creation and
  materialized under `$CODER_HOME/sessions` on the first turn.
- Send up to 8,192 UTF-8 bytes at a time. While busy, queue a follow-up,
  withdraw an unsent one, or stop the exact active turn. A phone-local queue
  needs a connection and the app in the foreground to deliver new work.
  Already accepted jobs can continue while the phone is offline. Use `/help`
  for the local command subset. Type `//` to send a literal leading slash.
- **Sessions have no timeout.** Neither the screen lock, pairing deadline,
  signaling deadlines nor an individual provider failure expires a conversation.
  Restart the host under the same Coder home to reconnect. Don't edit or move
  the SQLite ledger, bindings or native history. A folder replaced at the same
  path isn't the same workspace.
- Press **Q** or **Ctrl+C** to stop the foreground host. To forget the
  pairing and stop the host, press **R**, then **Y** to confirm (**Esc**
  cancels). Revoking cannot erase copies of history on a phone.
- A stopped host cannot continue executing turns. After an unexpected shutdown
  check any partial changes on the Mac. An uncertain job is never automatically
  rerun. Acknowledge the interruption to release waiting follow-ups in that
  conversation. Stopping or revoking cannot undo external effects.

## Scope

Phone-created sessions only. The client retains a bounded display history;
large replies may be shortened with a notice. Native history remains on the
Mac. This preview is not a full terminal replacement: live steering, importing
arbitrary pre-existing terminal chats, provider switching, fork/rewind, full
tool output, Git views, media, background notifications and off-LAN signaling
are not included.

The interactive Mac controls require no app update or wire protocol change.
`coder serve --stdio` remains a separate, unauthenticated **local
pipe** for testing the [v2 contract](../protocol/phone/v2/README.md), not a
network service. Never expose it through a socket or a public tunnel.

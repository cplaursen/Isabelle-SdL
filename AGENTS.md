# SdL project instructions

These extend `../AGENTS.md` (the Isabelle workflow). Also read `README.md`,
`PLAN.md` and, when resuming, `RESUME.md`.

`RESUME.md` holds only ephemeral session state (servers, in-flight work,
the next action). Rewrite it in full at the end of each session; the user
may delete it once the session has resumed. Anything that lasts beyond
one session, such as decisions, status or conventions, goes in `PLAN.md`
or this file.

## Soundness log

`SOUNDNESS.md` is the record of every soundness problem in the original
axiomatic development (commit `d38c2e7`) and in later designs.

- Whenever you find that an original axiom, definition or statement is
  inconsistent, false, unjustified or ill-defined, add an entry to
  `SOUNDNESS.md` in the same change that fixes it. This includes problems in
  our own intermediate designs.
- Each entry gives the original statement, the problem, a concrete witness
  where one exists, and the fix (theory and lemma names).
- Never silently weaken or strengthen a statement inherited from the original
  development: either it is the same statement, or `SOUNDNESS.md` explains why
  it changed.
- Number the entries consecutively, and do not renumber existing ones.

## Resources

- The machine has 31.5 GB (Windows host). IC2 servers on Ito heaps can grow to
  10–15 GB each. Prefer **one resident server per active project** and two
  concurrent proof agents at most to start. Check free memory on the Windows
  host, not in WSL, before starting a server and while agents run:
  `powershell.exe -NoProfile -Command '(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB'`
  (GB free). Pause proof trials if free memory approaches 3 GB. Use `threads=2`;
  run builds with `-j 1 -o threads=2` and stop idle servers before a full build.
- **Shared proof lanes:** the parent is the only source writer and owns server
  lifecycle and `ic2 check` (one in flight). It checks the common source snapshot
  and creates one uniquely named I/R state per independent proof, e.g.
  `md7_cross_01` and `md7_energy_01`. Give each agent its own state name and a
  proof boundary. With the same `IC2_SERVER` and the I/R venv on `PATH`, use
  `../scripts/repl.sh` from the project root; it discovers credentials automatically.
  Agents edit only their own cached state and return replayed Isar snippets, not
  source edits. Do not run Sledgehammer concurrently. The parent integrates the
  snippets, checks the result, and removes the states. If a lane needs a source
  change or another check, ask the parent rather than starting a second server.
- Commit only named files; never `git commit -a` while agents are editing.
  SdL work is committed on `master` (`ai-rewrite` is historical). The user pushes; agents do not. Ito_Integral and
  Brownian_Motion work is committed on `master`.
- Opus designs (definitions, statements, sketches) and does research-level
  proofs; Sonnet fills proofs against fixed statements. Never use Haiku.

## Commands

    ISA=~/fv/toolchains/isabelle/Isabelle2025-2/bin/isabelle
    UTP=/home/cplaursen/fv/src/isabelle-utp/Shallow-Expressions/Z
    D=/home/cplaursen/Documents/Isabelle
    # Ito_Integral development server (theory under development NOT in ROOT):
    $ISA ic2 server start --daemon -N -n ito_dev -l Ito_Integral \
      -d $D/Brownian_Motion -d $D/Ito_Integral -o threads=2
    # Ito_Integral full build (after adding a theory to ROOT):
    (cd $D/Ito_Integral && $ISA build -b -j 1 -o threads=2 -d ../Brownian_Motion -d . Ito_Integral)
    # SdL base heap (rebuild after Ito_Integral changes) and server:
    (cd $D/Isabelle-SdL && $ISA build -b -j 1 -o threads=2 -d $UTP \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL_Base)
    $ISA ic2 server start --daemon -N -n sdl_check -l SdL_Base -d $UTP \
      -d $D/Brownian_Motion -d $D/Ito_Integral -d $D/Isabelle-SdL -o threads=2
    # Server for work on one SdL session: use its parent session (e.g. SdL_SDE
    # when editing Fresh/) as -l, after building that heap with `build -b`.
    # SdL Isabelle2026 release build (all sessions). The wrapper does not find the
    # UTP sessions; Optics, Shallow_Expressions and Z_Toolkit come from afp-2026:
    A=~/fv/toolchains/afp-2026/thys
    EXTRA_SESSION_DIRS=$A/Optics:$A/Shallow_Expressions:$A/Z_Toolkit:$UTP \
      ../scripts/build.sh -b -j 1 -o threads=2
    # SdL full build (all sessions; see README for the session chain):
    (cd $D/Isabelle-SdL && $ISA build -j 1 -o threads=2 -d $UTP \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL)

`ROOT` is a chain `SdL_Base < SdL_Time < SdL_Superdense < SdL_SDE < SdL_Fresh <
SdL < SdL_Syntax`, one directory per session (README, Layout). Isabelle forbids
sharing a directory between sessions, so place a new theory in the directory of
its session and qualify imports from earlier sessions. A theory that uses
`SdL_Syntax` must `unbundle sdl_syntax` after its imports: merging imports
restores the original priority of `;`.

Pitfall: IC2 treats a theory listed in the parent session's ROOT as already
loaded, so a check can report `ok` without processing it. Keep a library
theory out of ROOT while developing it, and confirm once per server that a
deliberately planted error is reported.

## Housekeeping

- The tag `backup/pre-tidy` holds the history from before the tidy rewrite. It
  may be deleted.

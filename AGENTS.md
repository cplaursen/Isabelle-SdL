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

- The machine has 31.5 GB (Windows host). IC2 servers on Ito heaps grow to
  10–15 GB each. Subagents may run in parallel, each with its own server name,
  but check free memory on the Windows host, not in WSL, before starting each
  server, and watch it while they run:
  `powershell.exe -NoProfile -Command '(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory/1MB'`
  (GB free). Two concurrent agents are fine; be careful from the third on, and
  stop the newest server if free memory drops below about 3 GB. Use `threads=2`; run builds with `-j 1 -o threads=2` and
  stop idle servers before a full build.
- Commit only named files; never `git commit -a` while agents are editing.
  SdL work is on branch `ai-rewrite`, which is not pushed. Ito_Integral and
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
    # SdL full build:
    (cd $D/Isabelle-SdL && $ISA build -j 1 -o threads=2 -d $UTP \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL)

Pitfall: IC2 treats a theory listed in the parent session's ROOT as already
loaded, so a check can report `ok` without processing it. Keep a library
theory out of ROOT while developing it, and confirm once per server that a
deliberately planted error is reported.

## Housekeeping

- The tag `backup/pre-tidy` holds the history from before the tidy rewrite. It
  may be deleted.

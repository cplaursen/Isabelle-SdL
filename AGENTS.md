# SdL project instructions

These extend `../AGENTS.md` (the Isabelle workflow). Also read `README.md`,
`PLAN.md` and, when resuming, `RESUME.md`.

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

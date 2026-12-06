# SdL
This is a mechanisation of stochastic differential dynamic logic (SdL), first introduced by Platzer.

## Building

The session `SdL` depends on `Shallow_Expressions_Z`, which is not in the AFP.
It lives in the `Z/` directory of
[isabelle-utp/Shallow-Expressions](https://github.com/isabelle-utp/Shallow-Expressions)
and builds on the AFP sessions `Optics`, `Shallow_Expressions` and `Z_Toolkit`.
The parent session `SdL_Base` also needs the libraries `Brownian_Motion` and
`Ito_Integral`:

```sh
isabelle build -d /path/to/AFP/thys -d /path/to/Shallow-Expressions/Z \
  -d /path/to/Brownian_Motion -d /path/to/Ito_Integral -d . SdL
```

The session contains no `sorry` and builds without `quick_and_dirty`.

## Design note: superdense time

SdL uses superdense time (PLAN.md, Decisions 13 and 14, Phase 7). The superdense
core is in the `SHP_Dense` and `SdL_Dense_*` theories; the time-indexed theories
(`SHP`, `SdL`, …) remain as the layer it lifts and as Platzer's projection. A
program's run is indexed by pairs `(t, j)` of real time and micro-step, so each
zero-time step is a separate state of the run. The advantages for SdL:

1. **The diamond sees every state the run passes through.** `⟨α⟩f` becomes the
   supremum over all visited states, including those of zero-time steps. With
   real time alone, in `x := 30; x := 20` the state `x = 30` is invisible, so
   "the temperature never exceeds 25" is missed after discrete updates.
2. **Simpler sequencing and loops.** `α ; β` is trace concatenation, with no
   collapse of α's end state into β's start. Loops end at their last micro-step,
   so the star defects (SOUNDNESS.md #20, #21) disappear by construction, and
   the case analysis at stop times (`SHP_seq`, `loop_last`) goes away.
3. **More rules hold, with fewer side conditions.** `seq_cont`
   (`⟨α ; β⟩ f ≤ ⟨α⟩⟨β⟩ f`, removed as #9 because zero-time states were lost) is
   expected to hold again. `seq`, `seq'` and `starts_fdia_ge` should need fewer
   premises such as `SHP_starts`.
4. **Alignment with an established logic.** Differential dynamic logic (dL,
   KeYmaera X) and IsaVODEs use final-state relational semantics, where
   discrete steps are atomic and invisible to the modalities. The trace-based
   differential temporal dynamic logic (dTL, Platzer) records each discrete jump
   as a point segment of its trace. Under superdense time, SdL's `⟨α⟩f` is the
   quantitative, stochastic analogue of dTL's `⟨α⟩◇`. This also matches the
   hybrid time domains used in control (Goebel, Sanfelice and Teel).
5. **Clearer bookkeeping of randomness.** Each draw or probabilistic choice
   occupies its own trace position in the fresh-randomness semantics, so the
   draws a run consumes are visible in its trace.

It does not change these: idle loops such as `skip*` still diverge (#22); the
rule for fresh randomness through loops still needs blocking to depend only on
the state; and exact equivalence with Platzer's SdL (`SdL_Platzer_Equiv`)
becomes a projection, because Platzer's semantics records only the result of a
discrete step. The probability libraries (`Brownian_Motion`, `Ito_Integral`)
are unaffected.

# Soundness issues in the original development

This file records every soundness problem found in the original axiomatic SdL
development (commit `d38c2e7`, "Initial commit") and in its later designs, with
the fix adopted. "Inconsistent" means the axioms derive `False`. "False" means
the statement has counterexamples under the intended semantics, though the
axioms might still be consistent with some interpretation of the unspecified
constants. "Unjustified" means no proof is known and the statement was changed.

Every entry gives the original statement, the problem, a witness where one
exists, and the fix.

## Probabilistic axioms (`SdL_prob.thy`)

### 1. `diff` is inconsistent: no `0 < k`
- Original: `⟦∀ω. ⟨α⟩ (H →S f) Z ω ≤ k*p; H →S f ≥ 0; H →S (L b σ f) ≤ 0⟧ ⟹
  P(ω in M. ⟨α⟩ (⟨SDE b σ H⟩ f) Z ω ≥ k) ≤ p`.
- Witness: take `k = 0` and `f = 0`. Then every premise holds for every `p`,
  since `k*p = 0`. The event `{… ≥ 0}` is the whole space, because diamonds of
  non-negative formulas are non-negative. Choosing `p = -1` derives `False` in
  any non-empty probability space.
- Fix: added the premise `0 < k` (Phase 0).

### 2. `diff` and `distr` hold for every measure `M`
- Original: `M` is a free (schematic) variable of the axioms, and no
  `prob_space M` is assumed. Instantiating `M` with a measure of total mass
  greater than 1 (or `∞`) contradicts `diff` with `p = 1` and the trivial event.
- Fix: the axioms became locale assumptions over `prob_space M` (`sdl_space`),
  then theorems over `M = proc_source W` for a Brownian motion `W`
  (`sdl_brownian`).

### 3. `diff` allows outcome-dependent formulas
- Original: `f :: ('a, 's) sdl` may depend on `ω` arbitrarily, for example by
  anticipating the future of the noise. Then `f(Y_t)` need not be a
  supermartingale, and the Ville bound fails.
- Fix: `diff` is stated for `SdL_fun F`, a real-valued formula that does not
  depend on the outcome.

### 4. `diff` has no regularity premise, and `L` is an unspecified constant
- Original: `L` was a bare `consts`. Asserting `diff` therefore constrained `L`
  arbitrarily. No `C²` premise on `f` was given, yet Dynkin's formula needs one.
- Fix: `L` is a definition (generator along the coordinate slice, via `deriv`).
  `diff` requires `sde_c2 x H F`: `C²` on each open slice of `H`, and continuous
  up to the boundary of the slice.

### 5. `diff` in nested form `⟨α⟩ (⟨SDE⟩ f)` (unjustified)
- Original: the conclusion bounds `P(⟨α⟩ ⟨SDE⟩ f ≥ k)`. When `α` evolves
  continuously, this restarts the SDE from uncountably many intermediate states
  of `α`, and no Ville argument covers the supremum over all of them.
- Fix: stated for `⟨α ; SDE⟩ f` (Platzer's `diff'`). It is currently proved only
  for `α` with a deterministic end state (`SHP_det_end`), and (`diff_random`)
  for `α` ending, on an `F₀` event, at a random `F₀`-measurable value of the
  moving coordinate. Random changes to other coordinates need the parametric
  flow (Phase 5b.3).

### 6. `diff`'s premises only bound `f` inside `H`
- Original: `H →S f ≥ 0` and `⟨α⟩ (H →S f) ≤ k p`. The SDE runs up to and
  including its exit from `H`, and `α` may end outside `H`, so these premises
  say nothing about `f` at the states that matter.
- Fix: `0 ≤ f` everywhere, and `⟨α⟩ f ≤ k p`.

## Pathwise axioms (`SdL.thy`)

### 7. Real-valued diamond suprema are unspecified when unbounded
- Original: `⟨α⟩ f` was a real `⨆` over possibly unbounded sets, where `Sup` is
  an unspecified value. Hence `pos`, `mon` and `scale` asserted facts about
  unspecified values.
- Fix: formulas and suprema are `ereal`-valued (Phase 0).

### 8. `scale` is false for negative scalars
- Original: `⟨α⟩ (s *R f) = s *R ⟨α⟩ f` for every `s`.
- Witness: with `s = -1`, the left side is a supremum and the right side is the
  negation of a supremum, that is, an infimum.
- Fix: added the premise `0 ≤ s`.

### 9. `seq_cont` is false in general
- Original: `⟨α ; β⟩ f ≤ ⟨α⟩ (⟨β⟩ f)` for all `β` (comment: "if β continuous at
  0 a.s.", but this was not a premise).
- Witness: let `β` be an assignment. Then `⟨β⟩ f` evaluates `f` only after the
  update. `⟨α ; β⟩ f` also sees `f` along `α`, including its end state before
  the update.
- Fix: `seq_cont` was removed. It is replaced by `seq_starts`, which requires
  `SHP_starts β` (β's process at time 0 is its initial state; SDEs satisfy
  this).

### 10. `mon'` is false as stated
- Original: `(⋀k. (H →S f) k ω ≤ l) ⟹ ⟨SDE b σ H⟩ f k ω ≤ l`.
- Witness: the SDE's state at its exit time lies on the boundary of `H`, where
  `H →S f = 0`, so `f` is unconstrained there. The rule also fails when the
  start `k` is not in `H`, and when `l < 0`, because times where the process is
  undefined contribute `0` to the diamond.
- Fix: the premise is over the closure of the slice through `k`. Also added
  `H k`, `0 ≤ l`, `sde_open x H` and `vwb_lens x`.

### 11. `ind` is false at a Zeno limit
- Original: `⟨α⟩ g ≤ g ⟹ ⟨α*⟩ g ≤ g`.
- Problem: past the Zeno limit of the iterates, the loop is undefined. The
  diamond then contributes `0`, which may exceed a negative `g`.
- Fix: added the premise `0 ≤ g`.

## Program semantics (`SHP.thy`)

### 12. `SHP_star` is not well-formed
- Original: `mk_SHP` was applied to a function that was never shown to be a
  well-formed SHP. The stop time `lim (λn. τ(αⁿ))` is unspecified when the
  sequence diverges. The process uses the least `n` with `t ≤ τ(αⁿ)` without
  showing that such an `n` exists.
- Fix: process and stop time are defined explicitly (stop time
  `⨆n. τ(αⁿ)`), and well-formedness is proved (`SHP_star_rep`).

### 13. `SHP_seq` discards α's trajectory when α ends undefined
- Original: if α's state at its stop time is `None`, the whole process of
  `α ; β` became `λt. None`, which erased α's values before the stop time.
  Stop times were also real-valued.
- Fix: corrected in `a73a802` and Phase 0.1 (`ereal` stop times; β never runs
  if α never stops).

### 14. `SHP_oplus` correlates all choices (semantic gap, not inconsistent)
- `SHP_oplus` reads one global uniform variable `U ω`. Every probabilistic
  choice, including each iteration of a loop, therefore makes the same draw.
  This gap is deferred to Phase 6.

## Found during the mechanisation

### 15. The SDE's state at a finite explosion time is arbitrary
- Design up to 2026-12-04: the SDE program was defined up to and including its
  exit time ζ, with the library solution's frozen value `Y ζ` at ζ. When
  `ζ < ∞` and the path has no left limit there (explosion to `±∞`, or
  oscillation), `Y ζ` is only known to lie in the closure of the slice.
- Witness, making `diff` unprovable: take `H = True`, drift `v²`, no noise and
  `F v = e^{-v}`. This `F` is non-negative and has non-positive generator, and
  the solution explodes at a finite time. `F (Y ζ)` may be arbitrarily large,
  so the bound on `P(k ≤ ⟨SDE⟩ F)` cannot be derived.
- Fix: the SDE's state at ζ is defined only when the path has a left limit
  there (`sde_reach`, `SdL_SDE_sem.thy`). Otherwise the program has no end
  state.

### 16. `temp_safe` (thermostat) is false
- Original: `SdL_thermostat.thy` claimed `(⟨system⟩ temp) k ω ≤ 25` for every
  `k` and `ω`. Here `system` sets temp to 20 and then loops over a mode switch
  (`On` if temp ≤ 20, else `Off`) followed by `On_SDE` (domain temp < 25) or
  `Off_SDE` (domain temp > 20), both with diffusion 0.1.
- Witness: the first iteration heats from 20 until the path exits at 25. The
  second iteration switches to `Off` at 25 and runs `Off_SDE` from 25. Its
  solution is `25 + ∫ drift + 0.1·W_t`, and Brownian motion exceeds any linear
  bound immediately after 0 almost surely (law of the iterated logarithm). So
  temp > 25 at small positive times, the diamond exceeds 25, and the claim
  fails for almost every ω. Separately, the drifts are literally
  `temp + increase_rate` and `temp − decrease_rate`; the intended ones were
  probably `increase_rate` and `−decrease_rate`. With the literal `Off` drift,
  the temperature rises even without noise whenever `decrease_rate < 25`.
- Fix: `temp_safe` is removed. The true pathwise fact `On_SDE_temp_bound`
  (heating never overshoots 25) replaces it. A probabilistic safety bound for
  the loop is a Phase 6 target.

### 17. Sequencing reuses the noise (semantic gap, not inconsistent)
- `SHP_seq` runs β from α's end state `k'` as `β k' ω`, the trajectory of β
  started at time 0 under the same outcome. Its time axis is then shifted to
  start at α's stop time `s`. When β is an SDE, it is therefore driven by
  `W_0, W_1, …` rather than by the fresh increments `W_{s+t} − W_s`. After a
  time-consuming α (for example another SDE), both phases use the same Brownian
  path, so the composite is not the intended Markov concatenation.
- No proved theorem is affected. `diff` is only proved for a prefix with a
  deterministic end state, where an SDE driven by `W` from time 0 has the right
  law. Rules that sequence after SDEs (thermostat loop) need the restarted
  noise. Phase 6 must change the SDE semantics to use the noise after the
  start time (using `Ito_Strong_Markov`) before proving them.

### 18. `fresh_end_draw` is false outside the state space (prototype `SHP_Fresh.thy`)
- Original (6F.0 prototype): `fresh_end (vimage_algebra (space M) U borel) draw k`
  for every start state `k`.
- Problem: a draw ends at once in state `k`, so `fresh_end` requires the constant
  `λω. Some k` to be measurable into `option_measure S`. A constant is measurable
  only if its value lies in the target space, and `space (option_measure S)` is
  `insert None (Some ` space S)`.
- Witness: any `S` with `k ∉ space S`, for example `S = count_space {}`. The
  source `space M` is non-empty (a probability space), so the clause fails.
- Fix: `fresh_end_draw` assumes `k ∈ space S` (6F.2). The same issue makes the
  hypothesis `⋀k'. fresh_end (Q k') β k'` of `fresh_end_seq` unsatisfiable for
  `β = draw` unless `space S = UNIV`; it should range over `k' ∈ space S` when
  6F.4 restates that lemma.

### 19. `fresh_end_seq` had insufficient and unsatisfiable hypotheses (prototype `SHP_Fresh.thy`)
- Original (6F.0 prototype, admitted): from `fresh_end P α k`,
  `⋀k'. fresh_end (Q k') β k'`, `consumes β`, joint measurability of `β`'s stop
  time in `(k', ω)` and of `β`'s process at each *fixed* time `t` into
  `option_measure (S ⊗ M)`, conclude `∃R. fresh_end R (α ; β) k`.
- Problems:
  1. The composite's trajectory at time `t` is `β`'s trajectory at the random time
     `t − T_α(ω)`, and its end state is `β`'s state at `β`'s random stop time.
     Measurability at fixed times does not give measurability at random times.
     Witness in the canonical model (`SHP_Fresh_Model`): `α` consumes the current draw
     `U ω` and then waits for that time; `β` runs until time 2 with state `[t ∈ N]` at time `t`,
     for a non-Borel `N ⊆ [0,1]`. `β` satisfies the old hypotheses, because its stop
     time and its process at each fixed time are constant. The composite's state at
     time 1 is `[1 − U ω ∈ N]`, and `{ω. U ω ∈ 1 − N}` is not in the product
     sigma-algebra of the model, so the composite's trajectory is not measurable.
  2. The composite past must contain the events of `β`'s past along `α`'s end. With
     an arbitrary family `Q k'`, there is no measurable joint past unless `Q` is
     chosen measurably in `k'`.
  3. `⋀k'. fresh_end (Q k') β k'` fails for `β = draw` at every `k' ∉ space S`
     (#18), so the lemma could not be used with a draw, a test or a conditional
     second part unless `space S = UNIV`.
  `consumes β` was not needed.
- Fix (6F.4): `fresh_end_seq` assumes `⋀k'. k' ∈ space S ⟹ fresh_end (Q k') β k'`
  and `fresh_meas β`. `fresh_meas` is `shp_measurable` of `SdL_measurable` at the
  fresh type: state measure `S ⊗ M` and the trivial outer outcome. It asks for joint
  measurability of the stop time and of the process in time, state and outcome, and it
  is closed under `;`, cond, pow and star (`fresh_meas_seq` etc.). The composite past
  `R` is generated by `P` and the events
  `{ω. ends α k ω ⟶ ((T_α ω, X_α ω), Y_α ω) ∈ D}`, where `D` ranges over the sets of
  `(borel ⊗ S) ⊗ M` whose section at every end time `r` and end state `k'` lies in
  `Q k'`. These sectionwise sets form a sigma-algebra for any family `Q`, so `Q` need
  not be measurable in `k'`. The conclusion now also records `sets P ⊆ sets R`, which
  `fresh_end_foplus` uses. `fresh_end` itself is unchanged. Proved via the general
  restart lemma `restart_event` (now also behind `fresh_end_restart`) and Dynkin's
  argument (`indep_event_sigma`).

### 20. Iteration does not preserve fresh ends (design claim in PLAN.md 6F.4)
- Original: PLAN.md step 6F.4 planned closure of `fresh_end` under the star
  ("cond, pow and star").
- Problem: at a stop time reached by instantaneous iterations, `SHP_star` follows the
  *least* power that attains it. The draws consumed by the trailing zero-time
  iterations are discarded, and whether they are discarded depends on those draws.
- Witness: `α` from state 0 assigns 1 if `U ≤ 1/2` and 2 otherwise, consuming the
  draw (`frand_assign`, time 0); from 1 it skips; from 2 it runs a clocked
  deterministic program for time 1 and moves to 1. `α` is fresh from every state.
  For `SHP_star α` from `(0, ω)`: if `U ω ≤ 1/2`, every power stops at time 0, so the
  loop ends at power 0, in state 0 with outcome `ω`. Otherwise it ends at time 1, at
  power 2, with outcome `θ 1 (δ ω)`. With `B = {U ≤ 1/2}`, the loop ends almost
  surely and `P(end outcome ∈ B) = 1/2 + 1/2 · 1/2 = 3/4 ≠ M(B) = 1/2`. So
  `fresh_end R (SHP_star α) 0` fails for every past `R`, since `space M ∈ sets R`.
- Fix: none yet. `fresh_end_pow` is proved, and so are `fresh_end_cond`,
  `fresh_end_test` and `fresh_end_foplus`. A fresh loop end needs a different design
  of the star's end point, or a restriction on `α`. With iterations of strictly
  positive duration the star never ends, so `fresh_end` would hold only vacuously.
  Deferred to the loop work of 6F.7.

### 20 (closed). Iteration did not preserve fresh ends
- Fixed by entry 21: with the new end point of `SHP_star`, `fresh_end_star`
  (`SHP_Fresh_Star.thy`, no sorry) gives `∃R. fresh_end R (SHP_star α) k` for a body `α`
  that is fresh from every state, jointly measurable (`fresh_meas`) and blocks by state
  (`blocks_by_state`). Without `blocks_by_state` the statement is false: for the body
  `?(U ≤ 1/2) ; draw`, the loop ends before the blocking iteration in an outcome with `U > 1/2`.
  The pathwise core is `ends_loop`/`end_loop`; the past is the stopped sigma-algebra
  `{A | ∀n. A ∩ {n-th power is the last taken} ∈ past of the n-th power}`.

### 21. Zero-time loops ended in the wrong state (`SHP_star`, SHP.thy)
- Original: at a final stop time `t` reached by instantaneous iterations, `SHP_star` took
  the state of the *least* power with stop time `≥ t` (second branch of `SHP_process_star`).
- Problem: this ignores iterations that run later in zero time, contradicting `;`, which
  shows the last zero-time state. It also looked ahead at later iterations (entry 20).
- Witness: `(?x<3 ; x:=x+1)* ; ?x≥3` from `x = 0`. Every power stops at time 0; the loop
  ended in the least power, `x = 0`, so `?x≥3` failed and the diamond was 0, although the loop
  runs `x := 1, 2, 3`.
- Fix: the time star (now `SHP_star_time` in `SHP_Time`) ends where the body blocks:
  at the final time it follows the power `n` with `loop_last_time` (it reaches `t` with a
  state, and power `n+1` reaches `t` without one); if there is none it is undefined.
  Before the final time the definition is unchanged. The former comparison theorem
  `SHP_star_eq_star` showed agreement with `SHP_star_orig` when every zero-time run
  of the body blocks. The unused comparison definition and theorem were removed in 7.6. Ported: `SHP_star_rep`, `SHP_process_star`, `SHP_process_star_cases`
  (same statement, so `ind`, `fdia_pow`, `consumes_star` are untouched),
  `shp_measurable_star` (one more countable branch), `P_star` (new `P_last`) and
  `φ_star` (bijection still exact), `freeze_star`. `shp_rcont_star` is unchanged.

### 22. Semantic change: loops ending by idling now diverge
- Original: `⟨skip*⟩ f` took the least power at the final time, so the loop ended in the
  initial state and `⟨skip*⟩ f = f` (also for any body that is idle on its final iteration).
- Change: an idle body never blocks, so the final instant has infinitely many non-blocking
  zero-time iterations and `SHP_star` is undefined there: `⟨skip*⟩ f = 0` for `f ≥ 0`
  (like a Zeno limit). No proved theorem depends on the old value: `ind` and every
  inherited rule keep their statements (`SHP_process_star_cases` has the same statement).
  A loop whose body can idle is therefore guarded by a test, as in `(?b ; α)* ; ?¬b`.
- Superseded for `SHP_star` by #44; still describes `SHP_star_time`.

### 23. `fresh_end_SDE` lacked a measurability hypothesis (prototype `SHP_Fresh.thy`)
- Original (6F.0 prototype, admitted): `sde_ok x b σ H k ⟹ ∃P. fresh_end P (SDE_fresh x b σ H) k`.
- Problem: `fresh_end` asks for the trajectory (`λω. map_option fst (…)`) to be measurable
  from the past `P ⊆ sets M` into `option_measure S`. While the SDE runs, its state is
  `put⇘x⇙ k (Y t ω)`, so the hypothesis says nothing about whether `put⇘x⇙ k` is measurable into `S`.
- Witness: state type `real`, `x` the identity lens, `b = 0`, `σ = 1`, `H = (λ_. True)`, and
  `S` the measure on `UNIV` whose sigma-algebra is generated by a non-Borel set `N`. In the
  canonical model (`SHP_Fresh_Model`), the state at time 1 is `W 1`, and
  `{ω. W 1 ω ∈ N}` is not an event of the model, which is not complete. So the trajectory
  is not measurable for any `P`.
- Fix (6F.3): `fresh_end_SDE` also assumes `put⇘x⇙ k ∈ borel →⇩M S`. This is the hypothesis that
  `SDE_process_measurable` and `SDE_fdia_borel_measurable` already use. In addition, the
  locale `sdl_fresh` gains the assumption `θ_generated`: the events are generated by real
  functions that are right-continuous along the orbits of the shift. The simple Markov
  property at fixed times (`θ_indep_past`) does not by itself give the strong Markov property
  at the exit time, because the abstract locale has no regularity of `θ` in time. The
  canonical model meets the assumption (`fresh_model_generated`), so the interpretation is
  still proved. No proved theorem changes: `fresh_end_SDE` was admitted.

## Superdense time (Phase 7, Decisions 13 and 14)

The superdense core (`SHP`, `SdL`, `SdL_measurable`, `SdL_SDE_Trace`, `SHP_Fresh`,
`SdL_box`) gives programs dTL-style trace semantics. The time-only semantics
(`SHP_Time`, `SdL_Time`) stays as the layer that `dflow` lifts and as the target of
`dproj` (`SdL_Projection`). Milestone 7.6 promoted the former `*_Dense*` theories
and moved the time APIs to explicit time-only names, without changing denotations.
The historical names in earlier entries describe the code at the time of the fix.

### 24. Semantic change: runs are traces, and the initial state is visible
- Original: a run was indexed by real time; a zero-time step left only its result, and
  `⟨α⟩f` counted undefined times as 0.
- Change: a run is a sequence of segments (point segments for discrete steps), and every
  trace starts with the initial state (Decision 14). `⟨α⟩f` (`SdL_fdia`) is the supremum over
  all visited positions, including zero-time states; the old reading is
  `⟨dproj α⟩ₜ f` (`SdL_Platzer`), with `⟨dproj α⟩ₜ f ≤ ⟨α⟩f` for `f ≥ 0`, strict for
  `x := 30 ; x := 20`, `f = max 0 x` (`platzer_strict`: 20 vs. at least 30). The value at
  the end state is the new modality `dfend` (⊥ if the run does not end).
- `dproj_seq` preserves agreement up to the stop time, not equality of the raw programs.
  A failed test followed by skip stops at time 0 without an end. At time 1 the projection
  of the composite still reads the test's initial state, while the composite of the
  projections returns `None`. The difference is outside the run.

### 25. Rules that are false for the superdense diamond, and their restatements
- `test` (`⟨?H⟩f = (H ? f : 0)`): with `H = False`, `f = 1` the diamond is 1. Restated
  as the trace `test`: `⟨?H⟩f = f`; the guard reading is `dtest_seq` (`⟨?H;α⟩f = (H ? ⟨α⟩f : f)`) and
  `dfend_test`.
- `assign` (`⟨x := e⟩f = f(σ k)`): `x := 0` from `x = 1`, `f = x` gives 1. Restated as the trace `assign`:
  `f k ⊔ f (σ k)`; the old content is `dfend_assign`.
- `fdia_discrete`, `fdia_seq_discrete`: with `P = None`, `f = 1` the diamond is 1, not 0.
  Restated `dfdia_discrete`.
- `fdia_foplus`, `fdia_frand_assign`: they gain a term for the state before the draw
  (`x := 0` from `x = 1`, `f = x`). Restated `dfdia_foplus`, `dfdia_frand_assign`; the old
  content holds for `dfend` (`dfend_foplus`, `dfend_frand_assign`).
- `example`, `example_step` (SdL_example): false without a precondition, since the
  diamond is at least the value at Z (`dexample_fails`: at `x = y = 1` the probability is
  1 > 1/3; `dexample_step_fails`). Restated `dexample`, `dexample_step` with
  `x² + y² ≤ 1/3` at Z.
- `diff`, `diff_random`: same text (`ddiff`, `ddiff_random`), but the prefix bound now
  also covers the initial and zero-time states, so the hypothesis is stronger.
- `dfdia_dclocked`, `dfdia_dSDE_fresh`: add `0 ≤ f` and that the program starts in its
  initial state (the old diamond counts undefined times as 0).
- `dshp_rcont_dflow` (new lemma) needs the lifted trajectory to be defined before its stop
  time: a trajectory undefined on (1, 2) with `f = 0` has old value constantly 0 but new
  value jumping to ⊥. The SDE meets it (`SDE_defined_before_stop`).
- `dfresh_end` forces `k ∈ space S` (`dfresh_end_space`), since the start state is a position.

### 26. Rules strengthened or restored
- Trace `seq_cont` (#9) holds unconditionally; `seq_eq` is exact:
  `⟨α;β⟩f = ⟨α⟩f ⊔ dfend α (⟨β⟩f)`.
- Trace `ind` without `0 ≤ g` (#11); `mon'` without `0 ≤ l` (#10, `dSDE_mon`,
  `dSDE_fresh_mon`); `f ≤ ⟨α⟩f` for every trace program (`dfdia_ge`). The start
  condition is only needed on the time side (`SHP_starts_time`).
- `;` is exactly associative (`SHP_seq_assoc`); the star diamond is the supremum over the powers
  (`dfdia_star_SUP`), with no `0 ≤ f`.
- #20 and #21 hold by construction: loops end at the last micro-step after which the body
  blocks (`SHP_star`, `dlast`). `dfresh_end_star` keeps `dblocks_by_state` (still necessary:
  a body testing "current draw ≤ 1/2" then drawing ends in an outcome with U > 1/2).
- `dfresh_end_seq`, `dfresh_end_pow`, `dfresh_end_foplus`: `fresh_meas β` weakened to
  measurability at each fixed position (`dfresh_meas_pos`): the composite shifts indices,
  not times, so #19 problem 1 disappears. It cannot be dropped: `x := U ; ?(x ∈ N)` with N
  non-Borel ends on the non-event `{U ∈ N}`.
- #22 updated: `skip*` still diverges, but now `⟨skip*⟩f = f` (the initial state is visible).
  See #44: `skip*` now ends.

### 27 (closed). SDE measurability in the start state
- `dshp_measurable_dSDE` assumes `shp_time_measurable (SDE1_time …)`, joint
  measurability of the time-only SDE in its start state. The scalar reference in
  #28 (`SDE_sc`) has this property for measurable data (`SDE_measurable` in
  `SdL_SDE_sem`). For the current program, `SDE_md_measurable` supplies it;
  `dshp_measurable_dSDE_meas` discharges it from `sde_meas` via the scalar bridge.
  The corresponding time-fresh result is `fresh_meas_SDE_fresh` for `SDE_fresh1_time`
  (via `fresh_meas_clocked`). Non-admissible data yield an immediate stop.
- It could not hold for the earlier program (now `SDE_ref`): the flow of each slice was
  chosen separately (`sde_slice_flow`, by `SOME`), so nothing relates the runs of
  different slices.

### 28. Semantic change: the SDE follows a regularised parametric flow
- Before (Phase 3 to 6F.3): from `k`, `SDE x b σ H` ran along the flow chosen for the slice
  of `k` (`sde_path`, `sde_exit`). This program is kept as `SDE_ref`.
- Change (`SdL_SDE_sem`): when `sde_meas S x b σ H` holds and `put⇘x⇙ k 0 ∈ space S`
  (`sde_regb`), the run from `k` is the pathwise regular version of one parametric flow for
  all slices (`sde_pflow`, `pflow_reg`, from `Ito_Param_Flow_Regular`) with its lifetime
  (`sde_Y`, `sde_T`). On the set where that version is not regular (`¬ sde_good`), the run
  stops at time 0 in `k`. At the stop time the state is the left limit when it exists
  (`pflow_left`). Otherwise the run is the reference run, so the program is `SDE_ref`.
- The change is only on a null set for each start state: `SDE_ae_ref` (for every `k`, a.s.
  same stop time and same trajectory as `SDE_ref`, via `sde_run_ae_ref`, which uses
  `ito_lsde_unique` on the augmented filtration). The pathwise reasons are that both runs
  are frozen at their left limit at the stop time (`sde_Y_left`), and that a.s. the
  regularised run is good and follows a genuine flow (`sde_run_flow`).
- Statements unchanged: `SDE_starts`, `SDE_mon`, `SDE_not_ok_fdia`, the `sdl_sde`
  interpretation, `SDE_rcont`, `SDE_process_measurable`, `SDE_time_measurable`,
  `SDE_fdia_borel_measurable`, `SDE_ville_aux`, `SDE_ville`, `SDE_ville_random_aux`, `diff`,
  `diff_random`, `fresh_end_SDE` and every superdense lemma about `dSDE`. No rule gains a
  premise. `fresh_end_SDE` is moved from the reference program (`fresh_end_SDE_ref`, now with
  the past given explicitly as the exit-time sigma-algebra) by `fresh_end_clocked_null`.
  That lemma says a fresh end whose past contains the null sets
  (`null_sets_ito_pre_sigma_augment`) survives a per-state null change of the program.
- Changed statement: `SDE_reach_approx` (an auxiliary lemma of the mechanisation) gains the
  premise `0 < sde_T x b σ H k ω` and is stated for the run actually used (`sde_T`, `sde_Y`
  in place of `sde_exit`, `sde_path`). Reason: off the good set the run stops at once, so
  the diamond is `φ k` and there is no time before the stop time; for `c ≤ φ k` the
  conclusion then has no witness. Its uses (`SDE_ville_aux`, `SDE_ville_random_aux`) supply
  the premise outside a null set.
- Changed definition: `sde_meas` (moved from `SHP_Fresh` to `SdL_SDE_sem`) gains the clause
  `get⇘x⇙ ∈ borel_measurable S`. Reason: the program starts the parametric flow at parameter
  `(put⇘x⇙ k 0, get⇘x⇙ k)`, which must be measurable in `k`. The other clauses do not imply it.
  Witness: state type `real`, `x` the identity lens, `b = σ = 0`, `H = (λ_. True)` and `S`
  on `UNIV` with the trivial sigma-algebra `{∅, UNIV}`. Then `(k, v) ↦ put⇘x⇙ k v = v` is
  measurable, but `get⇘x⇙ = id` is not measurable into `borel`. No proved theorem used
  `sde_meas` before (it only fed `sde_param_flow_exists`).
- `SdL_SDE_sem`'s `left_limit_rat` is replaced by the library copy `left_limit_rat_iff`
  (`Ito_Param_Flow_Regular`); same statement.

### 29. Fresh `diff` needs measurability in the state (PLAN.md 6F.5, `SdL_Dense_Fresh_SDE.thy`)
- Planned (PLAN.md, Fresh randomness design): after a prefix, `diff`/`diff_random` are re-proved
  from `fresh_end_restart` and `SDE_ville`, with `SHP_det_end α Z Z'` replaced by
  `fresh_end P α Z`, and otherwise the premises of `diff`.
- Change: `dfresh_diff` (and `dfresh_diff_split`, `dfresh_diff_prob`, the box forms) also assume
  `sde_meas S x b σ H` and `φ ∈ borel_measurable S`. The restart averages over the law of α's end
  state, so it needs the event `{(k', ω'). c ≤ ⟨SDE⟩φ (k', ω')}` to be measurable for `S ⊗ M`; this is
  `dfdia_sdl_measurable` for the SDE, which needs both. With a deterministic end state (`ddiff`) no
  joint measurability was needed. No witness that the premises are necessary is known (if the
  certificate is not measurable the composite event may fail to be an event, and then its
  probability is 0 in Isabelle); they are the hypotheses under which the restart applies.
- Weakened: `sde_coeffs`, `sde_open` are dropped (without them the SDE stops at once and
  `dSDE_ville_all` still holds), and the prefix bound is only needed on `space M`.
- No proved statement changed.


### 30. Entries 14 and 17 closed: fresh randomness in the superdense core (PLAN.md 6F.6)
- #14 (`SHP_oplus` correlates all choices) is closed. Deleted everywhere: `consts U`,
  `SHP_oplus` (`SHP.thy`), `doplus` and its lemmas (`SHP_Dense.thy`; `dval_oplus`,
  `dshp_rcont_oplus`, `doplus_fields`, `dshp_measurable_oplus` in `SdL_Dense_measurable.thy`),
  `P_oplus` and `φ_oplus` (`SdL_Platzer_Equiv.thy`). Nothing else depended on them (neither
  example nor thermostat used a choice). The choice is `dfoplus` (`SHP_Dense`): a conditional on
  the *current* draw `V (snd z)` whose branches begin with `ddraw δ`, so each choice consumes
  its own draw and continues in the outcome `δ ω`. Witness for the old defect: in
  `(α ⊕ₓ β) ; (α ⊕ₓ β)` both guards were `U ω ≤ x`, so the branch pairs `(α,β)` and `(β,α)`
  were never taken. Freshness of the draws: `dconsumes_foplus`, `dfresh_end_foplus` (the second
  guard reads `V (δ ω)`, independent of the first by `U_indep`/`δ_preserving`).
- Platzer's formulation, after freezing the draw (`SdL_Dense_Platzer.thy`): the choice and the
  draw are programs over the extended state, so the projection and `φ` apply unchanged
  (`φ_dproj_draw`, `φ_dproj_frand_assign`, `φ_dproj_foplus`, with `P_agree_cond`). The old
  operators survive as `dfreeze` (the clocked embedding with the constant shift):
  `dproj_dfreeze`, `φ_dproj_dfreeze`, `dfdia_dfreeze` (old diamond, for `0 ≤ f`), and
  `φ_freeze_seq/cond/pow/star/discrete` from the `freeze_*` homomorphism lemmas. What the
  global `U ω` guard did is now `dfoplus_frozen` (the guard reads the frozen draw of the start
  outcome) and `dfdia_foplus_freeze`: for frozen branches
  `⟨α ⊕ β⟩ f (k, ω) = f k ω ⊔ (V ω ≤ p ? ⟨α⟩ f k (δ ω) : ⟨β⟩ f k (δ ω))`. The branches run in
  `δ ω`, not `ω`: that is the change from #14.
- #17 (`α ; SDE` reuses the noise) is closed for fresh programs. `dSDE_fresh = dclocked θ (SDE …)`
  is driven by `W_{s+t} − W_s` after the end `s` of the prefix (`W_θ`), and `dfresh_diff`
  (#29) bounds `α ; dSDE_fresh` from a random end state. Ported examples:
  `SdL_Dense_Fresh_example.thy` (`dfexample`: precondition `x² + y² ≤ 1/3` at Z and bound 1/3
  as `dexample`; `dfexample_fails` is the counterexample without the precondition) and
  `SdL_Dense_Fresh_thermostat.thy` (`dfsystem`, every loop iteration driven by fresh
  increments; one-step bound `dfOn_SDE_temp_bound`). The reference programs with reused noise
  (`SdL_example`, `SdL_thermostat`, `SdL_Dense_*`) remain as the semantics that #17 describes;
  their proved statements are unaffected (`diff` needed a deterministic prefix).

### 31. Restatements of `mon'`, `distr` and `SHP_det_end` for fresh programs
- `mon'` (`SDE_mon`, `dSDE_mon`) becomes `dSDE_fresh_mon` (and `SDE_fresh_mon`): the bound on
  the formula must hold at **every** outcome, `app_sdl f (put x k v, ω') () ≤ l` for all `ω'`.
  The fresh diamond sees the state at time `t` together with the outcome `θ t ω`, not `ω`,
  so a bound at the start outcome is not enough. Witness: `f (k, ω') = 0` if `ω' = ω0` and `1`
  otherwise; `f ≤ 0` at the start outcome `ω0`, but at every `t > 0` with `θ t ω0 ≠ ω0` the
  diamond is `1`. For outcome-independent formulas (`SdL_fun`, `lift_sdl`) it is the old
  statement (`dfdia_dSDE_fresh`); the sign condition on `l` is dropped, as in #26.
  `dfOn_SDE_temp_bound` applies it to `lift_sdl (SdL_fun temp)`.
- `distr` becomes `dfrand_distr_end` (end modality, the old content) and `dfrand_distr` (diamond,
  with the extra term for the state before the draw, #25). The assigned state is
  `put l Z (X (V ω))` and the continuation is read at `δ ω`, not `ω`: the draw is consumed.
  The old `distr` itself is unchanged; its measure-theoretic core is now `prob_indicator_eq`
  (`SdL_prob.thy`, same proof), shared by all three. The form as an integral over `u ∈ [0,1]`
  (independence of `V` and `δ`, so the continuation does not depend on the draw) is not
  proved; the statements above are pointwise in `ω`. *Closed (6F.7, `SdL_Dense_Fresh_loop.thy`):*
  the integral form is `dfrand_assign_end_distr` / `dfrand_assign_distr`, from `draw_nn_integral`
  (`∫⁺ h (U ω) (δ ω) dM = ∫⁺u∈[0,1]. ∫⁺ h u dM`, via `prob_space.indep_freeze` of Ito_Integral).
  It needs `(u, ω) ↦ [event at the assigned state, outcome ω]` jointly measurable on
  `borel ⊗ M`, and the diamond form needs the formula at the start state to be independent of
  the outcome (as for `⊕`, #34).
- `SHP_det_end α Z Z'` becomes `dfresh_end P α Z` (#29, #19). On the extended state the end
  outcome is never deterministic: for `α = ddraw δ` and outcomes with `δ ω1 ≠ δ ω2` the end
  states differ, so `SHP_det_end` fails for every `Z'`, whereas `dfresh_end` holds
  (`dfresh_end_draw`). Deterministic prefixes of the example (a test and an assignment on the
  state) satisfy `dfresh_end` with the trivial past: `dfresh_end_test`, and the new
  `dfresh_end_assign` for `dfassign σ` (`σ k ∈ space S`), with `dfresh_meas_assign`.

### 32. The fresh example needs measurability of the coordinates (`SdL_Dense_Fresh_example.thy`)
- `dfresh_diff` assumes `sde_meas S x b σ H` (#29, #28), which includes `get⇘x⇙ ∈ borel_measurable S`.
  For the example it is derived (`example_sde_meas`, with the closed form `example_infdist` of
  the distance to the complement of the ball) from the locale assumptions of
  `SdL_example_fresh`: `get x`, `get y` measurable and `(k, v) ↦ put x k v` measurable. They
  are not consequences of the dataspace: with the trivial sigma-algebra on the state space
  `get x` is not measurable (witness of #28). `dfexample` also assumes `Z ∈ space S`, which
  every fresh end implies (`dfresh_end_space`); on `dexample` this was implicit.

### 33. The thermostat loop bound is per number of iterations, not per time (PLAN.md 6F.7, Decision 11)
- Decision 11 asks for `P(temp ≥ c within T) ≤ p` with a clock guard. A clock is not expressible
  in the present SDE construct: `dSDE x b σ H` evolves the single real coordinate `x` (here
  `temp`), so a clock evolving with `dt` alongside `temp` needs a two-dimensional SDE, which the
  logic does not have. The horizon is therefore the number of loop iterations:
  `dfsystem_upto N = dfassign [temp ↝ 20] ;D dpow N dfbody` with
  `dfsystem = dfassign [temp ↝ 20] ;D dstar dfbody` (`dfsystem_body`) and
  `⟨dfsystem⟩ temp = ⨆N ⟨dfsystem_upto N⟩ temp` (`dfsystem_SUP`).
- The level is strict: the event is `c < ⟨dfsystem_upto N⟩ temp`, i.e. some visited state has
  `temp > c` (`dfsystem_upto_dia_le` for the complement). With a non-strict level `≥ c` the
  supremum could equal `c` without any visited state reaching it.
- Bound (`dfsystem_upto_bound`, locale `thermostat_loop`): for `Z ∈ space S`, `temp Z ≤ c` and
  `25 < c`,
  `P(c < ⟨dfsystem_upto N⟩ temp) ≤ (N div 2) · sOff 25 / sOff c`, where
  `sOff x = ∫_{20}^{x} exp(-(y - decrease_rate)² / 0.1²) dy` is the scale function of the
  cooling SDE (`scale_fn`; its generator is 0, `scale_fn_generator`). Box form
  (`dfsystem_upto_safe`): `P(every visited state has temp ≤ c) ≥ 1 - (N div 2) · sOff 25 / sOff c`.
  Heating never exceeds 25 (`dfOn_SDE_temp_bound`); heating phases end at 25 and cooling phases
  at 20 almost surely (`dSDE_fresh_end_frontier`), so iterations alternate (`Iloop_step`), and
  only the `N div 2` cooling phases contribute.
- The infinite-horizon statement is trivial: the bound grows linearly in `N`. With the literal
  drift `temp - decrease_rate` (#16) the cooling phase from 25 escapes upward with probability
  exactly `sOff 25 / sOff c`, which is not small unless `decrease_rate` is well below 25
  (the drift then points towards 20 near 25); for `decrease_rate ≥ 25` the drift at 25 points
  upward and the ratio is close to 1. The bound is exact per cooling phase (the scale function
  gives the exit probability), so no better constant holds for this model.
- New locale assumptions (`thermostat_loop`, as for #32): `(k, v) ↦ put temp k v` and
  `put state · v` measurable, `get temp` measurable, `{k. state k = On}` measurable.

### 34. Rules for probabilistic choice `⊕` (PLAN.md 6F.7)
- End modality (`dfend_foplus_prob`): for measurable events,
  `P(T(⟨α ⊕_p β⟩_end f)) = p · P(T(⟨α⟩_end f)) + (1 - p) · P(T(⟨β⟩_end f))`, from independence of
  the draw `U` and the continuation `δ` (`draw_choice_prob`). No condition on `f`.
- Diamond (`dfdia_foplus_prob`): the same mixture, but only if `f` at the start state does not
  depend on the outcome (`fk`). Without it the rule is false: the diamond of `⊕` includes the
  start state read at the undrawn outcome `ω` (`dfdia_foplus`), whereas the branches are read at
  `δ ω`. Witness: `α = β = dfassign id`, `f (k, ω) = [U ω ≤ p]`, `T = (1 ≤ ·)`, `0 < p < 1`. Each
  branch gives `P(U (δ ω) ≤ p) = p` (`δ` preserves `M`), so the mixture is `p`; but
  `⟨α ⊕_p β⟩ f (k, ω) = max [U ω ≤ p] [U (δ ω) ≤ p]`, and `U` is independent of `δ`, so the left
  side is `1 - (1 - p)² > p`.
- Box forms by duality: `dfbox_foplus_prob`, `dfend_box_foplus_prob`; pathwise
  `dfbox_foplus`, `dfend_box_foplus`; continuations `dfoplus_seq`, `dfdia_foplus_seq_prob`,
  `dfend_foplus_seq_prob`.

### 35. The vector cut-off bound depends on the coefficient’s codomain (MD.6b)
The draft bound for the drift cut-off used `DIM('z) * L`, where `'z` need not
be the drift codomain. For example, take `U = (-1,1)` in ℝ, `b = (0,0)` and
`σ = id`. The common constant computed on the dense set is 1. At `x > 1`
each McShane-extended drift coordinate is `x - 1`, so the vector cut-off
has slope of norm √2 there. An unrelated one-dimensional `'z` gives the
false bound 1. `ito_lsde_param_cut_md` now uses the dimensions of the drift
and diffusion codomains respectively; it does not claim these bounds are sharp.

### 36. Per-start almost-sure agreement is not random-start substitution (MD.6b / MS.2)
`∀x. AE w. A x w` does not imply `AE w. A (ξ w) w`, even for a jointly
measurable `A`. On the unit interval with uniform measure, take `A x w` to
mean `x ≠ w` and `ξ w = w`. Every deterministic section has full measure,
but the substituted event is empty.

`ito_lsde_param_flow_md_good_AE` therefore keeps the start fixed *outside*
`AE`. For random-initial Ville, `ito_lsde_param_flow_md_exists_natural`
provides natural joint measurability for the **same** total pair used in the
ambient solution theorem. `ito_natural_future_indep_initial` gives the
independent outcome algebra. MS.2 must freeze a jointly measurable crossing
event against this algebra; the flow theorem alone proves no random-start bound.

### 37. The vector SDE uses a selected natural kernel even without state measurability (MS.2)
The scalar `SDE` of #28 is pointwise `SDE_ref` when `sde_regb` is false, and
`sde_run_flow` supplies a single almost-sure event for all starts on the slice.
Neither scalar theorem changes. The distinct vector program `SDE_md` instead
uses `sde_slice_kernel_md`: when the state-parametric branch is unavailable,
it selects a unit-parameter family from the sliced domain and coefficients.
Under the lens, coefficient and openness hypotheses of
`sde_slice_kernel_md_natural`, the raw selected pair (in either branch,
including the fallback) has joint natural progressivity and stopping in the
moving coordinate and outcome, without assuming measurability across states.
This is not an unconditional kernel property: invalid data are handled by the
program's zero-stop guard. Masking the lifetime by whole-path goodness is not
claimed to preserve the stopping-time property. Its choice is invariant under putting
another value into the same lens (`sde_slice_kernel_md_put`). On its own this
does not give joint program measurability across separately selected slices
(#27). Under `sde_meas_md`, however, the parametric branch is available and
`SDE_md_measurable` (`SdL_SDE_Measurable_MD`) proves `shp_measurable (SDE_md
x b σ H)`. The quantifiers are not exchanged; the joint measurability comes
from the parametric kernel. Together with `SDE_md_rcont`,
`SDE_md_defined_before_stop` and `fresh_end_SDE_md` (`SdL_SDE_Fresh_MD`), it
discharges the fresh-rule premises of #29 for the vector program.

The selected family gives only sectionwise almost-sure agreement
(`sde_slice_kernel_md_good_AE`; the diagonal example in #36 rules out upgrading
this by quantifier exchange). `SDE_md_ae_ref` compares the vector program, for
each fixed start, with a genuine reference solution from that start. There is
no pointwise identity with the scalar fallback: for instance, when a selected
path fails the time-zero certificate on a null outcome, `SDE_md` stops there
at zero while the admissible reference solution has positive lifetime on every
outcome. A positive finite endpoint is still observed only at a left limit.

### 38. Random-start Ville for the vector SDE by freezing the start (MS.2)
- Statement: `SDE_md_ville_random` (`SdL_SDE_Ville_MD`) gives `ville_random (SDE_md x b σ H)
  x φ Z`: for a start `put⇘x⇙ Z (R ω)` with `R` and `A` measurable at time 0 and `φ ≤ B < c`
  on that start over `A`, the event `{ω ∈ A. c ≤ ⟨SDE_md⟩φ (put⇘x⇙ Z (R ω)) ω}` lies in an event
  of measure at most `B · P(A) / c`. `SDE_md_ville_at`/`SDE_md_ville_all` give the
  deterministic-start form.
- Route: the per-start bound is taken with the start fixed, and the random start is
  substituted only through independence, never into `∀x. AE ω. …` (#36). The inclusion
  `SDE_md_dia_hit` holds for every outcome, not almost everywhere. Its target is the hit
  event `sde_hit_md`: the start already meets `c`, or for every `n` the path crosses
  `c - 1/Suc n`. The crossing event is jointly measurable in the start and the future
  noise (`sde_hit_md_measurable`, against `ito_natural_future`). The per-start bound
  (`ville_natural_kernel_md_random`, Ito_Integral `Ito_Param_Ville_Random`) is then
  integrated over the law of the time-0 start by `indep_freeze_event_le`
  (`Indep_Freeze`).
- Threshold witness: the non-strict event `∃t. c ≤ φ (Y t)` misses outcomes where `c` is an
  unattained supremum of `φ` along the path, while the diamond reaches `c`. So the hit event
  uses the thresholds `c - 1/Suc n`.
- Split witness: bounding the time-zero part and the crossing part separately on all of
  `A` and adding them is unsound. With `φ (start) = c` and a positive crossing probability,
  Markov and Ville each contribute `φ`, giving `2φ`. The proof therefore uses the single hit
  event, whose time-zero disjunct is inside the frozen per-start bound.
- Strengthened: `SDE_md_ville_random`, `SDE_md_ville_at` and `SDE_md_ville_all` have no
  `vwb_lens`, `sde_coeffs_md` or `sde_open` premise. When the data are invalid,
  `sde_ok_md` fails and the program stops at once (`SDE_md_not_ok_fdia`), so the bound is
  trivial.
- Rules (`SdL_SDE_Rules_MD`): `diff_md`, `diff_random_md`, `ddiff_md`, `ddiff_random_md`,
  `dbox_diff_md`, `dbox_diff_safe_md` and the seven `dfresh_*_md` rules are the scalar statements
  with `SDE ↦ SDE_md`, `dSDE ↦ dSDE_md`, `dSDE_fresh ↦ dSDE_fresh_md`, `L ↦ L_md`,
  `sde_c2 ↦ sde_c2_md`, `sde_meas ↦ sde_meas_md`. They drop the premises `vwb_lens x`,
  `sde_coeffs` and `sde_open`, which is a strengthening for the reason above. Each is an
  instance of the program-generic `_gen` rule. Only the monotonicity adapters `dSDE_md_mon`
  and `dSDE_fresh_md_mon` keep `vwb_lens x`.
- No proved statement changed. The scalar `SDE`, its rules and #28 are untouched.

### 39. The program `SDE` is now the Euclidean program (T12; PLAN Decision 15)
- Change: `SDE` (and `dSDE`, `SDE_fresh`, `dSDE_fresh`) is now the vector program of #37
  (formerly `SDE_md`), with `x :: 'v ⟹ 's`, `'v::euclidean_space` and one `unit` column.
  The abbreviations `SDE1`, `dSDE1`, `SDE_fresh1`, `dSDE_fresh1` are the scalar instance
  `SDE x b (λk _. σ k) H`. The wrappers `SDE_md`, `dSDE_md`, `SDE_fresh_md` and
  `dSDE_fresh_md` are deleted. These are the T12 names; after 7.6, the trace
  forms are `SDE`, `SDE1`, `SDE_fresh`, `SDE_fresh1`, and the underlying
  time programs have the `_time` suffix.
- Semantics: on per-start null sets the pointwise behaviour differs from #28. For example,
  the vector program stops at time 0 on a null set even when its data are valid (#37).
  The uniform null set over the starts of a slice (`sde_run_flow`) has no counterpart.
  No statement depends on it: the rules use the per-start reference (`SDE_md_ae_ref`)
  and random-start Ville by freezing (#38).
- The old scalar program is kept as `SDE_sc` in `SdL_SDE_sem`, as a reference, with its
  lemmas (`sde_run_flow`, `sde_regb`, `sde_pflow`, `SDE_reach_approx`). The rules there
  are renamed `diff_sc` and `diff_random_sc`. `SdL_SDE_sem` is no longer a sublocale of
  `sdl_sde`; the sublocale now lives in `SdL_SDE_Scalar`.
- Locale `sdl_sde` (`SdL_SDE`): the program is polymorphic in `'v`, and `SDE_starts` loses
  its `vwb_lens x` premise. This is a strengthening.
- Every other lemma keeps its name, and its statement is the old text with `SDE ↦ SDE1`
  (etc.) substituted. This was checked mechanically against c3477bd. The scalar rules
  (`diff`, `diff_random`, `ddiff`, `dfresh_diff`, …) keep their premises, some of which
  are now unused (`vwb_lens`, `sde_coeffs`, `sde_open`). They are proved from the
  vector rules through the bridges `sde_ok_md_real`, `sde_c2_md_real`, `L_md_real`,
  `sde_meas_md_real`, `SDE1_ville_at`, `SDE1_ville_random` and `SDE1_not_ok_fdia`.
  `dfsystem_upto_bound` is byte-identical.
- Exceptions to the substitution rule: `dSDE_fresh_eq` is now stated at the general
  type, and the fact labels of `sde_run_md_measurable_at` are renamed (`good_at`, …)
  to avoid a duplicate-fact clash in the `fresh_model` interpretation. `SDE_fresh_mon`
  and `dSDE_mon` keep an `sde_open` premise that is no longer used.

### 40. The original 2-D example is restored (MS.3)
- Original (`d38c2e7`, `SdL_example.example`): the 2-D SDE `dx = -x/2 dt - y dW`,
  `dy = -y/2 dt + x dW`, with coefficients given as substitutions on the whole state. The
  generator computation was a `sorry`.
- Since Phase 3, `SdL_example` has used a scalar stand-in, `dx = -x/2 dt + x dW`, chosen so
  that the generator of `x² + y²` is still 0. No entry recorded this until now. The scalar
  examples stay as regressions.
- The time-only `example_2d` (`SdL_Time_example_2D`) is proved for `SDE_time (x +⇩L y)` with `b = (-x/2, -y/2)`,
  `σ = (-y, x)` and one driver. It has the original statement; `prob_space M` is no longer
  a hypothesis, because the locale supplies it. The generator of `x² + y²` is exactly 0 on
  `H` (`example_2d_generator_eq`), and `sde_c2_md` comes from `ito_c2_on_md_dist_sq`.
- The trace and fresh versions, `dexample_2d` (`SdL_example_2D`) and `dfexample_2d`
  (`SdL_Fresh_example_2D`), have the preconditions of #24/#25 (the precondition holds
  at `Z`) and of #32 (`Z ∈ space S`). `dexample_2d_fails` and `dfexample_2d_fails` show that
  the precondition cannot be dropped, as in the scalar versions.
- The fresh version adds one locale assumption, `put_y_meas` (`SdL_example_fresh_2d`), as
  #32 did for `put⇘x⇙`. It is needed for `put⇘x +⇩L y⇙` and does not follow from the
  dataspace (see the trivial-sigma-algebra witness of #28).
- Representation: the coefficients are vectors on the lens `x +⇩L y` instead of
  substitutions on the whole state. The dynamics are the same.
- Non-vacuity: the vector rules have no coefficient premise, so a bound would also hold
  trivially for a program that stops at once. `example_2d_ok` shows `sde_ok_md` on `H`,
  so the SDE genuinely runs.

### 41. The thermostat bound with a true time horizon (MS.4; completes Decision 11 after #33)
- #33 bounded the thermostat per number of loop iterations: with only a scalar SDE, a clock
  could not evolve with `dt` alongside `temp`. With the Euclidean `SDE` (T12, #39) the clock
  can be expressed, and Decision 11 is met with a time horizon. The iteration-horizon results
  of #33 (`dfsystem_upto_bound`, `dfsystem_upto_safe`, `dfsystem_SUP`) are kept unchanged as
  regressions.
- Model (`SdL_Fresh_thermostat_clock`): locale `thermostat_clock` is `thermostat_loop`
  plus a dataspace variable `clock :: real` and the assumptions `clock_put_meas` and
  `clock_get_meas`, the analogues of the #32 assumptions for `temp`. Each mode is a 2-D SDE on
  the lens `temp +⇩L clock` with one driver, drift `(temp + increase_rate, 1)` or
  `(temp − decrease_rate, 1)` and diffusion `(0.1, 0)`. These are the literal drifts of #16.
- Guard: PLAN asked for `clock ≤ T`; the formal guard is `clock < T`. It appears in the SDE
  domains `(temp < 25 ∧ clock < T)` and `(temp > 20 ∧ clock < T)` and in the loop test of
  `dfbodyT T = ?(clock < T) ; (update ; mode)`. An SDE domain must be open (`sde_open`). With
  `clock ≤ T` the SDE would not be admissible anywhere and would stop at once, which would
  make every bound vacuous. With `<`, the SDE stops at the first time `clock = T`, the same
  stopping time a closed guard would give. The loop body blocks once `clock ≥ T`
  (`dfbodyT_blocks`, Decision 10), so `dfsystemT T = [temp ↝ 20, clock ↝ 0] ; (dfbodyT T)*`
  observes exactly the time interval `[0, T]`. Non-vacuity: `On_ok_md` and `Off_ok_md` show
  `sde_ok_md` whenever the domain holds.
- Bound (`dfsystemT_bound`, stated with `emeasure M`, which equals the probability): for
  `Z ∈ space S`, `temp Z ≤ c`, `25 < c`, `β ≥ 0`, `u > 0` and `T < n·u`,
  `P(c < ⟨dfsystemT T⟩ temp) ≤ n · sOff 25 / sOff c + n·exp(λu − 5β) / (n − T/u)`, where
  `λ = heat_rate β = β(25 + increase_rate) + β²/200`, which is nonnegative by `inc_pos`.
  Explicit form (`dfsystemT_bound_explicit`, `β > 0`):
  `P(c < ⟨dfsystemT T⟩ temp) ≤ (⌈2λT⌉ + 1) · sOff 25 / sOff c + 2·exp(1 − 5β)`.
- Proof: after 2n iterations of the body, either the temperature has already exceeded `c`,
  or the iteration ended with `clock < T`. The first case comes from a cooling phase
  escaping: as in #33, this is bounded per phase by the scale function, and heating phases
  cannot exceed 25. In the second case the clock never decreases (`body_clock_mono`, by
  Ville's inequality applied to `exp(μ·(clock k − clock s))`, which rules out `Dback`). So
  more than `n − T/u` heating phases took less than `u`. Each such phase has probability at
  most `exp(λu − 5β)`, by Ville's inequality for `exp(β·temp − λ·clock)`, a supermartingale
  on the heating domain (`heat_ville`). Markov's inequality for counts finishes the bound.
- Caveats: the bound grows linearly in `T`, and it is small only when `sOff 25 / sOff c` is,
  i.e. when `decrease_rate` is well below 25 (#16, #33). The phase-count term is a
  Chernoff-type bound and is not tight. This is a probability bound for the stated model,
  not a safety guarantee for a thermostat.
- New generic results:
  - In `SdL_Dense_Fresh_horizon`: `dfdia_star_horizon` (a loop whose body blocks outside a
    guard), `dfresh_pow_bound_first` (union bound over first exceedances),
    `emeasure_count_ge` (Markov's inequality for counts), `card_short_steps`,
    `dSDE_fresh_md_not_ok`, `dfresh_end_dSDE_md_not_ok`, `dfresh_end_dSDE_md_all` and
    `dSDE_fresh_md_end_frontier`.
  - In Ito_Integral `Ito_Dynkin_Vector_Extras`: `ito_c2_on_md_blinfun_affine` and
    `ito_c2_on_md_compose_real_on`.

### 42. Several drivers; the one-driver program is the `unit` instance (MS.5; PLAN Decisions 20–21)
No soundness defect. This entry records how the MS.5 restructuring changed locales and
internal statements (phases F and S of `notes/ms5_design.md`).
- (i) Phase F: `sdl_fresh` is regrouped as `sdl_brownian + sdl_fresh_base + W_θ/W_δ`. The
  parameters and assumptions are identical, so the predicate is unchanged. Only
  `sdl_fresh_axioms`/`.intro` changed, and `fresh_model_sdl_fresh` was adapted. `W_θ`/`W_δ`
  remain unused.
- (ii) Phase F: the generic rules and the fresh machinery live in the driver-free locales
  `sdl_filtered`/`sdl_fresh_base`. Their statements are unchanged.
- (iii) Phase S: `sdl_brownian` and `sdl_fresh` are unprefixed sublocales of
  `sdl_multi_brownian`/`sdl_multi_fresh` at `'i = unit` (`SdL_SDE_Kernel_MD`,
  `SHP_Fresh_Time`), and the one-driver program is that instance. Every user-facing name
  keeps its text. This was checked by restating the 55 API statements verbatim in a scratch
  theory before and after the cut; Examples, Platzer and Syntax are unchanged.
  - Semantics: the kernel is selected progressive in `multi_past (λ_. W)` instead of in the
    natural filtration of `W`. That gives a different version for each start, but an
    a.s.-equal one, so no user-facing statement changes and #36–38 still apply.
    `SDE_md_ae_ref_single` keeps the old text of `SDE_md_ae_ref` and is proved from the
    generic lemma.
  - Internal lemmas that now exist only in the generic form: `sde_param_coeffs_md`,
    `sde_slice_param_coeffs_md`, `sde_kernel_md` (definition and lemma),
    `sde_kernel_md_left_measurable`, `sde_kernel_md_section`,
    `sde_kernel_md_section_good_AE`, `sde_slice_kernel_md` (column form),
    `sde_slice_kernel_md_unit`, `sde_slice_kernel_md_natural`,
    `sde_slice_kernel_md_good_AE`, `sde_ok_md_slice`, `sde_reference_md_exists`,
    `sde_run_md_good_AE`, `sde_run_md_ae_ref`, `SDE_md_ae_ref`,
    `sde_kernel_md_natural_data`, `sde_cross_md_measurable`, `sde_cross_md_event`,
    `sde_hit_md_measurable`, `sde_kernel_md_natural_slice`, `sde_reference_md`
    (definition) and `sde_reference_md_props`. None was used outside the deleted one-driver
    blocks.
  - What changed in their text: the reference premise `ito_lsde_props_md … (λv. σ (put k v) ())`
    became `rmb.ito_lsde_props_multi_md … (λi v. σ (put k v) i)`, which is equivalent at
    unit by `ito_lsde_props_multi_md_single`. The filtrations `past`/`ito_natural_future`
    became `rmb.multi_past`/`rmb.multi_natural_future`. `sde_unit_column` is deleted.
  - Naming: `sdl_multi_brownian` imports `relative_multi_brownian` under the mandatory
    qualifier `rmb`, because unqualified its abbreviation `X` clashes with
    `borel_brownian_motion.X` (experiment E0). The assumptions of `sdl_multi_fresh` are named
    `W_θ_multi`/`W_δ_multi`, with unchanged text: under the global interpretation
    `fresh_model: sdl_fresh`, equal names gave a duplicate-fact error.

### 43. The safety rules no longer need the safe event to be measurable (PLAN Decision 22, item 1)
No soundness defect. The safety rules come from our own design; the original development has
none. They concluded `1 - p ≤ 𝒫(ω in M. ∀v ∈ tr_states (SHP_trace (α ; β) Z ω). safe v)` under
the premise that this event is in `sets M`. For an arbitrary `safe`, the event quantifies over
uncountably many trace positions. It need not be measurable without completion or a début
theorem, so the premise could not be discharged in general. It could not simply be dropped
either: in Isabelle a non-measurable set has measure 0, so the conclusion would be false.
- New `_inner` rules need no measurability premise, on either the safe event or the box event.
  They conclude `∃A∈sets M. 1 - p ≤ measure M A ∧ (∀ω∈A. ∀v ∈ tr_states (…). safe v)`, a lower
  bound on the inner probability that is attained by a measurable set.
  - `SdL_box`: `dbox_diff_safe_gen_inner`, `dbox_diff_safe_inner`.
  - `SdL_SDE_Rules_MD`: `dbox_diff_safe_md_inner`, `dfresh_box_diff_safe_prob_md_inner`,
    `dfresh_box_diff_safe_md_inner`.
  - `SdL_Fresh_SDE`: `dfresh_box_diff_safe_prob(_gen)_inner`, `dfresh_box_diff_safe(_gen)_inner`.
  - The `_prob` forms also replace the measurability premise on the prefix event: any
    measurable cover `C` of it will do, and the bound uses `measure M C`.
- The box rules gain inner forms the same way, without their box-event premise:
  `dbox_diff_gen_inner`, `dbox_diff_inner`, `dbox_diff_md_inner`, `dfresh_box_diff_gen_inner`,
  `dfresh_box_diff_inner` and `dfresh_box_diff_md_inner`.
- Key lemma: `ddiff_gen_cover` (`SdL_SDE_Trace`) returns the measurable cover of the diamond
  event that `ddiff_gen` already built from `ville_at`. The fresh rules use
  `dfresh_diff_split_q(_gen)`.
- Statement changes:
  - `dbox_diff_safe_gen`, `dbox_diff_safe` and `dbox_diff_safe_md` lose the box-event premise
    `ev`. Their premises are otherwise unchanged and the conclusion is the same, so this is a
    strengthening. A scratch theory proves the old text (with `ev`) from the new rules.
  - Every other old rule keeps its exact text: `dbox_diff(_gen,_md)`,
    `dfresh_box_diff(_gen,_md)`, `dfresh_box_diff_safe(_prob)(_gen,_md)` and `ddiff_gen`.
    The old safety rules are now corollaries via `prob_space.prob_inner_le`.
- Helper for the old form: `dfdia_sublevel_sets` (`SdL_box`) proves the safe event measurable
  when `safe` is a sublevel set `f ≤ c` of a measurable formula that is right-continuous along
  the program, for example `infdist` to a closed set.

### 44. Semantic change: idle loops end (fixpoint exit) (PLAN Decision 22, item 2; updates #22)
- Original: `⟨skip*⟩ f = f`, ending in the initial state (#22). After #21/#22 the time-only loop
  diverged at an idle final instant (`⟨skip*⟩ₜ f = 0`). The superdense loop (#24, #26) sees the
  initial state, so `⟨skip*⟩ f = f`, but it still diverged: the end and what follows the loop
  were lost.
- Problem: an idle body never blocks, so `SHP_star` took infinitely many zero-time
  iterations and never ended, although by determinism (fixed outcome) every iteration after an
  idle one repeats it.
- Witness: `dfend (SHP_star SHP_skip) f = ⊥` (old) and `= f` (new) (`dfend_skip_star`).
  `⟨skip* ; x := 1⟩ x` from `x = 0`: old `0`, new `1`. Likewise `(x := x)*`.
  The diamond of the loop itself is unchanged (`⟨skip*⟩ f = f` before and after).
- Fix: `SHP_idles α k ω`: the body ends in `k` with zero duration. In the fresh skew product
  this also fixes the remaining outcome, so the iteration consumes no randomness. The loop
  stops at the least power `n` with `dstop`: the body blocks at once after `n` (`dlast`), or
  power `n` took an idle iteration (`didle`). After an idle exit the loop is the power that
  took the idle iteration. So the loop visits exactly the states of its powers, and `ind`,
  `dfdia_star_SUP`, `dfbox_star`, `dfbox_ind`, `dshp_rcont_star`, `dconsumes_star` and every
  example keep their statements. Bodies that never idle have the old loop (`dstop_no_idle`).
- Statement changes (premises added; each premise is necessary):
  - `dshp_measurable_star`, `dstar_*_measurable`, `dfresh_meas_star`: the idle event is
    measurable. Witness without it: `S = M` = the reals with the countable–cocountable
    σ-algebra and the cocountable measure, and the body `x := ω` (`discrete_SHP (λk ω. Some ω)`).
    The loop stops at power 1 (`tr_len = 2`) if `k = ω` and at power 2 (`tr_len = 4`)
    otherwise. So `{tr_len = 2}` is the diagonal, which is not in `S ⊗ M`. Holds when the body never idles
    (`idles_pred_never`) or `S` has a measurable diagonal (`idles_pred_diag`).
  - `dfresh_end_star`: the idle event is measurable, and `didles_by_state` (idling reads only
    the state, as `dblocks_by_state` does for blocking). Witness without the latter, in the
    canonical model: the zero-time outcome map `e ω = (if U ω ≤ 1/2 then ω else h ω)`. Here
    `h` replaces the second draw `d` by `1 - d`, so it preserves `U` and the measure. The body
    `(k, ω) ↦ (k, e ω)` is fresh from every state with the trivial past, never blocks, and is
    measurable. Its loop idles at once when `U ≤ 1/2`. Otherwise it alternates between `ω` and
    `h ω` (up to a null set) and does not end. So the loop ends with probability 1/2, and its
    end outcome lies in `{U ≤ 1/2}`. `P(ends ∧ U(end) > 1/2) = 0 ≠ P(ends) · 1/2`. Under the old
    semantics this loop never ended, and the rule held vacuously.
    `dfresh_end_star_no_idle` keeps the old premise list for bodies that never idle.
    Limitation: a body that draws and can return to its start pair on a null set of outcomes
    (for example rejection sampling without a counter) violates `didles_by_state`. Lifting this
    to "almost surely" belongs with item 3 of Decision 22. Lifted in #45.
  - `dproj_star`, `φ_dproj_star`: the body never idles. Witness: `skip`. The projection of the
    new `skip*` ends in `k` at time 0, while `SHP_star_time (dproj skip)` is undefined there.
- Unchanged: the time-only loop `SHP_star_time` (it keeps `⟨skip*⟩ₜ f = 0`; it is the projection
  target only), `SdL_Platzer_Equiv`, the SDE and fresh time layers, `SdL_Syntax`.
- #22 is closed for the superdense semantics.

### 45. The loop fresh-end rule with blocking and idling decided almost surely (PLAN Decision 22, item 3; Decision 23)
No soundness defect: a strengthening of our own rule. `dfresh_end_star` required that blocking
(`dblocks_by_state`, #20 (closed), #26) and idling (`didles_by_state`, #44) read only the state.
This excluded bodies that depend on the outcome only on a null set, for example rejection sampling
without a counter, `(?(x ∉ A) ; x := U)*`. That body idles exactly when `x ∉ A`, the draw equals
the old `x`, and the draw stream is constant.
- New premise `dae_by_state Q`: from each state in the space, the event `Q` of the state and the
  remaining outcome holds almost surely or fails almost surely. `dfresh_end_star` now takes
  `dae_by_state (λz. SHP_blocks α z ())` and `dae_by_state (λz. SHP_idles α z ())`. The
  other premises are unchanged.
- The premise is still necessary in this form. The witnesses of #20 (closed)/#26
  (`?(U ≤ 1/2) ; draw`: blocking has probability 1/2 from every state) and of #44 (idling with
  probability 1/2) violate it.
- Proof: `dfresh_end` is closed under adding `M`-null sets to the past (`dnull_ext`,
  `dfresh_end_null_ext`; this is not a completion, since only events of `M` are added). The stop
  events lie in the extended pasts (`dfresh_end_ae_event`). The end outcome of each power is
  independent of the past with law `M`, so the event differs from a past event by a null set
  (Fubini, via `dfresh_end_restart`).
- Old statement kept verbatim as `dfresh_end_star_by_state`, via `dblocks_by_state_ae` and
  `didles_by_state_ae`. `dfresh_end_star_no_idle` keeps its statement.
- Worked example: `dfresh_end_star_rejection`, which uses `drej_body` and `U_eq_null`.
- Limitation: the idle set must still be measurable (#44). An almost-sure version would need the
  loop's measurability (`dfresh_meas_star`) up to null sets.

### 46. Unused premises dropped (PLAN Decision 22, item 4; follows up #39)
No soundness defect. The rules below were strengthened: their conclusions are unchanged and
they have fewer premises. The premises dropped were no longer used by any proof. Most became
unused when the scalar rules were derived from the vector rules (#39).
- `vwb_lens x`, `sde_coeffs` and `sde_open` dropped from: `diff` (`SdL_SDE_Scalar`); `ddiff`
  (`SdL_SDE_Trace`); `dbox_diff`, `dbox_diff_inner`, `dbox_diff_safe`, `dbox_diff_safe_inner`
  (`SdL_box`).
- `sde_coeffs` dropped from: `SDE1_ville_random_aux`, `diff_random` (`SdL_SDE_Scalar`);
  `dSDE_ville_random_aux`, `ddiff_random` (`SdL_SDE_Trace`). These keep `vwb_lens x` and
  `sde_open`, which `L_md_real` uses.
- `sde_open` dropped from: `dSDE_mon` (`SdL_SDE_Trace`), `SDE_fresh_mon` (`SHP_Fresh_Time`),
  `dSDE_fresh_mon` (`SHP_Fresh`). They keep `vwb_lens x`, which `SDE_md_process_closure` uses
  in the non-admissible case. `SDE1_mon` keeps it for the same reason.
- Locale `sdl_sde`, assumption `mon'`: the premise `sde_open x H` dropped. This makes the
  assumption stronger. Its only interpretation, `SdL_SDE_Scalar`, still discharges it, and
  nothing uses the weaker form.
- `vwb_lens x` dropped from:
  - `SdL_SDE_Trace`: `dfdia_dSDE`, `dSDE_ville_aux`, `dSDE_ville`, `dshp_measurable_dSDE`,
    `dshp_measurable_dSDE_meas`.
  - `SHP_Fresh_Time`: `SDE_fresh_starts`.
  - `SHP_Fresh`: `dfdia_dSDE_fresh`.
  - `SdL_Fresh_SDE`: `dSDE_ville_all`, `dfresh_diff_events`, `dfresh_diff_split`,
    `dfresh_diff_split_q`, `dfresh_diff_prob`, `dfresh_diff`, `dfresh_box_diff`,
    `dfresh_box_diff_inner`, `dfresh_box_diff_safe(_prob)`,
    `dfresh_box_diff_safe(_prob)_inner`, `dshp_rcont_dSDE_fresh`.
- Callers in Examples drop the corresponding subgoals and `OF` arguments. Some example-local
  lemmas in `SdL_Fresh_loop` (`dSDE_fresh_fin`, `dSDE_fresh_not_ok`, …) still state
  `vwb_lens x`; they are examples, not rules.

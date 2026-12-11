# Plan: from axioms to theorems

Goal: replace every `axiomatization` in `SdL.thy` and `SdL_prob.thy` with proved
theorems, using the sibling `Ito_Integral` session for the stochastic content.
Phases are ordered by dependency; each ends in a checkable milestone.

## Status of the axioms

| Axiom | Nature | Phase |
|---|---|---|
| `seq`, `seq'`, `scale`, `pos`, `mon` | pathwise facts about the sup-semantics | 1 |
| `seq_cont` | false in general; replace with `seq'` plus "β starts where it is started" | 1 |
| `ind` | pathwise, needs a correct `SHP_star` | 1 |
| `mon'` | pathwise, once `SDE` has a semantics | 3 |
| `distr` | essentially `prob = integral of indicator`; needs measurability | 2 |
| `diff` | **inconsistent as stated** (no `k > 0`); Platzer Thm 4: Dynkin + Ville | 4–5 |

## Steps for Phases 0–1

Validation for every step: IC2 check (Isabelle2025-2, parent heap `SdL_Base`) of
all theories in `ROOT`, then `ic2 query sorry`; the only admitted proofs allowed
were the pre-existing `L` computations in `SdL_example` and `temp_safe`.
Since 2026-12-04 the `SdL` session has no sorries and builds without `quick_and_dirty`.

- [x] 0.1 `ereal` stop times.
  - Done: existing proofs went through unchanged; the abandoned `fdia_mono` attempt was removed (proved in 1.1).
  - Files: `SHP.thy`, `SdL.thy` (diamond range `ereal t ≤ stop`), `SdL_Platzer_Equiv.thy`.
  - `SHP_seq`: if `stop_α = ∞` then β never runs and the total is `∞`.
- [x] 0.2 `ereal`-valued formulas and sound axiom statements.
  - Done. `mon'` sits in its own `axiomatization`: its `topological_space` sort
    otherwise spreads to every axiom in the block. The example now proves its
    `α`-bound via a direct lemma `fdia_seq_discrete`; only the `L` subgoal is admitted.
  - Files: `SdL.thy`, `SdL_prob.thy`, `SdL_Platzer_Equiv.thy`, `SdL_example.thy`, `SdL_thermostat.thy`.
  - `sdl` = `'s ⇒ 'a ⇒ ereal`; drop the `real_vector`/`ring` instances in favour of
    `zero`, `one`, `plus`, `minus`, `uminus`, `times`, `scaleR` (`r *R f = ereal r * f`).
  - Axioms: `scale` gets `0 ≤ s`; `seq_cont` is replaced by `SHP_starts` and the
    SDE axiom `SDE_starts`; `mon'` is restated over `closure (Collect H)` with
    `H k` and `0 ≤ l`; `diff` is restated in `α ; SDE` form with `prob_space M`,
    `0 < k`, `0 ≤ f` and `⟨α⟩ f ≤ k p`. `diff'` and its measurability `sorry`
    disappear (measurability returns in Phase 2).
- [x] 1.1 Prove `pos`, `mon`, `fdia_mono`, `scale`.
  - Done (`mon` subsumes `fdia_mono`): `Sup_mono`; the t = 0 element; `Sup_ereal_mult_left'`.
- [x] 1.2 Prove `seq` (split time at `stop_α`); derive `seq'`, `starts_fdia_ge`, `seq_starts`.
  - Done: case split on `ereal t < stop_α`; the β part is bounded via the α-element at `stop_α`.
- [x] 1.3 Correct `SHP_star`.
  - Process at `t`: `α^n` at `t` for the least `n` with `t ≤ τ(α^n)`, else `None`;
    stop time `⨆n. τ(α^n)`. Prove well-formedness, `⟨α^n⟩ g ≤ g` by induction, and
    `ind` (with `0 ≤ g`, needed at a Zeno limit). Add `P_star` and its commutation
    lemma to `SdL_Platzer_Equiv`.
  - Done: `SHP_star_rep` via `mk_SHP_inverse`; `ind` takes the least power reaching t
    (`LeastI_ex`) and `fdia_pow`. Phase 1 milestone reached: the only remaining
    axioms are `SDE_starts`, `mon'` (SDE semantics, Phase 3), `distr` and `diff`.

## Phase 0: make the statements sound

- Add `0 < k` to `diff`/`diff'` and `0 ≤ s` to `scale`.
- Make `⨆` total by taking the diamond's supremum in `ereal` (decided
  2026-12-02), so that `mon`/`pos`/`fdia_mono` hold without `bdd_above` side
  conditions. Formulas stay real-valued, because `L f` must be allowed to be
  negative.
- Restate `diff` in the `α ; SDE` form (`diff'`), since `⟨α⟩⟨SDE⟩ f` takes a
  supremum over uncountably many restart points when α evolves continuously.

Milestone: the axiom block is consistent and every statement is believed true.

## Phase 1: pathwise rules (no probability)

- Prove `seq` by splitting `[0, τα + τβ]` at `τα` (uses the corrected `SHP_seq`).
- Introduce a predicate "β starts at its initial state" (`proc_β k 0 = Some k`)
  and prove `seq'` from it; delete `seq_cont`. SDEs satisfy the predicate;
  assignments and failing tests do not.
- Prove `scale`, `pos`, `mon`, `fdia_mono` under the Phase 0 choice.
- Give `SHP_star` a correct process part (run `α^n` for the least `n` whose
  time exceeds `t`, undefined from the Zeno limit on), prove it well-formed
  instead of using `mk_SHP` blindly, and derive `ind` from `seq` by induction on `n`.
- Extend `SdL_Platzer_Equiv` with `φ` commutation for `SHP_star`.

Milestone: `SdL.thy` has no axioms except `mon'`.

## Phase 2: the probabilistic setting

Programs stay pointwise (decision 4), so measurability is a property of a
program, a formula and a fixed initial state `k`, proved per construct.

- [x] 2.1 Prove `distr`.
  - Done: unconditional; three cases on the event (finite measure, infinite, non-measurable).
  - Files: `SdL_prob.thy`.
  - Both diamonds equal `f (put x k (X ω)) ω` pointwise, so both sides are the
    measure of `{ω. v ω ∈ S ω}`. Case split on measurability of that set:
    `measure_def`/`integral_indicator` when measurable and of finite measure;
    both sides are 0 otherwise.
- [x] 2.2 Measurability of the diamond by countable reduction.
  - Done: supremum over rationals indexed by `rat`; right-continuity enters via
    `order_tendstoD` and `Rats_dense_in_real`.
  - Files: `SdL_prob.thy`.
  - Define `fdia_val α f k t ω` (the value at time `t`, `0` when undefined).
  - `fdia_measurable`: if the stop time, every fixed-time value and the
    endpoint value `fdia_val … (real_of_ereal τ)` are measurable in ω, and
    `t ↦ fdia_val … t ω` is right-continuous on `[0, τ)`, then `ω ↦ ⟨α⟩ f k ω`
    is measurable. Proof: the supremum over `[0, τ]` is the maximum of the
    endpoint value and a countable supremum over rationals below `τ`.
- [x] 2.3 State-space σ-algebra and the probability locale (design).
  - Done in `SdL_measurable.thy`: `option_measure S` (HOL-Probability has none;
    `None` is an atom), `measurable_case_option_measure`; locale
    `sdl_space = prob_space M + fixes S`; `sdl_measurable f` (joint in `(k, ω)`),
    `shp_measurable α` (stop time joint in `(k, ω)`, process joint in `(t, k, ω)`
    into `option_measure S`), `shp_rcont α f`. Bridge lemma
    `fdia_borel_measurable`: these three and `k ∈ space S` make `ω ↦ ⟨α⟩ f k ω`
    measurable. The filtration and Brownian motion join in Phase 3.
- [x] 2.4a Closure for discrete programs and conditionals.
  - Done (`borel` needs an explicit `real measure` type in the joint statements).
  - `shp_measurable` for `discrete_SHP`, assignment, random assignment, test,
    `SHP_cond` (given measurable maps / guard sets); `shp_rcont` is vacuous for
    discrete programs (stop time 0) and inherited by `SHP_cond`.
- [x] 2.4b Closure for `;`.
  - Measurability via `measurable_case_option_measure`, composing with
    `((t, k, ω), k') ↦ (t − τα, k', ω)`. Right-continuity needs no extra
    hypothesis: at `t ≥ τα` the trajectory is β's, restarted at `t − τα`.
- [x] 2.4c Closure for `SHP_star`.
  - `SHP_star` now follows the least power with `t < τ(αⁿ)` (strictly), and at an
    attained final stop time the least power reaching it; `P_star` mirrors this
    so `φ_star` keeps its statement. `ind` re-proved, statement unchanged.
  - `shp_rcont_pow/star`, `shp_measurable_pow/star`. Neither monotonicity of
    `τ(αⁿ)` nor prefix consistency was needed: just after `t` the loop agrees with
    one fixed power.
- Known gap: `SHP_oplus` reuses one global `U` for every choice, so choices in a
  loop are perfectly correlated. Fresh randomness per execution needs a
  different design; deferred to Phase 6 since no axiom involves `⊕`.

Milestone: `distr` is a theorem; `⟨α⟩ f` is measurable for discrete programs.

## Where results go

General results that extend a library we control go into that library, as new
theories of its session, committed there (user, 2026-12-03); SdL keeps only
SdL-specific material. Steps are tagged **[Ito_Integral]**, **[Brownian_Motion]**
or **[SdL]** (untagged steps are SdL). Library theories are developed on an IC2
server whose parent heap lies below the library (`-l Brownian_Motion` for
Ito_Integral); after they land, rebuild the library heap and `SdL_Base`.

## Phase 3: SDE semantics (scalar)

Library facts (survey 2026-12-03): `Ito_Integral` proves existence and
uniqueness only for globally Lipschitz, linear-growth coefficients
`b σ :: real ⇒ real ⇒ real` (`brownian_picard`,
`brownian_strong_solution_exists`, `brownian_local_strong_solution_exists_unique`);
filtrations are raw (no usual conditions); solution paths are continuous only
almost surely; there is no exit-time lemma. Work in `relative_brownian_motion W F`
(Ito_Brownian.thy) with `M = proc_source W`.

- [x] 3.0 Parent heap: `SdL_Base` gains `Ito_Integral` (and its `-d` dirs:
  Brownian_Motion, Kolmogorov_Chentsov, Martingales, Lp). Check that a theory
  importing both `Ito_Integral` and `Shallow_Expressions_Z` has no clashes.
- [x] 3.1 Signature and locale. Done in `SdL_SDE.thy`; no `axiomatization` is left.
  - `sde_coeffs x b σ H` (continuous and Lipschitz on compacts of each slice
    `{v. H (put⇘x⇙ k v)}`), `sde_open x H`, locale
    `sdl_brownian = relative_brownian_motion W F + sdl_space (proc_source W) S`.
  - Former axioms are locale assumptions: `sdl_sde` fixes `SDE` and assumes
    `SDE_starts` (needs `vwb_lens x`) and `mon'` (now over the closure of the
    slice through `k`, which is stronger); `sdl_diff` adds `diff` (with
    `sde_coeffs`, `sde_open`). Steps 3.2–3.5 discharge `sdl_sde` by
    interpretation; `diff` stays assumed until Phase 5.
  - `SDE` must be total: bad coefficients or `¬ H k` give stop time 0 with
    `Some k` at time 0.
  - Examples: the thermostat's SDEs are literal translations (drift
    `temp + increase_rate`, as in the source). `SdL_example`'s SDE is 2D
    (`dx = -x/2 dt - y dW`, `dy = -y/2 dt + x dW`); it is replaced for now by
    the scalar `dx = -x/2 dt + x dW` (generator of `x² + y²` is still 0). The 2D
    original returns with the multidimensional extension (Phase 6).
- [x] 3.2 **[Ito_Integral]** Exit time (`thys/Ito_Exit_Time.thy`): the hitting
  time of a closed set by an adapted process with *all* paths continuous is an
  `ito_stopping_time` on the raw filtration; attainment, monotonicity in the
  set, exit from open sets, suprema of stopping times. (For merely a.s.
  continuous paths the hitting time is only an `F_{t+}` stopping time, so the
  rational-observation idea alone does not suffice.)
  - Done in Ito_Integral `0891398`: `ito_hitting_time`, `ito_exit_time` (any
    metric space), `ito_hitting_time_stopping_time`, `ito_exit_time_stopping_time`,
    `ito_stopping_time_SUP[_nat]`, `ito_exit_time_SUP_stopping_time` (explosion
    times), `ito_exit_time_closure`/`_frontier`, `ito_exit_time_SUP_exhaustion`.
- [x] 3.2b **[Ito_Integral]** Completing a filtration with the null sets of `M`
  preserves `relative_brownian_motion`. Then solutions have versions with all
  paths continuous that are adapted to the completed filtration, and 3.2
  applies to them.
- [x] 3.3 **[Ito_Integral]** Locally Lipschitz solutions up to explosion, then
  **[SdL]** the pointwise version. Take compact sets `Kₙ ↑ U` exhausting the
  coordinate slice `U` of `H`, and globally Lipschitz bounded coefficients
  `bₙ, σₙ` agreeing with `b, σ` on `Kₙ`. From `brownian_strong_solution_exists`
  with `ξ = λ_. x₀` get `Yₙ`; show `Yₙ` and `Yₙ₊₁` agree (a.s.) up to the exit
  time `τₙ` from `Kₙ` (template: `brownian_common_state_stop`,
  `brownian_stopped_difference_equation`), and glue them into `Y` on
  `[0, sup τₙ)`. Then take `Y`, and a measurable null set `N` outside which paths
  are continuous. The SDE's trajectory is `Y` modified to the constant start on
  `N` (all paths continuous, jointly measurable in `(t, ω)`, but adapted only
  up to `N`). Adaptedness-based arguments (stopping, Itô, Dynkin) use the raw
  `Y` and transfer along `AE` equality.
- Done (3.2b, 3.3) in Ito_Integral `239716d`, `Ito_Local_Lipschitz_SDE.thy`:
  `ito_augment`, `relative_brownian_motion_ito_augment`,
  `ito_augment_continuous_version`; `ito_lsde_coeffs G b σ`,
  `ito_lsde_solution` (agrees with every globally Lipschitz modification up to
  exit from every relatively compact open `U ⊆ G`; lifetime = SUP of those
  exits; a.s. continuous before it; leaves every such `U` before a finite
  lifetime), `ito_lsde_exists`, `ito_lsde_unique`, and
  `ito_lsde_exists_deterministic` (deterministic start, conclusions for every
  ω) — the entry point for 3.4. Work in the augmented filtration throughout.
- [x] 3.4 `SDE x b σ H` from a deterministic start `k`: trajectory
  `put⇘x⇙ k (Y t ω)` up to and including the exit time, stop time = exit time
  (`ennreal` → `ereal`). Prove `SDE_starts` and `shp_rcont` for continuous `f`.
  - Done in the new theory `SdL_SDE_sem.thy`: `sde_coeffs_ito_lsde` (bridge, Lipschitz
    constant `max L 0`); in `sdl_brownian`, `sde_sol` chooses (`SOME`) a pair satisfying
    `sde_sol_props` (the conclusions of `ito_lsde_exists_deterministic`), `sde_path`,
    `sde_exit`, and `SDE` via `mk_SHP` (stops at time 0 in `k` unless
    `sde_ok x b σ H k` = `vwb_lens x ∧ sde_coeffs ∧ sde_open ∧ H k`).
    `sublocale sdl_brownian ⊆ sde: sdl_sde W F S SDE`. Per-start lemmas:
    `SDE_process_measurable` (joint in `(t, ω)` into `option_measure S`, given
    `vwb_lens x` and `put⇘x⇙ k ∈ borel →⇩M S`; from progressiveness),
    `SDE_time_measurable`, `SDE_rcont` (f continuous on every slice through an `H`
    state), `SDE_fdia_borel_measurable` (diamond measurable from a fixed start).
  - `sdl_diff` moved to `SdL_SDE_sem` and now extends `sdl_brownian` with `diff` for
    the concrete `SDE`; the examples use `sdl_diff` / `sdl_brownian` and no longer fix
    an SDE parameter. `sdl_sde` stays in `SdL_SDE.thy` as the interface (snippet).
- [x] 3.5 `mon'`: before exit the state is in `H`, at exit in `closure H`.
  - Done (`SDE_mon`): the path lies in the closure of the slice at all times ≥ 0.
- SDEs start from deterministic states in this phase: `α ; SDE` is covered when
  `α`'s end state is not random (as in `SdL_example`). Random starting states
  need the flow theorem, deferred to Phase 5b. Measurability is then needed only
  per starting state: for each fixed `k`, the SDE's process is measurable in
  `(t, ω)`. `shp_measurable` (joint in `k`) is not available for SDEs until
  Phase 5b, so the `diff` proof takes the measurability of `⟨α ; SDE⟩ f k` for
  deterministic `α` directly from `fdia_measurable`.

Milestone: `SDE` is a definition and `mon'` a theorem; the thermostat's SDEs typecheck.

## Phase 4: generator and Dynkin

- [x] 4.1 **[Ito_Integral]** `thys/Ito_Dynkin.thy` (commit `4d088a0`, in ROOT):
  `ito_c2_on`, the C² step `ito_c2_step` and `ito_c2_extension` (C² cut-off
  extension from a compact set), `ito_generator b σ f' f'' x = b x·f' x + σ x²·f'' x/2`,
  locale `ito_lsde_process` (a locally Lipschitz solution with all paths
  continuous before the lifetime ζ), `exit_stopping_time` (exit from a relatively
  compact open `U` is an `ito_augment` stopping time), `dynkin_martingale` (the
  Dynkin process stopped at `τ_U` is a martingale), `dynkin_supermartingale`
  (`f ≥ 0`, generator `≤ 0` on `U`: `f(Y_{·∧τ_U})` is a non-negative continuous
  supermartingale), `ville_lsde` (Ville along the solution up to ζ, for the
  strict, approximate and `≤` events).
  - Not needed and not done: a non-negative local martingale is a
    supermartingale. The stopped Dynkin process is a true martingale.
- [x] 4.2 **[SdL]** Done 2026-12-04:
  - `L` (`SdL_SDE.thy`) is a definition: `ito_generator` of the slice coefficients,
    with `deriv` along the slice through the state, pointwise in `ω`.
    `L_SdL_fun_slice` gives the classical derivatives on an open slice.
  - `sde_c2 x H F`: on the slice through each `H` state, `F` is `ito_c2_on` the
    open slice and continuous on its closure.

## Phase 5: Ville's inequality and `diff`

- [x] 5.1 Done in Ito_Integral `50f329f` (`doob/Ville_Inequality.thy`): `ville_nat_nonneg`,
  `ville_nat_infinite`, `ville_continuous`, `ville_continuous_horizon` (right-
  continuous paths, raw filtration).
- [x] 5.2 **[SdL]** `diff` is a theorem (2026-12-04, `SdL_SDE_sem.thy`; helper `SDE_ville_aux`):
  - Semantics fix (SOUNDNESS.md #15): the SDE has a state at its exit time only
    when the path has a left limit there (`sde_reach`); `sde_reach_measurable`.
  - `SHP_ends_in`, `SHP_det_end` (the prefix can only end in one state) with rules
    for discrete programs, tests, assignments and `;`; `fdia_seq_ends` (the
    diamond of `α ; β` splits at α's end, with no assumptions) and `fdia_ends_in`.
  - `SDE_ville`: `c · P(c ≤ ⟨SDE⟩ F Z) ≤ F Z` from `ville_lsde`.
  - `theorem diff` in `sdl_brownian` (the `sdl_diff` locale is gone): for
    `SdL_fun F` with `sde_c2`, `0 < k`, `⟨α⟩ F ≤ k p`, `0 ≤ F`, `H →S L … ≤ 0`
    and `SHP_det_end α Z Z'`. Proof: if `p ≥ 1`, trivial; else the prefix
    contributes `≤ k p < k`, and the SDE part is bounded by `SDE_ville`.
  - `SdL_example`: `example_c2`, `example_det_end`, and the `L` subgoal (generator 0).

Milestone: `diff` is a theorem for SDEs started from deterministic states;
the scalar instance of the example (`SdL_example`) can be proved apart from its
`L` computation.

## Phase 5b: random starting states (flow theorem)

The L² stability estimate and the continuous flow are **[Ito_Integral]**.

Deferred (2026-12-03) so the riskiest piece is off the critical path: Phases
3–5 first prove `diff` for SDEs started from deterministic states, which
suffices for `SdL_example` apart from computing `L`.

- Flow theorem (decision 4): a version of `(k, ω) ↦ Yᵏ(ω)` that is jointly
  measurable and continuous in `k`, and `Y^{X(ω)}(ω) = Y^X(ω)` a.s. for
  F₀-measurable `X`. Route: an L² stability estimate in the initial value (the
  Ito library's planned next extension), then Kolmogorov–Chentsov (AFP) for a
  continuous version in `(k, t)`. Prove it for the scalar Lipschitz case first.

- [x] 5b.1 **[Ito_Integral]** `thys/Ito_Flow.thy` + `Dyadic_Extras.thy` (done 2026-12-04, global
  Lipschitz): `kolmogorov_dyadic_holder` (chaining for random pseudo-distances),
  `ito_lipschitz_coeffs`, `ito_flow_L2_stability`, `ito_flow`
  (solutions in `ito_augment`, all paths jointly continuous in `(x, t)`),
  `ito_flow_measurable`, `ito_flow_exists`, `ito_strong_solution_on_F0_paste`,
  `ito_flow_substitution` (`Φ (ξ ω) t ω` solves from an `F₀`-measurable L² `ξ`).
- [x] 5b.2a **[Ito_Integral]** `Ito_Local_Flow.thy` (`c6d7b43`): `ito_lsde_props`,
  `ito_lsde_flow` (jointly progressive, continuous before the lifetime, lower
  semicontinuous lifetime), `ito_lsde_flow_exists`, `ito_lsde_flow_substitution`
  (random start with values in a compact subset of G).
- [x] 5b.2b **[SdL]** SDE paths come from one flow per slice (`sde_slice_flow`,
  `sde_path_put`), commit `cc3db42`.
- [x] 5b.2c **[Ito_Integral]** `ville_lsde_event` in `Ito_Dynkin` (Ville on an
  initial event). **[SdL]** `SDE_ville_random_aux`, `diff_random`: the prefix ends,
  on an event `A ∈ F₀`, at `put x Z' (X ω)` with `X` `F₀`-measurable.
- [x] 5b.3 Random end states that also change other coordinates. The slice
  coefficients then depend on those coordinates, so this needs a flow that is
  measurable in a parameter (the other coordinates) as well as the start.
  **[Ito_Integral]** Done (`c2e3576`, in ROOT): `Indep_Freeze` (`indep_freeze`:
  a random F₀ parameter reduces to fixed parameters by independence),
  `Param_Limit` (`param_limit_version`), `Ito_Param_Integral`
  (`ito_integral_param`, Stricker–Yor). In `Ito_Param_Flow.thy` (`7091641`, in ROOT, no
  sorry, 2026-12-05): `ito_lipschitz_solution_param` (Picard),
  `ito_lsde_param_flow_stopping` (joint stopping-time lifetime, see Decision 12),
  `ito_lsde_param_flow_exists`, `ito_lsde_param_flow_exists_natural`. The flow is required only to be
  indistinguishable, per parameter, from an `ito_lsde_flow`: everywhere-continuity
  together with joint measurability over the augmented algebra is not attainable
  in general. This
  also gives `shp_measurable` for SDEs (joint in the initial state).
- [x] 5b.4 (superseded by the fresh semantics, Phase 6F/7: `dfresh_diff`) A time-consuming random prefix needs restarted noise (SOUNDNESS.md #17,
  Phase 6).

Milestone: `diff` holds when the SDE starts from the random end state of `α`.

## Phase 6: extensions (in scope; after the scalar milestone)

Per the user (2026-12-03), every item here is part of the target, not optional.

- **Sequencing after an SDE / loops of SDEs** (thermostat): strong Markov property
  of Brownian motion **[Ito_Integral, `thys/Ito_Strong_Markov.thy`]** (relative
  to a filtration, so it lives where `relative_brownian_motion` is; `W_{τ+t} − W_τ` is a Brownian motion independent of
  `F_τ`), then restart the solution at a stopping time.
  - [x] Strong Markov property done 2026-12-04 in Ito_Integral `cdac238`
    (`Ito_Strong_Markov.thy`, in ROOT): `restarted_relative_brownian_motion`
    (`W_{τ+t} − W_τ` is a relative Brownian motion on `{τ < ∞}`),
    `restart_indep_past`, `restart_indep_stopping_past`.
  - [x] Restart the SDE solution at a stopping time; rules for `SDE ; β` (superseded:
    `fresh_end_SDE`, `dfresh_end_seq`, `dfresh_diff`).
  - [x] Thermostat (time-horizon bound `dfsystemT_bound`, MS.4; SOUNDNESS #41): the original `temp_safe` was false (SOUNDNESS.md #16) and was
    replaced by `On_SDE_temp_bound`. Target: a probabilistic safety bound for
    the loop, such as `P(⟨system⟩ temp ≥ c) ≤ p`.
- **Multidimensional state** (`SdL_example` uses 2D `(x, y)`; restore its
  original SDE): vector SDE
  existence/uniqueness and the multivariate Itô formula. This is a substantial
  new branch of `Ito_Integral`, done there and then used here.
  - Design (2026-12-06): PLAN.md, "Appendix: Multidimensional Itô
    calculus" (representation, generalisation table with sizes, steps MD.0–MD.9).
    MD.0/MD.0b, MD.3 and MD.4 done and in the Ito_Integral ROOT (`Ito_Multi_Brownian`,
    `Ito_Vector_Integral`, `Ito_Multi_Formula`, `Ito_Multi_Formula_Local`: local
    formula, `ito_generator_md`, Brownian `md_dynkin_formula_local`). MD.5 is done
    (`Ito_S2_Vector`, `Ito_Picard_Vector`). MD.6a (vector `ito_lsde_*` existence and
    uniqueness, `Ito_Local_Lipschitz_SDE_Vector`) is done. MD.6b part 1 is done
    (`ito_lsde_props_md`, locale `ito_lsde_process_md`, vector Dynkin and
    `ville_lsde_event_md`/`ville_lsde_md` in `Ito_Dynkin_Vector`). MD.6b part 2 (vector parametric and regularised flows) now passes Isabelle2025-2
    source checks, including the natural-filtration and freezing APIs. See the MD.6b
    checkpoint below for integration status. Next SdL work: MS.1/MS.2.
  - Both payoffs need only Milestone A: vector state with **one** driver. The
    original `SdL_example` SDE has one `W`, and the thermostat clock has no
    noise. So the 1-D fresh model (`SHP_Fresh_Model`) is unchanged for A.
  - SdL changes (after Ito MD.6). Generalise rather than duplicate.
    - [x] MS.1 (signature switch done 2026-12-07, T12; SOUNDNESS #39) `SdL_SDE`: `SDE x b σ H` with `x :: 'v ⟹ 's`,
      `'v::euclidean_space`, `b :: 's ⇒ 'v`, `σ :: 's ⇒ 'i ⇒ 'v`
      (columns; `'i = unit` in A). `sde_coeffs` uses norms on slices, and
      the generator is `Df(b) + ½ Σ_i D2f(σ_i, σ_i)`. Scalar abbreviation `SDE1`,
      so existing examples change only by `SDE ↦ SDE1`.
      Calculus checkpoint (Isabelle2025-2 IC2 `ok`): `sde_open` is generic;
      `SdL_SDE_MD` provides `sde_coeffs_md`, `sde_c2_md`, `L_md`,
      `L_md_SdL_fun_slice` and the real/unit bridges `sde_coeffs_md_real`,
      `sde_c2_md_real`, `L_md_real` (generator agreement on the open domain only).
      `Ito_Multi_Formula_Local` supplies the bounded-linear derivative selector
      and the converse scalar C² bridge. Both Isabelle2026 sessions (`Ito_Integral`,
      `SdL`) passed after registration.
      `SdL_SDE_Kernel_MD` adds `sde_meas_md` and the real/unit bridge. The
      concrete program takes a Euclidean coordinate and one `unit` column
      (`SdL_SDE_Sem_MD.SDE_md`). The scalar program and locale are unchanged;
      the generalised abstract signature and scalar/dense/fresh adapters remain.
    - [x] MS.2 path semantics: `SdL_SDE_Kernel_MD` selects one pair with joint
      natural progressivity and joint stopping in each branch, including for a
      single slice without state measurability. `SdL_SDE_Sem_MD` guards the
      regularised path and lifetime, represents the pathwise program and
      compares it with a genuine reference for each fixed start. No uniform
      null-set statement is used (SOUNDNESS #36–37).
      T1–T11 of `notes/ms2_design.md` pass Isabelle2025-2 IC2 checks (2026-12-07):
      joint measurability (`SdL_SDE_Measurable_MD`), deterministic and random-start
      Ville by freezing (`SdL_SDE_Ville_MD`, SOUNDNESS #38), fresh ends
      (`SdL_SDE_Fresh_MD`), program-generic `_gen` rules with unchanged scalar
      statements, and the md wrappers and rules (`SdL_SDE_Rules_MD`). T12 subsequently
      landed in `7e39045` (Decision 15). The Isabelle2026 release builds passed for
      Ito_Integral and then SdL (2026-12-07).
    - [x] MS.3 (done 2026-12-07: `SdL_example_2D`, `SdL_Dense_example_2D`, `SdL_Dense_Fresh_example_2D`; SOUNDNESS #40) `SdL_example`, `SdL_Dense_example`, `SdL_Dense_Fresh_example`:
      restore `dx = -x/2 dt - y dW, dy = -y/2 dt + x dW` on the lens `x +⇩L y`.
      The generator of `x² + y²` is 0.
    - [x] MS.4 (done 2026-12-07: `SdL_Dense_Fresh_thermostat_clock`, guard `clock < T`; SOUNDNESS #41) Thermostat with clock: lens `temp +⇩L clock`, drift
      `(drift, 1)`, diffusion `(σ, 0)`, guard `clock ≤ T`. Target
      `P(c < ⟨system⟩ temp) ≤ p(T)` with a true time horizon (Decision 11).
      Record the change of statement in SOUNDNESS.md, under a new entry that
      references #33.
    - [x] MS.5 (Milestone B) matrix diffusion with several noises; d-dim fresh
      model (Ito MD.8). Design: `notes/ms5_design.md` (phases F, M, optional S).
      Decision: several noises = `'i::finite` columns in a new `sdl_multi_brownian`;
      the one-driver program stays as is (phase S would make it the `unit` instance).
      - [x] Phase F (driver-free bases; move-only). `sdl_filtered` and
        `sdl_fresh_base` hold the generic rules and fresh machinery; `sdl_fresh` is
        regrouped as `sdl_brownian + sdl_fresh_base + W_θ/W_δ` with identical
        parameters and assumptions (predicate unchanged, so no SOUNDNESS entry);
        `fresh_end_clocked_run_drv` takes any relative Brownian driver. No statement
        text changed. Sonnet; full 2025-2 `SdL` build passed (2:13).
      - [x] Phase M: M1–M9 several-driver theories, model interpretation and a
        two-noise example.
        - [x] M1–M4: `SdL_SDE_Kernel_Multi` (locale `sdl_multi_brownian`, kernel
          selected via `natural_kernel_multi_md` in `multi_past`), `SdL_SDE_Sem_Multi`
          (whole Sem_MD chain; `SDE1_time` omitted), `SdL_SDE_Measurable_Multi`
          (`SDE_md_measurable`, text unchanged). `sde_ok_md` moved to `SdL_SDE_MD`
          with column type generalised to `'i::finite` (type generalisation only).
          Sonnet; IC2 2025-2 `ok` for Measurable_Multi and Rules_MD, 0 sorry.
          The generalisation left the `_` column of `\<lambda>k _. \<sigma> k` untyped in three
          example proofs (`SdL_thermostat`, `SdL_Fresh_thermostat`, `SdL_Fresh_loop`),
          so `sde_ok_md_real` (stated at `unit`) no longer applied and `metis` ran
          without bound in batch builds. Fixed 2026-12-09 by proving the
          `sde_good_md` fact directly (`simp add: sde_good_md_def sde_ok_md_real`);
          statements unchanged.
        - [x] M5–M7: `SdL_SDE_Ville_Multi` (random-start Ville via
          `ville_natural_kernel_multi_md_random`; targets unchanged),
          `SdL_SDE_Rules_Multi` (`diff_md` … `dbox_diff_safe_md` via the `*_gen`
          rules), `SdL_SDE_Fresh_Multi` (locale `sdl_multi_fresh`, fresh SDE and
          `dfresh_*_md` rules; run is a fresh end by `fresh_end_clocked_run_drv` at
          `W undefined`). Sonnet; IC2 2025-2 `ok`, 0 sorry.
        - [x] M8–M9: `SHP_Fresh_Multi_Model` (polymorphic interpretation of
          `sdl_multi_fresh`) and `SdL_example_2noise` (two noises; `dexample_2noise`,
          `dfexample_2noise`). Full 2025-2 `SdL` build passed (2026-12-09).
        - [x] Release pass 2026-12-09: Isabelle2026 / `afp-2026` build of the whole
          chain `SdL_Base` … `SdL_Syntax` at `a3e5f3b`, against `Ito_Integral`
          `58e078b` and `Brownian_Motion` `3986c90` (`-b -j 1 -o threads=2`, 4:48), no
          Error/SORRY/Legacy; Windows minimum 6.98 GiB. Command in AGENTS.md.
      - [x] Phase S (user decision 2026-12-09: do it; dedup outweighs effort): the
        one-driver program as the `unit` instance of `sdl_multi_brownian`, and the
        `SdL_Multi` session removed. Design and steps S1–S8: `notes/ms5_design.md`,
        Phase S (E0: mandatory qualifier `rmb:` and unprefixed sublocales).
        - [x] S1: `sdl_multi_brownian = sdl_filtered M F S + rmb: relative_multi_brownian
          M F W`; 108 `rmb.` qualifications in `Multi/`, no other change. IC2 `ok`
          (example and model; planted error confirmed reprocessing).
        - [x] S2: generic Kernel/Sem/Measurable/Ville moved verbatim into
          `SDE/SdL_SDE_*_MD.thy` (before the one-driver blocks); four `Multi/` theories
          removed. Move-only diff verified; IC2 `ok`, 0 errors and 0 sorry.
        - [x] S3: `Rules_Multi` split verbatim into `SdL_SDE_Ville_MD`
          (`SDE_md_rcont_c2`), `SdL_SDE_Trace` (`SDE`, `dfdia_dSDE_md`, `dSDE_md_mon`) and
          `SdL_SDE_Rules_MD` (rules), each in `context sdl_multi_brownian`. IC2 `ok`.
        - [x] S4: `Fresh_Multi` split verbatim: `locale sdl_multi_fresh` and
          `SDE_fresh_time` into `SHP_Fresh_Time`, `SDE_fresh` into `SHP_Fresh`, the reference
          block and `fresh_end_SDE_md` into `SdL_SDE_Fresh_MD`, the fresh rules into
          `SdL_SDE_Rules_MD`. IC2 `ok` incl. `SHP_Time_Iteration`, `SdL_Fresh_horizon`.
        - [x] S5: session `SdL_Multi` and `Multi/` removed; `SHP_Fresh_Multi_Model` moved
          to `Fresh/` (session `SdL_Fresh`); `SdL = SdL_Fresh +`. README/AGENTS updated.
          Checkpoint (fallback for S6): full 2025-2 build to `SdL_Syntax` passed (3:17,
          no Error/SORRY). The one-driver twins are still present.
        - [x] S6 (Opus): unprefixed `sublocale sdl_brownian ⊆ sdl_multi_brownian` and
          `sdl_fresh ⊆ sdl_multi_fresh` at `'i = unit`; every one-driver twin deleted
          (+12/−2078 lines). Deviation: the `sdl_multi_fresh` assumptions are renamed
          `W_θ_multi`/`W_δ_multi` (text unchanged), because the global interpretation
          `fresh_model: sdl_fresh` rejected duplicate facts `W_θ`/`W_δ`. The 55 API
          statements restate verbatim (scratch theory); consumers untouched; full 2025-2
          build to `SdL_Syntax` passed (3:05, no Error/SORRY).
        - [x] S7: `SDE_md_ae_ref_single` (`SdL_SDE_Sem_MD`, one-driver text of the old
          `SDE_md_ae_ref`, cited by SOUNDNESS #36–38) proved from the generic lemma via
          `rmb.ito_lsde_props_multi_md_single`; prose of the SDE/fresh theories updated.
          IC2 `ok` to `SdL_Syntax_Examples`.
        - [x] S8: SOUNDNESS #42, Decisions 20–21, README. Builds 2026-12-10: Isabelle2025-2
          to `SdL_Syntax` (3:05) and the Isabelle2026 / `afp-2026` release build of the
          chain (3:18; base sessions unchanged and reused), no Error/SORRY/Legacy; Windows
          minimum 8.0 GiB. Net change of phase S: about −2.1k lines, one session fewer.
- Probabilistic choice `⊕` rules: first fix the known gap (independent
  randomness per choice, not one global `U`), then prove the rules.

### Fresh randomness: design (2026-12-05; prototype `SHP_Fresh.thy`, not in ROOT)

Fixes SOUNDNESS.md #14 (one global `U`) and #17 (`α ; SDE` reuses `W_0, W_1, …`).

**Chosen structure: skew product.** A fresh program runs on the extended state
`(k, ω)`, a program state together with the remaining outcome. Each primitive that
uses randomness also says what is left of the outcome: an SDE running for time `t`
leaves `θ t ω`, and a draw leaves `δ ω`. A fresh program is therefore an ordinary
`shp` over the state type `'s × 'a`, with trivial outer outcome:
`('a,'s) fshp = (unit, 's × 'a) shp`, and formulas are `('a,'s) fsdl = (unit, 's × 'a) sdl`.
`SHP_seq`, `SHP_cond`, `SHP_pow` and `SHP_star` are **unchanged**: β starts from the
state and the remaining outcome in which α ended, so no shift appears in `;`. Outcome
structure (locale `fresh_outcome`, abstract): a time shift `θ` that is a semigroup
on `[0,∞)` (`θ 0 = id`, `θ t ∘ θ s = θ (s+t)`), a draw shift `δ` commuting with it,
and the current draw `U`. In the probabilistic locale `sdl_fresh` (extends `sdl_brownian`), `W ∘ θ s` is
the increment process after `s`, `θ s` preserves `M` and is independent of `F s` (the
simple Markov property of the shift), `U` is uniform, not changed by `θ`, and
independent of `δ`. Model: Wiener space × `[0,1]^ℕ`, with
`θ t (w, u) = (w(t+·) − w t, u)`, `δ (w, u) = (w, u ∘ Suc)`, `U (w, u) = u 0`.

Constructs: `SDE_fresh = clocked θ SDE` (the current SDE run under the remaining
outcome, which it shifts by the elapsed time), `foplus p α β = if U ≤ p then (draw ; α)
else (draw ; β)`, `frand_assign l X` (assign `X (U ω)` and consume the draw; every
law on a standard Borel space has this form). `freeze = clocked (λ_ ω. ω)` embeds the
current semantics exactly (`fdia_freeze`, `freeze_seq/cond/pow/star`).

Options compared:
1. **Skew product, abstract shift locale (recommended).** The most general option.
   The pathwise theory is literally the existing one at a new type, and freshness is
   a property of the primitives.
2. *Shift inside `;`* (`β k' (θ s ω)`, type unchanged). Rejected. `seq` fails for
   outcome-reading formulas, so `seq'`, `ind` and `fdia_seq_ends` fail too, because
   `⟨α⟩ ⟨β⟩ f` reads `⟨β⟩ f` at `ω` while the composite runs β at `θ s ω`. Witness:
   wait 1, then `x := W 1`. The composite gives `W 2 − W 1`, but `⟨α⟩⟨β⟩ x` gives `W 1`.
   Draws would also need a counter that `;` cannot see.
3. *Kernel or law semantics* (Markov kernels, or Platzer's random variables in
   absolute time). Rejected: this breaks Decision 4, and the diamond's pathwise
   supremum does not commute with laws.
   A fixed concrete outcome type (`C[0,∞) × [0,1]^ℕ`) is the model for option 1, not
   an alternative design.

**Decision 4 is respected.** The semantics stays pointwise: from each `(k, ω)` there is
one trajectory. Every Phase 0–1 rule holds for every outcome, as the same theorem at the
new type (`fresh_seq`, `fresh_ind`, …, proved by `rule seq` etc.). The bijection of
`SdL_Platzer_Equiv` is polymorphic and stays exact. Fresh programs correspond to
Platzer's form over the extended state, and the current programs embed through `freeze`.
One meaning changes: a formula is now read at the *remaining* outcome
(`fdia_clocked_app`). For outcome-independent formulas (`SdL_fun`, `iverson`, and
diamonds of these through `freeze`) nothing changes.

**Freshness.** It has two halves.
- Pathwise, `consumes α`: at every time `t` within the run, the remaining outcome is
  `θ t (δⁿ ω)` for some `n`. It holds for clocked programs, draw, `frand_assign`,
  test, `;`, cond, pow, star and `foplus`, and is proved in the prototype. It fails
  for `freeze SDE` (#17).
- Probabilistic, `fresh_end P α k`: the past `P` determines whether and where α ends
  and its trajectory up to the end. On the event that α ends, the remaining outcome is
  independent of `P` and has law `M`.
- Key lemma `fresh_end_restart`: for `G` measurable on `S ⊗ M`,
  `∫_{A ∩ ends} G(end state, end outcome) = ∫_{A ∩ ends} ∫ G(end state, ω') dω'` for
  `A ∈ P`, i.e. β after α is β started afresh from α's end state.
  Closure: `fresh_end_seq`, `fresh_end_draw`, `fresh_end_SDE` (the strong Markov
  property of `θ` at the exit time: `ito_pre_sigma` of the exit time, via
  `restart_indep_stopping_past` or the dyadic argument of `strong_markov_indep`).

Existing rules (record in SOUNDNESS.md when migrating):
- Unchanged by instantiation: `mon`, `pos`, `scale`, `seq`, `seq'`,
  `starts_fdia_ge`, `seq_starts`, `fdia_pow`, `ind`, `test`, `assign`,
  `fdia_discrete`, the `SHP_star` lemmas and `SDE_starts` (`SDE_fresh_starts`).
- Restated:
  - `mon'` (`SDE_fresh_mon`): the bound on `f` must hold at every outcome. This is a
    stronger hypothesis for outcome-reading `f` and the same statement for
    outcome-independent `f`.
  - `distr`: holds verbatim for `freeze (SHP_rand_assign l X)`. For `frand_assign`
    it becomes an integral over `u ∈ [0,1]` with the continuation at `δ ω`
    (independent of `U`).
  - `SHP_det_end`: on the extended state the end outcome is never deterministic, so
    it is restated on the state component, or replaced by `fresh_end`.
  - The measurability layer (`sdl_measurable`, `shp_measurable`,
    `fdia_borel_measurable`): already joint in `(k, ω)`. It is re-instantiated with
    state measure `S ⊗ M`.
- Changed meaning:
  - `α ; SDE` now uses the increments after α's stop time: #17 is fixed.
  - `diff`/`diff_random` hold verbatim when the SDE runs first (`fdia_SDE_fresh`).
    After a prefix they are re-proved from `fresh_end_restart` and `SDE_ville`, with
    `SHP_det_end α Z Z'` replaced by `fresh_end P α Z`. This is weaker (random end
    states are allowed), so `diff_random`'s flow substitution is no longer needed.
    What remains is joint measurability of `⟨SDE⟩ F` in the start state (5b.3).
- Removed: `consts U`, `SHP_oplus`, `P_oplus` and `φ_oplus`. They are replaced by
  `foplus` and `fdia_foplus`, which closes #14.

Library facts needed:
- **[Brownian_Motion]** A canonical Wiener space: Brownian motion as the coordinate
  process on continuous paths. Its shift `θ` must be jointly measurable and
  measure-preserving, independent of the natural `F t`, and satisfy `W ∘ θ s = W(s+·) − W s`.
  `brownian_process` is only a modification of `gaussian_process`, so this needs the
  image measure of its paths.
- **[Ito_Integral]**
  - The product with the uniform stream as a `relative_brownian_motion`.
  - The strong Markov property of the whole shift at stopping times, extending
    `restart_indep_stopping_past` from increments to `θ τ` using generation by `W`
    and the draws.
  - Stopping points of the two-parameter (time, draws) filtration, for
    `fresh_end_seq` and the star.
  - SDE solutions as measurable functionals of the driving path (natural-filtration
    flow, `Ito_Param_Flow`), so that `sde_path k t (θ s ω)` is the solution driven by
    the shifted noise, jointly measurable in `(k, ω)`.

Migration steps:
- [x] 6F.0 Prototype `SHP_Fresh.thy` checks `ok` on IC2. It proves the instantiated
  rules, `freeze` homomorphism, `consumes` closure, `fdia_foplus`,
  `fdia_frand_assign`, `SDE_fresh_starts`, `SDE_fresh_mon` and `fdia_SDE_fresh`.
  `fresh_end_restart`, `fresh_end_seq`, `fresh_end_draw` and `fresh_end_SDE` are
  admitted with sketches.
- [x] 6F.1 **[Brownian_Motion/Ito_Integral]** Canonical model. Check: an
  interpretation of the `sdl_fresh` assumptions (non-vacuity). Done, no sorry:
  `Brownian_Motion/Wiener_Shift.thy` (`c3377e7`, in ROOT)
  (Wiener measure on continuous paths, shift semigroup, joint measurability, measure
  preservation), `Ito_Integral/thys/Wiener_Shift_Markov.thy` (`86fdd94`, in ROOT; simple Markov property,
  product with the uniform stream `fresh_model`), `SHP_Fresh_Model.thy`
  (`fresh_model_sdl_fresh`, `interpretation fresh_model`; not in ROOT until 6F.2).
- [x] 6F.2 Put `SHP_Fresh` in ROOT. Prove `fresh_end_restart` and
  `fresh_end_draw` (pure measure theory: π-λ on rectangles, Tonelli).
  Proofs done (IC2 `ok`, no new helpers): `fresh_end_restart` (product law on
  rectangles by `pair_measure_eqI`, then Tonelli) and `fresh_end_draw`, which now
  assumes `k ∈ space S` (SOUNDNESS.md #18). In ROOT (with `SHP_Fresh_Star`,
  `SHP_Fresh_Model`) since `210a3ae`, after `Shift_Strong_Markov` joined the
  Ito_Integral ROOT (`15e4f17`).
  `fresh_end_seq` stays with 6F.4: its hypotheses give measurability of β's process
  only at fixed times, but the composite evaluates it at the random time `t − T_α`
  and at β's end time; it also needs `Q` measurable in `k'` and `k' ∈ space S`.
- [x] 6F.3 Prove `fresh_end_SDE` (strong Markov property of the shift, from 6F.1 and
  `Ito_Strong_Markov`).
  - [x] `fresh_end_SDE` proved 2026-12-05 (IC2 `ok`; `SHP_Fresh`, `SHP_Fresh_Model` and
    `SHP_Fresh_Star` have no sorry). Statement change (SOUNDNESS.md #23): it also assumes
    `put⇘x⇙ k ∈ borel →⇩M S`. The past is `ito_pre_sigma M (ito_augment M F) τ` for the exit
    time τ. Its clauses come from the library lemma `ito_pre_sigma_measurableI` with the
    stopped path (`progressive_ito_stop_adapted`), and the left limit at the exit is tested
    along rationals (`left_limit_rat`).
  - [x] **[Ito_Integral]** `thys/Shift_Strong_Markov.thy` (new, not in ROOT, no sorry):
    `prob_space.indep_set_null_augment`, `ito_pre_sigma_measurableI`, `shift_markov_grid`
    and `shift_strong_markov`. The last is the strong Markov property of a measure-preserving
    shift θ at an optional time, for the strict past. It needs θ to be independent of the past
    at fixed times, and the events to be generated by real functions that are right-continuous
    along the orbits of θ. The proof uses grid times above τ, open and closed windows on
    cylinders, and `measure_eqI_generator_eq`.
  - [x] Locale `sdl_fresh` has the new assumption `θ_generated` (the right-continuity
    above). The canonical model meets it (`fresh_model_generated`: path evaluations at
    t ≥ 0 and the draws), so the interpretation `fresh_model` stays proved.
  - [x] Part 1 (joint measurability in the start state, for `fresh_end_seq` after an SDE and
    6F.5). **Done 2026-12-06** (switch landed; ROOT theories of SdL and Ito_Integral
    sorry-free; SOUNDNESS.md #27 closed, #28 new).
    - [x] **[Ito_Integral]** `thys/Ito_Param_Flow_Regular.thy`, now in ROOT after
      `Ito_Param_Flow` (README line added). Definitions `pflow_cert`, `pflow_reg`, `pflow_good`,
      `pflow_left`, `pflow_has_left`; pathwise and joint measurability lemmas;
      `ito_lsde_param_flow_total`, `ito_lsde_param_flow_good_AE`; `left_limit_rat_iff` (replaces
      SdL's `left_limit_rat`).
    - [x] **[Ito_Integral]** `Shift_Strong_Markov`: `measurable_null_transfer` (a map measurable
      for `M` that agrees outside a null set with one measurable for a sub-sigma-algebra
      containing the null sets is measurable for it) and
      `filtered_probability_space.null_sets_ito_pre_sigma_augment` (the past of a stopping
      time of the augmented filtration contains the null sets).
    - [x] `SdL_SDE_sem` (the prototype `SdL_SDE_reg` is folded in and deleted). Order: reference
      run (`sde_path`, `sde_exit`) and reference program `SDE_ref` (`SDE_ref_rep`,
      `SHP_process_SDE_ref`, `SHP_time_SDE_ref`, `SDE_ref_process_measurable`); `sde_meas`
      (moved from `SHP_Fresh`, with the new clause `get⇘x⇙ ∈ borel_measurable S`, replacing the
      prototype's `sde_measg`), `sde_param_coeffs`, `sde_param_flow_exists`; regularised run
      (`sde_pflow`, `sde_regb`, `sde_good`, `sde_Y`, `sde_T`, `sde_run_ok`, `sde_run_flow`);
      the program `SDE` (regularised under `sde_regb`, else the reference run) with
      `SDE_rep`, `SHP_process_SDE`, `SHP_time_SDE`, `SDE_process_closure`, `SDE_starts`,
      `SDE_mon`, `SDE_not_ok_fdia`, `SDE_rcont`, the `sdl_sde` interpretation; measurability:
      `sde_reach_reg`, **`SDE_measurable`: `sde_meas S x b σ H ⟹ shp_measurable (SDE x b σ H)`**,
      per state `sde_not_regb`, `SDE_process_measurable` (section of `SDE_measurable` under
      `sde_regb`, else the reference proof), `sde_T_measurable`, `SDE_time_measurable`,
      `SDE_fdia_borel_measurable`; Ville and the differential rules (`SDE_reach_approx` with the
      new premise `0 < sde_T k ω`, `SDE_ville_aux`, `SDE_ville`, `diff`, `SDE_ville_random_aux`,
      `diff_random`, same statements); agreement: `sde_run_ae_ref`, `sde_Y_left` (frozen at
      the left limit), `SDE_ae_ref` (a.s. same time and trajectory as `SDE_ref`).
    - [x] `SHP_Fresh`: `fresh_end_clocked_null` (a fresh end of `clocked θ α` whose past
      contains the null sets transfers to `clocked θ β` when β agrees with α from `k` outside
      a null set and is measurable from `k`); `fresh_end_SDE_ref` (the old proof, past
      `ito_pre_sigma M (ito_augment M F) (sde_exit …)` explicit); `fresh_end_SDE` (same
      statement as before) by transfer; `fresh_meas_SDE_fresh` (`sde_meas ⟹ fresh_meas
      (SDE_fresh …)`, by `fresh_meas_clocked`). `SDE_fresh_mon` reproved via
      `SDE_process_closure`.
    - [x] Downstream: `SHP_Dense.dSDE_mon` and `SHP_Dense_Fresh.dSDE_fresh_mon` via
      `SDE_process_closure`; `SdL_Dense_SDE`: `dshp_measurable_dSDE` keeps its premise
      `shp_measurable (SDE …)`, and `dshp_measurable_dSDE_meas` discharges it from `sde_meas`.
      Other uses (`SDE_rep`, `SHP_process_SDE`, `SHP_time_SDE`, `sde_reach_def`) needed no change.
- [x] 6F.4 (star done on the superdense core: `dfresh_end_star`, 7.4) Prove `fresh_end_seq`, then cond, pow and star (two-parameter stopping
  points). Done except star (IC2 `ok`; `fresh_end_SDE` was the last sorry in `SHP_Fresh`,
  proved in 6F.3). `fresh_end_seq` is restated (SOUNDNESS.md #19): `β` fresh from
  every `k' ∈ space S` and `fresh_meas β`, which is joint measurability in time, state
  and outcome (`shp_measurable` at the fresh type). The composite past is sectionwise
  in `α`'s end time and end state, so the pasts `Q k'` need not be measurable in `k'`.
  Also proved: `fresh_end_test` (guards that read only the state), `fresh_end_cond`
  (guards in both pasts), `fresh_end_pow`, `fresh_end_foplus`, `fresh_meas_*`
  closure and `fresh_meas_clocked`, which gives `fresh_meas (SDE_fresh …)` from
  `shp_measurable (SDE …)`. Star: false as planned (SOUNDNESS.md #20). `SHP_star`
  ends at the least power that attains the stop time, which discards the draws of
  trailing instantaneous iterations. This is deferred to 6F.7.
- [x] Loop migration 2026-12-05 (Decision 10, SOUNDNESS.md 20-22): `SHP_star` now ends where the
  body blocks (SHP.thy); `fresh_end_star` proved (`SHP_Fresh_Star.thy`, no sorry).
- [x] 6F.5 Prove `diff` after any `fresh_end` prefix, then do 5b.3 for joint
  measurability in the start state.
  `fresh_end_SDE` is proved (6F.3). The SDE is jointly measurable in the start state for
  data measurable in the state (`SDE_measurable`, 6F.3 part 1).
  **Done 2026-12-06** on the superdense core: `SdL_Dense_Fresh_SDE.thy` (in ROOT, last; no sorry;
  no library change). In `sdl_fresh`, for a prefix `α` with `dfresh_end P α Z` (random end state,
  not assumed determined) followed by `dSDE_fresh x b σ H`, formula `lift_sdl (SdL_fun φ)`:
  - `dfresh_end_pair_sets`, `dfresh_end_restart_event` (restart for events of end state and
    remaining outcome), `dfresh_end_state_space`, `dfresh_end_fun_measurable`.
  - `dSDE_ville_all`: `c · P(c ≤ ⟨dSDE⟩φ (k,·)) ≤ φ k` from every state (not-ok states stop at once).
  - `dfresh_diff_split` (general form): `{c ≤ ⟨α;SDE⟩φ} ⊆ {c ≤ ⟨α⟩φ} ∪ B`, `B` an event with
    `c · μ(B) ≤ ∫⁺ 1[α ends] · φ(end state of α)`. The strong Markov step is the fresh-end restart
    (`dfresh_end_restart` / `restart_event`, itself the freezing argument), applied to the jointly
    measurable diamond of the SDE (`dfdia_sdl_measurable`, `dshp_measurable_dSDE_meas`); no
    separate use of `indep_freeze` was needed.
  - `dfresh_diff_split_q`, `dfresh_diff_prob`: `P(c ≤ ⟨α;SDE⟩φ) ≤ P(c ≤ ⟨α⟩φ) + q` when the expected
    certificate at α's end is `≤ c·q` (the "E[V(end of α)]/c + P(prefix exceeds)" form; V = φ).
  - `dfresh_diff`: the `ddiff` form (`⟨α⟩φ ≤ k·p` on `space M` ⟹ `P(k ≤ ⟨α;SDE⟩φ) ≤ p`), via
    `dfresh_prefix_bound` (`dfresh_prefix_p0`, `dfresh_prefix_exp`, `dfresh_prefix_empty`).
  - Boxes: `dfresh_box_diff` (`1 − p ≤ P(−k < [α;SDE](−φ))`, event premise as `dbox_diff`),
    `dfresh_box_diff_safe` (`1 − p ≤ P(every visited state safe)`; since #43 the `_inner`
    forms need no measurability premise), general `dfresh_box_diff_safe_prob`
    (`1 − (P(prefix ≥ c) + q) ≤ P(always safe)`), pathwise `dfresh_unsafe_reaches`.
  - Measurability: `dfresh_dfdia_sets`, `dshp_rcont_dSDE_fresh`, `dfresh_diff_events` (both diamond
    events are events for `dfresh_meas α`, `dshp_rcont α (lift φ)`, `Z ∈ space S`).
  - Premises vs `ddiff` (SOUNDNESS.md #29): `SHP_det_end` replaced by `dfresh_end`; `sde_coeffs`,
    `sde_open` dropped; added `sde_meas S x b σ H` and `φ ∈ borel_measurable S`; prefix bound only
    on `space M`.
  - Closed 2026-12-10 (Decision 22.1, SOUNDNESS #43): the `_inner` rules need no safe-event
    premise, and the old rules are corollaries. Prefixes that themselves end with an SDE are covered through
    `dfresh_end_seq`/`dfresh_end_dSDE`.
- [x] 6F.6 Port `SdL_example` and `SdL_thermostat` to fresh programs. Delete
  `consts U`/`SHP_oplus`/`P_oplus`. Add `freeze` lemmas to `SdL_Platzer_Equiv`.
  Add SOUNDNESS.md entries closing #14 and #17 and recording the `mon'`, `distr` and
  `SHP_det_end` restatements.
  **Done 2026-12-06** on the superdense core (new theories in ROOT, no sorry; SOUNDNESS.md #30-#32):
  - `SdL_Dense_Fresh_example.thy`: locale `SdL_example_fresh` (= `SdL_example_sde` + `sdl_fresh`,
    assuming `get x`, `get y`, `put x` measurable); `example_infdist`, `example_sde_meas`;
    `dfSHP_example = (dftest ; dfassign) ; dSDE_fresh`, `dfexample` (same precondition and bound
    1/3 as `dexample`, plus `Z ∈ space S`) via `dfresh_diff`; `dfexample_fails`; `dfrand_distr(_end)`.
  - `SdL_Dense_Fresh_thermostat.thy`: `thermostat_fresh`, `dfsystem` from `dfassign`, `dcond`,
    `dstar`, `dSDE_fresh` (no choice, so no `dfoplus`); `dfOn_SDE_temp_bound` (via `dSDE_fresh_mon`).
  - Upstream additions: `dfassign`, `dftest`, `dfresh_end_assign`, `dfresh_meas_assign`
    (`SHP_Dense_Fresh`); `prob_indicator_eq` factored out of `distr` (`SdL_prob`).
  - Deleted: `consts U`, `SHP_oplus`, `doplus` and its measurability lemmas, `P_oplus`, `φ_oplus`.
  - `SdL_Dense_Platzer.thy` (not `SdL_Platzer_Equiv`, which is on the old type): `φ_dproj_draw`,
    `φ_dproj_frand_assign`, `φ_dproj_foplus`, `dfreeze` with `dproj_dfreeze`, `dfdia_dfreeze`,
    `φ_freeze_*`, `dfoplus_frozen`, `dfdia_foplus_freeze`.
  - Not done: `distr` for the fresh assignment as an integral over `u ∈ [0,1]` (pointwise forms only).
    Done in 6F.7 (`dfrand_assign_distr`).
- [x] 6F.7 Thermostat loop bound (`P(⟨system⟩ temp ≥ c) ≤ p`) and `⊕` rules
  (`SdL_Dense_Fresh_loop.thy`, 2026-12-06; SOUNDNESS.md #33, #34, #31 closed).
  - Loop machinery (locale `sdl_fresh`): `dfresh_seq_split`, `dfresh_restart_bound`,
    `dfresh_seq_inv`, `dfresh_pow_bound` (`P(T(⟨βⁿ⟩ f)) ≤ ∑i<n q i` from a time-inhomogeneous
    a.s. invariant `I i` and per-iteration bounds `q i` on the sections), `dfresh_star_bound`.
  - SDE ends on the frontier a.s.: `SDE_end_frontier`, `dSDE_fresh_end_frontier`; fresh ends from
    every state: `dfresh_end_dSDE_all` (`dfresh_end_dSDE_not_ok` for inadmissible data).
  - Scale function `scale_fn a d σ` (generator 0 for drift `x - d`, noise `σ`).
  - Thermostat (locale `thermostat_loop`, horizon = iterations, Decision 11 restated in #33):
    `dfsystem_upto_bound`: `temp Z ≤ c`, `25 < c` ⟹
    `P(c < ⟨dfsystem_upto N⟩ temp) ≤ (N div 2) · sOff 25 / sOff c`; box form
    `dfsystem_upto_safe` (`P(all visited temp ≤ c) ≥ 1 - (N div 2) · sOff 25 / sOff c`);
    `dfsystem_SUP` (whole loop = sup of truncations).
  - `⊕`: `dfend_foplus_prob`, `dfdia_foplus_prob` (outcome-independent `f` at the start, #34),
    `dfbox_foplus_prob`, `dfend_box_foplus_prob`, `dfoplus_seq` and the `_seq_prob` corollaries;
    integral `distr`: `draw_nn_integral`, `dfrand_assign_end_distr`, `dfrand_assign_distr`.

### Star and fresh randomness: options (2026-12-05; prototype `SHP_Fresh_Star.thy`, not in ROOT)

Problem (SOUNDNESS.md #20): at a final stop time reached by zero-time iterations,
`SHP_star` takes the *least* power that attains it. Whether that power is the last
one depends on later iterations, which read the outcome the loop then passes on. So
the iteration count at the end is not a stopping rule. The same rule has a
deterministic defect: a zero-time while loop `(?x<3 ; x:=x+1)* ; ?x≥3` ends in its
*initial* state, so the trailing test fails. This contradicts `;`, which shows the
last zero-time state.

Context: the thermostat loop (6F.7) never blocks and every iteration takes positive
time, so it never ends under any option, and `fresh_end` of the star holds vacuously
there. What 6F.7 needs is the reduction to powers, `⟨α*⟩ f ≤ ⨆n ⟨αⁿ⟩ f` for `f ≥ 0`
(proved for both loops: `fdia_star_le_SUP_pow`, `fdia_loop_le_SUP_pow`), together with
`fresh_end_pow` and `fresh_end_restart`. Caution: Off phases start at exactly 25 and
are i.i.d. under fresh semantics, each overshooting `c` with a positive probability.
So an infinite-horizon bound `P(⟨system⟩ temp ≥ c) ≤ p < 1` is false for every `c`,
and the target needs a time or iteration horizon. A clock guard makes the loop a
while loop that ends, and then a fresh loop end matters.

Options:
1. **End where the body blocks (recommended; `SHP_loop`).** Change only the state at
   the final time. Follow the power `n` that reaches it with a state while power `n+1`
   reaches it without one (`loop_last`). With infinitely many non-blocking zero-time
   iterations at the final time, the loop is undefined there, like a Zeno limit.
   Statement: `fresh_end_loop` needs α fresh from every state, `fresh_meas α`, and
   `blocks_by_state α` (blocking at time 0 reads only the state). The proof uses the
   stopping rule `N` = first power whose end state blocks, increasing pasts from
   `fresh_end_seq`, and the stopped sigma-algebra. Without `blocks_by_state` it is
   false: `?(U ≤ 1/2) ; draw` ends with `U > 1/2`. Covers while loops with any body,
   including zero-time draws and choices.
   Effects:
   - Unchanged: `SHP_time_star`, `shp_rcont_star`, and the behaviour before the final
     time (`SHP_process_loop_below`).
   - Same statement: `SHP_process_star_cases` (`SHP_process_loop_cases`), so `ind`
     (`loop_ind`), `fresh_ind`, `consumes_star` and `fdia_pow` are unaffected.
   - `shp_measurable_star`: one more countable branch (`shp_measurable_loop`, proved).
   - `P_star`/`φ_star`: `P_star` gets the same branch, and exactness stays (the
     bijection is polymorphic).
   - `freeze_star`: the same proof.
   - Decision 4 holds: the semantics stays pointwise.
   - Semantic change: loops that "end" by idling (`skip*`) now diverge, so
     `⟨skip*⟩ f = 0`. No current theorem depends on this.
   - When every zero-time run of the body blocks, `SHP_loop = SHP_star`
     (`SHP_loop_eq_star`, proved). The thermostat and positive-duration while loops
     are unchanged.
2. *Keep `SHP_star`, restrict the rule* (`fresh_end_star`). As for option 1, plus:
   every zero-time run of α blocks. No semantic change, and it is a corollary of
   option 1. It excludes zero-time iterations (discrete loops, an iteration that is
   only a draw or choice), and it keeps the while-loop defect.
3. *Freshness on an event / separate while construct.* Restricting `fresh_end` to
   `{N < ∞}` with `N` the least attaining power does not help, because `N` looks
   ahead. A separate `SHP_while b α` (stopped power) is option 1 for
   `(?b ; α)* ; ?¬b` with the guard built in. It is less general, and it leaves the
   star defective.
4. *Superdense time* (trajectories indexed by `(t, j)`): records every zero-time
   state and would make the diamond see them. Rejected: it changes the `shp` type and
   every theory.
   Variant 1′ (also end on an eventually idle tail) would need a measurable diagonal
   of `S ⊗ M` for `shp_measurable` and an "idle reads only the state" hypothesis.
   Deferred.

Prototype (IC2 `ok`):
- Proved: `SHP_loop` and its rep lemmas, `SHP_process_loop_cases`, `loop_ind`,
  `fdia_*_le_SUP_pow`, `SHP_seq_assoc`, `SHP_agree` with `SHP_pow_snoc` (powers built
  from either end agree up to the stop time), `SHP_time_pow_mono`, `SHP_loop_eq_star`,
  `shp_measurable_loop`, `fresh_meas_loop`, `consumes_loop`, `blocks_by_state_test`,
  and `fresh_end_star` from `fresh_end_loop`.
- Sorry: `ends_loop`/`end_loop` (pathwise, as in `SHP_loop_eq_star`) and
  `fresh_end_loop` (sketch in the theory).

Migration (with 6F.7): replace `SHP_star` by the `SHP_loop` definition in `SHP.thy`
and add the branch to `P_star`. Record the change, and the zero-time while-loop
defect, in SOUNDNESS.md, closing #20. Then prove `fresh_end_loop`. A further
generalisation: blocking that reads only the state almost surely.

## Phase 7: superdense time (Decision 13; prototype `SHP_Dense.thy`, not in ROOT)

Goal: zero-time steps become separate states that the diamond sees; `;` is trace
concatenation; loops end at their last micro-step; `⟨α⟩f` is the quantitative,
stochastic analogue of dTL's `⟨α⟩◇` (Platzer, differential temporal dynamic logic).

### Representation

Options compared (all are pointwise, so Decision 4 and the skew product of Decision 9
are kept, since every option is polymorphic in the state type):
1. *Superdense process* `real × nat ⇒ 's option` (micro-step index restarting at
   every time, lexicographic order) with a stop point `ereal × enat`. Rejected. `;`
   must shift time and, only at the junction time, the micro-step. The micro-steps
   occur at countably many *random* times, so countable reductions (SdL_measurable)
   need the "time of the j-th jump" anyway, which is option 3's index.
2. *Hybrid time domain with absolute time* (Goebel–Sanfelice–Teel): `real × nat ⇒
   's option`, j = global jump count, stop point `(T, J)`. Exact unit laws, but
   `;` evaluates β at `(t − T_α, j − J_α)`: a random time shift, which is what made
   `shp_measurable_seq` and `fresh_end_seq` need joint measurability in time
   (SOUNDNESS.md #19, problem 1).
3. **dTL trace of segments (recommended, prototyped).** A trace is a sequence of
   segments: segment j has a duration `tr_dur j :: ereal` and a trajectory
   `tr_seg j :: real ⇒ 's option` over relative time `[0, tr_dur j]`; plus the last
   index `tr_len :: enat` (∞ for infinitely many segments) and the end state
   `tr_fin :: 's option` (None: blocked, the dTL error state, or diverged). Position
   `(j, s)` has superdense time `(t_j + s, j)` with `t_j = Σ_{i<j} tr_dur i`
   (`tr_start`), so the user's `(t, j)` indexing is a derived view. `;` shifts only
   indices (by a random but countable amount), never times. This is the most general
   option (it is dTL's trace model exactly, and options 1–2 are projections of it),
   and the cheapest for the two expensive layers: measurability (no random-time
   evaluation in `;`) and fresh ends (`fresh_end_seq`'s composite at position
   `(j, s)` is β's at `(j − n − 1, s)`). Cost: `;` is associative but unital only up
   to a repeated point (`skip ; α` repeats the initial state), as in dTL.

Sub-decision 13a (adopted 2026-12-05; the user delegated the design choice):
**the initial state is the first position of every trace** (dTL: the trace of
`x := θ` is `(v̂, ŵ)`, of `?χ` is `(v̂)` or `(v̂, Λ)`). This is what makes `seq_cont`
true (goal (c)) and makes the diamond see the whole run (goal (a)). The alternative
(a discrete step's trace starts with its new state, as in Platzer's SdL) keeps
`assign`, `test` and `SdL_example` verbatim but keeps `seq_cont` false (#9) and
`seq'`/`seq_starts` conditional. Consequence of 13a: a failed test no longer hides the
states before it, so tests are guards for continuations, not preconditions (see `test`
and `example` below); the old content of `test`/`assign` moves to the end modality.

Type (`SHP_Dense.thy`): `datatype 's trace = Trace tr_seg tr_dur tr_len tr_fin`;
`typedef ('a,'s) dshp = {α :: 's ⇒ 'a ⇒ 's trace. ∀k ω. wf_trace k (α k ω)}` with
`wf_trace k τ`: `tr_seg τ 0 0 = Some k`, all durations `≥ 0`, and
`tr_fin τ = Some k'` implies a finite last index n with `tr_dur τ n = ereal d` and
`tr_seg τ n d = Some k'`. Minimal on purpose: positions are restricted in the
diamond (`tr_pos`: `j ≤ tr_len`, `0 ≤ s ≤ tr_dur j`), undefined points are allowed
(an exploding SDE's open end). "Only the last segment is infinite" is a derived
invariant of the constructors, needed only for the projection.

### Constructors (all defined in the prototype)

- `dtest H`: the point `[k]`, ends in k iff `H k`. `dskip = dtest True`.
- `ddiscrete P`: `[k]`, then the point `[k']` if `P k ω = Some k'`; otherwise blocks
  at its first point. `dassign`, `drand_assign` are instances.
- `α ;D β` (`seq_trace`): if α ends in k' with last index n, segments `0..n` of α then
  those of β from k' at indices `n+1, …`; `tr_len = n + 1 + tr_len β`, `tr_fin` of β.
  Otherwise α's trace.
- `dcond b α β`: pointwise choice, no step. `doplus` (global `U`) was deleted in 6F.6.
- `dpow`: `dpow 0 = dskip`, `dpow (n+1) = dpow n ;D α` (built from the left, so each
  power is a prefix of the next).
- `dstar` (Decision 10 at the last micro-step): `dblocks α k ω` = the body's trace is
  its initial point and does not end. If some power ends in a state from which the
  body blocks (`dlast`), the loop is that power. Otherwise it is the limit of the
  powers (segment j from the least power reaching j, `tr_len = ⨆ tr_len (dpow m)`,
  no end): a body stuck after progress (`x := 1 ; ?false`), divergence, or infinitely
  many iterations. Each iteration adds ≥ 1 segment, so `skip*` has infinitely many
  points at time 0 and does not end (#22 stays), but `⟨skip*⟩f = f` instead of 0.
- `dflow α` embeds an old (time-only) program that starts as one segment (else it
  blocks at once). `dSDE x b σ H = dflow (SDE x b σ H)` (in `sdl_brownian`): the whole
  SDE solution theory, `sde_reach`, `SDE_ville` are reused unchanged.
- Fresh (skew product, `fdshp = (unit, 's × 'a) dshp`): `ddraw δ` is a discrete step
  `(k, ω) ↦ (k, δ ω)`, so each draw occupies its own position (goal (e));
  `dfoplus V δ p α β = dcond (V ≤ p) (ddraw ; α) (ddraw ; β)`; `dfrand_assign`;
  `dclocked θ α` = `dflow (clocked θ α)` (the fresh SDE is `dclocked θ (SDE …)`).

### Diamond and end modality

`⟨α⟩f k ω = ⨆ v ∈ tr_states (α k ω). f v ω` (`dfdia`): the set always contains k, so
no value 0 for undefined times is needed. New: `dfend α f` = f at the end state, ⊥
if the run does not end (dTL's non-temporal `⟨α⟩`).

### Rule-by-rule impact (P = proved in the prototype, S = sorry with sketch)

| Rule | Status |
|---|---|
| `mon`, `pos`, `scale` (0 ≤ s) | same statement (P: `dmon`, `dpos`, `dscale`) |
| `seq` | same statement (P: `dseq`); new exact form `⟨α;β⟩f = ⟨α⟩f ⊔ dfend α (⟨β⟩f)` (P: `dseq_eq`, dTL's `[;]□`); replaces `fdia_seq_ends` |
| `seq_cont` (#9) | **newly true, unconditional** (P: `dseq_cont`) |
| `starts_fdia_ge`, `seq'`, `seq_starts` | true without premises: `f ≤ ⟨α⟩f` (P: `dfdia_ge`); `SHP_starts` becomes trivial and is deleted |
| `fdia_pow` | same (P: `dfdia_pow`) |
| `ind` | same statement, and the premise `0 ≤ g` (#11) can be dropped (P: `dind`) |
| `fdia_star_le_SUP_pow` | becomes an equality without `0 ≤ f` (S: `dfdia_star_SUP`) |
| `test` `⟨?H⟩f = H →S f` | **false**. Witness: `H = False`, `f = 1`: the new diamond is 1. Restated `⟨?H⟩f = f` (P: `dtest`), `dfend (?H) f = (H ? f : ⊥)` (P: `dfend_test`), `⟨?H;α⟩f = (H ? ⟨α⟩f : f)` (P: `dtest_seq`) |
| `assign` `⟨σ⟩f k = f (σ k)` | **false**. Witness: `x := 0` from `x = 1`, `f = x`: new value 1. Restated `⟨σ⟩f k = f k ⊔ f (σ k)` (P: `dassign`), `dfend (σ) f k = f (σ k)` (P: `dfend_assign`) |
| `fdia_discrete`, `fdia_seq_discrete` (example, SHP_Fresh) | **false** (witness `P = None`, `f = 1`: 1, not 0). Restated `dfdia_discrete` (P) |
| `mon'` (`SDE_mon`, `SDE_fresh_mon`) | true, and `0 ≤ l` can be dropped (S: `dSDE_mon`) |
| `distr` | same statement (both sides change alike; proof unchanged via `dfdia_discrete`) |
| `diff`, `diff_random` | same text (S: `ddiff`); the prefix premise now also bounds φ at Z and at zero-time states. `SHP_det_end` restated on `tr_fin` |
| `SdL_example.example`, `example_step` | **false**. Witness: Z with x = y = 1: `⟨system⟩(x²+y²) Z ≥ 2` surely, so P = 1 > 1/3. Restated with the precondition `x²+y² ≤ 1/3` at Z |
| `On_SDE_temp_bound` | same (via `mon'`); thermostat target (Decision 11) needs a precondition on the initial temperature |
| `fdia_foplus`, `fdia_frand_assign` | **false** (witness: `f` = x lifted, `x := 0` from `x = 1`). Restated with the extra term `f (k, ω)` (P: `dfdia_foplus`, `dfdia_frand_assign`) |
| `fdia_SDE_fresh`, `fdia_freeze`, `fdia_clocked` | same, for `f ≥ 0` (via `dfdia_dflow`, P) |
| fresh_* instantiation lemmas | same (by instantiation) |
| `consumes` | restated per position: at `(j, s)` the outcome is `consume (t_j + s) n ω` |
| `fresh_end`, `fresh_end_restart`, `_seq`, `_draw`, `_test`, `_cond`, `_pow`, `_foplus`, `_SDE` | same shape; `ends`/`end_state`/`end_outcome` read `tr_fin`; trajectory measurability is per position `(j, s)`, not per absolute time |
| `fresh_end_star`, `blocks_by_state` | same hypotheses with `dblocks`; #20/#21 hold by construction |
| `SHP_star_eq_orig`, `SHP_star_orig`, `loop_last` | retired |
| φ-lemmas of `SdL_Platzer_Equiv` | unchanged for the old type; new projection below |

### Platzer: a projection

`dproj α` (prototype) keeps, at each time t, the state at the last micro-step
(`tr_last_at`), and at the total duration the end state; this is the old `shp`.
Exact relationship (S, `dagree` = `SHP_agree`): `dproj (ddiscrete P) ≈ discrete_SHP P`,
`dproj (dtest H) ≈ SHP_test H`, `dproj (dflow α) ≈ α` for starting α,
`dproj (α ;D β) ≈ dproj α ; dproj β`, `dproj (dcond …) = SHP_cond …`, and
`dproj (dstar α) ≈ SHP_star (dproj α)` when every zero-time blocking run of α blocks at
once (otherwise the old loop ends where the new one is stuck: body `x := 1 ; ?false`).
Diamonds: `0 ≤ f ⟹ ⟨dproj α⟩_old f ≤ ⟨α⟩f` (`dproj_le`); not an equality (witness
`x := 30 ; x := 20`, f = x: old 20, new ≥ 30). Platzer's form is then
`φ (dest_SHP (dproj α))`, and `ξ_fdia` gives `P_fdia (φ (dproj α)) (ξ f) ≤ ξ (⟨α⟩f)`.

### Measurability

`dshp_measurable` (prototype, in `sdl_space`): `tr_len` into `count_space UNIV`, each
`tr_dur j`, each `tr_seg j` jointly in `(s, k, ω)`, and `tr_fin`. `dshp_rcont`: per
segment, right-continuity on `[0, tr_dur j)` (value ⊥ where undefined). The diamond is
`⨆_{j ≤ len} max (value at the end of segment j, ⨆_{q ∈ ℚ, q < dur j} value at q)`
(`dfdia_borel_measurable`, S). Closure: `;` by a countable split on α's last index
(no time shift), star by a countable split on the power, `dflow` from the old
`shp_measurable` (S). SDEs: `shp_measurable (SDE …)` from `sde_meas` (`SDE_measurable`, 6F.3 part 1).

### Migration (ROOT stays sorry-free at each landing point)

- [x] 7.0 Prototype `SHP_Dense.thy` (IC2 `ok`, server `sdl_dense`). Proved: wf, all
  constructors, `states_dseq`, `dseq_eq`, `dseq`, `dseq_cont`, `dfdia_ge`, `dmon`,
  `dpos`, `dscale`, `dfend_le`, `dtest`, `dtest_seq`, `dassign`, `dfend_*`,
  `dfdia_discrete`, `dcond`, `dfdia_pow`, `states_dstar`, `dind`, `dfdia_dflow`,
  `dfdia_dSDE`, `dfdia_foplus`, `dfdia_frand_assign`. Sorry (14): `dfdia_star_SUP`,
  `dSDE_mon`, `ddiff`, measurability (4), projection (7).
- [x] 7.1 (2026-12-06) Prove the remaining pathwise sorries
  (`dfdia_star_SUP`, `dSDE_mon`) and the projection lemmas in `SHP_Dense`, plus
  `dseq_assoc` (exact).
- [x] 7.2 (2026-12-06) `SdL_Dense_measurable.thy` (outside ROOT, sorry-free): diamond jointly
  measurable (`dfdia_sdl_measurable`, via `fdia_measurable`); `dshp_measurable`/`dshp_rcont` closed
  under test, discrete, cond, oplus, `;`, pow, star (no extra premise), `dflow` (rcont needs the
  trajectory defined before the stop time); definitions unchanged.
- [x] 7.3 (2026-12-06) `SdL_Dense_SDE.thy` (outside ROOT, sorry-free; `SHP_Dense` now sorry-free): `ddiff`,
  `ddiff_random` (from `dseq_eq`, same premises, now stated on `tr_fin`), `dSDE_ville(_aux)`, `dSDE_ville_random_aux`
  (via `dfdia_dSDE`), `dshp_rcont_dSDE` (stop-time premise proved), `dshp_measurable_dSDE` (needs `shp_measurable (SDE ..)`; discharged from `sde_meas` by `dshp_measurable_dSDE_meas`, 6F.3).
- [x] 7.4 (2026-12-06) `SHP_Dense_Fresh.thy` (outside ROOT, sorry-free, IC2 `ok`): `dconsumes`
  (per position) and its closure; `dfresh_end` on `tr_fin` with per-position trajectory clauses
  (`dpstate`), `dfresh_end_restart` via `restart_event`; `dfresh_end_seq` (index shift: β only
  needs `dfresh_meas_pos`, joint measurability at fixed positions, instead of `fresh_meas`;
  #19 problem 1 gone, 2 and 3 handled as before; witness that fixed-position measurability is
  needed in the theory text), `_Ustep` (`_draw`, new `_frand_assign`), `_test`, `_cond`, `_pow`
  and `_foplus` (also only `dfresh_meas_pos`), `_dSDE` (old `fresh_end_SDE` transferred by
  `dfresh_end_dflow`, premises unchanged), `_star` (same premises with `dblocks_by_state`;
  stopped past on `dlast`). New consequence: `dfresh_end` implies `k ∈ space S`. Diamonds:
  `dfend_foplus`/`dfend_frand_assign` (old content on the end modality), `dfdia_dclocked`,
  `dfdia_dSDE_fresh` (need `0 ≤ f` and a starting program), `dSDE_fresh_mon` (no `0 ≤ l`).
  No fresh `diff` existed to port (6F.5).
- [x] 7.5 (2026-12-06) Examples and projection, in new theories outside ROOT (IC2 `ok`, sorry-free).
  `SdL_Dense_example.thy`: `dexample_step`, `dexample` with the precondition `x^2+y^2 <= 1/3` at Z (via
  `ddiff`; old generator/coefficient lemmas reused), plus `dexample_step_fails`/`dexample_fails`
  (Z with x = y = 1: probability exactly 1). `SdL_Dense_thermostat.thy`: dense program (`dsystem`),
  `dOn_SDE_temp_bound` with the same bound 25 (via `dSDE_mon`). `SdL_Dense_Platzer.thy`: `P_agree`,
  `phi_dproj_*` for every constructor (discrete, test, assign, rand_assign, seq, cond (exact), pow,
  star (hypothesis of `dproj_star`), dflow), `fdia_agree` and `fdia_dproj_*`, bridge
  `platzer_fdia_le` (and `dproj_le`), strictness witness `platzer_strict` (`x := 30 ; x := 20`: 20 < 30).
- [x] 7.6 Promote the superdense core to `SHP` and `SdL` (`shp` is the trace type).
  Keep the time type `shp_time` and `SDE_time` for the SDE solution layer;
  `SDE = dflow ∘ SDE_time` at fixed coefficients. `SdL_SDE_sem` retains the
  scalar reference `SDE_sc`. Remove the obsolete comparison star and retire
  the unqualified `loop_last`/`SHP_starts` names. See
  `notes/phase7_6_design.md` for the migration and its validation gates.
  - [x] Remove the unused comparison star and its comparison theorem. The live
    time-layer predicates are still needed by the Platzer projection and SDE
    embedding and will move to `loop_last_time` and `SHP_starts_time`.
    Isabelle2025-2 IC2 passed `SHP_Fresh_Star` and `SdL_Dense_Platzer`, with no
    diagnostics or admitted proofs in either theory.
  - [x] Vacate the time names without changing the superdense API: `SHP_Time`,
    `SdL_Formula`, `SdL_Time` and the `*_Time*` consumers; `shp_time`, `SDE_time`,
    `SDE_fresh_time`, and explicit time notation. Isabelle2025-2 IC2 passed
    37 of 38 ROOT theories, with no admitted proofs in the checked theories;
    `SHP_Fresh_Model` was deferred to integration (baseline command timeout).
  - [x] Split and promote the superdense theories. The ordinary diamond and `;`
    now take traces; the time layer has explicit notation. The Platzer projection,
    fresh rules, and 2-D and clock examples retain their statements modulo renames.
    Isabelle2025-2 IC2 passed all 40 ROOT theories (zero errors and zero
    `sorry`/`oops`); the Isabelle2026 `SdL` integration build passed on 2026-12-08.
- [x] 7.6b (2026-12-06, `SdL_Dense_box.thy`, outside ROOT, IC2 `ok`, sorry-free) Boxes by duality (decided 2026-12-06, user): `dfbox α f = −⟨α⟩(−f)` (inf over
  visited states; exact because every trace contains the initial state) and the
  final-state box `dfend_box α f = −dfend α (−f)` (f at the end, ⊤ if no end: partial
  correctness beside `dfend`'s total correctness). No new semantic primitive; derive
  `mon`, `seq` (from `dseq_eq`), `ind` as an invariant rule and the box form of `diff`
  (lower bound) from the diamond rules. Express safety specs as `P([α]safe) ≥ 1 − p`.
  Done: `dfbox`, `dfend_box`; `dfbox_app` (inf over `tr_states`), `dfend_box_app`; duality both ways;
  `dfbox_le`, `dfbox_mono`, `dfend_box_mono`, `dfbox_le_end_box`; `dfbox_seq` (`[α;β]f = [α]f ⊓ dfend_box α ([β]f)`),
  `dfend_box_seq`; test, discrete, assign, cond; `dfbox_pow_Suc/_antimono/_inv`, `dfbox_star` (inf over powers),
  `dfbox_ind` (no sign condition); `dfbox_sdl_measurable`/`dfbox_borel_measurable` (premises on `-f`);
  `dbox_diff` (`1 − p ≤ P(−k < [α;SDE](−φ))`) and `dbox_diff_safe` (`1 − p ≤ P(every visited state safe)`),
  both with the measurability of the bad event as an explicit premise (needed to pass to the complement).
- [x] 7.7 (2026-12-06, entries #24-#27) SOUNDNESS.md, in the switching change: one entry for the semantic change
  (superdense traces, initial state visible), entries for each rule that became false
  (`test`, `assign`, `fdia_discrete`/`fdia_seq_discrete`, `fdia_foplus`,
  `fdia_frand_assign`, `example`/`example_step`) with the witnesses above and the
  restatements; notes for strengthened rules (`seq_cont` restored, closing #9;
  `ind` without `0 ≤ g`, #11; `mon'` without `0 ≤ l`, #10; `starts`/`seq'` premises
  vacuous) and for #20/#21 holding by construction; #22 updated (`⟨skip*⟩f = f`).
- Then resume 6F.3 part 1 (SDE regularisation, done 2026-12-06) and 6F.5–6F.7 on the new core.

## Decisions

1. Decided 2026-12-02: the diamond's supremum is taken in `ereal`.
2. Decided 2026-12-02: the SDE domain `H` is open; `mon'` is stated over its closure.
3. Derived 2026-12-02: formulas are `ereal`-valued, not only the supremum, so
   that diamonds nest; stop times are `ereal` so that non-terminating loops have
   a semantics.
4. Decided 2026-12-03: the SDE semantics stays pointwise. Programs remain
   plain functions, so the Phase 0–1 rules hold for every ω and
   `SdL_Platzer_Equiv` stays exact. The cost is the flow theorem in Phase 3.
   Platzer's random-initial-state form would avoid it, but SDE solutions are
   only unique up to null sets, so its locality condition would have to hold
   only almost surely, weakening the whole semantics.
5. Decided 2026-12-03: SDE coefficients are locally Lipschitz on `H` (Lipschitz
   on every compact subset of the open coordinate slice of `H`), with no growth
   condition. `Ito_Integral` needs global Lipschitz and linear growth, so the
   solution is built from cut-off coefficients on a compact exhaustion of `H`
   and glued (step 3.3). The solution may explode; the stop time is then the
   limit of the compact exit times, with no state at it.
6. Decided 2026-12-03 (standing rule from the user): when a design choice
   arises, take the most ambitious version (weakest hypotheses, most general
   statement). Special cases may come first as milestones, but the general
   version stays in scope.
7. Decided 2026-12-03 (user): extensions of libraries we control (Ito_Integral,
   Brownian_Motion) go into those libraries; see "Where results go".
8. Decided 2026-12-04: `diff` is stated for real, outcome-independent formulas
   `SdL_fun F` with `sde_c2`, after a prefix with a deterministic end state.
   Random end states wait for Phase 5b. The SDE has no state at an exit time
   without a left limit (SOUNDNESS.md #15).
9. Decided 2026-12-05 (user): adopt the skew-product semantics for fresh
   randomness (Phase 6, "Fresh randomness: design"; migration steps 6F.1–6F.7).
10. Decided 2026-12-05 (user): loops end where the body blocks (`SHP_loop`,
    prototype `SHP_Fresh_Star.thy`), replacing `SHP_star`'s "least power
    attaining the stop time" end point. This also fixes the zero-time-loop defect
    (`(?x<3 ; x:=x+1)* ; ?x≥3` from x=0 ended at x=0); log both in SOUNDNESS.md
    when migrating.
11. Decided 2026-12-05 (user): the thermostat target (6F.7) is a time-bounded
    bound: a clock guard with horizon T, and P(temp ≥ c within T) ≤ p. The
    infinite-horizon form is false under fresh semantics. Realised with the number
    of loop iterations as horizon (no clock in a scalar SDE; SOUNDNESS.md #33).
12. Decided 2026-12-05 (user): the parametric local flow (5b.3) uses the
    optional-time form of the lifetime, {ζ < t} ∈ (P ⊗ borel)|G ⊗ ito_augment M F t,
    with the flow jointly progressive. The stopping-time form {ζ ≤ t} in the same
    product algebra was later obtained for the constructed flow
    (`ito_lsde_param_flow_stopping`, via regular hitting times); the remarks below
    explain why it does not follow from the optional-time form in general.
    Blumenthal's 0–1 law gives it for each fixed parameter, but jointly it needs
    ⋂ε (P ⊗ A(t+ε)) = P ⊗ A(t) for these sets, with ito_augment not right-continuous
    and the product algebra not completed.
13. Decided 2026-12-05 (user): move to superdense time. Trajectories are indexed
    by (time, micro-step), so zero-time steps are separate states and the diamond
    sees them. This supersedes the "rejected" note under "Star and fresh
    randomness: options" (option 4). Scope: the SdL semantics layer (SHP, SdL,
    SdL_prob, SdL_measurable, SdL_Platzer_Equiv, the semantic parts of
    SdL_SDE_sem, SHP_Fresh*, examples). The libraries (Ito_Integral,
    Brownian_Motion) are unaffected. 6F.3 part 1 (SDE regularisation) waits until
    the superdense core is in place. Known limits that remain: idle loops
    (`skip*`) still diverged (#22; fixed by #44, Decision 23), and the fresh-end rule for loops needs
    blocking and idling to be decided by the state almost surely (#45).
14. Decided 2026-12-05 (sub-decision 13a, user delegated): the initial state is
    the first position of every trace, as in dTL. `seq_cont` holds and the diamond
    sees the whole run; `test`, `assign`, `fdia_discrete`, `fdia_foplus`,
    `fdia_frand_assign` and `SdL_example` are restated (witnesses in Phase 7), with
    their old content moved to the end modality `dfend`. Representation: dTL trace of
    segments (`'s trace`, `dshp`).

15. Decided 2026-12-07 (user): switch the program signature (MS.2 design T12,
    `notes/ms2_design.md` §4.1). The vector `SDE_md` becomes `SDE`, the old scalar
    program becomes `SDE1` (and likewise `dSDE1`, `SDE_fresh1`, `dSDE_fresh1`), and the
    examples and thermostats are ported. `dfsystem_upto_bound` keeps its statement.
    Record the change in SOUNDNESS #39.
16. Decided 2026-12-07 (user): the paper snippets (`\DefineSnippet`) are removed
    entirely (commit c3477bd). No statement is constrained by a paper snippet.
17. Decided 2026-12-07 (user): finish all remaining milestones in this order: T12,
    MS.3, MS.4, 7.6, then Milestone B (Ito MD.7, MD.8, then MS.5), then MD.9.
    Follow `../MECHANISATION_WORKFLOW.md`.
    Status 2026-12-08: T12, MS.3, MS.4 and 7.6 are done; Milestone B is in MD.7.
    Isabelle2026 verified `Ito_Integral` through `bb45a6f`. The `SdL` theory
    snapshot at `d2ec5b0` was last rebuilt from `a83e907` against Ito `d996f56`.
    Multi-driver local parametric flows and their consumers remain open, as do
    MD.8, MD.9 and MS.5. The dated checkpoints sit under MD.7 in the appendix.
18. Decided 2026-12-09 (user): split the single `SdL` session into the chain
    `SdL_Base < SdL_Time < SdL_Superdense < SdL_SDE < SdL_Fresh < SdL_Multi < SdL`,
    one directory per session (README, Layout); `SdL` holds the examples and
    Platzer. Imports from earlier sessions are qualified. For interactive work,
    use the parent of the session being edited as the IC2/jEdit logic.
19. Decided 2026-12-09 (user asked for a separate directory): IsaVODEs-style syntax goes in a separate session
    `SdL_Syntax` (`Syntax/`, on top of `SdL`), leaving the existing theories
    unchanged. Overloading by type selects the fresh variants; the SDE syntax
    names the locale constant of the context. `SdL_Syntax_Examples` proves the
    restated examples equal to the original definitions.
20. Decided 2026-12-09 (MS.5): several noises are `'i::finite` columns in the locale
    `sdl_multi_brownian` (fresh: `sdl_multi_fresh`). The one-driver program is the
    `'i = unit` instance: `sdl_brownian`/`sdl_fresh` are unprefixed sublocales, and there is
    no duplicated one-driver chain (SOUNDNESS #42).
21. Decided 2026-12-09 (user: deduplication outweighs effort): the `SdL_Multi` session is
    removed. The generic chain lives in `SDE/`/`Fresh/` under the `_MD` theory names, and
    `SdL = SdL_Fresh +`. Decision 18's chain is now `SdL_Base < SdL_Time < SdL_Superdense <
    SdL_SDE < SdL_Fresh < SdL < SdL_Syntax`.
22. Decided 2026-12-10 (user): after MD.1 steps 11–12, SdL-facing work comes before the
    remaining library milestones (rest of MD.1, the exact MD.2 stopping form, MD.8 C, MD.9),
    none of which any SdL theorem uses. Order: (1) [done 2026-12-10, SOUNDNESS #43] remove the safe-event premise of
    `dfresh_box_diff_safe(_prob)` (right-continuity for indicator formulas); (2) [done 2026-12-10,
    `notes/idle_loop_design.md`, SOUNDNESS #44] idle loops `skip*` (SOUNDNESS #22): fixpoint
    exit in `SHP_star` (`SHP_idles`, `didle`, `dstop`); the time-only star is unchanged
    (option d3 deferred); new premises on `dshp_measurable_star`, `dfresh_meas_star`,
    `dfresh_end_star`, `dproj_star`; (3) [done 2026-12-10,
    `notes/loop_fresh_end_ae_design.md`, SOUNDNESS #45] the loop fresh-end rule with blocking
    and idling decided by the state almost surely (`dae_by_state`; old form
    `dfresh_end_star_by_state`; example `dfresh_end_star_rejection`);
    (4) [done 2026-12-10, SOUNDNESS #46] drop the unused premises listed in SOUNDNESS #39.
23. Decided 2026-12-10 (user: finish the outstanding items): loops also end at a fixpoint. An
    iteration that ends in its start state in zero time ends the loop; in the fresh skew
    product this means the iteration also consumed no randomness. The loop keeps the idle
    iteration, so its visited states and all diamond and box rules are unchanged.
    `SHP_star_time` keeps the old behaviour. "Idling reads only the state"
    (`didles_by_state`) joins `dblocks_by_state` as a premise of `dfresh_end_star`; item 3
    of Decision 22 should weaken both together (to "almost surely", which also admits
    rejection sampling). Done: SOUNDNESS #45.
    Release pass 2026-12-11: after Decision 22, MD.1, MD.2, MD.8 C and closing MD.9, the
    Isabelle2026 / `afp-2026` builds of `Ito_Integral` (14:38, at `664dd60`) and of the whole
    SdL chain (13:14) passed, with no Error/SORRY/Legacy.

## Appendix: Multidimensional Itô calculus (Ito_Integral work)

Design written 2026-12-06 for Isabelle-SdL Phase 6, "Multidimensional state"
(SdL PLAN.md, Decision 11, SOUNDNESS.md #33). Everything here belongs to this
library, apart from the multi-dimensional Wiener space, which belongs to
Brownian_Motion (see MD.B5). SdL only uses it.

### Survey (what exists)

- **Brownian_Motion** already has the vector process:
  `Euclidean_Brownian_Motion.thy` constructs `euclidean_brownian_process ::
  (real, 'd ⇒ real ⇒ real, real^'d) stochastic_process` on the product space
  `euclidean_brownian_source = PiM UNIV (λ_. proc_source brownian_process)`.
  It proves the locale `euclidean_brownian_motion` (start 0, `indep_increments`,
  increments `euclidean_centered_normal`, continuous paths), and has
  `indep_vars_PiM_finite_family` and `borel_measurable_vec_lambda`. There is no
  filtration and no `d`-dimensional Wiener space or shift (`Wiener_Shift` is
  scalar).
- **Ito_Integral** is scalar throughout. The integral is parametric in a scalar
  driver `ito_driver M F X A`. The local integral `local_ito_integral_rep` has
  existence (`ito_bracket.local_ito_integral_rep_exists`), uniqueness and
  linearity (`local_ito_integral_rep_linear`). There are cross brackets and
  cross quadratic variation only between integrals against the **same**
  driver (`Ito_Covariation`: `ito_cross_prefix`, `ito_integral_product_rule`,
  `ito_cross_qvar_uniform_in_probability`). The Itô formula is scalar
  (`scalar_ito_formula_finite`, `scalar_ito_formula_local`; `Ito_Formula.thy`,
  6.3k lines). The SDE layer is scalar: `ito_strong_solution`
  (`Ito_SDE`), Picard and S² (`Ito_Brownian_Picard`, `Ito_S2`),
  `ito_lsde_*` (`Ito_Local_Lipschitz_SDE`), flows `ito_flow`, `ito_lsde_flow`
  (continuous in the initial value, through 1-D Kolmogorov chaining in
  `Dyadic_Extras`), parametric flows (`Ito_Param_Flow`,
  `Ito_Param_Integral` Stricker–Yor, `Param_Limit`, `Indep_Freeze`), the
  regularised parametric flow (`Ito_Param_Flow_Regular`: `pflow_cert`,
  `pflow_reg`), Dynkin/Ville (`Ito_Dynkin`: `ito_generator`, `ito_c2_on`,
  `dynkin_supermartingale`, `ville_lsde`) and strong Markov
  (`Ito_Strong_Markov`, `Shift_Strong_Markov`, `Wiener_Shift_Markov`).
  `Ito_Exit_Time` (`ito_hitting_time`, `ito_exit_time`) already works for any
  metric space.
- **AFP / HOL** (searched with find_theorems/find_consts on the `ito_md`
  server, Ito_Integral heap): no multivariate normal law beyond
  `prob_space.sum_indep_normal` (sum of independent normals),
  `indep_vars_lebesgue_integral`, `indep_vars_subset`,
  `prob_space.cond_exp_indep`, AFP Martingales (`martingale.add`,
  `martingale.scaleR_const`, `progressive_process.add_progressive`). There is
  no finite-sum martingale lemma; `martingale_sum` is now in
  `Ito_Multi_Brownian`. No AFP entry provides Euclidean-space stochastic
  calculus. `Ordinary_Differential_Equations` and `Smooth_Manifolds` (not
  loaded here) have multivariate derivatives. The multivariate Itô formula
  needs only HOL-Analysis `has_derivative`, plus scalar Taylor along segments.

### Representation (decision)

**Components, not a vector-valued process.** A `d`-dimensional Brownian
motion relative to `F` is a family `W :: 'i::finite ⇒ (real, 'a, real)
stochastic_process` (locale `relative_multi_brownian M F W`) with:
each `W i` a scalar `relative_brownian_motion (W i) F` on the common source
`M`; the vector increment `λw i. X i t w - X i s w` (into `PiM UNIV (λ_.
borel)`) independent of `F s`; and its coordinates `indep_vars`. This is
exactly an `F`-Brownian motion in `ℝ^'i`. It reuses the scalar library most:

- every scalar result (integral, formula, S², local SDEs, strong Markov) applies to
  each component without change;
- the vector integral is a finite sum of scalar integrals (below);
- the only new probabilistic fact needed for calculus is orthogonality:
  `X i * X j` is a martingale for `i ≠ j` (`cross_martingale`, proved).

The generic interface is the locale **`ito_orthogonal_drivers M F X A`**: scalar
drivers `ito_driver M F (X i) (A i)` on one filtration with `X i * X j` a
martingale for `i ≠ j`. With `'i = unit` it is exactly one scalar driver
(`ito_orthogonal_drivers_single`). `relative_multi_brownian` is a sublocale
with `A i t = t`. All multidimensional calculus is stated in
`ito_orthogonal_drivers`, so the scalar case is the `unit` instance, not a
second copy. Correlated noise is `C · W`, a linear image: general matrix
brackets are not needed.

**State space.** The state space is `'v::euclidean_space` (`real`, `real × real`,
`real^'n` are instances). The diffusion is a matrix given by columns,
`σ :: 'i ⇒ 'v ⇒ 'v` (one column per driver), and the drift is `b :: 'v ⇒ 'v`.
Scalar theorems are kept as corollaries with their current names
(`'v = real`, `'i = unit`) so SdL keeps compiling at every step.

**Generalise in place where the proof is coordinate-free; never duplicate.** Where
a scalar proof only uses the metric/normed structure (exit times, gluing,
regular hitting, path regularisation, parametric limits), change `real` to
`'v::euclidean_space` (or `metric_space`) in the existing theory and keep the
`real` statement as an instance. Where it uses order or `abs` essentially (Taylor
in one variable, McShane extension, Kolmogorov chaining on an interval), add an
`_MD` theory that reduces to the scalar result coordinatewise or along
segments.

### Generalisation table

Sizes are estimates of new or changed lines. R = reduces componentwise to scalar
results; G = generalise the existing theory in place; N = new proof.

| Item | How | Size | Where |
|---|---|---|---|
| d-dim relative BM, orthogonality, linear combinations are drivers, scalar instance | N (done) | 310 | `Ito_Multi_Brownian` |
| Canonical instance: components of `euclidean_brownian_process` with their joint natural filtration; bridge to/from `euclidean_brownian_motion` | N | 400–600 | `Ito_Multi_Brownian` |
| Vector integral = sums of scalar local integrals: existence, uniqueness, `J 0 = 0`, continuity, progressive, linearity | R (done) | 235 | `Ito_Vector_Integral` |
| Horizon cut, stopping, `ito_integral_at` (L²) form, local martingale of each coordinate | R | 200 | `Ito_Vector_Integral` |
| Cross bracket of integrals against distinct orthogonal drivers is 0 (`(H·X_i)(G·X_j)` local martingale; cross qvar → 0) | N: elementary integrands by conditioning (`cross_martingale`), then L² extension via `Ito_L2` isometry, then localisation | 800–1200 | `Ito_Multi_Covariation` |
| Vector isometry `E‖∫σ dW‖² = Σ_i E∫‖σ_i‖² dA_i` | R + cross term 0 from the row above | 200 | same |
| Multivariate Itô formula (finite horizon, bounded weights) for `Y = y + V + Σ_i ∫ H_i dX_i` in `'v`, `f` C² (Fréchet, Hessian continuous) | N: redo the Taylor/dyadic argument of `Ito_Formula` with second-order Taylor along segments; quadratic terms from `capped_dyadic_qvar` (diagonal, existing) and `ito_cross_qvar` (same driver, existing) plus the new distinct-driver cross qvar | 3000–4500 | `Ito_Formula_MD` |
| Local multivariate formula (stages as in `scalar_ito_formula_local`) | R (reuses stage machinery) | 800 | `Ito_Formula_MD` |
| Vector S² space and Picard: global Lipschitz, linear growth | G of `Ito_S2` to `'v` (norm for `abs`); Picard estimate via the vector isometry | 2000–3000 | `Ito_S2`, `Ito_Brownian_Picard` (generalised) |
| Locally Lipschitz vector SDE up to explosion (`ito_lsde_*`) | G: exhaustion by compacts in `'v`, cut-off by coordinatewise McShane (constant √n L) or Kirszbraun-free radial cut-off; gluing and exit already generic | 1500–2500 | `Ito_Local_Lipschitz_SDE` (generalised) |
| Measurable (parametric) flow with the initial value as part of the parameter | G of `Ito_Param_Flow`/`Ito_Param_Integral`/`Param_Limit` to `'v`; no continuity in x needed | 1000–1500 | in place |
| Flow continuous in the initial value (d ≥ 2) | N: Kolmogorov in d parameters needs L^p bounds with p > d (BDG or Itô on ‖x‖^p) and chaining on dyadic cubes (`Dyadic_Extras` is 1-D) | 2000–3000 | `Ito_Flow_MD` (later; not needed by SdL if SdL uses the parametric flow) |
| Regularised parametric flow (`pflow_cert`, `pflow_reg`, joint measurability with lifetime and left limit) | G: time-dyadic certification only uses the metric of the state space | 600–900 | `Ito_Param_Flow_Regular`, `Ito_Regular_Hitting` (generalised) |
| Strong Markov in d dims (restart of all components at τ; jointly independent of `F_τ`) | R per component (`restarted_relative_brownian_motion`) + N for the joint part (grid approximation `ito_grid_above` with vector increments) | 400–600 | `Ito_Strong_Markov_MD` |
| d-dim Wiener space, shift, measure preservation; fresh model `Wiener^d × uniform stream` | N (product of scalar Wiener spaces, product shift) | 400–700 | Brownian_Motion `Wiener_Shift` (generalise) + `Wiener_Shift_Markov` |
| Dynkin/Ville for vector diffusions: generator `b·∇f + ½ Σ_i D²f(σ_i, σ_i)`, C² cut-offs in `'v`, Dynkin super/martingale, `ville_lsde` | R once the formula exists; cut-off: `ito_c2_step ∘ ‖·‖²` | 1000–1500 | `Ito_Dynkin` (generalised) |

Total: about 15–22k lines; the scalar library is 43k.

### Milestones

- **A: vector state, one driver** (`'i = unit`, one Brownian motion). Both SdL
  payoffs need only this. The original `SdL_example` SDE
  `dx = -x/2 dt - y dW, dy = -y/2 dt + x dW` has one `W`, and the thermostat
  clock `dc = dt` has no noise. With one driver the vector integral, its
  isometry and all cross brackets come from existing same-driver results
  (`ito_cross_prefix`, `ito_cross_qvar_uniform_in_probability`): the
  distinct-driver row and the d-dim strong Markov/Wiener rows are not needed.
  The fresh-randomness model (1-D Wiener × uniform stream) is unchanged.
- **B: several drivers** (orthogonal family, d-dim Brownian motion). This adds the
  distinct-driver cross bracket, the multi-driver formula and Picard, d-dim
  strong Markov and the d-dim fresh model.
- Statements are made for `ito_orthogonal_drivers` from the start. A proves them
  with the extra premise `card UNIV = 1` where the distinct-driver row is used;
  B removes that premise. No statement is restated.

### Migration steps (each landing point sorry-free)

- [x] MD.0 `thys/Ito_Multi_Brownian.thy` (in ROOT since 2026-12-06):
  `relative_multi_brownian` (assumptions `source`, `component`,
  `joint_future`, `indep_components`), `X_measurable`, `X_adapted_at`,
  `component_driver`, `X_continuous`, `X_moment_integrable`,
  `increment_mean`, `conditional_increment_zero`, `increment_product_mean`,
  **`cross_martingale`** (`X i * X j` martingale, `i ≠ j`),
  `compensated_product_martingale` (`X i X j - δ_ij t`),
  `filtered_probability_space.martingale_sum`, `martingale_scale`,
  **`linear_combination_driver`** (`Σ c_i X_i` is an `ito_driver` with bracket
  `(Σ c_i²) t`), locale `ito_orthogonal_drivers`,
  `ito_orthogonal_drivers_single`, `relative_multi_brownian_single` (a scalar
  `relative_brownian_motion W F` is the `'i = unit` instance), sublocale `relative_multi_brownian ⊆
  orthogonal: ito_orthogonal_drivers M F X (λ_ t _. t)`. IC2 `ok`, 0 sorry.
- [x] MD.0b `thys/Ito_Vector_Integral.thy` (in ROOT since 2026-12-06):
  `local_ito_integral_rep_exists_local_driver` (scalar, from
  `ito_local_driver`; belongs in `Ito_Local_SDE` when it lands),
  `ito_vec_integral_rep M F X A H J` (`J = Σ_b (Σ_i I i b) *R b`, with `I i b` the
  local integral of `H i • b` against `X i`), `ito_vec_integrable`,
  `ito_vec_integral_repE` (coordinates `J t w • b = Σ_i I i b t w`),
  `ito_vec_integral_rep_exists`, `_unique` (indistinguishable), `_zero`,
  `_continuous`, `_progressive`, `_linear`; in `relative_multi_brownian`:
  `component_local_driver`, `brownian_vec_integral_exists`, `_unique`.
  IC2 `ok`, 0 sorry.
- [x] MD.1 Canonical instance. (Done 2026-12-10: bridge steps 11–17 in `Multi_Brownian_Euclidean`, in ROOT; Ito_Integral 2025-2 build passed.) (Audit 2026-12-10, `notes/md12_design.md`: the instance is
  subsumed by `multi_borel_brownian_motion` / `multi_wiener_mbm` (MD.8); ROOT/README done.
  Remaining: the bridge to and from `euclidean_brownian_motion`, both directions, steps 11–17.) Components `W i` = `process_of` of
  `λt w. process brownian_process t (w i)` on `euclidean_brownian_source`,
  `F t` = joint natural filtration (σ of all `X i s`, `s ≤ t`). Proof sketch:
  each component is a `borel_brownian_motion` (law of a coordinate of `PiM`);
  `indep_components` from `indep_vars_PiM_finite_family`; `joint_future` by the
  π-system of finite past cylinders of all components (template
  `natural_filtration_increment_independent`, Ito_Brownian.thy). The past
  cylinder and the future increment depend on independent blocks
  (`indep_increments` of the vector process, `euclidean_brownian_process_indep_increments`).
  Then a bridge: `relative_multi_brownian M F W ⟹ euclidean_brownian_motion`
  of `λt w. χ i. X i t w` with `F`-independence, and the converse for any
  `euclidean_brownian_motion` with a filtration. Then add `Ito_Multi_Brownian` and
  `Ito_Vector_Integral` to ROOT; rebuild; README line.
- [x] MD.2 Vector integral, rest: horizon cut and `ito_integral_at` form;
  stopping commutes; each coordinate is a local martingale. (Milestone A:
  isometry from same-driver results.)
  - Audit and design 2026-12-10: `Ito_Integral/notes/md12_design.md`. The isometry item is
    superseded by MD.7 (`ito_vec_integral_at_prefix_isometry`).
  - [x] Steps 1–10 (`Ito_Integral` `7897235`…, theory `Ito_Vector_Integral_Local`, in ROOT):
    horizon cut and comparison, `ito_integral_at` form, stopping commutes with the vector
    integral (AE form), closure of `ito_raw_local_martingale_witness` (zero, scale, add, sum),
    every `J•v` a local martingale, vector isometry and S² bound for `ito_vec_integral_rep`
    and their Brownian corollaries. Integrated 2025-2 build passed; not yet release-built.
  - [x] Exact form of stopping (2026-12-10, `ito_vec_integral_rep_stop_exact`): true with no
    extra hypothesis; stopping preserves progressivity (`progressive_ito_stop`). Integrated
    2025-2 build passed.
- [x] MD.3 (A) Multivariate Itô formula, one driver, finite horizon
  (`thys/Ito_Multi_Formula.thy`, in ROOT, 2026-12-06, 0 sorry). Main theorem
  `ito_horizon.md_ito_formula_finite`: `'v::euclidean_space`,
  `Y = y + V + J` with `J t • b ∈ ito_integral_at (H • b) t` for each basis
  vector `b` (one driver; the coordinates of `H` are the scalar integrands),
  `V` continuous, adapted, coordinatewise BV; `f, ft :: real ⇒ 'v ⇒ real`,
  `Df :: real ⇒ 'v ⇒ 'v ⇒L real`, `D2f :: real ⇒ 'v ⇒ 'v ⇒L 'v ⇒L real`,
  global Fréchet derivatives for `s ∈ {0..T}`, `ft/Df/D2f` continuous on
  `{0..T} × K` for compact `K`, and an AE bound `norm (Df s (Y s)) ≤ B`
  (the same bounded-weight premise as `scalar_ito_formula_finite`). It obtains a
  predictable `Q = Df(Y)(H)` (AE on `[0,T]`) in L² and a progressive continuous
  `I` with `I t ∈ ito_integral_at Q t` and, AE uniformly in `t ∈ [0,T]`,
  `f t (Y t) - f 0 (Y 0) = ∫_{(0,t]} ft(Y) ds + Σ_b signed_stieltjes_integral T
  (Df(Y) b) (V • b) t + I t + ½ ∫_{(0,t]} D2f(Y)(H, H) d(bracket_kernel)`.
  `md_ito_formula_finite_real` gives the scalar formula (`'v = real`, with
  `has_real_derivative` and continuity on `{0..T} × {L..U}`) as the instance.
  Proof route (reusable lemmas in the theory): `md_capped_taylor_telescope`
  (second-order Taylor along segments), `md_capped_taylor_remainder_uniform`;
  first-order sums split by `md_capped_first_order_Basis` into scalar Stieltjes
  sums; quadratic sums by `md_capped_second_order_Basis` plus polarization
  (`sgn_bool`, `set_integral_polarization`) into scalar weighted qvars of
  `Y • b ± Y • c` (drivers `H • b ± H • c`); `integral_weighted_qvar_from_qvar`
  identifies each limit; one common subsequence for the finite family by
  `finite_subseq_refine`; Riemann sums by `integral_riemann_exists`; the
  stochastic term is `ito_horizon.ito_integral_at_sum`.
- [x] MD.4 (A) Local formula, dt-form drift, vector generator, Brownian Dynkin
  formula (`thys/Ito_Multi_Formula_Local.thy`, in ROOT after
  `Ito_Multi_Formula`, 2026-12-06, 0 sorry). All in `ito_bracket` (one scalar
  driver `X` with bracket `A`), `'v::euclidean_space`, integrand given by
  coordinates: `H • b` predictable with finite energy on integer horizons and
  `λt w. J t w • b` a `local_ito_integral_rep` of `H • b` for `b ∈ Basis`
  (`ito_vec_integral_rep_single_coordinates` turns a `unit`-indexed
  `ito_vec_integral_rep` into this form).
  - **`md_ito_formula_local`** (raw localising data of `X` as in
    `scalar_ito_formula_local`; `md_ito_formula_local_driver` takes
    `ito_local_driver M F X A` instead): `y` `F 0`-measurable, `V` adapted,
    continuous with coordinates BV on `[0, k+1]`; `f, ft :: real ⇒ 'v ⇒ real`,
    `Df`, `D2f` Fréchet derivatives for `s ≥ 0`, `ft/Df/D2f` continuous on
    `{0..T} × K` (`K` compact). Obtains `Q` predictable, `Q s w = Df s (Y s w)
    (H s w)` AE for `s ≥ 0`, finite energy for every `T ≥ 0`, and `I` with
    `local_ito_integral_rep M F X A Q I` such that AE, for all `T ≥ 0` and `t ∈
    [0,T]`: `f t (Y t) - f 0 (Y 0) = ∫_{(0,t]} ft(Y) ds + Σ_b
    signed_stieltjes_integral T (λs. Df s (Y s) b) (λs. V s • b) t + I t +
    ½ ∫_{(0,t]} D2f(Y)(H, H) d(bracket_kernel M A T)`. No bounded-weight
    premise.
  - Route (reusable lemmas): `md_ito_formula_predictable_weight` (Q = P • H
    with P a predictable version of the gradient), `md_ito_formula_common_stages`
    (scalar construction with energy monitor `norm H`, path monitor
    `norm J + norm (V - V 0)`; stages common to all `H • b` and `Q`),
    `md_clip` (coordinatewise clip; `md_clip_id`, `md_clip_norm`),
    `md_ito_formula_local_stage` (applies `md_ito_formula_finite` to the
    clipped state), `md_ito_formula_from_bounded_stages` (pasting). Helpers:
    `predictable_norm_Basis`, `ito_path_energy_norm_Basis` (energy of `norm H`
    is the sum of coordinate energies), `ito_path_energy_dominated`,
    `ito_path_energy_clamped`, `local_ito_integral_rep_coordinates`,
    `continuous_on_nonneg_integer_horizons`, `ito_local_driver_witnesses`.
  - **`md_ito_formula_local_dt`**: drift `V s w = Σ_c (∫_{(0,s]} β u w • c du)
    *R c` with `β • c` predictable and `β` AE continuous on `[0,∞)`
    (adaptedness of `V` and the path premises are derived). AE for all `t ≥ 0`:
    `f t (Y t) - f 0 (Y 0) = ∫_{(0,t]} (ft s (Y s) + Df s (Y s) (β s)) ds + I t +
    ½ ∫_{(0,t]} D2f(Y)(H,H) d(bracket_kernel M A t)`.
  - Generator: `ito_c2_on_md S f Df D2f` (Fréchet C² on `S`; `ito_c2_on_mdD`,
    `ito_c2_on_md_continuous_on`), `ito_generator_md b σ Df D2f x = Df x (b x)
    + (Σ_i D2f x (σ i x) (σ i x)) / 2` with `σ :: 'i::finite ⇒ 'v ⇒ 'v`
    (columns; Milestone B ready), `ito_generator_md_single` (`'i = unit`),
    `continuous_on_ito_generator_md`; scalar instances
    `ito_c2_on_md_real` (`ito_c2_on S f f' f''` gives `ito_c2_on_md` with
    `blinfun_mult_left (f' x)` and `blinfun_scaleR_left (blinfun_mult_left (f'' x))`)
    and `ito_generator_md_real` (equals `ito_generator b σ f' f''`).
  - **`relative_brownian_motion.md_dynkin_formula_local`**: `Y = y + Σ_c
    (∫β•c) c + J` as above with `A t = t`, `ito_c2_on_md UNIV f Df D2f`,
    `b`, `σ` continuous, `β s = b (Y s)` and `H s = σ (Y s)` AE for `s > 0`.
    Obtains predictable `Q = Df(Y)(H)` and its local integral `I` with AE for
    all `t ≥ 0`: `f (Y t) - f (Y 0) - ∫_{(0,t]} ito_generator_md b (λ_::unit. σ)
    Df D2f (Y s) ds = I t`.
  - (Done in MD.6b: `Ito_Dynkin_Vector`.) Previously not done here: Dynkin super/martingale and
    `ville_lsde` for vector SDEs (need `ito_lsde_*` over `'v`, i.e. MD.6, and a
    C² cut-off in `'v`, e.g. `ito_c2_step ∘ norm²`); the martingale property of
    `I` up to exit times is the scalar `Ito_Dynkin` argument applied to `Q`.
- [x] MD.5 (A) Vector S²/Picard (2026-12-07; in the Ito_Integral ROOT after
  `Ito_Multi_Formula_Local`). The work is in two new theories.
  `thys/Ito_S2_Vector.thy` defines the coordinatewise S² space:
  - `ito_S2v_space T = {Y. ∀c∈Basis. (λt w. Y t w ∙ c) ∈ ito_S2_space T}`.
  - The moment is `ito_S2v_moment M u Y = Σ_c ito_S2_moment M u (Y∙c)`, and the sup
    norm `ito_S2v_sup` is the sqrt of the sum of the squared coordinate sups.
  - Completeness is `ito_S2v_summable_limit`, which uses the scalar
    `ito_S2_complete` on each coordinate. Other results are `ito_S2v_limit_unique`
    and `ito_S2v_moment_zero_iff`.
  - The generic Volterra iteration lemmas are `ito_volterra_iterate` and
    `ito_volterra_zero`. No quotient or Banach fixed point is used.

  `thys/Ito_Picard_Vector.thy` holds the solution notion and the main results.
  - The solution notion is multi-driver ready:
    `ito_strong_solution_md_on M F X A T ξ b σ Y` with
    `X A :: 'i::finite ⇒ real ⇒ 'a ⇒ real` and `σ :: 'i ⇒ real ⇒ 'v ⇒ 'v`. For
    each driver `i` and basis vector `c`, it has a scalar `ito_sde_integral_witness`
    for the coefficient `λs x. σ i s x ∙ c`, and the equation is AE on `[0,T]`:
    `Y t = ξ + ∫_{(0,t]} b s (Y s) ds + Σ_c (Σ_i J i c t) *R c`.
  - `ito_strong_solution_md` is the version for all `T ≥ 0`.
  - The helper lemmas are `_on_single` (the unit form), `_on_restrict`, `_on_cong`,
    `_iff_integer_horizons`, `_adapted` and `_continuous`.
  - The locale `brownian_picard_md` (one Brownian driver, `ξ :: 'a ⇒ 'v`,
    `b σ :: real ⇒ 'v ⇒ 'v`) assumes the following:
    - `ξ` is `F 0`-measurable and `E‖ξ‖²` is integrable;
    - `b` and `σ` are Borel in `t`;
    - both are norm-Lipschitz with constant `L` on `[0,T]`;
    - both satisfy linear growth with constant `K` on `[0,T]`.
  - The locale proves the following:
    - `brownian_strong_solution_md_on_S2_exists`: Picard iterates
      `brownian_picard_md_iterate` converge, giving a solution in S²v.
    - `brownian_strong_solution_md_on_imp_S2`: an a priori estimate by pathwise
      Gronwall.
    - `brownian_strong_solution_md_on_unique`: any two horizon solutions agree AE
      on `[0,T]`.
  - In `relative_brownian_motion` the global results are:
    - `brownian_strong_solution_md_exists`, `brownian_strong_solution_md_unique`
      (AE `∀t≥0`), and `brownian_strong_solution_md_exists_unique`. The last one
      has direct hypotheses for all `t ≥ 0`, with the solution form
      `ito_strong_solution_md M F (λ_::unit. X) (λ_ t _. t) ξ b (λ_. σ) Y`.
    - `brownian_picard_md_on_nonnegative`.
  - The bridge to `ito_vec_integral_rep` covers any finite driver family.
    - `ito_strong_solution_md_vec_integral` requires
      `(λ(t,x). if t∈{0..} then σ i t x else 0)` to be Borel. It gives a
      predictable `H` with `ito_vec_integrable M F A H`, a `J` with
      `ito_vec_integral_rep M F X A H J`, `H i t = σ i t (Y t)`, and
      `Y t = ξ + ∫b + J t` (AE for all `t ≥ 0`).
    - The Brownian corollary `brownian_strong_solution_md_vec_integral` assumes a
      Lipschitz σ.
    - The helpers in `ito_horizon` are `ito_sde_integral_witness_local_compare`,
      `ito_sde_integral_witness_integrand_energy` and
      `ito_sde_integral_witness_restrict`.
  - In-place change in `Ito_Brownian_Picard`: `ito_coefficient_joint_borel` now
    allows `c :: real ⇒ 'v::euclidean_space ⇒ 'w::euclidean_space`, so the
    scalar uses are unchanged.
  - Not done: a scalar-instance lemma (`'v = real`, unit driver) relating the new
    notion to `ito_strong_solution`, and a multi-driver Picard locale. The
    multi-driver case only needs the Volterra estimate summed over `i`, so it
    belongs with MD.7.
- [x] MD.6a (A) Locally Lipschitz vector SDE, one driver (2026-12-07;
  `thys/Ito_Local_Lipschitz_SDE_Vector.thy`, in the Ito_Integral ROOT after
  `Ito_Picard_Vector`; README layout line added). Proved, with no sorry:
  - `ito_strong_solution_md_on_real` / `ito_strong_solution_md_real`: for `'v = real`
    and one driver, `ito_strong_solution_md(_on) M F (λ_::unit. X) (λ_. A) .. ξ b (λ_. σ) Y
    ⟷ ito_strong_solution(_on) M F X A .. ξ b σ Y`. This closes the MD.5 gap.
  - `brownian_picard_md.md_stopped_difference_zero` and
    `brownian_picard_md.brownian_md_solution_agree_until`. Let `Y` solve the md
    equation for `(b, σ)` and `Z` the one for `(b', σ')` on `[0,T]` (same `ξ`, one
    driver). If `b' = b` and `σ' = σ` along `Z` before the stopping time `τ`, then
    `AE w. ∀t∈{0..T}. t ≤ τ w ⟶ Y t w = Z t w`. The coordinatewise step is
    `brownian_horizon.lsde_stopped_coordinate_equation`. The Gronwall step uses
    the new `brownian_picard_md.brownian_md_energy_estimate` (in
    `Ito_Picard_Vector`; `brownian_md_lipschitz_estimates` now derives from it),
    then `ito_volterra_zero`.
  - In `relative_brownian_motion`:
    - `brownian_picard_md_lipschitz` (time-homogeneous `L`-Lipschitz `b σ :: 'v ⇒ 'v`,
      `K = max L (max ‖b 0‖ ‖σ 0‖)`).
    - `brownian_md_lipschitz_agree_until_exit` (vector `brownian_lipschitz_agree_until_exit`).
    - `brownian_md_lipschitz_solution_continuous`: a solution on `ito_augment` with every
      path continuous and `Y 0 = ξ`.
    - `ito_lsde_solution_md_agree`, `ito_lsde_initial_L2_md`, `ito_lsde_seq_md`,
      `ito_lsde_seq_consistent_md`, `ito_lsde_local_agree_md`.
    - `ito_lsde_exists_md`, `ito_lsde_unique_md` and
      `ito_lsde_exists_deterministic_md`. Each has the same conclusions as its scalar
      counterpart, with `ito_lsde_solution_md M F' (λ_::unit. X) G ξ b (λ_. σ) Y ζ`.
  - Generic helpers:
    - `ito_strong_solution_md_on_initial` and `ito_strong_solution_md_AE_cong`.
    - The coordinatewise McShane cut-off `ito_lsde_cutoff_md`, with lemmas
      `ito_lsde_extend_md` and `ito_lsde_cutoff_md`. It is `DIM('w)·L`-Lipschitz and
      equals `f` on `C`.
    - `ito_lsde_bn_md`/`ito_lsde_sn_md` with `_lipschitz` and `_eq`.
    - `unit_fun_eq_md`.
  - Design: `ito_lsde_solution_md M F X G ξ b σ Y ζ` already takes a driver family
    `X :: 'i::finite ⇒ …` and `σ :: 'i ⇒ 'v ⇒ 'v`. The local solution property
    quantifies over `b'` and all `σ' i`, each `L`-Lipschitz and agreeing on `U`.
    Milestone B therefore needs no restatement; only existence and uniqueness are
    for `'i = unit` so far.
  - Generalised in place in `Ito_Local_Lipschitz_SDE`. Scalar statements are
    unchanged as instances, and the downstream theories (Param_Flow*, Dynkin,
    Shift_Strong_Markov) were rechecked:
    - `ito_lsde_coeffs`, `ito_lsde_cutoff(_const)` and `ito_lsde_extend` (now
      `INF y∈C. f y + L * dist x y`) are over metric spaces.
    - `ito_lsde_inner` is over a topological space.
    - `ito_lsde_exhaust` uses `norm x < n`, over `{real_normed_vector,heine_borel}`.
    - `ito_lsde_glue` is over `t2_space`.
    - `ito_lsde_tau`, `ito_lsde_path`, `ito_lsde_glued_props` and
      `ito_lsde_glued_measurable` are generic.
    - `ito_continuous_adapted_progressive` and `ito_lsde_glue_progressive` are over
      `{second_countable_topology,banach}`.
    - `ito_exit_time_agree` and `ito_lsde_exit_le_aux` are over metric spaces.
    - The pair stop (`lsde_pair_stop*`, now with norms), `lsde_cut*` and
      `lsde_drift_prefix` moved from `brownian_picard` into `brownian_horizon`.
      `lsde_cut_bound` is over `real_normed_vector` and takes `0 ≤ K`.
    - `Ito_Param_Flow` has two one-line `dist_real_def` fixes.
- [x] MD.6b (A) Vector props, locale, Dynkin and Ville; parametric and regularised
  flows over `'v` for one Brownian driver. Integrated 2026-12-07.
  - Done, with no sorry, all checked on the `ito_md` server (Isabelle2025-2):
    - `Ito_Dynkin` (generalised in place): new locale `ito_lsde_paths W F G ξ Y ζ`
      over `'v::euclidean_space`. It has the pathwise assumptions of
      `ito_lsde_process` without `coeffs`/`solution`, and
      `ito_lsde_process ⊆ paths?: ito_lsde_paths`. `ito_dynkin_process` is now
      over `'v`. The stopping, adaptedness and sign lemmas (`dynkin_bounds`,
      `dynkin_adapted`, `Y_in_closure_upto`, `closure_f_sign`,
      `generator_integral_decr`, `stop_less_zeta`, `ville_lsde_space_weight`) live
      in `ito_lsde_paths`. Generic results take the martingale property as a
      premise (`mart: ⋀U. U ∈ ito_lsde_inner G ⟹ martingale M Fa 0
      (ito_dynkin_process Y (ito_exit_time Y U) f Lf)`) plus `continuous_on G Lf`:
      `dynkin_supermartingale_gen`, `ville_lsde_event_gen`, `ville_lsde_gen`,
      `ville_lsde_strict(_event)_gen`.
      The scalar `dynkin_supermartingale`, `ville_lsde_event` and `ville_lsde` have
      unchanged statements (SdL's `lp.ville_lsde(3,4)` and `lp.ville_lsde_event`
      are unaffected). New scalar helpers are `generator_continuous_on` and
      `dynkin_martingale_inner`. The scalar `ville_lsde_strict(_event)` were
      removed: they were used only internally, and the `_gen` versions replace them.
      `ito_continuous_set_integrable` is now over Banach spaces.
    - `Ito_Local_Lipschitz_SDE_Vector`:
      - `ito_lsde_solution_md_real` (`'v = real`, unit driver ⟷ `ito_lsde_solution`).
      - In `relative_brownian_motion`: `definition ito_lsde_props_md G b σ ξ Y ζ`
        (exactly the conjuncts of `ito_lsde_props`, with
        `ito_lsde_solution_md M (ito_augment M F) (λ_::unit. X) G ξ b (λ_. σ) Y ζ`).
      - `ito_lsde_props_md_real` (⟷ `ito_lsde_props` on `real`),
        `ito_lsde_props_md_exist`, `ito_lsde_props_md_exist_deterministic` and
        `ito_lsde_props_md_unique`.
    - New `thys/Ito_Dynkin_Vector.thy` (ROOT, after `Ito_Local_Lipschitz_SDE_Vector`;
      README line added):
      - Vector C² calculus: `ito_c2_on_md_sum`, `_mult` (product rule with
        `blinfun_scaleR_left`), `_compose_real` (scalar C² `q` after vector C² `h`),
        `_dist_sq`, `ito_c2_on_step`.
      - `ito_c2_bump_md`, `ito_c2_extension_md` (compactly supported C² extension
        agreeing with `f` and its derivatives near a compact `K ⊆ V`) and
        `ito_c2_extension_md_bounded`.
      - `relative_brownian_motion.ito_formula_strong_solution_md`: for
        `ito_strong_solution_md_on M F (λ_::unit. X) (λ_ t _. t) T ξ (λ_. b')
        (λ_ _. σ') Z` with continuous `b' σ'` and `ito_c2_on_md UNIV g Dg D2g`,
        `‖Dg x‖ ≤ B`, it obtains a continuous progressive martingale `S` with
        `S 0 = 0` and, AE for all `t ∈ [0,T]`,
        `g (Z t) - g ξ - ∫_{(0,t]} ito_generator_md b' (λ_::unit. σ') Dg D2g (Z s) ds = S t`.
        This is the vector analogue of `ito_formula_strong_solution`, via
        `md_ito_formula_finite` and `ito_integral_process_martingale`.
      - `locale ito_lsde_process_md W F G b σ ξ Y ζ` (`G :: 'v set`, `b σ :: 'v ⇒ 'v`;
        same assumptions as `ito_lsde_process`, with the md solution), and
        `ito_lsde_process_md ⊆ paths?: ito_lsde_paths`.
        Also `ito_lsde_props_md_process`, `ito_lsde_process_md_exists` and
        `ito_lsde_process_md_real` (⟷ `ito_lsde_process` on `real`).
      - In `ito_lsde_process_md`:
        - `dynkin_martingale_md`: for `U` inner and `ito_c2_on_md V f Df D2f` with
          `closure U ⊆ V`, the Dynkin process with generator
          `ito_generator_md b (λ_::unit. σ) Df D2f` is an `Fa`-martingale.
        - `dynkin_martingale_md_inner`, `generator_md_continuous_on`,
          `dynkin_supermartingale_md`.
        - `ville_lsde_event_md` and `ville_lsde_md`. These have the same
          conclusions as the scalar `ville_lsde_event`/`ville_lsde` (four and five
          conclusions respectively), with `ito_c2_on_md` and `ito_generator_md` premises.
  - Original construction plan (items 1–2 now implemented):
    1. `Ito_Param_Flow_Vector`: the vector parametric flow consumed by SdL
       (`ito_lsde_param_coeffs`, `ito_lsde_param_flow`, `_exists_natural`, `_total`,
       `_good_AE`, `ito_lsde_param_exhaust_measurable`) for `x ∈ G p ⊆ 'v`.
       Design note: the scalar `ito_lsde_param_flow` is stated via
       `ito_lsde_flow`, i.e. continuity in `x`. Its construction certifies
       space-time dyadic grids, which is Kolmogorov in `x` and needs L^p
       estimates (MD.9) for d ≥ 2. The vector version should therefore be per-`(p, x)`.
       - For each `p` and `x ∈ G p`, `Φ p x` and `ζ p x` satisfy
         `ito_lsde_props_md` AE.
       - `Φ` is jointly progressively measurable in `(p, x, s, w)`, and
         `{ζ ≤ t}` is jointly measurable.
       - There is no continuity in `x`.
       Use time-only certification: the scalar `pflow_cert` is effectively
       time-only via the `q - x + Φ p x r w` trick. The parametric Picard
       iteration can reuse the scalar `ito_integral_param`/`param_limit_version`
       per coordinate with the `brownian_md_energy_estimate` bound. SdL MS.1/MS.2
       must then argue per initial value, using independence of the restart and
       Fubini, rather than through flow continuity.
    2. `Ito_Param_Flow_Regular(_Hitting)` over `'v`. The `pflow_*` notions are
       pathwise; one route is the coordinate trick (apply the scalar `pflow_reg`
       to each coordinate `Φ ∙ c`, with parameter `(p, x)`). `regular_hitting_time`
       and `dyadic_certified` are real-valued and need generalising by type
       (`abs` → `norm`).
    3. For SdL: the scalar `ville_lsde_event` consumer becomes
       `ito_lsde_process_md.ville_lsde_event_md` (already available) once the
       state is vector.
  - `ito_lsde_flow` (continuous in `x`) for d ≥ 2 stays MD.9.
  - **Current MD.6b checkpoint:** `ito_lsde_param_flow_md_exists_natural` selects one total
    pair with joint natural progressivity/stopping and ambient per-start solution properties.
    `ito_lsde_param_flow_md_good_AE` identifies its regularisation before the lifetime
    per fixed start. `Ito_Natural_Freeze` supplies an independent outcome algebra for MS.2;
    it does not itself prove random-start Ville (SOUNDNESS #36). Isabelle2025-2 IC2 passed
    the full vector theory (`ok 9916ms`). The three new theories are registered;
    the Isabelle2026 builds of `Ito_Integral` and `SdL` both passed. The two scalar
    consumers of `left_limit_rat_iff` use `dist_real_def`; their statements are unchanged.
  - **Historical hand-over (superseded): UNCOMMITTED, UNCHECKED work in the
    Ito_Integral working tree.** An agent working on items 1–2 was stopped
    mid-edit (last action: "generalise `ito_lsde_param_coeffs` and the exhaust
    measurability lemma in place"). Ito_Integral HEAD `df6e1f3` is the last
    verified state (both builds passed). The working tree contains:
    - new `thys/Ito_Param_Flow_Vector.thy` (547 lines, not in ROOT, no sorry
      text): `ito_param_progressive_inner/_Basis`, `ito_param_S2v_continuous`,
      `ito_eq_on_rat_vec`, `lip_growth_const`, `ito_param_picard_step_md`,
      `theorem ito_lipschitz_solution_param_md` (the per-`(p,x)` Lipschitz
      parametric solution; item 1's core);
    - in-place generalisation of `Ito_Param_Flow_Regular.thy` to `'v` (~400 lines
      changed): `pflow_cert/_reg/_good/_left/_has_left` now over
      `'v::euclidean_space`, new time-only certification `time_certified`,
      `time_ext` (+ `_down`, `_uniformly_continuous`, `_cert`, `_of_continuous`,
      `_param_measurable`), `closure_Rats_Icc`, `pflow_cert_continuous`;
      `pflow_Z_measurable` removed/rewritten (item 2);
    - smaller edits to `Ito_Param_Flow.thy` (52 lines), `Ito_Param_Integral.thy`
      (1 line), `Ito_Local_Lipschitz_SDE_Vector.thy` (104 lines).
    None of this has a confirmed IC2 verdict. Next session: start `ito_md`
    (`-l Brownian_Motion -d Brownian_Motion -d Ito_Integral`), check
    `Ito_Param_Flow_Regular`, `Ito_Param_Flow_Regular_Hitting`, `Ito_Param_Flow`
    and downstream (SdL `SdL_SDE_reg`, `SdL_Dense_*SDE*` consume `pflow_*`), fix,
    then finish `Ito_Param_Flow_Vector` (lsde-level param flow via
    `ito_lsde_extend_md` + exhaustion, `ito_lsde_param_exhaust_measurable` over
    `'v`), add it to ROOT/README, run both builds, commit. If the in-place
    `pflow_*` generalisation proves too costly, `git checkout` those files and use
    the coordinate trick instead. Remember to check which SdL proofs (if any) use
    flow continuity in `x` before designing MS.2.
  Then SdL Phase 6 MD-SdL (below) for Milestone A.
- [x] MD.7 (B) Distinct-driver cross bracket (`Ito_Multi_Covariation`): elementary
  integrands (`cross_martingale` + conditioning as in `Ito_Isometry`), L² extension,
  localisation; cross qvar → 0. Remove the `card UNIV = 1` premises from MD.3–MD.6.
  See [MD.7a design and checkpoints](../Ito_Integral/notes/md7a_design.md) and the
  PaperLib proof references below.
  - **Checkpoint 2026-12-08 (development).** The sibling
    `Ito_Integral` has dev-verified work through `fdc6ce0`, all checked on the
    Isabelle2025-2 `ito_md7` server against the `Brownian_Motion` heap
    (`Ito_Multi_Covariation` was registered in `ROOT` at `d8d8e59`): `d8d8e59`
    (MD.7a regressions
    `ito_distinct_drivers_crossing_grid_prefix_example` and
    `ito_distinct_drivers_zero_horizon_example`, plus the `ROOT`/dev pass; it also
    respells the raw `×` that aborted the Isabelle2026 attempt of
    2026-12-08T02:37 as `\<times>` in `Ito_Multi_Covariation.thy`), `0b6959d`
    (stopped-driver stages: `martingale_ito_stop_product_versions`,
    `ito_orthogonal_drivers_stopped`), `fc10109` (local product of distinct-driver
    stages: `local_ito_integral_stages_shrink`,
    `local_ito_integral_rep_product_martingale`), `e42ab5c` (one literal clock for
    both signs: `ito_driver_sum_diff_shared_bracket`), `2626586` (MD.5
    `ito_vec_integral_at_prefix_isometry`), `fd3486c` (the three finite cross-qvar
    lemmas ending in the public
    `ito_integral_cross_qvar_zero_uniform_in_probability`), `b140e61` (generic
    scalar `ito_continuous_martingale_maximal` in `Ito_Process`, with the private
    `continuous_martingale_maximal` reduced to a one-line wrapper), `fdc6ce0`
    (MD.5 finite-prefix vector Doob bound `ito_vec_integral_process_prefix_S2`).
    Strategies and pitfalls for the open proofs are in
    [notes/md7_sol_strategies.md](notes/md7_sol_strategies.md); the design note and
    the PaperLib outlines above stay the statement-level sources.
  - **Release 2026-12-08T10:00Z (Isabelle2026, closed through `fdc6ce0`).** One
    real Isabelle2026 session build of `Ito_Integral` (not `-n`, which takes
    existing build databases) with the matching AFP (`afp-2026` `795031ba`),
    parent `Brownian_Motion` `c3377e7`, no dev server, REPL, `poly` or `java`
    running and the tree clean: `isabelle build -b -j 1 -o threads=2 -D
    .../Ito_Integral` finished in `0:04:19` (`Ito_Integral 0:04:09`, factor 1.78)
    with no `FAILED` and no unfinished session, leaving a fresh 77.6 MB heap image
    and build database; no Isabelle2026 heap for this session existed before, so
    the whole `ROOT` was processed under the release toolchain. `isabelle
    build_log -H Error`, `-H SORRY` and `-H Legacy` are all empty, and the
    remaining warnings are the library's pre-existing hygiene classes, naming none
    of the new facts. Host guard: Windows free 15575 MiB before launch, 6797 MiB
    minimum. Logs `/tmp/md7a_release_2026_retry.log` and
    `/tmp/md7a_release_2026_retry_mem.log`; the record is the note-only
    `Ito_Integral` commit `7f5bba6` (`notes/md7a_design.md`). Fail-fixed-pass:
    the one original real build (02:33–02:37) failed on the raw `×` lexer error
    at line 925 and in the same run drained Windows free to a 549 MiB minimum (an
    exported `--maxheap` is ignored, so memory cannot be capped that way); the
    escape rewrite in `d8d8e59` fixed the syntax and passed Isabelle2025-2 IC2,
    but the 02:43–02:51 window held only ~9.35 GiB free, below the ≥12 GiB gate
    an uncapped release needs, so no retry was launched then; the first real
    retry ran 09:56–10:00 and is the pass above.
    Scope: this closes the **MD.7a release gate** and covers the MD.7
    stopped/common-past stages, the shared bracket, the §2 local product, the
    finite-qvar preparation, and the MD.5 vector isometry and vector Doob bound.
    It does not complete MD.7 or MD.5, and MD.8, MD.9 and MS.5 remain open. The
    REPL-accepted local cross-qvar endpoint (`md7_local_qvar_verified_snippets.thy`)
    and the offline weighted cross-qvar and multi-driver Volterra drafts are
    outside this release: unintegrated and unverified.
    Isabelle2026 evidence for SdL itself is still the 7.6 build at `ad0a6d4`
    (`/tmp/sdl-76-release/SdL.log`); this run is `Ito_Integral` only, and no SdL
    theory has changed since.
  - **Checkpoint 2026-12-08 (afternoon, development).** Milestone B
    landings in `Ito_Integral` on `master`, each passing a single Isabelle2025-2 IC2
    check on `ito_md7` with 0 errors and 0 `sorry`. The evening release
    below supersedes the earlier release-pending status for these commits.
    - `1dc34fd`: `md_noise_sum_cross_qvar_AE_refine` and
      `md_state_weighted_cross_qvar_AE_refine` (`Ito_Multi_Formula`).
    - `83cb908` (MD.5-B), in `Ito_Picard_Vector`:
      - In `brownian_multi_picard_md`: the fixed-point characterisation
        `brownian_multi_picard_md_fixed_iff`, plus
        `brownian_multi_strong_solution_md_on_S2_exists`, `_S2_unique`,
        `_imp_S2` and `_on_unique`.
      - The generic `ito_strong_solution_md_paste`.
      - In `relative_multi_brownian`: `brownian_multi_strong_solution_md_exists`,
        `_unique` and `_exists_unique`, which give existence and uniqueness of the
        strong solution on all times for several Brownian drivers.
    - `04db700` (MD.3-B): `ito_orthogonal_drivers.md_multi_ito_formula_finite`,
      the Itô formula for a finite set of orthogonal drivers. The quadratic term is
      the sum over drivers of `D2f(H i, H i)` against each driver's bracket.
    - `bd2ecc0` (MD.4-B): `md_multi_ito_formula_local` and
      `relative_multi_brownian.md_multi_dynkin_formula_local` in
      `Ito_Multi_Formula_Local`. The proof uses common stages over all drivers
      (`md_multi_common_stages`), the stopped orthogonal family at each stage, and
      the clipped finite formula (`md_multi_ito_formula_local_stage`), then pastes
      the stages.
    - `1825ca6` (MD.6-B, part 1), in the final section of
      `Ito_Local_Lipschitz_SDE_Vector`: `ito_lsde_exists_multi_md`,
      `ito_lsde_unique_multi_md`, `ito_lsde_props_multi_md` (with `_exist`,
      `_unique`, and `_single` for the `unit` instance), and
      `relative_multi_brownian_ito_augment`. The drift and each column are cut off
      separately.
    - `dcba031` (MD.6-B, part 2), in `Ito_Dynkin_Vector`: the locale
      `ito_lsde_process_multi_md`, with `dynkin_martingale_multi_md`,
      `dynkin_supermartingale_multi_md`, `ville_lsde_event_multi_md` and
      `ville_lsde_multi_md`. Its `ito_lsde_paths` sublocale, taken at any one
      component, has the mandatory prefix `paths`, so `X` keeps meaning the
      driver family inside the locale.
    - Still open after that, for MS.5: multi-driver parametric flows
      (`Ito_Param_Flow_Vector`), the random-start Ville bound
      (`Ito_Param_Ville_Random`) and filtration transfer
      (`Ito_Vector_Filtration_Transfer`); then the SdL side.
  - **Release 2026-12-08 (evening).** Isabelle2026 with AFP `795031ba`,
    `-b -j 1 -o threads=2`, no resident prover: `Ito_Integral` at `719eb8e`
    built in `0:04:24`, followed by `SdL_Base` (`0:00:53`) and `SdL`
    (`0:02:20`) at `d2ec5b0`. `build_log -H Error,SORRY,Legacy` was empty
    across all three sessions. Lowest sampled Windows available memory was
    4.49 GiB (Ito) and 5.09 GiB (SdL). Logs: `/tmp/sdl-md7-release.eU1dZN/`.
    This closes the release gate for the afternoon checkpoint, not MD.7 itself.
  - [x] Multi-driver strong-solution transfer (`Ito_Integral` `d481193`).
    `transfer_strong_solution_multi_md_on` and `_multi_md` in
    `Ito_Vector_Filtration_Transfer` preserve the state and integral witnesses
    by applying the scalar transfer at every driver and basis coordinate.
    Isabelle2025-2 IC2 `ok` (2.758 s, no errors or admissions); not yet included
    in an Isabelle2026 build. The one-driver API is unchanged.
  - [x] Multi-driver local-solution transfer (`Ito_Integral` `2416063`).
    `transfer_lsde_props_multi_md` uses the strong-solution transfer under
    both augmented filtrations and preserves the path, lifetime and cut-off
    witnesses. Isabelle2025-2 IC2 `ok` (2.889 s, no errors or admissions);
    not yet included in an Isabelle2026 build.
  - [x] Raw joint natural filtration (`Ito_Integral` `6f1601d`).
    `multi_natural_filtration` uses all driver evaluations up to the given
    time. `multi_past_sets_subset` and `relative_multi_brownian_multi_past`
    inherit fixed-time increment independence by shrinking the ambient past.
    These provide the inputs for natural-to-ambient transfer, not whole-future
    freezing. Isabelle2025-2 IC2 `ok` (2.455 s, no errors or admissions);
    not yet included in an Isabelle2026 build.
  - [x] Joint parametric integral family (`Ito_Integral` `0d351d6`).
    `ito_integral_param_multi_family` chooses one jointly progressive witness
    per driver/coordinate, retaining each driver's actual prefix classes and
    per-parameter continuity. `multi_param_progressive_component` shows that
    progressivity itself does not depend on the component. Isabelle2025-2
    IC2 `ok` (2.940 s, no errors or admissions); not yet release-built.
  - [x] Picard input bounds and locale constructor (`Ito_Integral` `91e0e35`).
    `brownian_multi_picard_md_lipschitz` shares the column growth argument with
    the pre-existing `multi_lipschitz_solution` without changing its statement;
    `multi_column_nn_integral_finite` supplies the parametric stochastic integral
    energy premise. Isabelle2025-2 IC2 passed in 42.076 s for `Ito_Picard_Vector`,
    `Ito_Local_Lipschitz_SDE_Vector` and `Ito_Param_Flow_Vector` together, with
    no errors or admissions; not yet release-built.
  - [x] Joint multi-driver Picard step (`Ito_Integral` `1cffff9`).
    `ito_param_picard_step_multi_md` sums the parametric integrals and compares
    them to actual fixed-parameter representatives, preserving joint
    progressivity, per-parameter S² membership and pointwise initial values.
    `ito_sde_integral_witness_prefix_ae_eq` handles each component's comparison
    using compact-path integral uniqueness. Isabelle2025-2 IC2 `ok` (3.036 s,
    no errors or admissions); not yet release-built.
  - **Follow-up release attempt:** Isabelle2026 at `1cffff9` was interrupted
    by the Windows memory guard (2.47 GiB available, exit 143), before an
    `Ito_Integral` verdict or an `SdL` build. Logs:
    `/tmp/sdl-md7-picard-release.zC83fR/`. The prior release gate remains valid
    through `719eb8e`; the six later commits have development checks only.
  - [x] Joint multi-driver Picard iterates (`Ito_Integral` `d996f56`).
    `ito_param_picard_iterates_multi_md` chooses each successor as an entire
    jointly progressive family, with per-parameter S² membership and
    compact-path agreement with a Picard representative. After the cold IC2
    checks hit the host-memory guard, the proof replayed in a scratch theory
    over the frozen development heap with the newer helpers reproved there.
  - **Follow-up Ito release pass:** the integrated `Ito_Integral` session at
    `d996f56` built with Isabelle2026 / AFP `795031ba` in 10:48, no Error,
    SORRY or Legacy diagnostics. This supersedes the interrupted follow-up for
    Ito, covering the intervening changes as well. The process-local Java and
    Poly/ML caps kept sampled Windows available memory above 3.85 GiB. Logs:
    `/tmp/sdl-md7-iter-release.RT13CP/`. The downstream Isabelle2026 rebuild
    from `a83e907` also passed (`SdL_Base` 2:05, `SdL` 5:51), with no Error,
    SORRY or Legacy diagnostics and a 4.28 GiB Windows memory minimum.
  - [x] Multi-driver parametric Lipschitz solution (`Ito_Integral` `55f0c46`).
    `brownian_multi_picard_md_iterates_domination` bounds the compact-path error
    by using the multi-driver Volterra coefficient and factorial recurrence.
    `ito_lipschitz_solution_param_multi_md` assembles the joint version from
    coordinatewise parametric limits, with per-parameter strong solutions and
    a pointwise initial condition. Both replayed in the scratch theory; the
    actual Isabelle2026 `Ito_Integral` build then passed (4:18, no Error,
    SORRY or Legacy diagnostics). Logs: `/tmp/sdl-md7-limit-release.bGr0Iq/`.
  - [x] Construct the locally Lipschitz kernels, their stopping lifetimes and
    regularisation, then use natural-to-ambient transfer.
    - [x] Measurable cut-offs and global exhaustion-stage witnesses
      (`Ito_Integral` `bb45a6f`). `ito_lsde_param_multi_cutoffs_md` builds one
      drift extension and one per diffusion column, with a common Lipschitz
      bound. `ito_lsde_param_multi_stages_md` chooses one jointly progressive
      solution family per stage on the full parameter–start product. Both
      passed the scratch source check (2.402 s) and the full Isabelle2026
      `Ito_Integral` build (12:25, no Error, SORRY or Legacy diagnostics).
      Logs: `/tmp/sdl-md7-stages-release.gdRcBr/`.
    - [x] Joint stopping exits, glued flow and per-start identification
      (`Ito_Integral` `cc20dbb`). `ito_lsde_param_exhaust_exits_md` (in
      `relative_brownian_motion`) certifies the exhaustion exits through the
      scalar score, so measurability needs no path continuity; on continuous
      paths they equal `ito_exit_time`. `ito_lsde_param_flow_multi_md_exists`
      defines `ito_lsde_param_flow_multi_md` (off-domain constant path, zero
      lifetime; per-start `ito_lsde_props_multi_md` up to a start-dependent
      null set) and `_exists_natural` keeps progressivity and stopping in the
      augmented `multi_past`. Replayed in a scratch session over a fresh
      2025-2 heap, then the integrated `Ito_Integral` 2025-2 build passed
      (4:45, no Error/SORRY/Legacy; Poly/ML heap capped at 6656M, Windows
      minimum 4.97 GiB). Not yet in an Isabelle2026 build.
    - [x] Multi-driver consumer and random-start Ville (`Ito_Integral`
      `fa66eb7`). `indep_sets_increments_filtration_gen` (`Ito_Strong_Markov`)
      allows increments in any measurable space; `multi_future_indep_past`
      gives whole-future (joint cylinder) independence from `F s`, and
      `multi_natural_future` contains every augmented `multi_past` and is
      independent of `ito_augment M F 0`. In `Ito_Param_Ville_Random`:
      `ito_lsde_param_flow_multi_md_good_AE`, `pflow_reg_multi_past_progressive`,
      `natural_kernel_multi_md_data`, `pflow_cross_multi_natural_measurable`
      and `ville_natural_kernel_multi_md_random`. Statements drafted by Opus,
      proofs filled by Sonnet in a scratch session; the integrated
      `Ito_Integral` 2025-2 build passed (4:42, no Error/SORRY/Legacy). Not
      yet in an Isabelle2026 build. MD.7 is now complete except the release
      build. Next: MD.8 per `Ito_Integral/notes/md8_design.md` (units A1–B14).
  - **Release pass 2026-12-09:** Isabelle2026 / `afp-2026` build of `Brownian_Motion`
    `3986c90` and `Ito_Integral` `58e078b` passed (`-b -j 1 -o threads=2`, Java and
    Poly/ML caps, 0:18 and 5:18), no Error/SORRY/Legacy; Windows minimum 5.17 GiB.
    This covers MD.7 (all of `cc20dbb`, `fa66eb7`) and MD.8 A/B. The downstream SdL
    release rebuild passed the same day (MS.5, release pass).
- [x] MD.8 (B) d-dim strong Markov; d-dim Wiener space and shift (Brownian_Motion);
  d-dim fresh model (`Wiener_Shift_Markov`). Design and unit list (A1–A8, B1–B14,
  stretch C): `Ito_Integral/notes/md8_design.md`. The joint future algebra it needs
  landed in `Ito_Param_Ville_Random` (not a separate light theory).
  - [x] Phase A, A1–A7 (`Brownian_Motion` `3986c90`, `Multi_Wiener_Shift`):
    `multi_wiener` = finite product of `wiener`, `multi_wiener_process`,
    `multi_wiener_brownian_motion`, `multi_wiener_indep_increments` (joint, via
    `indep_vars_PiM_finite_family`), `multi_wiener_shift` with joint measurability
    and `multi_wiener_shift_preserving` (via `distr_PiM_finite_prob_space'`).
    Statements as designed; Sonnet-filled in scratch; 2025-2 builds of
    `Brownian_Motion` and `Ito_Integral` passed. A8 skipped (not needed).
  - [x] Phase B, B1–B14 (`Ito_Integral` `58e078b`, new theory
    `Multi_Wiener_Shift_Markov`). `multi_borel_brownian_motion` ⊆
    `relative_multi_brownian` for `multi_natural_filtration` (B2
    `multi_past_cylinder_increment`, drafted by Opus); canonical
    `multi_wiener_shift_indep_past`; `multi_fresh_model`/`_W`/`_F` with
    shift/drop/draw lemmas, `multi_fresh_shift_indep_past`,
    `multi_fresh_model_generated`; `relative_multi_brownian.multi_shift_strong_markov`;
    `multi_fresh_shift_strong_markov(_stopping)`; `multi_fresh_restart_law`
    (needs `fin` of positive measure, as the scalar `fin_pos`). Sonnet filled
    B5–B14. Integrated 2025-2 `Ito_Integral` build passed (5:36). Phase C
    (restart for arbitrary `relative_multi_brownian`) done 2026-12-11 in
    `Multi_Strong_Markov` (`multi_restart_indep_past`,
    `multi_restarted_relative_multi_brownian`; under `fin_pos` as the scalar locale);
    integrated 2025-2 build passed. MS.5 does not need it. Covered by the 2026-12-09 Isabelle2026 release pass (MD.7).
- [-] MD.9 (closed 2026-12-11, user: not needed) Continuous flow in the initial value for
  d ≥ 2 (L^p estimates, Kolmogorov on cubes). No SdL theorem uses it: the vector chain is
  per-`(p, x)` with freezing. Design and cost estimate kept in `Ito_Integral/notes/md9_design.md`
  (≈ 2,650 lines for the globally Lipschitz flow, ≈ 3,950 with the local flow; the moment
  estimate alone, ≈ 1,150 lines, gives Feller continuity).

### PaperLib proof references for MD.7–MD.9

These are proof outlines from the sibling Lean repository `formal-papers`
(surveyed at `d081ab71d`), not dependencies or assumptions for Isabelle. Check
hypotheses and any transitive Lean `megatheorem` dependencies before porting.

- **MD.7a:** [`MultiIto.lean`](../formal-papers/PaperLib/Probability/StochasticCalculus/MultiIto.lean#L719),
  `integral_itoIntegral_mul_of_ne` and `martingale_itoIntegral_mul_of_ne`:
  common-grid approximation and L²-to-L¹ passage for *different* inputs. Keep
  our aligned-grid proof and generic orthogonal drivers with separate bracket
  energies. If the conditional step becomes a bottleneck, review the alternative
  at `setIntegral_itoIntegral_sub_mul_of_ne`: take the stop equal to `s` on a
  past event `A ∈ F_s` and `t` off `A`, then derive the event-restricted
  increment identity from unconditional orthogonality and the stopping law.
- **Rest of MD.7:** [`FiniteDimCovariation.lean`](../formal-papers/PaperLib/Probability/StochasticCalculus/MultidimItoFormula/FiniteDimCovariation.lean#L481),
  `tendstoInMeasure_covariationSum_multiLocalItoIntegral` and
  `exists_strictMono_ae_quadVar_and_cross_semimartingale` for polarization and a
  shared subsequence for weighted cross terms. The cited convergence theorem is
  fixed-endpoint; retain the Isabelle uniform-on-compacts requirement. See
  [`FiniteDimIto.lean`](../formal-papers/PaperLib/Probability/StochasticCalculus/MultidimItoFormula/FiniteDimIto.lean#L1206)
  (`ito_formula_contDiff_finiteDim`) for the basis reduction and
  [`MultivariateLipschitz/Picard.lean`](../formal-papers/PaperLib/Probability/StochasticDifferentialEquation/MultivariateLipschitz/Picard.lean)
  for the finite-driver Picard step, uniform L² convergence, and verification.
- **MD.8:** [`WienerSpace.lean`](../formal-papers/PaperLib/Probability/HypoellipticDiffusion/WienerSpace.lean#L182),
  `indep_iSup_comap_sub_multiWienerFiltration`, for joint future increments
  versus the joint natural filtration. [`StrongMarkov.lean`](../formal-papers/PaperLib/Probability/BrownianMotion/StrongMarkov.lean)
  gives upward dyadic approximation and factorization of stopped cylinder
  laws for a scalar driver. Lift the cylinder argument jointly: coordinatewise
  strong Markov does not by itself give joint restart independence.
- **MD.9:** [`BurkholderLp.lean`](../formal-papers/PaperLib/Probability/StochasticCalculus/ItoIntegral/BurkholderLp.lean)
  (`integral_sSup_abs_indepMultiIto_rpow_le_of_integrable_quadVar`) for higher
  moments of the running supremum, and
  [`EuclideanExt.lean`](../formal-papers/PaperLib/Probability/StochasticProcess/KolmogorovContinuity/EuclideanExt.lean#L783)
  (`exists_holderModification_euclideanSet`) for multidimensional dyadic
  chaining. Try Kolmogorov on `x ↦ Xˣ|[0,T]` valued in continuous path space:
  a p-moment sup-norm difference estimate of order `‖x − y‖^p` with `p > d`
  avoids chaining in time as an extra parameter. This stability estimate and
  the resulting SDE flow are not supplied by those two lemmas alone.

### SdL side (summary; details in SdL PLAN.md Phase 6)

- `SDE x b σ H` with `x :: 'v ⟹ 's`, `'v::euclidean_space`, `b :: 's ⇒ 'v`,
  `σ :: 's ⇒ 'i ⇒ 'v`. The scalar form is the instance `'v = real`,
  `'i = unit` (abbreviation `SDE1`). Lens products `x +⇩L y` give
  `real × real`.
- `sde_coeffs` (local Lipschitz on slices, in norm), `sde_open`, the generator and
  `sde_c2` take Fréchet derivatives. Changed theories: `SdL_SDE`,
  `SdL_SDE_sem`, `SdL_Dense_SDE`, `SdL_Dense_Fresh_SDE`, `SHP_Fresh_Model`
  (B only), `SdL_example`/`SdL_Dense_example` (original 2-D SDE),
  thermostat theories and `SdL_Dense_Fresh_loop` (clock). The SHP/SdL core and
  the measurability theories are unaffected: they are generic in the state.
- Payoff: the original `SdL_example` (`L(x² + y²) = 0`), and the thermostat
  with a clock `(temp, clock)`, `dclock = dt`, guard `clock ≤ T`, so
  `P(temp ≥ c within T) ≤ p` as Decision 11 intended (closing the restatement in
  SOUNDNESS.md #33).

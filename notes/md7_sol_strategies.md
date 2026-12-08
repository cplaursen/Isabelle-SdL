# MD.7-MD.9 implementation strategies (read-only design artifacts)

Written 2026-12-08 for Decision 17 and Milestone B. This note records the
durable implementation strategies from four read-only design runs on the sibling
libraries. None of them is a proof, and none of them advances a plan checkbox.
Lemma names are located at `Ito_Integral` `2626586` unless marked proposed. The
run logs are the `subagent-log-<run id>.md` files of the runs below; exact paths
for the two checked-but-uncommitted proof texts are recorded in `RESUME.md`.

| Run | Target | Status at `2626586` |
|---|---|---|
| `50cce67a-4cce-4a58-9755-e02f0419be5c` | MD.7 common stops, local products, cross-qvar (`Ito_Multi_Covariation`) | stopping and local-product seams committed (`0b6959d`, `fc10109`, `e42ab5c`); finite cross-qvar dev-checked in a cached REPL, not committed |
| `a0af7d98-6d68-4a4f-b14b-648c918b0c13` | MD.5/MD.7 finite-driver Picard estimates | read-only design; its prefix isometry landed at `2626586`; its Volterra step is still to be proved, and the generic scalar Doob theorem that step needs was dev-checked in a separate run (`RESUME.md`) |
| `831fddc0-fed5-48b5-bc3a-5359a4ee9508` | MD.8 joint restart (`Brownian_Motion`, `Wiener_Shift_Markov_MD`) | design only |
| `cb5228d6-039a-4e4f-a850-446396ef9fb8` | MD.9 continuity in the initial value (`Ito_Flow_MD`) | design only |

## MD.7: one raw stop, then local products

- Stop the **product** version of the driver product with
  `martingale_ito_stop_predictable_version`, taking path continuity from the two
  driver paths, then transfer to the sampled product with
  `martingale_fixed_time_AE_cong` (`adapted_real_mult` for target adaptedness).
  Substitute the nonnegative random time into the simultaneous agreement first
  and only then specialise to a fixed time; agreement fixed in advance is not
  enough. This is `martingale_ito_stop_product_versions`.
- Centring: a mixed product of two centred drivers is a martingale, but
  `ito_driver_centered` gives only the two scalar facts. Prove privately that
  `h * X` is a martingale for `h` measurable in `F 0` with integrable `h^2`
  (`afp.martingale_of_set_integral_eq` plus `weighted_increment_zero` on
  `indicator E * h`), and get the constant process from
  `afp.martingale_const_fun`.
- Family version `ito_orthogonal_drivers_stopped`: choose each stopped driver with
  `ito_stopped_driver`, then intersect pairwise events for `i != j` and use
  `orthogonal[OF ij]` per pair. Never demand one simultaneous event over an
  uncountable index type. The centred family goes through `ito_stop_at_zero`.
- Local products: shrink the existing scalar stages instead of re-centring, then
  synchronise. `local_ito_integral_stages_common` is for one shared `X, A` clock
  only and cannot span the two clocks; `local_ito_integral_stages_shrink` is the
  one-input helper extracted for that. Use the common exhaustion
  `r n w = min (a n w) (min (b n w) (c n w))` with `ito_stopping_time_min`, and
  take `ito_raw_local_martingale_witness` of the centred driver product as the
  compatibility hypothesis (own raw exhaustion, no new local predicate).
  `local_ito_integral_rep_product_martingale` is the resulting seam.
- Obstruction worth remembering: label one Brownian motion as two drivers, both
  with clock `t` and both inputs `1`. Every scalar hypothesis holds, but the
  product is `W^2` and its cross qvar limit is `t`, not zero, and no raw local
  witness can make `W^2` a local martingale. Every endpoint must therefore keep a
  genuine orthogonality or centring hypothesis; "distinct drivers" alone is a
  naming convention.
- Finite cross-qvar: both signs share the **same literal clock**
  (`martingale.add`/`martingale.diff`; committed as
  `ito_driver_sum_diff_shared_bracket`). The exact measurable compact supremum of
  the error comes from `capped_dyadic_qvar_uniform_in_probability` on both signed
  drivers plus `ito_cross_qvar_polarization`, and the tail from
  `measure_subadditive` at `2 * e`. `T = 0` is a literal zero process. Keep the
  grid horizon fixed while comparing stages: shortening the grid horizon is not
  restriction of prefix time.
- Still open after that endpoint: MD.3 needs weighted cross-qvar on one refined
  subsequence for both signs (`capped_dyadic_weighted_qvar_AE`,
  `capped_dyadic_qvar_uniform_AE_refine`); unweighted convergence does not give
  weighted convergence. MD.4 needs common stages over all columns and Basis
  coordinates plus the derivative-weight inputs. Apply the stage formula at a
  deterministic `T` and transfer before the common stop.

## MD.5/MD.7: finite-driver Picard estimates

- Prefix isometry `ito_vec_integral_at_prefix_isometry` (committed): expand the
  square of the finite coordinate sum per Basis vector, use
  `ito_terminal_integral_second_moment` on the diagonal and
  `ito_integral_at_distinct_drivers_orthogonal` for the integrable zero-expectation
  cross terms, then sum inside each **own** bracket-energy integral. No global
  predictability and no energy against another column's clock is needed.
- Doob goes on the **coordinate sum** of true martingales, not on each driver
  separately; cap slices at `u` with `min t u` and `measurable_F_mono`. The
  proposed generic theorem is `ito_continuous_martingale_maximal` (dev-checked,
  `filtered_probability_space`, explicit `0 <= u`); the private
  `continuous_martingale_maximal` in `Ito_Process` then becomes a one-line
  wrapper with an unchanged statement. `ito_S2v_sup` dominates the true path norm
  supremum AE but is not equal to it.
- Brownian Volterra step: coefficient `2 * (u * Lb^2 + 4 * sum_i (Lc i)^2)`. The
  drift costs `u * Lb^2` (`brownian_predictable_drift_moment`), the stochastic
  term `4 * sum_i Lc i^2` via orthogonality plus the Doob bound. With `unit` and
  `Lb = Lc () = L` this is exactly `2 * L^2 * (u + 4)`; an empty family gives the
  drift-only bound; `u = 0` gives a zero moment. Factor the coefficient-independent
  part of `brownian_md_energy_estimate` out with an explicit `0 <= L` instead of
  copying it.
- Representation boundary: `ito_vec_integral_repE` supplies the pointwise
  coordinate sum with progressivity and AE continuity, but not finite own-clock
  energy, freezing at a deterministic horizon, or membership in the
  original-driver `ito_integral_at` classes. For Picard take
  `ito_sde_integral_witnessD(2-7)`, or build scalar witnesses with
  `ito_integral_process_progressive_exists`.
- The Volterra step only estimates an already constructed difference. The
  multi-driver Picard locale and map, and the self-map/fixed-point argument, are
  still to be built; `ito_volterra_iterate` gives the factorial estimate for
  successive iterates once they exist.

## MD.8: joint restart

- Acceptance shape: `wiener_md = PiM UNIV (lambda_. wiener)`, the joint raw
  natural filtration, one `ito_stopping_time`, and one joint future law. For
  `A` in the stopped past and `D = {tau < top}`, the restriction pushforward
  under the restart is `scale_measure (measure (A \<inter> D)) wiener_md`, and the whole
  shifted path family is independent of the whole stopped past. The restricted
  form matters: it covers null past events and stops that are infinite with
  positive probability.
- Build the deterministic slice first: past/future rectangles factor via
  `emeasure_PiM_emb` and the scalar `wiener_shift_indep_past`, then extend with
  `indep_set_sigma_sets`. Transfer scalar Brownian laws with `distr_PiM_component`
  and `indep_vars_distr_iff`; derive the vector increment law by evaluating the
  shifted path vector at `t - s` into `PiM UNIV (lambda_. borel)`.
- Factor vector increments on a common ordered time grid and telescope before
  applying the stopped action. Scalar strong Markov applied coordinatewise gives
  neither the joint restart independence nor a joint future law.
- Reuse `shift_strong_markov` unchanged: interpret the scalar locale with any one
  component for the context, but supply the whole product action and the joint
  filtration. Work with `ito_pre_sigma`, and do not identify `F_tau` with
  `F_{tau+}`.
- On an arbitrary raw source, AE path continuity gives neither measurability of
  the literal restart nor target membership on every point. Use `AE_E` to choose
  one measurable full event of continuous paths and extend by the zero path
  there; canonical Wiener paths do not have the gap. Keep the first slice in
  `PiM`, not an asserted Borel space of paths; go to `real^'i` only through
  `borel_measurable_vec_lambda`.
- SdL handoff: model `wiener_md \<otimes>M unif_stream` with the path-only raw filtration
  pulled back by `fst`; full-outcome restart needs both the path and the stream
  evaluations as generators, and revealing the retained stream in the past breaks
  independence. `SHP_Fresh_Time.fresh_end_clocked_run` shows the downstream
  contract (extend deterministic independence by `indep_set_null_augment`, then
  apply the stopped identity to the augmented filtration). MS.5 can use the
  per-start measurable kernel and Fubini route of `SdL_SDE_Kernel_MD` and
  `Ito_Param_Ville_Random`; it does not need MD.9 continuity.

## MD.9: continuity in the initial value

- Endpoint: the Euclidean counterpart of `ito_lsde_flow`, for `open G` and
  `ito_lsde_coeffs G b sigma`. It gives joint progressivity, joint measurability
  of `{zeta <= t}`, joint `(x, t)` continuity before `zeta`, and lower
  semicontinuity of `zeta` in `x`. On a compact set of starts it gives continuity
  into `C([0,T], 'v)` only on outcomes where every start survives strictly past
  `T`. It asserts neither continuity at the lifetime nor nonexplosion; even
  `b = 1`, `sigma = 0` exits `G = (0,1)`.
- The missing estimate is Kolmogorov **in the initial state** with the solution
  on `[0,T]` as the value:
  `E sup_{s <= T} ||Y^x_s - Y^y_s||^p <= C ||x - y||^p` for `p > DIM('v)`.
  Chaining in time as an extra parameter would not deliver this sup-norm
  estimate; the scalar `ito_flow_exists` chains the path supremum in `x` at
  `p = 2` and is the template.
- Doob alone does not bound a terminal `p`-moment by bracket energy, and no
  usable `p > d` BDG or strong `L^p` Doob was identified in the available
  interfaces. A sufficient route is an even exponent `q > p`: package the pair
  `(Y, Z)` as one product-state solution, apply Ito to a smoothly cut-off even
  norm power of the difference, use the generator bound
  `(q L + q(q-1) L^2 / 2) ||Delta||^q`, then a stopped expectation with Gronwall,
  then tail integration. Stop before taking expectations so that the
  integrability being proved is not assumed. The cutoff supplies the bounded
  derivative that the existing Dynkin interface needs.
- Path space: a fixed clamped-time `bcontfun` representation works, but
  separability must be proved for the clamped subspace (for example rational
  polygonal paths), not for all bounded continuous functions on the reals.
  Alternatively chain the measurable pseudodistance
  `ito_S2_sup T (lambda t w. norm (Y x t w - Y y t w))` and extend by uniform
  completeness. `ito_S2v_sup` is a coordinate maximum, not the Euclidean sup
  metric.
- First batch: global coefficients, one driver, `Ito_Flow_MD` importing
  `Ito_Dynkin_Vector` and `Ito_Flow`. State dimension and driver count are
  independent: the finite-driver endpoint waits on the MD.7 lifts, and MD.8 does
  not supply these moments.
- Versions and localisation: one measurable null cover for the countable grids at
  fixed coefficients, in every `ito_augment M F t`. Do not use a whole-horizon
  goodness test to define an earlier value, do not infer `{zeta <= t}` from
  `{zeta < t}`, and do not substitute a dependent random start into a per-start AE
  equality (SOUNDNESS.md #36). Localisation is a separate batch on the cut-off
  coefficients: extend agreement strictly before the exit using the compact path's
  positive clearance, and handle equality at the exit by continuity. A later
  nonexplosion result needs its own hypotheses.

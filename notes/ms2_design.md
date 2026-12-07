# MS.1/MS.2 design: crossing events, random-start Ville, program signature

Read-only design (2026-12-07). Sources: Isabelle-SdL `ai-rewrite` working tree (uncommitted
`SdL_SDE_Kernel_MD`, `SdL_SDE_Sem_MD`, untracked `SdL_SDE_Measurable_MD`), Ito_Integral
`bbba262`. These lemma names were checked to exist: `sde_kernel_md(_section,_section_good_AE)`,
`sde_slice_kernel_md(_put,_natural,_good_AE)`, `sde_run_md_good_AE`, `SDE_md_ae_ref`,
`sde_kernel_md_natural_data`, `sde_cross_md(_measurable,_event)`,
`sde_endpoint_md_cross_approx`, `SDE_md_measurable`, `ito_lsde_param_flow_md(_good_AE,
_exists_natural)`, `ito_natural_future(_indep_initial)`, `natural_augment_future_pair_ident`,
`prob_space.indep_freeze` (nn-integral form, `Indep_Freeze.thy`), `ville_lsde_md`,
`ville_lsde_event_md`, `ito_lsde_props_md_process`, `ito_lsde_props_md_unique`,
`pflow_good_measurable`, `pflow_reg_measurable`, `ito_lsde_param_exhaust_measurable`,
`indep_set_null_augment`, `borel_measurable_continuous_on_if`, `nn_integral_distr`,
`nn_integral_indicator`, `measure_Un_null_set`, `AE_E3`, `pred_intros_countable`,
`dfresh_end_restart_event`, `fresh_end_clocked_null`, `L_md_SdL_fun_slice`, `L_md_real`,
`sde_coeffs_md_real`, `sde_c2_md_real`, `sde_meas_md_real`.
Names marked NEW are proposals.

## 0. Verdict on the current `SdL_SDE_Measurable_MD.thy`

Correct as far as it goes:
- `sde_cross_md` reads the program's own `sde_T_md`/`sde_Y_md`, so it uses the same selected
  pair as `SDE_md`. `sde_cross_md_measurable` splits on `sde_use_param_md`. The fallback branch
  uses only `sde_slice_param_coeffs_md` (open slice, continuous coefficients). No state
  measurability is assumed, and the conclusion is in `borel ⊗M ito_natural_future`.
- `sde_endpoint_md_cross_approx` is the right endpoint lemma: strict exceedance at an attained
  positive finite endpoint, for a test continuous on the slice closure.
- `SDE_md_measurable` (joint, under `sde_meas_md`) is what fresh rules need (#29).

Missing (all supplied below):
1. **Thresholds increasing to `c`.** `c ≤ ⟨SDE⟩φ` is a supremum statement. The value `c` need
   not be attained, so the event must be `∀n. cross (c - 1/Suc n)`.
2. **Time zero / bad paths.** The event deliberately omits `t = 0`. On a bad path (`¬good`, so
   `T = 0`) the diamond equals `φ(start)`. On a good path, `t = 0` is covered by right
   continuity. We need the disjunct `c ≤ test v`, and the Ville bound must **not** add a
   Markov term on top of the crossing term (double counting; see §3.3).
3. **A globally measurable test.** `sde_cross_md_measurable` needs `f ∈ borel_measurable
   borel`, but `φ ∘ put k` is only continuous on the slice closure, and the scalar rules never
   assume `φ` measurable. Use the zero extension off `closure G` (§2.1).
4. **Interior approximation.** There is an endpoint lemma, but none for `t < T`, which includes
   `t = 0` on a good path.
5. **A pathwise inclusion** of the diamond event into the hit event, for every outcome (no
   null set). Also the per-start bound, the unit lift of the slice kernel and per-`k`
   measurability (needed by `fresh_end_SDE_md`).
6. Doc: SOUNDNESS #37 says that `SDE_md` does not establish joint program measurability (#27).
   Under `sde_meas_md` it now does (`SDE_md_measurable`). Update that sentence when the
   theory lands.

## 1. Upstream (Ito_Integral) — generic, no SdL notions

### U1 `Indep_Freeze.thy` — event form of freezing (NEW)

```isabelle
lemma (in prob_space) indep_freeze_event_le:
  fixes K :: "'p ⇒ 'a ⇒ bool" and u :: "'p ⇒ ennreal"
  assumes subG: "subalgebra M G" and subH: "subalgebra M H"
    and ind: "indep_set (sets G) (sets H)"
    and K: "Measurable.pred (P ⊗⇩M G) (λ(p, w). K p w)"
    and π: "π ∈ H →⇩M P" and A: "A ∈ sets H" and u: "u ∈ borel_measurable P"
    and bnd: "⋀p. p ∈ space P ⟹ ennreal c * emeasure M {w∈space M. K p w} ≤ u p"
  shows "ennreal c * emeasure M {w∈space M. w ∈ A ∧ K (π w) w}
           ≤ (∫⁺w. indicator A w * u (π w) ∂M)"
```
Sketch. Take the parameter space `P' = count_space UNIV ⊗⇩M P`, `π' w = (w ∈ A, π w)` (in
`H →⇩M P'` since `A ∈ sets H`), and `f (a,p) w = indicator {w. a ∧ K p w} w`. Then
`indep_freeze` gives `∫⁺ f (π' w) w = ∫⁺ (a,p). ∫⁺ f (a,p) ∂M ∂distr M P' π'`. Multiply by
`c` (`nn_integral_cmult`). Bound the integrand pointwise by `u' (a,p) = (if a then u p else 0)`
(`nn_integral_mono`; this needs **no** measurability of the section integral). Then
`nn_integral_distr` for the measurable `u'`, and `nn_integral_indicator` on the left.
Sonnet, about 40 lines.

### U2 `Ito_Param_Ville_Random.thy` (NEW; imports `Ito_Param_Flow_Vector Ito_Natural_Freeze Ito_Dynkin_Vector Indep_Freeze`)

This goes upstream because it is a pure Itô fact about a natural parametric kernel (memory:
extensions go upstream). It takes the three properties of the selected pair as **premises**,
so SdL's `sde_kernel_md` need not move.

```isabelle
context relative_brownian_motion begin

definition pflow_cross :: "('p ⇒ 'v::euclidean_space set) ⇒ ('p ⇒ 'v ⇒ real ⇒ 'a ⇒ 'v) ⇒
    ('p ⇒ 'v ⇒ 'a ⇒ ennreal) ⇒ 'p ⇒ ('v ⇒ real) ⇒ real ⇒ 'v ⇒ 'a ⇒ bool" where
  "pflow_cross G Φ ζ p f c x w ⟷ x ∈ G p ∧ pflow_good G Φ ζ p x w ∧
     (∃q∈ℚ. 0 < q ∧ ennreal q < ζ p x w ∧ c < f (pflow_reg Φ p x q w))"

abbreviation (input) natural_kernel_md where
  "natural_kernel_md P G b σ Φ ζ ≡ ito_lsde_param_flow_md P G b σ Φ ζ ∧
     natural_driver.ito_param_progressive (P ⊗⇩M borel) (λz. Φ (fst z) (snd z)) ∧
     (∀t≥0. {((p, x), w). p ∈ space P ∧ w ∈ space M ∧ ζ p x w ≤ ennreal t}
        ∈ sets ((P ⊗⇩M borel) ⊗⇩M ito_augment M past t))"

lemma pflow_cross_natural_measurable:
  assumes co: "ito_lsde_param_coeffs P G b σ" and K: "natural_kernel_md P G b σ Φ ζ"
    and p: "p ∈ space P" and f: "f ∈ borel_measurable borel"
  shows "Measurable.pred (borel ⊗⇩M ito_natural_future) (λ(x, w). pflow_cross G Φ ζ p f c x w)"
```
Sketch: this is the `test` sub-proof of `sde_cross_md_measurable`, with `sde_kernel_md_natural_data`
inlined: natural progressivity ⇒ `pflow_reg_measurable`; natural stopping ⇒ ζ measurable;
`pflow_good_measurable` with `ito_lsde_param_exhaust_measurable`; `x ∈ G p` from the graph clause
of `co`. Then `pred_intros_countable` over ℚ. Move that proof here, and let SdL's
`sde_kernel_md_natural_data` become a two-line corollary.

```isabelle
theorem ville_natural_kernel_md_random:
  assumes co: "ito_lsde_param_coeffs P G b σ" and K: "natural_kernel_md P G b σ Φ ζ"
    and p: "p ∈ space P"
    and f2: "ito_c2_on_md (G p) f Df D2f" and fm: "f ∈ borel_measurable borel"
    and nn: "⋀x. x ∈ G p ⟹ 0 ≤ f x"
    and gen: "⋀x. x ∈ G p ⟹ ito_generator_md (b p) (λ_::unit. σ p) Df D2f x ≤ 0"
    and c: "0 < c"
    and R: "R ∈ borel_measurable (ito_augment M F 0)" and A: "A ∈ sets (ito_augment M F 0)"
  defines "E ≡ {w∈space M. w ∈ A ∧ (∀n::nat. pflow_cross G Φ ζ p f (c - 1 / Suc n) (R w) w)}"
  shows "E ∈ sets M"
    and "ennreal c * emeasure M E ≤ (∫⁺w. indicator A w * ennreal (max 0 (f (R w))) ∂M)"
```
(`R w ∉ G p` makes the event false, so no premise `A ⟹ R ∈ G p` is needed. `max 0` keeps
`f` free off `G p`.)

Sketch.
- (a) The section `x ↦ {w. ∀n. pflow_cross … x w}` is jointly measurable: `pflow_cross_natural_measurable`
  and `pred_intros_countable` over `nat`.
- (b) Per start: for `x ∈ G p`, `ito_lsde_param_flow_md_good_AE` gives `Y Z` and AE
  `ζ=Z ∧ good ∧ reg=Y before Z`. `ito_lsde_props_md_process` (G open from `co`,
  `ito_lsde_coeffs` from `co`) then interprets `ito_lsde_process_md`. AE, the event lies in
  `{∀c'<c. ∃t≥0. t<Z ∧ c' < f (Y t)}`: given `c'`, choose `n` with `c - 1/Suc n > c'`. Then
  `ville_lsde_md(4)` with `V = G p` and constant ξ (integrable on a probability space) gives
  `c·measure ≤ f x`. Pass to the event with `AE_E3` and `measure_Un_null_set`, as in the
  scalar `SDE_ville_aux`. For `x ∉ G p` the event is empty.
- (c) U1 with `G = ito_natural_future`, `H = ito_augment M F 0`, `P = borel`,
  `ind = ito_natural_future_indep_initial` (its `natural.indep_set` is `prob_space.indep_set M`),
  `u x = ennreal (max 0 (f x))`.

The fixed start stays **outside** AE in (b), and (c) integrates sections. No random start is
substituted into `∀x. AE`, no common null set is assumed, and there is no continuity in `x`
(#36). Opus for the statement review; Sonnet fills it, about 150 lines.

## 2. SdL: one slice, the program's own pair (append to `SdL_SDE_Measurable_MD` or a new `SdL_SDE_Ville_MD`)

### 2.0 Unit lift of the selected slice pair (`SdL_SDE_Kernel_MD`, NEW)

This removes the branch split from every later proof.
```isabelle
lemma sde_slice_kernel_md_unit:
  assumes x: "vwb_lens x" and co: "sde_coeffs_md x b σ H" and op: "sde_open x H"
  defines "K ≡ sde_slice_kernel_md x b σ H k"
  shows "ito_lsde_param_coeffs (count_space UNIV) (λ_::unit. {v. H (put⇘x⇙ k v)})
           (λ_ v. b (put⇘x⇙ k v)) (λ_ v. σ (put⇘x⇙ k v) ())"
    and "natural_kernel_md (count_space UNIV) (λ_::unit. {v. H (put⇘x⇙ k v)})
           (λ_ v. b (put⇘x⇙ k v)) (λ_ v. σ (put⇘x⇙ k v) ()) (λ_. fst K) (λ_. snd K)"
```
Sketch: the first conjunct is `sde_slice_param_coeffs_md`. In the `sde_use_param_md` branch,
restrict `sde_kernel_md(1–3)` at `p = put k 0`, using `vwb` (`put (put k 0) v = put k v`). The
lift is `measurable_compose` with `λ((_,v),…). ((p,v),…)` (the same pattern as
`sde_kernel_md_section`). The ambient progressive and stopping clauses of `ito_lsde_param_flow_md`
are restricted the same way. The per-`x` clause is the section clause. In the fallback branch
everything holds by `sde_kernel_md` itself. Sonnet.

### 2.1 Test, slice continuity and the hit event

```isabelle
definition sde_test_md :: "('v::euclidean_space ⟹ 's) ⇒ ('s ⇒ bool) ⇒ ('s ⇒ real) ⇒ 's ⇒ 'v ⇒ real" where
  "sde_test_md x H φ k v = (if v ∈ closure {u. H (put⇘x⇙ k u)} then φ (put⇘x⇙ k v) else 0)"

lemma sde_c2_md_slice:            (* every k, not only H k *)
  assumes "vwb_lens x" "sde_c2_md x H φ"
  shows "continuous_on (closure {u. H (put⇘x⇙ k u)}) (λv. φ (put⇘x⇙ k v))"
    and "{u. H (put⇘x⇙ k u)} ≠ {} ⟹ ∃D D2. ito_c2_on_md {u. H (put⇘x⇙ k u)} (λv. φ (put⇘x⇙ k v)) D D2"
  (* empty slice: trivial; otherwise apply sde_c2_md at put k v and use put_put *)

lemma sde_test_md_measurable:
  "continuous_on (closure {u. H (put⇘x⇙ k u)}) (λv. φ (put⇘x⇙ k v)) ⟹
   sde_test_md x H φ k ∈ borel_measurable borel"      (* borel_measurable_continuous_on_if *)

lemma sde_cross_md_pflow:          (* extract the `event` step of sde_cross_md_measurable *)
  assumes "vwb_lens x" "sde_coeffs_md x b σ H" "sde_open x H"
  defines "K ≡ sde_slice_kernel_md x b σ H k"
  shows "sde_cross_md x b σ H k f c v w ⟷
         pflow_cross (λ_::unit. {u. H (put⇘x⇙ k u)}) (λ_. fst K) (λ_. snd K) () f c v w"

definition sde_hit_md where
  "sde_hit_md x b σ H φ k c v w ⟷ c ≤ sde_test_md x H φ k v ∨
     (∀n::nat. sde_cross_md x b σ H k (sde_test_md x H φ k) (c - 1 / real (Suc n)) v w)"

lemma sde_hit_md_measurable:
  "continuous_on (closure {u. H (put⇘x⇙ k u)}) (λv. φ (put⇘x⇙ k v)) ⟹
   Measurable.pred (borel ⊗⇩M ito_natural_future) (λ(v, w). sde_hit_md x b σ H φ k c v w)"
  (* sde_cross_md_measurable[OF sde_test_md_measurable] + pred_intros_countable; the first
     disjunct via measurable_compose fst *)
```

### 2.2 Pathwise inclusion (holds for every outcome)

```isabelle
lemma SDE_md_dia_hit:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H φ" and nn: "⋀s. 0 ≤ φ s"
    and Hv: "H (put⇘x⇙ k v)"
    and le: "ereal c ≤ (⟨SDE_md x b σ H⟩ (SdL_fun φ)) (put⇘x⇙ k v) w"
  shows "sde_hit_md x b σ H φ k c v w"
```
Sketch (the analogue of `SDE_reach_approx`). Let `u = put k v`, so `test v = φ u` by `Hv`.
- `¬ sde_good_md … u w`: by `SDE_md_stop_zero` and `fdia_eq_Sup_val`, the diamond is
  `max (φ u) 0 = φ u`, which gives the first disjunct.
- Good: fix `n` and put `c' = c - 1/Suc n < c`. `less_Sup_iff` gives `t` with
  `c' < fdia_val … t w`.
  - If the process at `t` is `None`, the value is 0, so `c' < 0`. Take any rational
    `q ∈ (0, T)`: `Y q ∈ G` and `test ≥ 0 > c'`.
  - If it is `Some`, then `sde_reach_md` holds. With `ennreal t < T` (this includes
    `t = 0`): `sde_Y_md_continuous` with `test = φ∘put k` continuous on the open `G`
    (`sde_Y_md_domain`) is right-continuous at `t`. `order_tendstoD` and `Rats_dense_in_real`
    give `q > max 0 t` with `q < T` and `c' < test (Y q)` (NEW helper
    `sde_interior_md_cross_approx`, same shape as the endpoint lemma).
  - If `t = T`: `sde_reach_md_iff` gives `sde_endpoint_md`, and
    `sde_endpoint_md_cross_approx` applies with the test continuous on the closure (via
    `continuous_on_cong`, since `test = φ∘put k` on the closure).

Sonnet with this sketch (about 120 lines). It is fiddly but standard.

### 2.3 Random-start Ville for `SDE_md` (statement as the scalar one, md calculus)

```isabelle
theorem SDE_md_ville_random:
  assumes x: "vwb_lens x" and c2: "sde_c2_md x H φ" and c: "0 < c" and nn: "⋀s. 0 ≤ φ s"
    and gen: "⋀v ω. H (put⇘x⇙ Z v) ⟹ app_sdl (L_md x b σ (SdL_fun φ)) (put⇘x⇙ Z v) ω ≤ 0"
    and R: "R ∈ borel_measurable (ito_augment M F 0)" and A: "A ∈ sets (ito_augment M F 0)"
    and AH: "⋀ω. ω ∈ A ⟹ H (put⇘x⇙ Z (R ω))"
  shows "∃E∈sets M. {ω∈space M. ω ∈ A ∧ ereal c ≤ (⟨SDE_md x b σ H⟩ (SdL_fun φ)) (put⇘x⇙ Z (R ω)) ω} ⊆ E
     ∧ ennreal c * emeasure M E ≤ (∫⁺ω. indicator A ω * ennreal (φ (put⇘x⇙ Z (R ω))) ∂M)"

corollary SDE_md_ville_random_aux:   (* exact shape of the scalar SDE_ville_random_aux *)
  [same premises] and bnd: "⋀ω. ω ∈ A ⟹ φ (put⇘x⇙ Z (R ω)) ≤ B"
  shows "∃E∈sets M. {…} ⊆ E ∧ c * measure M E ≤ (∫ω. indicator A ω * φ (put⇘x⇙ Z (R ω)) ∂M)"

corollary SDE_md_ville_all:          (* deterministic; every Z, as dSDE_ville_all *)
  assumes "vwb_lens x" "sde_c2_md x H φ" "0 < c" "⋀s. 0 ≤ φ s"
    and "⋀s ω. H s ⟹ app_sdl (L_md x b σ (SdL_fun φ)) s ω ≤ 0"
  shows "ennreal c * emeasure M {ω∈space M. ereal c ≤ (⟨SDE_md x b σ H⟩ (SdL_fun φ)) Z ω} ≤ ennreal (φ Z)"
```
There are no `sde_coeffs_md`/`sde_open` premises. If they fail, the run stops at once and only
the Markov part remains. This is a **strengthening** relative to scalar `SDE_ville_random_aux`,
so record it in SOUNDNESS (§5). For the corollary `_all`: if `H Z`, use `R = λ_. get Z` and
`A = space M`; otherwise `SDE_md_stop_zero` applies.

Proof of `SDE_md_ville_random`. Write `G = {u. H (put Z u)}` and `g = sde_test_md x H φ Z`
(borel by 2.1).
- (i) Split the initial event: `A₀ = A ∩ {c ≤ g ∘ R}` and `A₁ = A ∩ {g ∘ R < c}`. Both are in
  `ito_augment M F 0`.
- (ii) `E₀ = A₀` (as a subset of `space M`). Markov: `c·μ(A₀) ≤ ∫⁺ 1_{A₀} g(R)`.
- (iii) `E₁ = {ω ∈ A₁. ∀n. cross_n (R ω) ω}`. If `vwb ∧ coeffs ∧ open`, rewrite with
  `sde_cross_md_pflow` and apply U2 (`ville_natural_kernel_md_random`) to the unit kernel of 2.0
  (`p = ()`, f = g). Its premises: C² on `G` from `sde_c2_md_slice`. `gen` comes from
  `L_md_SdL_fun_slice`, plus the unit rewrite `(λi u. σ (put Z u) i) = (λ_::unit u. σ (put Z u) ())`
  (`unit_eq`). If the slice is empty, `E₁ = {}`. Otherwise no start is good and `E₁ = {}`.
- (iv) Inclusion: `SDE_md_dia_hit`, with `put Z (R ω)`'s slice equal to `Z`'s
  (`sde_slice_kernel_md_put`). If `c ≤ g(R ω)` then `ω ∈ E₀`. Otherwise the hit disjunct
  forces `∀n. cross_n`, so `ω ∈ E₁`.
- (v) Sum: `c·μ(E₀∪E₁) ≤ ∫⁺ 1_{A₀} g(R) + ∫⁺ 1_{A₁} g(R) = ∫⁺ 1_A g(R)`, because `A₀`, `A₁`
  are disjoint (`nn_integral_add`). On `A`, `g(R) = φ(put Z (R ω))` by `AH`.

The split in (i) is essential. Bounding `{c ≤ φ(start)}` and the crossing event separately on
all of `A` gives `2∫φ`.

Real corollary: `bnd`, `φ ≥ 0` and the measurability of `g ∘ R` give integrability. Then
`nn_integral_eq_integral` and `emeasure_eq_measure`.

### 2.4 Per-`k` measurability without `sde_meas_md` (needed by `fresh_end_clocked_null`)

```isabelle
lemma SDE_md_time_measurable_at: "SHP_time (SDE_md x b σ H) k ∈ borel_measurable M"
lemma SDE_md_process_measurable_at:
  "vwb_lens x ⟹ put⇘x⇙ k ∈ borel →⇩M S ⟹
   (λ(t, ω). SHP_process (SDE_md x b σ H) k t ω) ∈ borel ⊗⇩M M →⇩M option_measure S"
```
Sketch: if not `vwb ∧ coeffs ∧ open`, the run stops at zero, which is trivially measurable.
Otherwise use `sde_kernel_md_natural_data` on the unit kernel (2.0) at the constant
`((), get k)`, then `measurable_from_subalg subalgebra_ito_natural_future`. Copy the
`if`-structure proof from `sde_md_run_measurable`, with `k` fixed. Sonnet.

## 3. Fresh random prefix (joint state measurability + independent remaining outcome)

This is a different mechanism from §2.3. The prefix ends at a positive random time, so its
end state is not `ito_augment M F 0`-measurable, and freezing at time 0 does not apply.
Keep the scalar route of `dfresh_diff_split`.
- `dfresh_end_restart_event` integrates the section measure over the joint law of the end
  state and the remaining outcome.
- `D = {(k',ω'). c ≤ dfdia (dSDE_md …) (SdL_fun φ) k' ω'} ∈ sets (S ⊗⇩M M)` comes from
  `SDE_md_measurable` (premise `sde_meas_md`), `dshp_measurable_dflow[OF SDE_md_starts]`,
  `SDE_md_rcont` and `dfdia_sdl_measurable`.
- The section bound is `SDE_md_ville_all`, the deterministic Ville bound for each end state.

Premises are exactly those of #29 with md calculus: `sde_c2_md`, `sde_meas_md`, `φ` measurable,
`L_md ≤ 0` on `H`, and `dfresh_end P α Z`. No new premise is needed.

`fresh_end_SDE_md` (needed for `;` after an SDE and for loops):
- (a) Generalise `fresh_end_SDE_ref` (SHP_Fresh 1739, about 250 lines) to a program-generic
  `fresh_end_clocked_run`. The input is any `Y :: real ⇒ 'a ⇒ 'v::euclidean_space` and
  `τ` with the `ito_lsde_props_md`-style clauses (stopping time, progressive, `0<τ`,
  continuity before `τ`, frozen at its left limit), and `put k ∈ borel →⇩M S`. The scalar
  lemma becomes an instance (statement unchanged).
- (b) Reference program `SDE_ref_md` = the same `mk_SHP` shape as `SDE_md`, along
  `SOME (Y,Z). ito_lsde_props_md (slice k) … (λ_. get k) Y Z`. A per-start choice is fine for
  a reference.
- (c) `SDE_md_ae_ref` plus §2.4 measurability, `null_sets_ito_pre_sigma_augment` and
  `fresh_end_clocked_null`.

Sonnet, with an Opus check that (a) does not use `real`-specific facts silently.

## 4. MS.1/MS.2 remainder: signature, adapters, rules

### 4.1 Recommended signature plan

The plan generalises in place, with `SDE1`, and is gated by md parity.

Final state:
```isabelle
locale sdl_sde = sdl_brownian W F S for … +
  fixes SDE :: "('v::euclidean_space ⟹ 's) ⇒ ('s ⇒ 'v) ⇒ ('s ⇒ unit ⇒ 'v) ⇒ ('s ⇒ bool) ⇒ ('a,'s) shp"
  assumes SDE_starts: "SHP_starts (SDE x b σ H)"
    and mon': (unchanged text; closure over 'v)
abbreviation SDE1 :: "(real ⟹ 's) ⇒ ('s ⇒ real) ⇒ ('s ⇒ real) ⇒ ('s ⇒ bool) ⇒ ('a,'s) shp"
  where "SDE1 x b σ H ≡ SDE x b (λk _. σ k) H"     (* likewise dSDE1, SDE_fresh1, dSDE_fresh1 *)
```
- The program index stays `unit`. Calculus predicates (`sde_coeffs_md`, `L_md`) remain
  `'i::finite`. The Brownian locale supplies one real driver, so a program over a general
  `'i` would promise semantics it cannot provide; that is Milestone B (MD.7/MD.8).
- `SDE_starts` loses `vwb_lens x`: `SDE_md_starts` has no premise. This is a strengthening,
  so note it in SOUNDNESS.
- The `sdl_sde` text is a paper snippet (`\DefineSnippet{SdL_axioms}`). Changing the locale
  changes the paper, so flag it to the user.

Rule statements: make the rule **proofs program-generic** first. This avoids duplication and
is also what a non-breaking variant would need.
```isabelle
definition ville_all :: "('a,'s) shp ⇒ ('s ⇒ real) ⇒ bool" where   (* NEW, SdL_SDE_sem *)
  "ville_all β φ ⟷ (∀Z c. 0 < c ⟶
     ennreal c * emeasure M {ω∈space M. ereal c ≤ (⟨β⟩ (SdL_fun φ)) Z ω} ≤ ennreal (φ Z))"
theorem diff_gen:  (* text of `diff` with  SDE x b σ H ↦ β  and  the four calculus premises ↦ ville_all β φ *)
theorem diff_random_gen: (* needs the random-start form: premise = conclusion shape of SDE_md_ville_random for β on the slice of Z' *)
```
Then:
- `diff`/`diff_random`/`ddiff`/`ddiff_random`/`dfresh_diff*`/box forms are short instances.
- Scalar names keep their **current statements** on `SDE1`, with premises bridged by
  `sde_coeffs_md_real`, `sde_c2_md_real`, `L_md_real` (needs `sde_open`, `sde_c2` and `H k`;
  the rules consult `L` only on `H`) and `sde_meas_md_real`.
- md names `diff_md` etc. carry `sde_c2_md`/`L_md`/`sde_meas_md`.
- `dfresh_*` scalar rules already lack `sde_open`. Bridge by a case split on `sde_ok_md`: if it
  fails, the run stops at once and the bound is trivial.

Switch step, one mechanical commit:
- Rename the old scalar program `SDE ↦ SDE_sc` inside `SdL_SDE_sem` only (it keeps
  `sde_run_flow` etc. as history).
- Rename `SDE_md ↦ SDE`, and change the types of `dSDE` (SHP_Dense 852), `SDE_fresh`
  (SHP_Fresh 469) and `dSDE_fresh` (SHP_Dense_Fresh 326) to `'v`. Their definitions stay
  `dflow`/`clocked θ`/`dclocked θ`.
- Examples: `SDE ↦ SDE1` only, since they use the rule names.
- The thermostat files use internals: `sde_ok`, `SDE_fresh_starts`, `SDE_ref_end_frontier`.
  They need the bridges `sde_ok_md_real: sde_ok_md x b (λk _. σ k) H k ⟷ sde_ok x b σ H k` and
  `SDE_md_end_frontier` (from `SDE_md_ae_ref` and the frontier clause of
  `ito_lsde_props_md`), so they change slightly more than `SDE ↦ SDE1`.
- `dfsystem_upto_bound` must keep its exact statement; this is the regression.

Non-breaking alternative (acceptable if the user prefers no semantic change to the scalar
program): skip the switch. Keep the scalar `SDE` with #28 semantics and its uniform-null-set
lemma, and add `dSDE_md`/`SDE_fresh_md`/`dSDE_fresh_md` as one-line wrappers. All rules are
still instances of the generic proofs, so there is no duplicated proof text. MS.3/MS.4 then
use the md names. This keeps every scalar example and `dfsystem_upto_bound` byte-identical.
The cost is two program constants. Recommendation: build everything up to the switch first
(T1–T11); then the switch (T12) is a user decision.

### 4.2 Adapters and rules

- dense: `dfdia_dSDE_md` (from `dfdia_dflow[OF SDE_md_starts]`, no `vwb`), `dSDE_md_mon`,
  `dshp_rcont_dSDE_md` (`SDE_md_rcont`; needs `SDE_md_defined_before_stop`),
  `dshp_measurable_dSDE_md_meas`.
- fresh: `dfdia_dSDE_fresh_md`, `dSDE_fresh_md_mon`, `dfresh_end_dSDE_md` (§3),
  `dshp_rcont_dSDE_fresh_md`, `dfresh_meas_dSDE_fresh_md`.
- Also needed: `SDE_md_not_ok_fdia: ¬ sde_ok_md x b σ H k ⟹ (⟨SDE_md x b σ H⟩ f) k ω = app_sdl f k ω`
  when `0 ≤ f` (from `SDE_md_stop_zero`).
- Vector Dynkin enters only through U2(b) (`ville_lsde_md`). No rule uses flow continuity
  in `x`.

## 5. SOUNDNESS entries (consecutive after #37)

- **#38 Random-start Ville by freezing (MS.2).**
  - Record the route of `SDE_md_ville_random`: a pathwise inclusion for every outcome, the
    hit event with time-zero disjunct and thresholds `c - 1/Suc n`, a per-start bound with the
    start fixed outside AE, and `indep_freeze` against `ito_natural_future`.
  - Strengthened: no `sde_coeffs`/`sde_open` premise.
  - Witness for the threshold design: with `c` equal to an unattained supremum, the
    non-strict "∃t. c ≤ φ(Y t)" event misses the outcome.
  - Witness for the split (i): a one-point check, `φ(start) = c` with a positive crossing
    probability. Summing the Markov and crossing bounds gives `2φ`, not `φ`.
- **#39 (only if T12 is done) Scalar `SDE` becomes `SDE1`.**
  - Pointwise semantics change on per-start null sets relative to #28.
  - `sde_run_flow` (one null set for all starts of a slice) has no counterpart.
  - `SDE_starts` loses `vwb_lens`.
  - Rule statements are unchanged. List the internal lemmas that were dropped or renamed
    (`SDE_reach_approx`, `sde_regb`, `sde_pflow`).
- **#40 MS.4 clock thermostat** (already planned; reference #33 and #16).
- Edit #37's last paragraph (§0.6). Under `sde_meas_md`, joint measurability now holds via
  the parametric branch; this is not a quantifier change.

## 6. Work order (worker-sized; statements fixed above)

| # | Task | Where | Who |
|---|------|-------|-----|
| T1 | U1 `indep_freeze_event_le` | Ito `Indep_Freeze` | Sonnet |
| T2 | U2 `pflow_cross`, `natural_kernel_md`, `pflow_cross_natural_measurable` | Ito new theory | Sonnet |
| T3 | U2 `ville_natural_kernel_md_random` (per-start AE step + freeze) | Ito | Opus review of statement; Sonnet fill |
| — | Rebuild SdL_Base (Ito changed); check scalar Ito consumers; both toolchains at commit | | |
| T4 | `sde_slice_kernel_md_unit`; refactor `sde_kernel_md_natural_data`/`sde_cross_md_measurable` onto U2 | SdL Kernel/Measurable_MD | Sonnet |
| T5 | 2.1: `sde_test_md`, `sde_c2_md_slice`, `sde_cross_md_pflow`, `sde_hit_md(_measurable)` | SdL | Sonnet |
| T6 | 2.2: `sde_interior_md_cross_approx`, `SDE_md_dia_hit` | SdL | Sonnet (Opus sketch above) |
| T7 | 2.3: `SDE_md_ville_random`, `_aux`, `SDE_md_ville_all` | SdL | Sonnet; Opus check of split (i)/(v) |
| T8 | 2.4 per-`k` measurability; `SDE_md_not_ok_fdia`, `SDE_md_defined_before_stop` | SdL | Sonnet |
| T9 | §3: `fresh_end_clocked_run` generalisation, `SDE_ref_md`, `fresh_end_SDE_md`, `SDE_md_end_frontier` | SHP_Fresh / SdL | Sonnet; Opus check (a) |
| T10 | `ville_all`, `diff_gen`, `diff_random_gen`; re-derive scalar rules as instances (statements unchanged) | SdL_SDE_sem, Dense_SDE, Dense_Fresh_SDE, Dense_box | Opus decides generic premise shape; Sonnet ports |
| T11 | md wrappers and md rules (`ddiff_md`, `dfresh_diff_md`, box forms) as instances | SdL | Sonnet |
| T12 | (gated, user decision) switch `SDE_md ↦ SDE`, `SDE1` abbreviations, examples `SDE↦SDE1`, thermostat port; `dfsystem_upto_bound` unchanged | all | Opus plans; Sonnet executes |
| T13 | SOUNDNESS #38 (+#39), #37 edit; PLAN MS.1/MS.2 ticks | docs | with T7/T12 |

Critical path: T1→T3→T7. T4–T6 and T8–T9 can run in parallel with T1–T3, within memory limits
(two IC2 servers at most). T10 does not depend on T1–T9 for the scalar side, so it can start
at once.

## 7. Skeptical notes / risks

- `indep_freeze` is in `prob_space` with an nn-integral conclusion. U1 avoids measurability
  of `p ↦ ∫⁺ f p` by bounding pointwise **before** `nn_integral_distr`. Keep it that way.
- `ito_natural_future_indep_initial` is against `ito_augment M F 0` (the ambient filtration,
  augmented). `R` must be measurable there, which is the scalar premise. A prefix taking
  positive time does not satisfy it; use §3.
- The `prog` clause in `natural_kernel_md` must be the **natural** (`natural_driver`) one. The
  ambient one in `ito_lsde_param_flow_md` does not give `ito_natural_future` measurability.
- `ville_lsde_md` uses `ito_generator_md b (λ_::unit. σ)`, while `L_md` uses `(λi v. σ (put k v) i)`.
  Prove a one-line `unit` rewrite once (T5), not inline in every proof.
- Using `sde_c2_md` at states outside `H` needs `sde_c2_md_slice` (vwb `put_put`).
  Otherwise the random-start lemma silently needs `H Z`, which the scalar lemma does not
  assume.
- The masked lifetime `sde_T_md` is not claimed to be a stopping time (#37). §2 never uses
  it as one; only U2 uses the raw kernel's stopping property, and only via the unit kernel.
- Do not state `SDE_md_dia_hit` with AE. It holds for every `w`, which is what keeps the
  random start out of any AE statement.

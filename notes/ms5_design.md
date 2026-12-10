# MS.5 (Milestone B): several noises in SdL — design

Design only, written against SdL `ai-rewrite` (Kernel/Sem/Measurable/Ville_MD, SHP_Fresh_Time,
SHP_Fresh, SdL_Fresh_SDE, SHP_Fresh_Model, SdL_SDE_Rules_MD) and Ito MD.7/MD.8 APIs. No prover runs.

## 0. Findings that drive the design

1. The calculus layer is **already general in `'i::finite`**. `sde_coeffs_md`, `sde_c2_md`, `L_md`
   (Σ_i), `sde_meas_md`, `L_md_SdL_fun_slice` and `ito_generator_md` need no changes. Only the
   *program* layer is fixed to `unit`: `sde_ok_md`, the kernel/semantics chain and `SDE_time`,
   `SDE`, `SDE_fresh_time`, `SDE_fresh` all take `σ :: 's ⇒ unit ⇒ 'v`. They are defined in
   `context sdl_brownian`, whose driver `W` is scalar.
2. The ~20 downstream-used md names are the only coupling (`SDE_time`, `sde_ok_md`, `sde_good_md`,
   `SDE_md_starts/_mon/_rcont/_process_closure/_measurable/_defined_before_stop/_end_frontier/
   _not_ok_fdia/_ville_at/_ville_random/_ville_random_aux`, `SHP_process_SDE_md`, `SHP_time_SDE_md`,
   `fresh_end_SDE(_md)`, `sde_meas_md(_real)`). No file outside Kernel/Measurable/Ville_MD mentions
   `natural_driver`/`ito_natural_future`.
3. **The fresh layer barely uses the driver.** In `sdl_fresh`, `W_θ` and `W_δ` are used nowhere. The
   only proof-level use of `W` is `fresh_end_clocked_run` (`interpret ito_strong_markov W …`, using
   just `SM.fin` and `SM.shift_strong_markov`). All of SHP_Fresh_Time/SHP_Fresh/SdL_Fresh_SDE/
   SHP_Time_Iteration (~5.7k lines) is driver-free apart from the SDE-specific lemmas.
4. The generic rules (`ville_at`, `ville_random`, `diff_gen`, `diff_random_gen`, `ddiff_gen`,
   `ddiff_random_gen`, `dbox_diff_gen`, `dbox_diff_safe_gen`, the fresh `*_gen`) depend only on
   `M`, `F` and `S`, but they sit in `context sdl_brownian`/`sdl_fresh`.
5. An unprefixed `sublocale sdl_brownian ⊆ sdl_multi_brownian … (λ_::unit. W) …` would bring
   in a second abbreviation `X` (`relative_multi_brownian.X i ≡ process (W i)` against
   `borel_brownian_motion.X ≡ process W`) and duplicate short fact names. Treat this as a clash
   (md8 risk 2) unless experiment E0 shows otherwise.
6. Bridges already exist: `relative_multi_brownian_single`, `ito_lsde_props_multi_md_single`
   (Ito), `L_md_real`, `sde_coeffs_md_real`, `sde_meas_md_real`.

**Design in one line.** Lift everything driver-free into two driver-free base locales. Build the
several-driver program in a new locale `sdl_multi_brownian` with `W :: 'i::finite ⇒ …`, and a
fresh counterpart `sdl_multi_fresh`, instantiated by `multi_fresh_model`. Finally (phase S),
make the one-driver program the `'i = unit` instance through a *prefixed* sublocale and delete
the one-driver chain. All user-facing statements keep their text.

## 1. The several-driver SDE construct

- **Syntax.** Unchanged: `SDE x b σ H` (superdense) and `SDE_time x b σ H` (time-only), with
  `x :: 'v::euclidean_space ⟹ 's`, `b :: 's ⇒ 'v`, and now `σ :: 's ⇒ 'i ⇒ 'v`. Column `σ s i` is
  the diffusion against driver `W i`: `dx = b dt + Σ_i σ_i dW_i`. Fresh variants are
  `SDE_fresh_time` and `SDE_fresh`. The matrix is given by its columns, so no `'v^'i` type is
  needed. `'i` is fixed by the locale's `W`. Examples use `'i = bool` (two noises); `'i = unit`
  is the current one-driver program.
- **Semantics.** As now: the regularised path of a jointly natural parametric flow selected once
  per slice, with lifetime, `sde_good_md` guard and left-limit end (MS.2 design, SOUNDNESS
  #36–38). The kernel now comes from `natural_kernel_multi_md` (progressive in `multi_past`,
  stopping in `ito_augment M multi_past`). Reference solutions are `ito_lsde_props_multi_md`.
- **Rules affected.** These keep their exact text but become generic in `'i`: `diff_md`,
  `diff_random_md`, `ddiff_md`, `ddiff_random_md`, `dbox_diff_md`, `dbox_diff_safe_md`,
  `dfresh_diff_events_md`, `dfresh_diff_split_md`, `dfresh_diff_prob_md`, `dfresh_diff_md`,
  `dfresh_box_diff_safe_prob_md`, `dfresh_box_diff_safe_md`, `dfresh_box_diff_md`, and the
  structural facts (`SDE_md_starts/_mon/_rcont(_c2)/_measurable/_defined_before_stop`,
  `dSDE_md_mon`, `dSDE_fresh_md_mon`, `dfresh_end_dSDE_md`, `dfresh_meas_dSDE_fresh_md`). The
  generator premise `H →S L_md x b σ (SdL_fun φ) ≤ 0` already sums over columns. Scalar rules
  (`diff`, `SDE1*`, `SDE_sc`) are untouched.

## 2. Locale structure

```isabelle
(* SdL_SDE.thy, before sdl_brownian *)
locale sdl_filtered = filtered_probability_space M F + sdl_space M S
  for M :: "'a measure" and F :: "real ⇒ 'a measure" and S :: "'s measure"
(* after sdl_brownian; sdl_brownian's own definition is unchanged *)
sublocale sdl_brownian ⊆ sdl_filtered "proc_source W" F S  by unfold_locales
(* the instances filtered_probability_space/sdl_space coincide, so roundup adds no duplicates *)

(* SdL_SDE_Kernel_Multi.thy *)
locale sdl_multi_brownian = relative_multi_brownian M F W + sdl_filtered M F S
  for M :: "'a measure" and F :: "real ⇒ 'a measure"
    and W :: "'i::finite ⇒ (real, 'a, real) stochastic_process" and S :: "'s measure"

(* SHP_Fresh_Time.thy, replacing the body of sdl_fresh *)
locale sdl_fresh_base = sdl_filtered M F S + fresh_outcome θ δ U
  for M F S θ δ U +
  assumes θ_measurable … θ_indep_past, δ_measurable, δ_preserving, U_measurable, U_uniform,
          U_θ, U_indep, θ_generated   (* verbatim from sdl_fresh; no W *)
locale sdl_fresh = sdl_brownian W F S + sdl_fresh_base "proc_source W" F S θ δ U
  for W :: "(real, 'a, real) stochastic_process" and F S θ δ U +
  assumes W_θ: (unchanged) and W_δ: (unchanged)
locale sdl_multi_fresh = sdl_multi_brownian M F W S + sdl_fresh_base M F S θ δ U
  for M F W S θ δ U +
  assumes W_θ: "⋀i. 0 ≤ s ⟹ 0 ≤ t ⟹ ω ∈ space M ⟹
        process (W i) t (θ s ω) = process (W i) (s + t) ω - process (W i) s ω"
    and W_δ: "process (W i) t (δ ω) = process (W i) t ω"
```

The `sdl_fresh W F S θ δ U` predicate is logically unchanged: the same parameters and the same
assumption names, regrouped. Only `sdl_fresh_axioms`/`.intro` change, which
`SHP_Fresh_Model.fresh_model_sdl_fresh` must adapt to. Log this (§5).

**Instantiation.** `multi_fresh_model_sdl_multi_fresh` is assembled from MD.8 B5–B11. The
locale's `F` is `multi_fresh_F`, and `θ_indep_past` is `multi_fresh_shift_indep_past`.
`θ_generated` is `multi_fresh_model_generated`; it is no longer an SdL-local proof as in the
scalar model.

**Strong Markov in the base.** Generalise `fresh_end_clocked_run` to take a driver premise. A
Brownian `V` relative to the augmented filtration suffices, because `shift_strong_markov` never
uses the driver. The scalar instance uses `V = W`; the multi instance uses `V = W undefined`
via `relative_multi_brownian_ito_augment` + `component` + `source`, as in Ito B12. This avoids
the 350-line Ito refactor (md8 risk 7).

## 3. Ordered proof units

S = Sonnet (routine, against fixed statements); O = Opus (design/judgement). "Mirror" names the
one-driver original to copy. Every unit ends with an IC2 check of the edited theory. A whole-
session check is needed only where noted.

### Phase 0 — prerequisites (parent)
- **P0.** Ito `Multi_Wiener_Shift_Markov` checked in the 2025-2 Ito build; rebuild the
  `SdL_Base` heap; plant an error once to confirm the server reprocesses SdL theories.
  M7–M9 depend on it; F*/M1–M6 do not (they need only `Ito_Param_Ville_Random`).
- **E0 (O, 15 min, scratch theory only).** Test whether
  `sublocale sdl_brownian ⊆ sdl_multi_brownian "proc_source W" F "λ_::unit. W" S` without a
  prefix is accepted with no `X`/fact clash. The result fixes the phase-S variant (aliases or
  none). It does not affect F/M.

### Phase F — driver-free bases (moves only; no statement text changes)
- **F1 (S)** `SdL_SDE.thy`: add `sdl_filtered` and the sublocale above. Move `sdl_prob_space`
  from `sdl_brownian` into `sdl_filtered` (same statement).
- **F2 (S)** Move to `context sdl_filtered`, unchanged: `ville_at`, `ville_all`, `ville_random`,
  `SdL_imp_L_le_0`, `diff_gen`, `diff_random_gen` (SdL_SDE_sem); `ddiff_gen`, `ddiff_random_gen`
  (SdL_SDE_Trace); `dbox_diff_gen`, `dbox_diff_safe_gen` (SdL_box). Split the contexts in
  place. If a proof uses a fact that exists only in `sdl_brownian`, move that fact too when it is
  driver-free; otherwise stop and report. Whole-session check (statements are textually
  identical, but downstream proofs re-run).
- **F3 (S; statement given above)** `SHP_Fresh_Time`: add `sdl_fresh_base` and re-express
  `sdl_fresh`. Fix `fresh_model_sdl_fresh` (intro now: `sdl_fresh.intro sdl_brownian.intro
  sdl_fresh_base.intro sdl_filtered.intro fresh_outcome.intro sdl_fresh_base_axioms.intro
  sdl_fresh_axioms.intro`).
- **F4a–d (S, one per file)** Move driver-free content from `context sdl_fresh` to
  `context sdl_fresh_base`:
  - (a) SHP_Fresh_Time: `ends`, `end_state`, `end_outcome`, `fresh_end`, `restart_event`,
    `fresh_end_restart`, `fresh_meas*`, `fresh_end_seq/draw/test/cond/pow/foplus`,
    `θ_indep_augment`, `fresh_end_clocked_null`.
  - (b) SHP_Fresh: `d*` fresh machinery, `dfdia_dclocked`, `dfresh_meas_dclocked`,
    `dfresh_end_dflow`, ….
  - (c) SdL_Fresh_SDE: `dfresh_end_restart_event`, `dshp_rcont_dclocked`, and all `*_gen`.
  - (d) SHP_Time_Iteration (from l. 438).

  In each case, lemmas that mention `SDE_fresh_time`, `SDE_fresh`, `SDE1*`, `SDE_ref` or
  `sde_*` stay in a trailing `context sdl_fresh` block. Sequencing: a–d in order, then a
  whole-session check.
- **F5 (S)** In `sdl_fresh_base`:
  ```isabelle
  lemma fresh_end_clocked_run_drv:
    fixes Y :: "real ⇒ 'a ⇒ 'v::euclidean_space" and τ :: "'a ⇒ ennreal" and u :: "'v ⇒ 's"
    assumes V: "relative_brownian_motion V (ito_augment M F)" "proc_source V = M"
      and st/pr/pos/cont/um/time_run/proc_run: (verbatim from fresh_end_clocked_run)
    shows "fresh_end (ito_pre_sigma M (ito_augment M F) τ) (clocked θ β) k"
  ```
  The proof is the existing one, with `interpret SM: ito_strong_markov V (ito_augment M F) τ`
  and `source`-rewriting of `proc_source V`. Then add, in `sdl_fresh`, the wrapper
  `fresh_end_clocked_run` (identical statement) `by (rule fresh_end_clocked_run_drv[OF
  relative_brownian_motion_ito_augment refl …])`. **Checkpoint:** full SdL 2025-2 build with
  no statement diffs (`git diff` shows only moved blocks).

### Phase M — the several-driver program (new theories, all in `sdl_multi_brownian`/`sdl_multi_fresh`)
Names are deliberately the *same* as the md chain (different locale), so phase S needs only
aliases. Global `sde_ok_md`: generalise its type in place to `('s ⇒ 'i::finite ⇒ 'v)` (M1). This
is a type generalisation: unit uses are unchanged.

- **M1 (S)** `SDE/SdL_SDE_Kernel_Multi.thy` (imports `SdL_SDE_MD SdL_SDE_sem
  "Ito_Integral.Ito_Param_Ville_Random"`): locale `sdl_multi_brownian`; move `sde_ok_md` here
  (now in Sem_MD) with the general type, or generalise it where it is.
  ```isabelle
  lemma sde_param_coeffs_md:           (* mirror Kernel_MD.sde_param_coeffs_md *)
    assumes "sde_coeffs_md x b σ H" "sde_open x H" "sde_meas_md S x b σ H"
    shows "relative_brownian_motion.ito_lsde_param_coeffs S (λk. {v. H (put⇘x⇙ k v)})
             (λk v. b (put⇘x⇙ k v)) (λk v. σ (put⇘x⇙ k v) i)"
  lemma sde_slice_param_coeffs_md:     (* P = count_space (UNIV::unit), column i *)
  ```
  Both proofs are the existing ones with `()` replaced by `i`.
- **M2 (S)** Same theory: kernel and slice selector.
  ```isabelle
  definition sde_kernel_md :: "'p measure ⇒ ('p ⇒ 'v::euclidean_space set) ⇒ ('p ⇒ 'v ⇒ 'v) ⇒
      ('p ⇒ 'i ⇒ 'v ⇒ 'v) ⇒ ('p ⇒ 'v ⇒ real ⇒ 'a ⇒ 'v) × ('p ⇒ 'v ⇒ 'a ⇒ ennreal)" where
    "sde_kernel_md P G b σ = (SOME K. natural_kernel_multi_md P G b σ (fst K) (snd K))"
  lemma sde_kernel_md:
    assumes co: "⋀i. relative_brownian_motion.ito_lsde_param_coeffs P G b (λp. σ p i)"
    defines "K ≡ sde_kernel_md P G b σ"
    shows "natural_kernel_multi_md P G b σ (fst K) (snd K)"
       (* by someI + ito_lsde_param_flow_multi_md_exists_natural *)
  definition sde_slice_kernel_md :: "('v ⟹ 's) ⇒ ('s ⇒ 'v) ⇒ ('s ⇒ 'i ⇒ 'v) ⇒ ('s ⇒ bool) ⇒ 's ⇒ …"
    (* as Kernel_MD, with columns λp i v. σ (put⇘x⇙ p v) i and λ_ i v. σ (put⇘x⇙ k v) i *)
  ```
  Then mirror `sde_kernel_md_left_measurable`, `_section`, `_section_good_AE` (via
  `ito_lsde_param_flow_multi_md_good_AE`), `sde_slice_kernel_md_put/_unit/_natural/_good_AE`.
  Replace `natural_driver.ito_param_progressive` by `relative_brownian_motion.
  ito_param_progressive (W undefined) multi_past`, `past` by `multi_past`, and `ito_lsde_props_md
  … (λu. σ (put k u) ())` by `ito_lsde_props_multi_md … (λi u. σ (put⇘x⇙ k u) i)`.
- **M3 (S)** `SDE/SdL_SDE_Sem_Multi.thy`: mirror the whole of `SdL_SDE_Sem_MD`
  (`sde_reg_md`…`SDE_time`…`SDE_md_ae_ref`). The only text change is in the reference
  premise:
  ```isabelle
  lemma SDE_md_ae_ref:
    assumes ok: "sde_ok_md x b σ H k"
      and ref: "ito_lsde_props_multi_md {v. H (put⇘x⇙ k v)} (λv. b (put⇘x⇙ k v))
                  (λi v. σ (put⇘x⇙ k v) i) (λ_. get⇘x⇙ k) Y Z"
    shows (verbatim)
  ```
  `sde_reference_md_exists` uses `ito_lsde_props_multi_md_exist` with `K = {get⇘x⇙ k}`, as in
  the scalar `_exist_deterministic`. Omit `SDE1_time` here; it stays one-driver.
- **M4 (S)** `SDE/SdL_SDE_Measurable_Multi.thy`: mirror `SdL_SDE_Measurable_MD`, replacing
  `ito_natural_future` by `multi_natural_future`, `subalgebra_ito_natural_future` by
  `subalgebra_multi_natural_future`, and `natural_kernel_md_data` by
  `natural_kernel_multi_md_data`. Target: `theorem SDE_md_measurable: "sde_meas_md S x b σ H ⟹
  shp_time_measurable (SDE_time x b σ H)"`, with the text unchanged.
- **M5 (S, moderate; O review if the freeze step does not port)** `SDE/SdL_SDE_Ville_Multi.thy`:
  mirror `SdL_SDE_Ville_MD`. Drop `sde_unit_column`. Use `pflow_cross_multi_natural_measurable`
  and `ville_natural_kernel_multi_md_random` (the parameter is still the unit slice), and
  `multi_natural_future_indep_initial` for the freeze. Targets, with the text unchanged:
  `SDE_md_ville_random_integral`, `SDE_md_ville_random_aux`, `SDE_md_ville_all`,
  `SDE_md_ville_at`, `SDE_md_ville_random`, `SDE_md_not_ok_fdia`, `SDE_md_defined_before_stop`.
- **M6 (S)** `SDE/SdL_SDE_Rules_Multi.thy` (imports Ville_Multi, SdL_SDE_Trace, SdL_box):
  `SDE_md_rcont_c2` (mirror Scalar l.86); `definition SDE … = dflow (SDE_time x b σ H)`;
  `dfdia_dSDE_md`, `dSDE_md_mon`, `dshp_rcont_dSDE_md`, `dshp_measurable_dSDE_md_meas`. Then the
  rules `diff_md`, `diff_random_md`, `ddiff_md`, `ddiff_random_md`, `dbox_diff_md`,
  `dbox_diff_safe_md`, verbatim from Rules_MD/Trace, each by the `*_gen` rule now in
  `sdl_filtered`.
- **M7 (S, moderate)** `Fresh/SdL_SDE_Fresh_Multi.thy` (imports Rules_Multi, SdL_Fresh_SDE,
  SdL_SDE_Rules_MD): locale `sdl_multi_fresh`;
  `definition SDE_fresh_time x b σ H = clocked θ (SDE_time x b σ H)`, `SDE_fresh` (mirror
  SHP_Fresh l.325), `SDE_fresh_md_starts`, `dSDE_fresh_eq`. Mirror SdL_SDE_Fresh_MD
  (`sde_reference_md`, `SDE_ref_md`, `SDE_md_end_frontier`, `fresh_end_SDE_md`): the run is a
  fresh end by `fresh_end_clocked_run_drv[OF A.component[of undefined] A.source]`, where
  `A: relative_multi_brownian M (ito_augment M F) W` via `relative_multi_brownian_ito_augment`.
  Then the fresh part of Rules_MD verbatim: `dfdia_dSDE_fresh_md`, `dSDE_fresh_md_mon`,
  `dshp_rcont_dSDE_fresh_md`, `dfresh_end_dSDE_md`, `dfresh_meas_dSDE_fresh_md`, and
  `dfresh_diff_events_md` … `dfresh_box_diff_md`. Optionally port `dSDE_fresh_md_not_ok`,
  `dfresh_end_dSDE_md_all`, `dSDE_fresh_md_end_frontier` (SdL_Fresh_horizon) if an example
  needs them.
- **M8 (S)** `Fresh/SHP_Fresh_Multi_Model.thy` (imports SdL_SDE_Fresh_Multi
  `"Ito_Integral.Multi_Wiener_Shift_Markov"`):
  ```isabelle
  theorem multi_fresh_model_sdl_multi_fresh:
    "sdl_multi_fresh (multi_fresh_model :: 'i::finite multi_fresh measure) multi_fresh_F
       multi_fresh_W S multi_fresh_shift multi_fresh_drop multi_fresh_draw"
  interpretation multi_fresh_model: sdl_multi_fresh "multi_fresh_model :: 'i::finite multi_fresh measure"
    multi_fresh_F multi_fresh_W S multi_fresh_shift multi_fresh_drop multi_fresh_draw for S :: "'s measure"
  ```
  The proof mirrors `fresh_model_sdl_fresh`. Its facts are `multi_fresh_relative_multi_brownian`,
  `prob_space_multi_fresh_model`, `multi_fresh_shift_{0,add,drop,joint_measurable,preserving,
  indep_past}`, `multi_fresh_W_{shift,drop}`, `multi_fresh_drop_{measurable,preserving}`,
  `multi_fresh_draw_{measurable,uniform,shift,indep_drop}` and `multi_fresh_model_generated`.
  `unif01 = uniform_measure lborel {0..1}` may need `unif01_def`.
- **M9 (S; O fixes the statements)** `Examples/SdL_example_2noise.thy` (two independent
  geometric noises, 'i = bool):
  ```isabelle
  locale SdL_example_2noise = SdL_Time_example x y + sdl_multi_fresh M F W S θ δ U
    for x y :: "real ⟹ 's::scene_space" and M F and W :: "bool ⇒ (real, 'a, real) stochastic_process"
      and S θ δ U +
    assumes get_x_meas/get_y_meas/put_x_meas/put_y_meas   (as SdL_example_fresh(_2d))
  definition "noise2_b ≡ λs. (- get⇘x⇙ s, - get⇘y⇙ s)"
  definition "noise2_σ ≡ λs (i::bool). if i then (get⇘x⇙ s, 0) else (0, get⇘y⇙ s)"
  lemma noise2_generator:                 (* L(x²+y²) = -2(x²+y²) + (x²+y²) = -(x²+y²) *)
    "H →⇩S L_md (x +⇩L y) noise2_b noise2_σ (SdL_fun (x⇧2 + y⇧2)⇩e) ≤ 0"
  theorem dexample_2noise  (* superdense, mirror SdL_example_2D.dexample_2d, via ddiff_md *)
  theorem dfexample_2noise (* fresh, mirror SdL_Fresh_example_2D.dfexample_2d, via dfresh_diff_md *)
    assumes "get⇘x⇙ Z ^ 2 + get⇘y⇙ Z ^ 2 ≤ 1/3" "Z ∈ space S"
    shows "𝒫(ω in M. app_sdl dfSdL_system_2noise (Z, ω) () ≥ 1) ≤ 1/3"
  ```
  The coefficients are globally Lipschitz (`sde_coeffs_md_global`), and C² follows from
  `example_2d_c2`. Reuse `example_2d_H_slice`, `example_2d_lens` and the prefix lemmas. Also
  record a non-vacuity remark: M8 interprets the locale at `'i = bool`.

### Phase S — one generic SDE chain; the one-driver program is the `unit` instance

Revised 2026-12-09 against `418fa15` (phases F and M1–M9 done, sessions split by Decision 18).
The user has decided to do phase S and to restructure the sessions as needed. This section
replaces the earlier S1–S3 sketch, the expectation of §0.5 and the "prefixed sublocale" of the
one-line design summary.

#### S.0 Experiment E0 (done; Isabelle2025-2, IC2 server `sdl_s` on the `SdL_Superdense` heap)

The scratch theories `E0a`, `E0b`, `E0c`, `E0e`, `E0_Kernel` and `p1/Q_*` were outside ROOT.
`sdl_bm*` and `sdl_fr*` are verbatim copies of `sdl_brownian` and `sdl_fresh` without the MD content.

| Test | Result |
|---|---|
| (u) Unprefixed `sublocale sdl_bm0 ⊆ sdl_multi_brownian "proc_source W" F "λ_::unit. W" S`, locale as now (`relative_multi_brownian M F W + sdl_filtered M F S`) | **Rejected by Isabelle**: `Duplicate constant declaration "local.X"` (`relative_multi_brownian.X` against `borel_brownian_motion.X`) while it activates `relative_multi_brownian M F (λ_. W)`. |
| (a) Prefixed `sublocale … ⊆ mb: sdl_multi_brownian …`, on a copy and on the real `sdl_brownian`/`sdl_fresh` (`mf: sdl_multi_fresh`) with the whole one-driver chain loaded; aliases `abbreviation SDE_time ≡ mb.SDE_time`, `abbreviation sde_good_md ≡ mb.sde_good_md`, `lemmas sde_good_md_def = mb.sde_good_md_def`, `lemmas SDE_md_measurable = mb.SDE_md_measurable`, `lemmas diff_md = mb.diff_md` | Accepted. The one-driver text of `diff_md` is proved `by (rule diff_md[OF assms])`. However, constants without an alias print qualified (for example `mb.sde_slice_kernel_md` inside `sde_good_md_def`). Every name used downstream needs an alias (about 45 lines, plus one for each future generic lemma). The `SdL_Syntax` parse translation builds `Ast.Variable "SDE"`, so it also depends on an alias. |
| (c″) Optional qualifier `rmb?: relative_multi_brownian M F W` | Accepted, but in `sdl_brownian` the name `X` then resolves to `rmb.X :: unit ⇒ …`, and `X t` prints as `??.local.X`. One-driver text breaks. **Rejected.** |
| (c) **Mandatory qualifier**: `locale sdl_mbq = sdl_filtered M F S + rmb: relative_multi_brownian M F W`, then an unprefixed `sublocale sdl_bm7 ⊆ sdl_mbq "proc_source W" F "λ_::unit. W" S` | **Accepted.** `X` stays `process W`. Ito's multi-driver names become `rmb.X`, `rmb.component`, `rmb.multi_past`, …. `filtration_subalgebra` and `sdl_prob_space` stay unqualified: with `sdl_filtered` listed first, `filtered_probability_space M F` enters unqualified and roundup drops the second copy. Generic lemmas print unprefixed at `'i = unit`, for example `sde_slice_kernel_md_good_AE` and `sde_kernel_md`. Definitions and lemmas added to the generic locale *after* the `sublocale` command also appear in the sublocale. |
| (c), fresh | `locale sdl_mfq = sdl_mbq M F W S + sdl_fresh_base M F S θ δ U + W_θ/W_δ`, then an unprefixed `sublocale sdl_fr7 ⊆ sdl_mfq "proc_source W" F "λ_::unit. W" S θ δ U` by `intro … (simp_all add: W_θ W_δ)`: accepted. A later generic definition appears with diffusion type `'s ⇒ unit ⇒ 'v`. |
| (c), whole chain (dry run of S1) | Copies of `Kernel/Sem/Measurable/Ville/Rules/Fresh_Multi` were made with the locale line changed and 108 `rmb.` qualifications inserted by the perl pass of S1 (59/10/16/18/0/5). All six theories were `fully processed` with 0 errors. The copy of the model failed only on `R.filtered_probability_space_axioms`, because the scratch theory also imported the original global interpretation. That is a scratch artefact. |
| Name clashes | A **constant** defined in both the sub- and the super-locale is an error (`Duplicate constant declaration`). A **fact** name defined in both is accepted **silently**, and the sub-locale's own fact wins (`thm foo_fact` printed `True`). Hence the name-disjointness check in S.4. |
| Bridge | The old one-driver text of `SDE_md_ae_ref` (premise `ito_lsde_props_md … (λv. σ (put⇘x⇙ k v) ())`) is proved from the generic lemma. The proof is in S7. |

**Decision: variant (c).** `sdl_multi_brownian` imports `relative_multi_brownian` under the
mandatory qualifier `rmb`, and `sdl_brownian`/`sdl_fresh` become *unprefixed* sublocales of
`sdl_multi_brownian`/`sdl_multi_fresh` at `'i = unit`. Every generic name then resolves in
`sdl_brownian`/`sdl_fresh` under its own name and with identical text, with no aliases.
Variant (a) is rejected because of the alias maintenance, the qualified printing and the syntax
dependence. The cost of (c) is a mechanical qualification of 108 occurrences in the generic
chain (S1).

#### S.1 Target layout

Sessions: `SdL_Base < SdL_Time < SdL_Superdense < SdL_SDE < SdL_Fresh < SdL < SdL_Syntax`.
**Session `SdL_Multi` and directory `Multi/` are removed**, and `SdL`'s parent becomes
`SdL_Fresh`. Justification: after S the several-driver theories *are* the SDE and fresh SDE
chains, and they must sit where the one-driver chain sat, because `SdL_SDE_Scalar`,
`SdL_SDE_Trace`, `SHP_Fresh_Time`, … define one-driver content on top of them. A separate
session above `SdL_Fresh` would invert the dependency, which the one-directory-per-session rule
does not allow. Moving the files into `SDE/` and `Fresh/` keeps the session order and the
qualified imports.

Theory names keep the `_MD` suffix ("Euclidean coordinate", as in `SdL_SDE_MD`). Reasons: the 16
importers of the one-driver MD theories, and all of Examples, Platzer and Syntax, stay unchanged.
Dropping the suffix would give `SdL_SDE_Sem` next to `SdL_SDE_sem`, which differ only in case
(unsafe on the Windows host). The locale names `sdl_multi_brownian`/`sdl_multi_fresh` are kept.

| Theory (session/dir) | Contents after S | Imports |
|---|---|---|
| `SdL_SDE`, `SdL_SDE_MD`, `SdL_SDE_sem` (SDE/) | unchanged (`sdl_filtered`, `sdl_brownian`, `sdl_sde`; calculus; scalar `SDE_sc`) | unchanged |
| `SdL_SDE_Kernel_MD` | global `sde_meas_md`, `sde_meas_md_real` (unchanged); `locale sdl_multi_brownian` (S1 text); **`sublocale sdl_brownian ⊆ sdl_multi_brownian (unit)`**; generic kernel (ex `Kernel_Multi`) | unchanged: `SdL_SDE_MD SdL_SDE_sem "Ito_Integral.Ito_Param_Ville_Random"` |
| `SdL_SDE_Sem_MD` | generic program (ex `Sem_Multi`); `context sdl_brownian`: `abbreviation SDE1_time` (verbatim), bridge `SDE_md_ae_ref_single` | unchanged |
| `SdL_SDE_Measurable_MD` | generic (ex `Measurable_Multi`) | unchanged |
| `SdL_SDE_Ville_MD` | generic (ex `Ville_Multi`) + `SDE_md_rcont_c2` (ex `Rules_Multi`) | unchanged |
| `SdL_SDE_Scalar` | one-driver only: `sde: sdl_sde` sublocale, `sde_ok_md_real`, `L_md_real_le`, the `SDE1*` lemmas, `diff`, `diff_random` (its `SDE_md_rcont_c2` is removed) | unchanged |
| `SdL_SDE_Trace` | `definition SDE`, `dfdia_dSDE_md`, `dSDE_md_mon` in `sdl_multi_brownian`; the rest unchanged | unchanged |
| `SdL_box` | unchanged | unchanged |
| `SHP_Fresh_Time` (Fresh/) | `locale sdl_multi_fresh` (before `sdl_fresh`); **`sublocale sdl_fresh ⊆ sdl_multi_fresh (unit)`**; `SDE_fresh_time`, `SDE_fresh_md_starts` in `sdl_multi_fresh`; the rest unchanged | unchanged |
| `SHP_Fresh` | `SDE_fresh`, `dSDE_fresh_eq` in `sdl_multi_fresh`; the rest unchanged | unchanged |
| `SdL_SDE_Fresh_MD` | reference block (`sde_reference_md`, `SDE_ref_md`, `SDE_md_end_frontier`) in `sdl_multi_brownian`; `fresh_end_SDE_md` in `sdl_multi_fresh`; `fresh_end_SDE` stays in `sdl_fresh` | unchanged |
| `SdL_SDE_Rules_MD` | `dshp_*_dSDE_md`, `diff_md` … `dbox_diff_safe_md` in `sdl_multi_brownian`; fresh wrappers and `dfresh_*_md` rules in `sdl_multi_fresh` | unchanged |
| `SHP_Fresh_Multi_Model` (**moved** `Multi/` → `Fresh/`) | unchanged | `SHP_Fresh_Time "Ito_Integral.Multi_Wiener_Shift_Markov"` |
| Other theories in `Fresh/`, `Examples/`, `Platzer/`, `Syntax/` | unchanged | `SdL_example_2noise` only: `"SdL_Multi.SHP_Fresh_Multi_Model"` → `"SdL_Fresh.SHP_Fresh_Multi_Model"` |

Final `ROOT`: `SdL_SDE` theories unchanged. `SdL_Fresh` gains `SHP_Fresh_Multi_Model` after
`SHP_Fresh_Model`. The `SdL_Multi` session block is deleted, and `session SdL = SdL_Fresh +`.
Update the descriptions: `SdL_SDE` becomes "SDE programs with several Brownian drivers (one
driver as the unit instance), …", and `SdL_Fresh` gains "… and the canonical models for one and
several drivers".

#### S.2 Method: relocate, then cut

The deduplication cannot proceed layer by layer. Generic and one-driver content share constant
names, so they cannot both be visible in `sdl_brownian`. The one-driver Sem/Ville/Fresh proofs
use one-driver Kernel statements, whose text differs from the generic ones (S.4 lists them). And
the one-driver `fresh_end_SDE_md` uses `ito_lsde_props_md_def`, so the brownian and fresh cuts
cannot be separated either. The plan therefore has two phases:

1. **Relocate (S1–S5, all green).** Qualify the generic chain, then move each generic block from
   `Multi/` into the theory that holds its one-driver twin, next to it, in its own
   `context sdl_multi_brownian`/`sdl_multi_fresh` block. No sublocale exists yet, so the twins
   live in different locales and do not clash, as they do today in `SdL_Multi`. At the end,
   `Multi/` and `SdL_Multi` are gone and every generic block is in its final place.
2. **Cut (S6, one step).** Add the two unprefixed sublocales and delete every one-driver twin.
   This step only deletes text and adds the two `sublocale` commands. No proof is written or
   moved.

Invariants for every step: ROOT builds with no `sorry`. The text of every statement in the API
list (S.4) is unchanged. Examples, Platzer and Syntax are untouched, apart from the import of
`SdL_example_2noise` (S4/S5). IC2 checks use `sdl_s` (heap `SdL_Superdense`), so the `SdL_SDE`
and `SdL_Fresh` theories are processed from source (AGENTS.md pitfall). Use one check in flight,
with `--command-timeout 120`.

#### S.3 Steps

- **S1 (S) Qualify the Ito multi-driver API in the generic chain.**
  Files: `Multi/SdL_SDE_{Kernel,Sem,Measurable,Ville,Fresh}_Multi.thy`.
  - Locale (Kernel_Multi l.7):
    ```isabelle
    locale sdl_multi_brownian = sdl_filtered M F S + rmb: relative_multi_brownian M F W
      for M :: "'a measure" and F :: "real ⇒ 'a measure"
        and W :: "'i::finite ⇒ (real, 'a, real) stochastic_process" and S :: "'s measure"
    ```
    `sdl_filtered` must come first (E0).
  - Qualify exactly these names (all `relative_multi_brownian` locale names that occur in
    `Multi/`, from the E0 count) when they are not already preceded by `.`, a letter, digit, `_` or `'`:
    `multi_past multi_natural_future subalgebra_multi_natural_future ito_lsde_props_multi_md
    ito_lsde_props_multi_md_def ito_lsde_props_multi_md_exist ito_lsde_props_multi_md_unique
    ito_lsde_param_flow_multi_md ito_lsde_param_flow_multi_md_def
    ito_lsde_param_flow_multi_md_exists_natural ito_lsde_param_flow_multi_md_good_AE
    natural_kernel_multi_md natural_kernel_multi_md_data multi_param_progressive
    relative_multi_brownian_multi_past ville_natural_kernel_multi_md_random
    pflow_cross_multi_natural_measurable component source`.
    ```bash
    N='multi_past|multi_natural_future|…|component|source'   # the list above, joined by |
    perl -0pi -e "s/(?<![.\w'])($N)(?![\w'])/rmb.\$1/g" \
      Multi/SdL_SDE_{Kernel,Sem,Measurable,Ville,Fresh}_Multi.thy
    ```
    Expected count: 59/10/16/18/5 = 108. Do not touch `relative_brownian_motion.ito_lsde_param_coeffs`,
    `relative_brownian_motion.ito_param_progressive`, `N.component`, `A.source` or
    `A.component[of undefined]`; the look-behind excludes them. If a name is missed, the check
    reports `Undefined fact`/`Undefined constant`: prefix it with `rmb.`. `Rules_Multi` and the
    model need no change. `intro sdl_multi_brownian.intro …` is insensitive to the order of the
    locale expression.
  - Statement text changes only in the internal lemmas of the generic chain (`rmb.` inside
    their statements), none of which is used outside `Multi/`.
  - Validation: IC2 check `Examples/SdL_example_2noise.thy` (it loads all of `Multi/`) and
    `Multi/SHP_Fresh_Multi_Model.thy`. Check `git diff --word-diff` (only `rmb.` insertions
    and the locale line).

- **S2 (S) Relocate Kernel, Sem, Measurable and Ville.** For X ∈ {Kernel, Sem, Measurable,
  Ville}, insert the body of `Multi/SdL_SDE_X_Multi.thy` (the lines after `begin` up to, but not
  including, the final `end`) into `SDE/SdL_SDE_X_MD.thy`, directly after its `begin`. For
  Kernel the insertion point is after `sde_meas_md_real`, before `context sdl_brownian`, so the
  locale follows the global definitions it uses. Then `git rm` the four `Multi` files, remove
  them from the `SdL_Multi` theories in ROOT, and change the import of `Multi/SdL_SDE_Rules_Multi.thy`
  from `SdL_SDE_Ville_Multi` to `"SdL_SDE.SdL_SDE_Ville_MD"`. No import of an `_MD` theory changes.
  Each MD theory now holds `[generic block][one-driver block]`.
  - Moved proofs: all of `Kernel/Sem/Measurable/Ville_Multi`, verbatim. Deleted: none.
  - Validation: IC2 check `SDE/SdL_SDE_Ville_MD.thy`, then `Fresh/SdL_SDE_Rules_MD.thy` and
    `Examples/SdL_example_2noise.thy`. Run the move-only diff of S.4(3).

- **S3 (S) Relocate Rules_Multi.**
  - `SDE_md_rcont_c2` (generic) goes to the end of the generic block of `SdL_SDE_Ville_MD`.
  - `definition SDE`, `dfdia_dSDE_md` and `dSDE_md_mon` go to `SdL_SDE_Trace`, as a
    `context sdl_multi_brownian begin … end` block directly before the existing
    `context sdl_brownian` (l.49).
  - `dshp_rcont_dSDE_md`, `dshp_measurable_dSDE_md_meas` and `diff_md` … `dbox_diff_safe_md` go
    to `SdL_SDE_Rules_MD`, as one `context sdl_multi_brownian` block after the section text and
    before l.13.
  - `git rm Multi/SdL_SDE_Rules_Multi.thy` and update ROOT. `Multi/SdL_SDE_Fresh_Multi.thy`
    then imports `"SdL_Fresh.SdL_Fresh_SDE" "SdL_Fresh.SdL_SDE_Rules_MD"` only.
  - Validation: IC2 check `Fresh/SdL_SDE_Rules_MD.thy`, `Multi/SdL_SDE_Fresh_Multi.thy` and
    `Examples/SdL_example_2noise.thy`, then S.4(3).

- **S4 (S) Relocate Fresh_Multi.**
  - `SHP_Fresh_Time`: directly *before* `locale sdl_fresh` (l.459), insert the
    `locale sdl_multi_fresh` declaration (Fresh_Multi l.7–14, verbatim). Follow it with
    `context sdl_multi_fresh begin … end`, holding `definition SDE_fresh_time` and
    `SDE_fresh_md_starts` (Fresh_Multi l.98–99 and l.104–105).
  - `SHP_Fresh`: directly before `context sdl_fresh` (l.319), insert `context sdl_multi_fresh
    begin … end` with `definition SDE_fresh` and `dSDE_fresh_eq` (Fresh_Multi l.101–102 and
    l.107–108).
  - `SdL_SDE_Fresh_MD`: after `begin`, insert the `context sdl_multi_brownian` reference block
    (Fresh_Multi l.16–93) and the `context sdl_multi_fresh` block with `fresh_end_SDE_md`
    (l.112–141).
  - `SdL_SDE_Rules_MD`: after the S3 block, insert the two `context sdl_multi_fresh` blocks
    (Fresh_Multi l.143–188 and l.190–303).
  - `git rm Multi/SdL_SDE_Fresh_Multi.thy` and update ROOT. `Multi/SHP_Fresh_Multi_Model.thy`
    then imports `"SdL_Fresh.SHP_Fresh_Time" "Ito_Integral.Multi_Wiener_Shift_Markov"`; it
    needs only the locale, and the global interpretation picks up later content.
  - Validation: IC2 check `Fresh/SdL_SDE_Rules_MD.thy`, then `Fresh/SHP_Time_Iteration.thy`,
    `Examples/SdL_example_2noise.thy` and `Examples/SdL_Fresh_horizon.thy`, then S.4(3).

- **S5 (S) Remove the `SdL_Multi` session.**
  - `git mv Multi/SHP_Fresh_Multi_Model.thy Fresh/` and change its import
    `"SdL_Fresh.SHP_Fresh_Time"` to `SHP_Fresh_Time`.
  - ROOT as in S.1.
  - In `Examples/SdL_example_2noise.thy`, change the import to
    `"SdL_Fresh.SHP_Fresh_Multi_Model"`.
  - README Layout: drop the `SdL_Multi` row and update the `SdL_SDE`/`SdL_Fresh` rows. AGENTS.md:
    the session chain (l.79–80) and the example "(e.g. `SdL_Fresh` when editing `Multi/`)"
    become "(e.g. `SdL_SDE` when editing `Fresh/`)".
  - Validation: IC2 check `Syntax/SdL_Syntax_Examples.thy` (it loads everything). **Checkpoint
    (parent):** full 2025-2 build `SdL_Syntax` (`-j 1 -o threads=2`, after stopping idle
    servers), and commit. This state is the fallback if S6 stalls. It has the final layout, but
    the one-driver twins are still present.

- **S6 (O) The cut: two sublocales, delete the one-driver twins.** Deletions only, plus the
  commands below. No proof is written or moved.
  - (a) `SdL_SDE_Kernel_MD`, directly after the `locale sdl_multi_brownian` declaration (proof as
    in E0):
    ```isabelle
    sublocale sdl_brownian ⊆ sdl_multi_brownian "proc_source W" F "λ_::unit. W" S
      by (intro sdl_multi_brownian.intro sdl_filtered.intro relative_multi_brownian_single
          relative_brownian_motion_axioms filtered_probability_space_axioms sdl_space_axioms)
    ```
    Delete the one-driver `context sdl_brownian … end` block (now after the generic block;
    today l.20–371).
  - (b) `SdL_SDE_Sem_MD`: delete the one-driver block, keeping `SDE1_time` verbatim in a
    trailing block:
    ```isabelle
    context sdl_brownian
    begin
    abbreviation SDE1_time :: "(real ⟹ 's) ⇒ ('s ⇒ real) ⇒ ('s ⇒ real) ⇒ ('s ⇒ bool) ⇒ ('a, 's) shp_time" where
      "SDE1_time x b σ H ≡ SDE_time x b (λk _. σ k) H"
    end
    ```
  - (c) `SdL_SDE_Measurable_MD` and `SdL_SDE_Ville_MD`: delete the one-driver blocks, including
    `sde_unit_column`, which is used only there.
  - (d) `SdL_SDE_Scalar`: delete `SDE_md_rcont_c2`.
  - (e) `SdL_SDE_Trace`: in `context sdl_brownian`, delete `definition SDE`, `dfdia_dSDE_md`
    and `dSDE_md_mon`. Keep `SDE1`, `dfdia_dSDE`, `dSDE_mon` and the rest.
  - (f) `SHP_Fresh_Time`: end the `locale sdl_fresh = … assumes W_θ … and W_δ …` declaration
    without `begin`; the predicate is unchanged. Follow it with
    ```isabelle
    sublocale sdl_fresh ⊆ sdl_multi_fresh "proc_source W" F "λ_::unit. W" S θ δ U
      by (intro sdl_multi_fresh.intro sdl_multi_fresh_axioms.intro sdl_multi_brownian_axioms
          sdl_fresh_base_axioms) (simp_all add: W_θ W_δ)

    context sdl_fresh
    begin
    ```
    and delete the one-driver `definition SDE_fresh_time` and `SDE_fresh_md_starts`. Keep
    `SDE_fresh1_time`, `SDE_fresh_starts`, `consumes_SDE_fresh`, `SDE_fresh_mon` and
    `fdia_SDE_fresh`.
  - (g) `SHP_Fresh`: delete the `sdl_fresh` `definition SDE_fresh` and `dSDE_fresh_eq`. Keep
    `SDE_fresh1` and `dconsumes_dSDE_fresh`.
  - (h) `SdL_SDE_Fresh_MD`: delete the one-driver `context sdl_brownian` block and the `sdl_fresh`
    `fresh_end_SDE_md`. Keep `fresh_end_SDE`: its proof uses `fresh_end_SDE_md`,
    `sde_ok_md_real` and `SDE_fresh_time_def`, which now come from the sublocale with the same text.
  - (i) `SdL_SDE_Rules_MD`: delete the four one-driver blocks (today l.13–26, 28–73, 75–159 and
    161–274).
  - Validation, in order, each `ok`: `SdL_SDE_Kernel_MD` (a leftover twin definition shows here
    or later as `Duplicate constant declaration`), `SdL_SDE_Ville_MD`, `SdL_SDE_Scalar`,
    `SdL_box`, `SHP_Fresh_Time`, `SdL_SDE_Fresh_MD`, `SHP_Time_Iteration`, `SdL_Fresh_SDE`,
    `SdL_SDE_Rules_MD`, `SdL_Projection`, `SHP_Fresh_Model`, `SHP_Fresh_Multi_Model`; then
    `Examples/SdL_Fresh_horizon.thy`, `SdL_Fresh_thermostat_clock.thy`, `SdL_Fresh_loop.thy`,
    `SdL_example_2noise.thy`, `Platzer/SdL_Platzer.thy` and `Syntax/SdL_Syntax_Examples.thy`.
    Then run S.4(1)–(5). Then (parent) a full 2025-2 build.
  - Expected failures and fixes:
    - A `Duplicate constant declaration`: a twin definition was left; delete it.
    - A proof fails on a one-driver internal fact whose text changed (S.4 list): grep found no
      use outside the deleted blocks. If one appears, use the generic fact and convert the noise
      argument with `(λ(i::unit) v. σ (put⇘x⇙ k v) i) = (λ_ v. σ (put⇘x⇙ k v) ())`
      `by (simp add: fun_eq_iff)`. **Do not** add `unit_eq` as a simp rule (risk 4: the slice
      `()` in `pflow_reg (λ_::unit. …) ()` is unrelated to the noise index).
    - `@{const SDE_fresh_time}`-style antiquotations in text that no longer resolve: write
      `@{term …}`.
    - `W_θ`/`W_δ` of `sdl_multi_fresh` are shadowed by `sdl_fresh`'s own inside the locale, but the
      global interpretation `fresh_model: sdl_fresh` rejects them (`Duplicate fact declaration
      fresh_model.W_θ`). Done in S6: the `sdl_multi_fresh` assumptions are named `W_θ_multi` and
      `W_δ_multi` (text unchanged); `sdl_fresh` keeps `W_θ`/`W_δ`.
  - Why O: the step is mechanical, but a failure needs a judgement on whether a fix keeps the
    statement text. If the cut cannot be closed, revert to the S5 commit.

- **S7 (S) Bridge and prose.**
  - In `SdL_SDE_Sem_MD`, `context sdl_brownian`, keep the old one-driver statement of
    `SDE_md_ae_ref` (SOUNDNESS #36–38 refer to it). The proof was tested in E0 with prefix `mb.`
    on the current locale; after S1 write `rmb.` as below:
    ```isabelle
    lemma SDE_md_ae_ref_single:
      assumes ok: "sde_ok_md x b σ H k"
        and ref: "ito_lsde_props_md {v. H (put⇘x⇙ k v)} (λv. b (put⇘x⇙ k v))
          (λv. σ (put⇘x⇙ k v) ()) (λ_. get⇘x⇙ k) Y Z"
      shows "AE w in M. SHP_time (SDE_time x b σ H) k w = enn2ereal (Z w) ∧
        (∀t. SHP_process (SDE_time x b σ H) k t w =
          (if sde_reach_md Y Z t w then Some (put⇘x⇙ k (Y t w)) else None))"
    proof (rule SDE_md_ae_ref[OF ok])
      have col: "(λ(i::unit) v. σ (put⇘x⇙ k v) i) = (λ_ v. σ (put⇘x⇙ k v) ())"
        by (simp add: fun_eq_iff)
      show "relative_multi_brownian.ito_lsde_props_multi_md (proc_source W) F (λ_::unit. W)
          {v. H (put⇘x⇙ k v)} (λv. b (put⇘x⇙ k v)) (λi v. σ (put⇘x⇙ k v) i) (λ_. get⇘x⇙ k) Y Z"
        unfolding col
        by (rule rmb.ito_lsde_props_multi_md_single[OF relative_brownian_motion_axioms refl,
              THEN iffD2, OF ref])
    qed
    ```
  - Prose (no statements): the section text of `Sem_MD` becomes "The Euclidean SDE program
    with one column per driver. The program of the logic is the instance `'i = unit`
    (sublocale in `SdL_SDE_Kernel_MD`)". Also update the `SDE`/`SDE_fresh_time` texts in
    `Trace`, `SHP_Fresh_Time` and `SHP_Fresh`, the header of `Scalar`, and the `sdl_sde` text
    in `SdL_SDE` (which names `SdL_SDE_Sem_MD`).
  - Validation: IC2 check `SdL_SDE_Sem_MD` and S.4(1).

- **S8 (parent) Records and builds.** Write SOUNDNESS #42 (§5) and update PLAN (tick phase S,
  Decision 20), README and AGENTS.md. Run a full 2025-2 build of `SdL_Syntax`, then the
  Isabelle2026 release build of the chain (README command), with no Error, SORRY or Legacy.

#### S.4 Statement-drift check

1. **API restatement (authoritative).** At the baseline `418fa15`, write a scratch theory
   `Drift.thy` (outside ROOT, imports `"SdL_Syntax.SdL_Syntax_Examples"`). Inside
   `context sdl_brownian` and `context sdl_fresh`, restate verbatim, from the baseline source,
   every name in the API list below, as `NAME_drift`. Prove lemmas `using assms by (rule NAME)`,
   or `by (fact NAME)` when there are no assumptions or several conclusions. Restate
   definitions as their `NAME_def` equation `by (rule NAME_def)`, and check abbreviations with
   `term`. Check it at the baseline, after S5 and after S7. It must pass unchanged.
   API list: the names used outside the MD/Multi theories (grep at `418fa15`): `SDE`, `SDE1_time`,
   `SDE_fresh`, `SDE_fresh_time`, `SDE_fresh_md_starts`, `SDE_time`, `sde_good_md`, `sde_T_md`,
   `sde_meas_md`, `sde_meas_md_real`, `SDE_md_starts`, `SDE_md_mon`, `SDE_md_rcont`,
   `SDE_md_rcont_c2`, `SDE_md_process_closure`, `SDE_md_measurable`,
   `SDE_md_defined_before_stop`, `SDE_md_end_frontier`, `SDE_md_not_ok_fdia`, `SDE_md_ville_at`,
   `SDE_md_ville_random`, `SDE_md_ville_random_aux`, `SHP_process_SDE_md`, `SHP_time_SDE_md`,
   `dfdia_dSDE_md`, `dSDE_md_mon`, `dshp_measurable_dSDE_md_meas`, `dSDE_fresh_eq`,
   `dSDE_fresh_md_mon`, `dshp_rcont_dSDE_fresh_md`, `dfresh_end_dSDE_md`,
   `dfresh_meas_dSDE_fresh_md`, `diff_md`, `ddiff_md`, `dfresh_diff_md`, `fresh_end_SDE`. Add the
   rest of §0.2 and §1: `SDE_md_ville_all`, `SDE_md_ville_random_integral`, `fresh_end_SDE_md`,
   `diff_random_md`, `ddiff_random_md`, `dbox_diff_md`, `dbox_diff_safe_md`,
   `dshp_rcont_dSDE_md`, `dfdia_dSDE_fresh_md`, `dfresh_diff_events_md`, `dfresh_diff_split_md`,
   `dfresh_diff_prob_md`, `dfresh_box_diff_safe_prob_md`, `dfresh_box_diff_safe_md`,
   `dfresh_box_diff_md`, `SDE_ref_md`, `SDE_ref_md_run`, `sde_Y_md`, `sde_ok_md`.
2. **Name disjointness (catches silent shadowing, E0).** After S6, no lemma or definition name
   declared in a `context sdl_brownian`/`context sdl_fresh` block, or in the `sdl_fresh` locale,
   may also be declared in a `sdl_multi_brownian`/`sdl_multi_fresh` block. Extract the pairs
   (context, name) with a small awk/python pass over `context X begin … end` blocks in
   `SDE/ Fresh/`, and intersect. No overlap is allowed (after S6 the locale assumptions
   of `sdl_multi_fresh` are `W_θ_multi`/`W_δ_multi`).
3. **Move-only diffs (S2–S5).** The added lines must be the removed lines, apart from theory
   headers, `begin`/`end`, imports and blank lines:
   `diff <(git diff HEAD -- Multi | grep '^-[^-]' | cut -c2- | grep -v '^\(theory\|  imports\|begin\|end\)' | sort) <(git diff HEAD -- SDE Fresh | grep '^+[^+]' | cut -c2- | grep -v '^\(  imports\|begin\|end\)' | sort)`
   must be empty, except for the `context` lines. For S1, `git diff --word-diff` shows only
   `rmb.` insertions and the locale line. For S6, `git diff` shows only deletions, the two
   `sublocale` commands, the `SDE1_time` block and the `locale sdl_fresh`/`context sdl_fresh`
   split.
4. **Untouched consumers.** `git diff --stat 418fa15 -- Examples Platzer Syntax` lists only
   `Examples/SdL_example_2noise.thy`, with one import line changed.
5. **Admitted work.** `grep -rn 'sorry\|oops\|axiomatization' SDE Fresh` finds nothing, and
   `ic2 query sorry` is empty for each checked theory.

Internal one-driver lemmas whose text changes, none used outside the deleted blocks: these now
exist only in generic form, and SOUNDNESS #42 (iii) records them. They are `sde_param_coeffs_md`,
`sde_slice_param_coeffs_md`, `sde_kernel_md` (definition and lemma),
`sde_kernel_md_left_measurable`, `sde_kernel_md_section`, `sde_kernel_md_section_good_AE`,
`sde_slice_kernel_md` (column form), `sde_slice_kernel_md_unit`, `sde_slice_kernel_md_natural`,
`sde_slice_kernel_md_good_AE`, `sde_ok_md_slice`, `sde_reference_md_exists`,
`sde_run_md_good_AE`, `sde_run_md_ae_ref`, `SDE_md_ae_ref` (kept in the old form as
`SDE_md_ae_ref_single`, S7), `sde_kernel_md_natural_data`, `sde_cross_md_measurable`,
`sde_cross_md_event`, `sde_hit_md_measurable`, `sde_kernel_md_natural_slice`,
`sde_reference_md` (definition) and `sde_reference_md_props`. Deleted: `sde_unit_column`. The
reference premise changes from `ito_lsde_props_md … (λv. σ (put k v) ())` to
`rmb.ito_lsde_props_multi_md … (λi v. σ (put k v) i)`, which is equivalent at unit by
`ito_lsde_props_multi_md_single`. The filtration changes from `past`/`ito_natural_future` to
`rmb.multi_past`/`rmb.multi_natural_future` of `λ_. W`.

#### S.5 Expected line delta

At `418fa15`: `SDE/` 5,231, `Fresh/` 7,238 and `Multi/` 2,268, so 14,737 lines.
- S1: ±0.
- S2–S5: about −40 (headers and footers of six `Multi` theories) and −12 in ROOT.
- S6: about −2,140. The one-driver blocks are `Kernel_MD` 352, `Sem_MD` 366, `Measurable_MD` 320,
  `Ville_MD` 628, `Rules_MD` 259, `Fresh_MD` 100, `Trace` 22, `Scalar` 16, `SHP_Fresh_Time` 6 and
  `SHP_Fresh` 6. Add about +15 (sublocales, `SDE1_time` block, locale split).
- S7: about +15.

**Net: about −2,150 lines (≈ 15% of SDE+Fresh+Multi), one session fewer, and no proof text
duplicated between one and several drivers.**

## 4. Build and session impact

- **Ito_Integral / Brownian_Motion.** No changes for MS.5, phase S included. Prerequisites: the MD.8 B-phase in the
  2025-2 build; MD.7/MD.8 in an Isabelle2026 build before the SdL release build.
- **SdL_Base.** The ROOT is unchanged; rebuild the heap after Ito lands `Multi_Wiener_Shift_
  Markov`.
- **SdL ROOT (F/M, done).** Phase M added the session `SdL_Multi` (`Multi/`) with the seven
  several-driver theories (Decision 18), and `SdL_example_2noise` under `SdL`.
- **SdL ROOT (S).** The session `SdL_Multi` is removed (S5): the chain becomes `SdL_Base < SdL_Time <
  SdL_Superdense < SdL_SDE < SdL_Fresh < SdL < SdL_Syntax`. `SdL_SDE` keeps its theory list.
  `SdL_Fresh` gains `SHP_Fresh_Multi_Model` (moved from `Multi/`). The other six `Multi` theories
  are merged into `SDE/` and `Fresh/` (S2–S4). See the layout table in Phase S, S.1.
- **Edited existing theories.**
  - F: SdL_SDE, SdL_SDE_sem, SdL_SDE_Trace, SdL_box, SHP_Fresh_Time, SHP_Fresh,
    SdL_Fresh_SDE, SHP_Time_Iteration, SHP_Fresh_Model (intro only).
  - M1: Sem_MD (`sde_ok_md` type).
  - S: the Multi chain (S1, qualifier only); SdL_SDE_{Kernel,Sem,Measurable,Ville}_MD,
    SdL_SDE_Scalar, SdL_SDE_Trace, SHP_Fresh_Time, SHP_Fresh, SdL_SDE_Fresh_MD and
    SdL_SDE_Rules_MD (generic blocks in by S2–S4, one-driver twins out by S6); ROOT, README and
    AGENTS.md (S5).

  Examples and Platzer are not edited, except that the import of `SdL_example_2noise`
  changes (S5). Syntax is not edited. All of them are re-checked.
- **Checks.** Use one resident server (`sdl_check`, threads=2); for S use `sdl_s` (heap
  `SdL_Superdense`), so that `SdL_SDE` and `SdL_Fresh` are processed from source. Run a
  whole-session check after F2, after F4 (with F5), after M8/M9, at the S5 checkpoint and after
  S6. Within a unit, check single theories with `ic2 check`.

## 5. Records
- **SOUNDNESS.md #42 (new; no soundness defect).** Write it with phase S (S8). It covers F and S.
  - (i) `sdl_fresh` is regrouped as `sdl_brownian + sdl_fresh_base + W_θ/W_δ`. The parameters
    and assumptions are identical, so the predicate is unchanged. Note that `W_θ`/`W_δ` are
    unused.
  - (ii) The generic rules and the fresh machinery now live in the driver-free locales
    `sdl_filtered`/`sdl_fresh_base`, with statements unchanged.
  - (iii) After S, `sdl_brownian`/`sdl_fresh` are unprefixed sublocales of
    `sdl_multi_brownian`/`sdl_multi_fresh` at `'i = unit`, and the one-driver program is that
    instance. Every user-facing name (S.4 API list) keeps its text. The kernel is selected
    progressive in `multi_past (λ_. W)` rather than in the natural filtration of `W`. This is a
    different but a.s.-equal version per start, so no user-facing statement changes; SOUNDNESS
    #36–38 still apply, and `SDE_md_ae_ref_single` keeps the old text of `SDE_md_ae_ref`.
    The internal lemmas listed at the end of S.4 now exist only in the generic form (reference
    premise `rmb.ito_lsde_props_multi_md`, equivalent at unit by `ito_lsde_props_multi_md_single`;
    filtration `rmb.multi_past`/`rmb.multi_natural_future`). `sde_unit_column` is deleted.
    `sdl_multi_brownian` imports `relative_multi_brownian` under the mandatory qualifier `rmb`
    (E0: unqualified, its abbreviation `X` clashes with `borel_brownian_motion.X`).
- **PLAN.md.** Tick MS.5. Add a decision: "several noises = `'i::finite` columns in
  `sdl_multi_brownian`; one-driver = `'i = unit` instance". Add Decision 20 (session change):
  `SdL_Multi` is removed, the generic chain lives in `SDE/`/`Fresh/` under the `_MD` names, and
  `SdL`'s parent is `SdL_Fresh`. Update Decision 18's chain by reference.

## 6. Risks
1. **Locale-name clashes (§0.5).** Resolved by E0 (Phase S, S.0). An unprefixed sublocale into
   the original `sdl_multi_brownian` fails on the abbreviation `X`. The mandatory qualifier `rmb`
   on the `relative_multi_brownian` import (S1) removes the clash, so the S6 sublocales are
   unprefixed and need no aliases. Within F, keep the regrouped `sdl_fresh` definition rather
   than an extra sublocale (F3).
2. **Hidden driver dependence in moved proofs (F2/F4).** For example, a proof might use a
   `relative_brownian_motion`-only `ito_augment` fact. Most are `filtered_probability_space`
   facts (`ito_augment_filtered_probability_space`, `ito_stopping_time_optional`). Otherwise,
   leave the lemma in the driver locale and add a `_drv` premise as in F5.
3. **Global polymorphic interpretation** (M8, `'i::finite` free; md8 risk 5). Fallback: keep
   only the theorem and `interpret` locally at `'i = bool` in the example.
4. **Two `unit`s.** The slice parameter `count_space (UNIV::unit)` is unrelated to the noise
   index. Keep the variable names `p` (slice) and `i` (noise). Phase S restates nothing, except
   the bridge `SDE_md_ae_ref_single` (S7). There, rewrite only the noise column, by
   `fun_eq_iff` on an explicit equation; never use `unit_eq` as a simp rule.
5. **`relative_brownian_motion.ito_lsde_param_coeffs` / `ito_param_progressive` are used
   qualified.** Ito's multi API does the same, so this is safe. Write the qualified forms
   exactly as in `natural_kernel_multi_md`. The S1 perl pass must leave them alone (look-behind on `.`).
6. **Freeze argument in M5.** It relies on `multi_natural_future` being independent of
   `ito_augment M F 0` and containing the kernel's natural data. Both are supplied by Ito; if
   a projection lemma is missing, it goes upstream into Ito (Extensions go upstream), not into
   SdL.
7. **Cost and memory.** F4 re-checks about 6k lines. Do it file by file, with one server and
   at most two proof lanes. Phase S is no longer optional (user decision). If S6 stalls, the S5
   commit is a consistent fallback with the final layout. Its remaining duplication is the
   one-driver twins, about 2.1k lines; record that as PLAN debt.
8. **Statement drift.** Use the procedure in S.4: API restatement, name disjointness, move-only
   diffs and untouched consumers. Every name in the API list must still resolve in
   `sdl_brownian`/`sdl_fresh` with identical text.
9. **Silent fact shadowing (E0).** A fact name declared both in a sublocale and in its
   super-locale is accepted silently, and the sub-locale's own fact wins. After S6, a forgotten
   one-driver twin lemma would hide the generic one without any error. S.4(2) is therefore
   mandatory before the S6 commit. The only intended overlap is `W_θ`/`W_δ`.
10. **The cut is atomic.** About 2.1k lines are deleted in one step, because the brownian and the
    fresh cut cannot be separated (S.2). The mitigations: the cut only deletes; every generic
    block is already in place and checked at S5; E0 tested the sublocale commands on copies; and
    the validation order in S6 localises failures theory by theory.
11. **Printing.** Internal generic statements print with `rmb.` (for example
    `rmb.ito_lsde_props_multi_md`), and probabilities may print as `natural.prob {…}` instead of
    `𝒫(…)` (E0). This is cosmetic and does not affect the source text.

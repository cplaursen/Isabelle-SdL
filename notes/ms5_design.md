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

### Phase S — one-driver = unit instance (deduplicate; separate commit, can be deferred)
- **S1 (O)** `sublocale sdl_brownian ⊆ mb: sdl_multi_brownian "proc_source W" F "λ_::unit. W" S`
  via `relative_multi_brownian_single` (prefixed unless E0 says no prefix is needed). Likewise
  `sublocale sdl_fresh ⊆ mf: sdl_multi_fresh "proc_source W" F "λ_::unit. W" S θ δ U`, with
  `W_θ`/`W_δ` trivial at unit.
- **S2 (S)** Delete the `sdl_brownian` definitions in Kernel/Sem/Measurable/Ville_MD and
  SdL_SDE_Fresh_MD. In `sdl_brownian`, add `abbreviation SDE_time ≡ mb.SDE_time` (and the same
  for `sde_good_md`, `sde_T_md`, `sde_Y_md`, `sde_reg_md`, `sde_left_md`), plus
  `lemmas X = mb.X` for each name in §0.2 and its `_def`. Do the same for `SDE` and
  `SDE_fresh(_time)` via `mf`. Restate the internal facts whose text mentions
  `ito_lsde_props_md` (`SDE_md_ae_ref`, `sde_run_md_good_AE`, `sde_reference_md_*`) by
  `ito_lsde_props_multi_md_single` + `unit_eq`. Keep theory names: Kernel/Sem/Measurable/
  Ville_MD become thin alias theories (or the `_Multi` files are `git mv`ed over them). The
  other one-driver rules then come from `mb`/`mf` as aliases, and Rules_MD shrinks to
  `lemmas`.
- **S3 (parent)** Full 2025-2 SdL build, then the Isabelle2026 release builds (Ito_Integral,
  then SdL). Expected net change about −1,700 lines.

## 4. Build and session impact

- **Ito_Integral / Brownian_Motion.** No changes for MS.5. Prerequisites: MD.8 B-phase in the
  2025-2 build; MD.7/MD.8 in an Isabelle2026 build before the SdL release build.
- **SdL_Base.** The ROOT is unchanged; rebuild the heap after Ito lands `Multi_Wiener_Shift_
  Markov`.
- **SdL ROOT `theories`.** Add, after `SdL_SDE_Ville_MD`: `SdL_SDE_Kernel_Multi`,
  `SdL_SDE_Sem_Multi`, `SdL_SDE_Measurable_Multi`, `SdL_SDE_Ville_Multi`. After
  `SdL_SDE_Rules_MD`: `SdL_SDE_Rules_Multi`, `SdL_SDE_Fresh_Multi`, `SHP_Fresh_Multi_Model`.
  Under Examples: `SdL_example_2noise`. Phase S removes nothing from ROOT if alias theories keep
  the names.
- **Edited existing theories.**
  - F: SdL_SDE, SdL_SDE_sem, SdL_SDE_Trace, SdL_box, SHP_Fresh_Time, SHP_Fresh,
    SdL_Fresh_SDE, SHP_Time_Iteration, SHP_Fresh_Model (intro only).
  - M1: Sem_MD (`sde_ok_md` type).
  - S: the md chain and Rules_MD.

  Examples and Platzer are not edited; they are re-checked.
- **Checks.** Use one resident server (`sdl_check`, threads=2). Run a whole-session check after
  F2, after F4 (with F5), after M8/M9 and after S2. Within a unit, check single theories with
  `ic2 check`.

## 5. Records
- **SOUNDNESS.md #42 (new; no soundness defect).**
  - (i) `sdl_fresh` is regrouped as `sdl_brownian + sdl_fresh_base + W_θ/W_δ`. The parameters
    and assumptions are identical, so the predicate is unchanged. Note that `W_θ`/`W_δ` are
    unused.
  - (ii) The generic rules and the fresh machinery now live in the driver-free locales
    `sdl_filtered`/`sdl_fresh_base`, with statements unchanged.
  - (iii) After S, the one-driver `SDE_time` is the unit instance of the several-driver
    program. It selects a kernel progressive in `multi_past (λ_. W)` rather than in the natural
    filtration of `W`. This is a different but a.s.-equal version per start, so no statement
    changes; SOUNDNESS #36–38 still apply.
- **PLAN.md.** Tick MS.5. Add a decision: "several noises = `'i::finite` columns in
  `sdl_multi_brownian`; one-driver = `'i = unit` instance".

## 6. Risks
1. **Locale-name clashes (§0.5).** This is why the shared content goes into driver-free bases
   and the S1 sublocale is prefixed. E0 decides between aliases and an unprefixed sublocale. If
   short fact names clash after F3 (for example `θ_measurable` from both locales), keep the
   regrouped definition rather than an extra sublocale. That is the reason for the F3 design.
2. **Hidden driver dependence in moved proofs (F2/F4).** For example, a proof might use a
   `relative_brownian_motion`-only `ito_augment` fact. Most are `filtered_probability_space`
   facts (`ito_augment_filtered_probability_space`, `ito_stopping_time_optional`). Otherwise,
   leave the lemma in the driver locale and add a `_drv` premise as in F5.
3. **Global polymorphic interpretation** (M8, `'i::finite` free; md8 risk 5). Fallback: keep
   only the theorem and `interpret` locally at `'i = bool` in the example.
4. **Two `unit`s.** The slice parameter `count_space (UNIV::unit)` is unrelated to the noise
   index. Keep the variable names `p` (slice) and `i` (noise). In S2, `unit_eq` rewrites must
   target the noise index only.
5. **`relative_brownian_motion.ito_lsde_param_coeffs` / `ito_param_progressive` are used
   qualified.** Ito's multi API does the same, so this is safe. Write the qualified forms
   exactly as in `natural_kernel_multi_md`.
6. **Freeze argument in M5.** It relies on `multi_natural_future` being independent of
   `ito_augment M F 0` and containing the kernel's natural data. Both are supplied by Ito; if
   a projection lemma is missing, it goes upstream into Ito (Extensions go upstream), not into
   SdL.
7. **Cost and memory.** F4 re-checks about 6k lines. Do it file by file, with one server and
   at most two proof lanes. Phase S is optional: if it stalls, ship MS.5 after M9 with the
   one-driver chain intact. Record the remaining duplication (~1.8k lines) as PLAN debt.
8. **Statement drift.** Before each commit, `git diff --stat` and a grep of `^ *\(lemma\|theorem\)`
   lines must show only moved blocks and new names in F/S. Every lemma name in §0.2 must
   still resolve in `sdl_brownian`/`sdl_fresh` with identical text.

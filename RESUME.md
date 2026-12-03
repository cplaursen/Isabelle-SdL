# Resume notes (paused 2026-12-03, usage limit)

Read with PLAN.md. Rules in force: decisions 5–7 in PLAN.md (locally Lipschitz
coefficients; most ambitious choice; library extensions go into Ito_Integral /
Brownian_Motion). Model choice: Opus designs, Sonnet fills long proofs.
At most two IC2 servers at once on this machine (each grows to 10–15 GB);
run a memory watchdog while two are up.

## SdL (this repo, branch `ai-rewrite`, not pushed)

- Done: Phases 0–2; Phase 3 steps 3.0 (SdL_Base on Ito_Integral), 3.1
  (`SdL_SDE.thy`: `sde_coeffs`, `sde_open`, locales `sdl_brownian`, `sdl_sde`,
  `sdl_diff`; no axiomatization left), 3.2 (exit time, in Ito_Integral).
- Done since: 3.4 and 3.5 (`SdL_SDE_sem.thy`: concrete `SDE`, `sdl_brownian` is a
  sublocale of `sdl_sde`; `sdl_diff` moved there). Next: Phase 4.
- After Ito_Integral changes land: rebuild heaps
  `isabelle build -b -j 1 -o threads=2 -d <isabelle-utp>/Shallow-Expressions/Z
   -d ../Brownian_Motion -d ../Ito_Integral -d . SdL_Base`, then restart
  `sdl_check` with the same `-d` dirs and `-l SdL_Base` (it is stopped).
- Tag `backup/pre-tidy` holds the pre-rewrite history; delete when no longer wanted.

## Ito_Integral (master) — work in progress, uncommitted

New theories are kept OUT of ROOT while in development (IC2 treats theories
listed in the parent session's ROOT as already loaded, giving false "ok").
Develop on a server `-l Ito_Integral -d ../Brownian_Motion -d ../Ito_Integral`;
before committing, add the theory to ROOT and run a full
`isabelle build -b -j 1 -o threads=2 -d ../Brownian_Motion -d . Ito_Integral`.

- `thys/Ito_Exit_Time.thy` — DONE, committed (0891398).
- `thys/doob/Ville_Inequality.thy` — Sonnet filling (plan items 1–6 below);
  status: see "Agent status".
  1. `measure_le_set_integral`; 2. `ville_nat_general` (first-hit induction);
  3. non-negative discrete corollaries (finite and infinite horizon);
  4. `supermartingale_sampled` (copy `Sampled_Martingale.martingale_sampled`);
  5. grid-family bound (dyadic grids, continuity from below);
  6. continuous-time Ville under right-continuous paths: sup-event and strict
     event measurable with the bound; finite-horizon forms; literal `≥ c` form
     via measurable superset (its measurability is not claimed).
- `thys/Ito_Strong_Markov.thy` — Opus design done: part (a) proved (F_τ,
  F_{τ+}, optional times, `distr_AE_limit_const`); 26 `sorry`s with proof
  sketches in comments, to be filled by Sonnet. Hard ones:
  `strong_markov_increment`, `restart_adapted`,
  `indep_sets_increments_filtration`, `restarted_borel_brownian_motion`.
  Restarted process is a grid limit (`ito_restart`), filtration
  `G s = F_{(τ+s)+}`, conditioned on {τ < ∞}.
- `thys/Ito_Local_Lipschitz_SDE.thy` — Opus design of 3.2b (filtration
  completion preserves `relative_brownian_motion`; continuous versions) and
  3.3 (locally Lipschitz solutions up to exit/explosion by cutoff + gluing);
  status: see "Agent status".

## Agent status at pause

- Ville (Sonnet): items 1–2 checked ok (`measure_le_set_integral`,
  `ville_nat_general`); file checks, no sorry. Items 3–6 designed, not written.
  Next: finiteness lemma `emeasure {∃k≤n. c ≤ X k} < ∞` (Markov on
  `Σ_{k≤n} |X k|`), then item 3 (`ville_nat_nonneg`, `ville_nat_infinite` via
  `SUP_emeasure_incseq`), item 4 (needs the lemma "integral of cond_exp =
  integral", name not yet found), item 5, item 6 via a generic
  `ville_cont_gen` over a dense grid, instances `k/2^n` and `min (k/2^n) T`.
- Local-Lipschitz SDE (Opus design, 3.2b/3.3): nothing written yet; stub only.
  Planned: `F' t = sigma (space M) (sets (F t) ∪ null_sets M)`, prove
  `filtered_probability_space M F'` and `relative_brownian_motion W F'`
  (independence preserved by adding null sets, via generating π-systems);
  then predicate `ito_local_lipschitz_on G b σ`, cutoff (clamp or McShane),
  Picard instances, consistency up to τₙ, gluing, existence/uniqueness — with
  sorries + sketches for Sonnet.
- Strong Markov: waiting for Sonnet fill (26 sorries).

Resume order: (1) local-Lipschitz design (critical path for SdL 3.4),
(2) Ville fill, in parallel (2-server limit), then (3) strong Markov fill.
All IC2 servers are stopped; no REPLs are left.

## Update (resumed, one subagent at a time per user)

- `Ito_Local_Lipschitz_SDE.thy` design done (~1035 lines, checks): part A
  (`ito_augment`, `relative_brownian_motion_ito_augment`,
  `ito_augment_continuous_version`, `brownian_lipschitz_solution_continuous`)
  fully proved. Part B: `ito_lsde_coeffs`, McShane cutoff, exhaustion,
  `ito_lsde_solution` (intrinsic: agrees with every globally Lipschitz
  modification up to exit from every relatively compact open U ⊆ G),
  `ito_lsde_exists_deterministic` (for SdL 3.4). 4 sorries, filled in order:
  1. `brownian_local_solution_agree_until` (hard; in progress, Sonnet)
  2. `ito_continuous_adapted_progressive` (medium)
  3. `ito_lsde_exists` (hard; split into ~6 lemmas per its sketch)
  4. `ito_lsde_unique` (medium)
  Later generalisations: time-dependent coefficients; unbounded F₀ starts.

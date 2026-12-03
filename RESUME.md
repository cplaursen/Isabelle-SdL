# Resume instructions (paused 2026-12-03)

Read together with PLAN.md (phases, decisions 1–7). Standing rules:
- Most ambitious version of every design choice (decision 6).
- General results extending our libraries go into Ito_Integral /
  Brownian_Motion (decision 7); commit there on master.
- Opus designs (definitions, exact statements, sketches); Sonnet fills long
  proofs. Never Haiku.
- ONE subagent and ONE IC2 server at a time (user needs the resources;
  Ito-heap servers grow to 10–15 GB). threads=2, builds `-j 1 -o threads=2`.
- Commit only named files (never `git commit -a` while agents edit).

## State

SdL (branch `ai-rewrite`, not pushed): Phases 0–3 done. No axioms; the only
assumption left is `diff` (locale `sdl_diff` in `SdL_SDE_sem.thy`). Existing
sorries: `SdL_example` (the `L` subgoal), `SdL_thermostat` (`temp_safe`).
Tag `backup/pre-tidy` = history before the tidy rewrite (deletable).

Ito_Integral (master), committed: `Ito_Exit_Time` (0891398),
`Ito_Local_Lipschitz_SDE` (239716d), `doob/Ville_Inequality` (50f329f).
Uncommitted, untracked, NOT in ROOT (work in progress):
- `thys/Ito_Dynkin.thy` — Phase 4 design (Opus) done; checks; 5 sorries:
  1. `exit_stopping_time` (medium): exit time of `Y` from inner U is a
     stopping time for `ito_augment M F` although paths are only continuous
     before ζ (redo the rational argument with `cont_upto_exit`, or a.s.
     equality with the continuous cut-off solution + null sets in Fa).
  2. `dynkin_bounds` (short): compactness + continuity.
  3. `dynkin_martingale` (long): C² extension (`ito_c2_extension`, proved),
     cut-off solution Z agreeing with Y up to τ_U, Itô formula for g(Z),
     bounded integrand ⇒ true martingale, stop (`martingale_ito_stop`),
     transfer (`martingale_fixed_time_AE_cong`).
  4. `dynkin_supermartingale` (medium): via 3 and
     `supermartingale_of_set_integral_ge`.
  5. `ville_lsde` (medium): `ville_continuous` on each `ito_lsde_exhaust G n`,
     continuity from below to [0, ζ).
  Optional later: (e) non-negative local martingale ⇒ supermartingale.
- `thys/Ito_Strong_Markov.thy` — Phase 6 item; part (a) proved; 26 sorries
  with sketches (hard: `strong_markov_increment`, `restart_adapted`,
  `indep_sets_increments_filtration`, `restarted_borel_brownian_motion`).

## Next steps, in order

1. Sonnet: fill the 5 sorries of `Ito_Dynkin.thy` (in order 1,2,3,4,5; 3 is
   the big one — give it its own agent). Then add `Ito_Dynkin` to ROOT after
   `"doob/Ville_Inequality"`, run the full build, commit, add a README line.
2. Rebuild heaps (below), restart `sdl_check`.
3. SdL Phase 4/5 (Opus design, then fill): define `L x b σ f` from
   `ito_generator` on the slice (f along the slice C² on an open V ⊇ slice,
   with explicit f', f''; `diff` gains that premise and requires f not to
   depend on ω), instantiate `ito_lsde_process` from `sde_sol_props`
   (`ito_lsde_process.intro`), prove `diff` from `ville_lsde` with
   ξ = λ_. x0 plus the Phase 1 rules for the `α ;` prefix (deterministic α
   end state), then discharge the `sdl_diff` locale. Then the example's `L`
   subgoal.
4. Strong Markov fill (Sonnet), then Phase 5b (flow theorem) and Phase 6.

## Commands

    ISA=~/fv/toolchains/isabelle/Isabelle2025-2/bin/isabelle
    UTP=/home/cplaursen/fv/src/isabelle-utp/Shallow-Expressions/Z
    D=/home/cplaursen/Documents/Isabelle
    # Ito_Integral development server (theory under development NOT in ROOT):
    $ISA ic2 server start --daemon -N -n ito_dev -l Ito_Integral \
      -d $D/Brownian_Motion -d $D/Ito_Integral -o threads=2
    # Ito_Integral full build (after adding a theory to ROOT):
    (cd $D/Ito_Integral && $ISA build -b -j 1 -o threads=2 -d ../Brownian_Motion -d . Ito_Integral)
    # SdL base heap and server:
    (cd $D/Isabelle-SdL && $ISA build -b -j 1 -o threads=2 -d $UTP \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL_Base)
    $ISA ic2 server start --daemon -N -n sdl_check -l SdL_Base -d $UTP \
      -d $D/Brownian_Motion -d $D/Ito_Integral -d $D/Isabelle-SdL -o threads=2
    # SdL full build:
    (cd $D/Isabelle-SdL && $ISA build -j 1 -o threads=2 -d $UTP \
      -d ../Brownian_Motion -d ../Ito_Integral -d . SdL)

Pitfall: a theory listed in the parent session's ROOT is treated as already
loaded by IC2 (false "ok"); keep theories out of ROOT while developing, and
confirm once per server that a planted error is reported.
All servers are stopped; no REPLs are left.

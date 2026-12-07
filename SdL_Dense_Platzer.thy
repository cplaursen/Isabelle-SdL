theory SdL_Dense_Platzer
  imports SdL_Platzer_Equiv SdL_Time_example SHP_Dense_Fresh
begin

section \<open> Platzer's formulation and the superdense core: a projection \<close>

text \<open> PLAN.md, step 7.5. Not in ROOT. @{text SdL_Platzer_Equiv} shows that the pointwise
  programs of @{text SHP} correspond to Platzer's programs on partial random states, and that
  every operator commutes with the bijection @{text \<phi>}. The superdense programs
  (@{text dshp}) are traces of segments, not processes in time, so they are not in that
  bijection. What survives is a projection @{text dproj} (@{text SHP_Dense}) onto the old
  type, which keeps the state at the last micro-step at each time and the end state at the
  total duration. Platzer's program for a superdense @{text \<alpha>} is then
  @{text "\<phi> (dest_SHP (dproj \<alpha>))"}, and Platzer's diamond is the old diamond of @{text "dproj \<alpha>"}.

  Statement changes. The old equivalence lemmas are equalities of raw functions
  (@{text "\<phi> (dest_SHP (SHP_seq \<alpha> \<beta>)) = P_seq \<dots>"}). For @{text dproj} they can only hold up to
  agreement (@{text P_agree}, the raw version of @{text dagree}: the same stop time and the
  same process up to it), because the projection of a composite is the composite of the
  projections only up to the process after the stop time. Counterexample for equality:
  @{text "dproj (dskip ;D dskip)"} and @{text "dproj dskip ; dproj dskip"} have the same
  stop time 0 but are only compared at times up to it; @{text SHP_agree} was introduced for
  exactly this reason (Decision 10). For @{text dcond} the projection commutes exactly.
  Star needs the hypothesis of @{text dproj_star}: a zero-time run of the body that does not
  end must block at once (counterexample: the body @{text "x := 1 ; ?false"}, where the new
  loop is stuck after the assignment and the old loop ends).

  The diamonds are not equal either: @{text "\<langle>dproj \<alpha>\<rangle> f \<le> \<langle>\<alpha>\<rangle> f"} for @{text "0 \<le> f"}, strictly
  for @{text "x := 30 ; x := 20"} (below). \<close>

subsection \<open> Agreement of raw programs \<close>

text \<open> Platzer's programs agree if they have the same stop time and the same process up to it. \<close>

definition P_agree where
"P_agree \<alpha> \<beta> \<longleftrightarrow> (\<forall>Z \<omega>. snd (\<alpha> Z) \<omega> = snd (\<beta> Z) \<omega> \<and>
   (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> snd (\<alpha> Z) \<omega> \<longrightarrow> fst (\<alpha> Z) t \<omega> = fst (\<beta> Z) t \<omega>))"

lemma \<phi>_agree: "dagree a b \<Longrightarrow> P_agree (\<phi> (dest_SHP_time a)) (\<phi> (dest_SHP_time b))"
  unfolding P_agree_def dagree_def \<phi>_def
proof (intro allI conjI impI)
  assume ag: "\<forall>k \<omega>. SHP_time a k \<omega> = SHP_time b k \<omega> \<and>
    (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time a k \<omega> \<longrightarrow> SHP_process a k t \<omega> = SHP_process b k t \<omega>)"
  fix Z \<omega>
  show "snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP_time a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega> =
        snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP_time b k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega>"
    using ag by (cases "Z \<omega>") (simp_all add: SHP_time.rep_eq)
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP_time a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega>"
  then show "fst (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP_time a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) t \<omega> =
        fst (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP_time b k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) t \<omega>"
    using ag by (cases "Z \<omega>") (auto simp: SHP_time.rep_eq SHP_process.rep_eq)
qed

text \<open> Platzer's diamond of an agreeing program is the same, for formulas of the form
  @{text "\<xi> g"} (which depend on the random state only at the current outcome). \<close>

lemma P_agree_fdia: "P_agree \<alpha> \<beta> \<Longrightarrow> P_fdia \<alpha> (\<xi> g) Z \<omega> = P_fdia \<beta> (\<xi> g) Z \<omega>"
proof -
  assume ag: "P_agree \<alpha> \<beta>"
  then have s: "snd (\<alpha> Z) \<omega> = snd (\<beta> Z) \<omega>"
    and p: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> snd (\<beta> Z) \<omega> \<Longrightarrow> fst (\<alpha> Z) t \<omega> = fst (\<beta> Z) t \<omega>"
    unfolding P_agree_def by metis+
  show ?thesis unfolding P_fdia_def s
    apply (rule arg_cong[where f=Sup])
    apply (auto simp: p)
    subgoal for t by (rule exI[of _ t]) (simp add: p \<xi>_def)
    subgoal for t by (rule exI[of _ t]) (simp add: p \<xi>_def)
    done
qed

subsection \<open> The old equivalence holds for the projection of each constructor \<close>

lemma \<phi>_dproj_discrete:
  "P_agree (\<phi> (dest_SHP_time (dproj (ddiscrete P))))
     (P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k. P k \<omega>)))"
  using \<phi>_agree[OF dproj_discrete[of P]] by (simp add: \<phi>_discrete_SHP)

lemma \<phi>_dproj_test: "P_agree (\<phi> (dest_SHP_time (dproj (dtest H)))) (P_test H)"
  using \<phi>_agree[OF dproj_test[of H]] by (simp add: \<phi>_test)

lemma \<phi>_dproj_assign: "P_agree (\<phi> (dest_SHP_time (dproj (dassign \<sigma>)))) (P_assign \<sigma>)"
  using \<phi>_agree[OF dproj_discrete[of "\<lambda>k \<omega>. Some (\<sigma> k)"]]
  by (simp add: dassign_def SHP_assign_time_def[symmetric] \<phi>_assign)

lemma \<phi>_dproj_rand_assign:
  "P_agree (\<phi> (dest_SHP_time (dproj (drand_assign l X)))) (P_rand_assign l X)"
  using \<phi>_agree[OF dproj_discrete[of "\<lambda>k \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>))"]]
  by (simp add: drand_assign_def SHP_rand_assign_time_def[symmetric] \<phi>_rand_assign)

lemma \<phi>_dproj_seq:
  "P_agree (\<phi> (dest_SHP_time (dproj (\<alpha> ;\<^sub>D \<beta>))))
     (P_seq (\<phi> (dest_SHP_time (dproj \<alpha>))) (\<phi> (dest_SHP_time (dproj \<beta>))))"
  using \<phi>_agree[OF dproj_seq[of \<alpha> \<beta>]] by (simp add: \<phi>_seq)

lemma \<phi>_dproj_cond:
  "\<phi> (dest_SHP_time (dproj (dcond b \<alpha> \<beta>))) =
     P_cond b (\<phi> (dest_SHP_time (dproj \<alpha>))) (\<phi> (dest_SHP_time (dproj \<beta>)))"
  by (simp add: dproj_cond \<phi>_cond)

lemma \<phi>_dproj_pow:
  "P_agree (\<phi> (dest_SHP_time (dproj (dpow n \<alpha>)))) (P_pow n (\<phi> (dest_SHP_time (dproj \<alpha>))))"
  using \<phi>_agree[OF dagree_pow[of n \<alpha>]] by (simp add: \<phi>_pow)

lemma \<phi>_dproj_star:
  assumes "\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>"
  shows "P_agree (\<phi> (dest_SHP_time (dproj (dstar \<alpha>))))
     (\<phi> (dest_SHP_time (SHP_star_time (dproj \<alpha>))))"
  by (rule \<phi>_agree[OF dproj_star[OF assms]])

lemma \<phi>_dproj_dflow:
  "SHP_starts_time \<alpha> \<Longrightarrow> P_agree (\<phi> (dest_SHP_time (dproj (dflow \<alpha>)))) (\<phi> (dest_SHP_time \<alpha>))"
  by (rule \<phi>_agree[OF dproj_dflow])

subsection \<open> Diamonds \<close>

text \<open> The old diamond does not see the difference between agreeing programs, so the old
  rules for sequencing, conditionals and powers apply to the projections. \<close>

lemma fdia_agree: "dagree a b \<Longrightarrow> SdL_fdia_time a f = SdL_fdia_time b f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume ag: "dagree a b"
  have p: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> snd (dest_SHP_time b k \<omega>) \<Longrightarrow> fst (dest_SHP_time a k \<omega>) t = fst (dest_SHP_time b k \<omega>) t"
    using ag unfolding dagree_def by (auto simp: SHP_time.rep_eq SHP_process.rep_eq fun_eq_iff)
  have s: "snd (dest_SHP_time a k \<omega>) = snd (dest_SHP_time b k \<omega>)"
    using ag unfolding dagree_def by (auto simp: SHP_time.rep_eq fun_eq_iff)
  show "app_sdl (SdL_fdia_time a f) k \<omega> = app_sdl (SdL_fdia_time b f) k \<omega>"
    unfolding fdia_app s
    apply (rule arg_cong[where f=Sup])
    apply (auto simp: p)
    subgoal for t by (rule exI[of _ t]) (simp add: p)
    done
qed

lemma fdia_dproj_seq: "SdL_fdia_time (dproj (\<alpha> ;\<^sub>D \<beta>)) f = SdL_fdia_time (dproj \<alpha> ;\<^sub>T dproj \<beta>) f"
  by (rule fdia_agree[OF dproj_seq])

lemma fdia_dproj_cond:
  "SdL_fdia_time (dproj (dcond b \<alpha> \<beta>)) f = SdL_fdia_time (SHP_cond_time b (dproj \<alpha>) (dproj \<beta>)) f"
  by (simp add: dproj_cond)

lemma fdia_dproj_pow: "SdL_fdia_time (dproj (dpow n \<alpha>)) f = SdL_fdia_time (SHP_pow_time n (dproj \<alpha>)) f"
  by (rule fdia_agree[OF dagree_pow])

text \<open> Platzer's diamond of the projection is the old diamond of @{text "dproj \<alpha>"}
  (@{thm [source] \<xi>_fdia_time}); it is below the superdense diamond for non-negative formulas
  (@{thm [source] dproj_le}), since the old diamond only sees the last micro-step at each time
  and counts undefined times as 0. \<close>

lemma platzer_fdia_le:
  assumes "0 \<le> f"
  shows "P_fdia (\<phi> (dest_SHP_time (dproj \<alpha>))) (\<xi> (app_sdl f)) Z \<omega> \<le> \<xi> (app_sdl (dfdia \<alpha> f)) Z \<omega>"
proof -
  have "P_fdia (\<phi> (dest_SHP_time (dproj \<alpha>))) (\<xi> (app_sdl f)) Z \<omega>
      = \<xi> (app_sdl (SdL_fdia_time (dproj \<alpha>) f)) Z \<omega>"
    by (simp add: \<xi>_fdia_time)
  also have "\<dots> \<le> \<xi> (app_sdl (dfdia \<alpha> f)) Z \<omega>"
    using \<xi>_less_eq[of "SdL_fdia_time (dproj \<alpha>) f" "dfdia \<alpha> f"] dproj_le[OF assms] by blast
  finally show ?thesis .
qed

subsection \<open> Fresh randomness: the draw and the choice \<close>

text \<open> PLAN.md, step 6F.6. Platzer's formulation has one probabilistic choice, whose semantics
  reads a global uniform variable (the deleted @{text P_oplus} and @{text SHP_oplus};
  SOUNDNESS.md, entry 14). The fresh choice @{const dfoplus} and the draw @{const ddraw} are
  programs over the extended state (the program state with the remaining outcome), so the
  projection @{const dproj} and the equivalence @{text \<phi>} apply to them at that state type
  without change. Platzer's form of the draw is a discrete step on the extended state, and
  that of the choice is a conditional (exact, as for @{const dcond}) on the current draw, whose
  branches begin with the draw.

  What the old operators did with the global uniform now happens after @{emph \<open>freezing\<close>} the
  draw: from the extended state @{term "(k, \<omega>)"} the choice reads the frozen value of the draw
  in @{term \<omega>} and continues with the remaining outcome @{term "\<delta> \<omega>"}
  (@{text dfoplus_frozen}, @{text dfdia_foplus_freeze}). \<close>

lemma P_agree_cond:
  "P_agree a a' \<Longrightarrow> P_agree b b' \<Longrightarrow> P_agree (P_cond g a b) (P_cond g a' b')"
  unfolding P_agree_def P_cond_def by (auto split: prod.splits)

lemma \<phi>_dproj_draw:
  "P_agree (\<phi> (dest_SHP_time (dproj (ddraw \<delta>))))
     (P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k. Some (fst k, \<delta> (snd k)))))"
  unfolding ddraw_def by (rule \<phi>_dproj_discrete)

lemma \<phi>_dproj_frand_assign:
  "P_agree (\<phi> (dest_SHP_time (dproj (dfrand_assign V \<delta> l X))))
     (P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k. Some (put\<^bsub>l\<^esub> (fst k) (X (V (snd k))), \<delta> (snd k)))))"
  unfolding dfrand_assign_def by (rule \<phi>_dproj_discrete)

text \<open> The fresh choice in Platzer's form: a conditional on the current draw, each branch the
  draw followed by the program. \<close>

lemma \<phi>_dproj_foplus:
  "P_agree (\<phi> (dest_SHP_time (dproj (dfoplus V \<delta> p \<alpha> \<beta>))))
     (P_cond (\<lambda>k\<omega>. V (snd k\<omega>) \<le> p)
        (P_seq (\<phi> (dest_SHP_time (dproj (ddraw \<delta>)))) (\<phi> (dest_SHP_time (dproj \<alpha>))))
        (P_seq (\<phi> (dest_SHP_time (dproj (ddraw \<delta>)))) (\<phi> (dest_SHP_time (dproj \<beta>)))))"
  unfolding dfoplus_def \<phi>_dproj_cond
  by (rule P_agree_cond[OF \<phi>_dproj_seq \<phi>_dproj_seq])

subsection \<open> Freezing: the current semantics inside the fresh one \<close>

text \<open> @{text freeze} (SHP_Fresh) runs an old program under the outcome it starts with, with no
  shift; @{text dfreeze} is its embedding in the superdense core (the clocked embedding with
  the constant shift). It is the identity on formulas that read the outcome only at the start,
  and a homomorphism for the outcome-blind operators (@{text freeze_seq}, @{text freeze_cond},
  @{text freeze_pow}, @{text freeze_star}). Freezing is what lets a fresh program stay in Platzer's
  formulation: the Platzer program of a frozen program is the Platzer program of the old one
  on the extended state. \<close>

definition dfreeze :: "('a, 's) shp_time \<Rightarrow> ('a, 's) fdshp" where
"dfreeze \<alpha> = dclocked (\<lambda>_ \<omega>. \<omega>) \<alpha>"

lemma dfreeze_eq: "dfreeze \<alpha> = dflow (freeze \<alpha>)"
  by (simp add: dfreeze_def freeze_def dclocked_eq)

lemma SHP_starts_freeze: "SHP_starts_time \<alpha> \<Longrightarrow> SHP_starts_time (freeze \<alpha>)"
  unfolding freeze_def by (rule SHP_starts_clocked) simp_all

lemma dproj_dfreeze: "SHP_starts_time \<alpha> \<Longrightarrow> dagree (dproj (dfreeze \<alpha>)) (freeze \<alpha>)"
  unfolding dfreeze_eq by (rule dproj_dflow[OF SHP_starts_freeze])

lemma \<phi>_dproj_dfreeze:
  "SHP_starts_time \<alpha> \<Longrightarrow> P_agree (\<phi> (dest_SHP_time (dproj (dfreeze \<alpha>)))) (\<phi> (dest_SHP_time (freeze \<alpha>)))"
  by (rule \<phi>_agree[OF dproj_dfreeze])

text \<open> The diamond of a frozen program is the old diamond, read at the start outcome (non-negative
  formulas: the embedding counts no undefined time, @{thm [source] dfdia_dflow}). \<close>

lemma dfdia_dfreeze:
  assumes st: "SHP_starts_time \<alpha>" and f0: "0 \<le> f"
  shows "dfdia (dfreeze \<alpha>) (lift_sdl f) = lift_sdl (SdL_fdia_time \<alpha> f)"
proof -
  have "0 \<le> lift_sdl f"
  proof -
    have "0 \<le> app_sdl f k \<omega>" for k \<omega> using sdl_le_app[OF f0] by (simp add: zero_sdl.rep_eq)
    then show ?thesis by (auto simp: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq split_paired_all)
  qed
  then show ?thesis
    unfolding dfreeze_eq by (simp add: dfdia_dflow[OF SHP_starts_freeze[OF st]] fdia_freeze)
qed

lemma \<phi>_freeze_seq:
  "\<phi> (dest_SHP_time (freeze (\<alpha> ;\<^sub>T \<beta>))) = P_seq (\<phi> (dest_SHP_time (freeze \<alpha>))) (\<phi> (dest_SHP_time (freeze \<beta>)))"
  by (simp add: freeze_seq \<phi>_seq)

lemma \<phi>_freeze_cond:
  "\<phi> (dest_SHP_time (freeze (SHP_cond_time b \<alpha> \<beta>))) =
     P_cond (b \<circ> fst) (\<phi> (dest_SHP_time (freeze \<alpha>))) (\<phi> (dest_SHP_time (freeze \<beta>)))"
  by (simp add: freeze_cond \<phi>_cond)

lemma \<phi>_freeze_pow:
  "\<phi> (dest_SHP_time (freeze (SHP_pow_time n \<alpha>))) = P_pow n (\<phi> (dest_SHP_time (freeze \<alpha>)))"
  by (simp add: freeze_pow \<phi>_pow)

lemma \<phi>_freeze_star:
  "\<phi> (dest_SHP_time (freeze (SHP_star_time \<alpha>))) = P_star (\<phi> (dest_SHP_time (freeze \<alpha>)))"
  by (simp add: freeze_star \<phi>_star)

lemma \<phi>_freeze_discrete:
  "\<phi> (dest_SHP_time (freeze (discrete_SHP_time P))) =
     P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k\<omega>. map_option (\<lambda>k'. (k', snd k\<omega>)) (P (fst k\<omega>) (snd k\<omega>))))"
  by (simp add: freeze_discrete \<phi>_discrete_SHP)

text \<open> The old global choice read the uniform @{term "U \<omega>"} of the outcome and continued in
  the same outcome (so two choices on one path used the same draw). With the draw frozen, the
  fresh choice is that conditional, but the guard is the draw consumed by this choice and the
  branch continues with the next outcome @{term "\<delta> \<omega>"}: the branches of two choices read
  different draws. As a trace and as a diamond of frozen branches. \<close>

lemma dfoplus_frozen:
  "dtr (dfoplus V \<delta> p \<alpha> \<beta>) z u =
     (if V (snd z) \<le> p then dtr (ddraw \<delta> ;\<^sub>D \<alpha>) z u else dtr (ddraw \<delta> ;\<^sub>D \<beta>) z u)"
  by (simp add: dfoplus_def dcond.rep_eq)

lemma dfdia_foplus_freeze:
  assumes a: "SHP_starts_time \<alpha>" and b: "SHP_starts_time \<beta>" and f0: "0 \<le> f"
  shows "app_sdl (dfdia (dfoplus V \<delta> p (dfreeze \<alpha>) (dfreeze \<beta>)) (lift_sdl f)) (k, \<omega>) u =
    sup (app_sdl f k \<omega>)
        (if V \<omega> \<le> p then app_sdl (SdL_fdia_time \<alpha> f) k (\<delta> \<omega>) else app_sdl (SdL_fdia_time \<beta> f) k (\<delta> \<omega>))"
  by (simp add: dfdia_foplus dfdia_dfreeze[OF a f0] dfdia_dfreeze[OF b f0])

subsection \<open> The projection is strictly below: @{text "x := 30 ; x := 20"} \<close>

context SdL_Time_example
begin

text \<open> Old semantics: the run @{text "x := 30 ; x := 20"} takes no time, so the old diamond
  sees only its end state, where @{text "x = 20"}. \<close>

lemma old_two_assign:
  "app_sdl (SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> =
     app_sdl f ([x \<leadsto> 20] ([x \<leadsto> 30] k)) \<omega>"
proof -
  have a: "SHP_agree (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]))
      (SHP_assign_time [x \<leadsto> 30] ;\<^sub>T SHP_assign_time [x \<leadsto> 20])"
  proof (rule SHP_agree_trans)
    show "SHP_agree (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) (dproj (dassign [x \<leadsto> 30]) ;\<^sub>T dproj (dassign [x \<leadsto> 20]))"
      using dproj_seq[of "dassign [x \<leadsto> 30]" "dassign [x \<leadsto> 20]"] by (simp add: dagree_eq)
    show "SHP_agree (dproj (dassign [x \<leadsto> 30]) ;\<^sub>T dproj (dassign [x \<leadsto> 20])) (SHP_assign_time [x \<leadsto> 30] ;\<^sub>T SHP_assign_time [x \<leadsto> 20])"
      by (rule SHP_agree_seq) (simp_all add: dassign_def SHP_assign_time_def dproj_discrete[unfolded dagree_eq])
  qed
  have "SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f =
        SdL_fdia_time (SHP_assign_time [x \<leadsto> 30] ;\<^sub>T SHP_assign_time [x \<leadsto> 20]) f"
    by (rule fdia_agree[OF a[folded dagree_eq]])
  moreover have "app_sdl (SdL_fdia_time (discrete_SHP_time (\<lambda>k \<omega>. Some ([x \<leadsto> 20] k))) f) k' \<omega> = app_sdl f ([x \<leadsto> 20] k') \<omega>" for k'
    using fun_cong[OF assign_time[of "[x \<leadsto> 20]" f k', unfolded SHP_assign_time_def]] by simp
  ultimately show ?thesis
    by (simp add: SHP_assign_time_def fdia_seq_discrete)
qed

text \<open> Superdense semantics: the diamond also sees the intermediate state, where
  @{text "x = 30"}. \<close>

lemma new_two_assign_ge:
  "app_sdl f ([x \<leadsto> 30] k) \<omega> \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
  by (simp add: dseq_eq sup_sdl_app dassign le_max_iff_disj)

lemma platzer_strict:
  defines "f \<equiv> SdL_fun (\<lambda>k. max 0 (get\<^bsub>x\<^esub> k))"
  shows "0 \<le> f"
    and "app_sdl (SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> = 20"
    and "30 \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    and "app_sdl (SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega>
       < app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
proof -
  show "0 \<le> f" unfolding f_def
    by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq le_max_iff_disj)
  show old: "app_sdl (SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> = 20"
    unfolding f_def by (simp add: old_two_assign SdL_fun.rep_eq usubst_eval)
  show new: "30 \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    using new_two_assign_ge[of f k \<omega>] unfolding f_def by (simp add: SdL_fun.rep_eq usubst_eval)
  show "app_sdl (SdL_fdia_time (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega>
       < app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    unfolding old by (rule order_less_le_trans[OF _ new]) simp
qed

end

end

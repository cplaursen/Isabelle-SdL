theory SdL_Dense_Platzer
  imports SdL_Platzer_Equiv SdL_example SHP_Dense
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

lemma \<phi>_agree: "dagree a b \<Longrightarrow> P_agree (\<phi> (dest_SHP a)) (\<phi> (dest_SHP b))"
  unfolding P_agree_def dagree_def \<phi>_def
proof (intro allI conjI impI)
  assume ag: "\<forall>k \<omega>. SHP_time a k \<omega> = SHP_time b k \<omega> \<and>
    (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time a k \<omega> \<longrightarrow> SHP_process a k t \<omega> = SHP_process b k t \<omega>)"
  fix Z \<omega>
  show "snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega> =
        snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP b k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega>"
    using ag by (cases "Z \<omega>") (simp_all add: SHP_time.rep_eq)
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> snd (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) \<omega>"
  then show "fst (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP a k \<omega> in
            (\<lambda>t \<omega>. fst (v \<omega>) t, \<lambda>\<omega>. snd (v \<omega>))) t \<omega> =
        fst (let v = \<lambda>\<omega>. case Z \<omega> of None \<Rightarrow> (\<lambda>_. None, 0) | Some k \<Rightarrow> dest_SHP b k \<omega> in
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
  "P_agree (\<phi> (dest_SHP (dproj (ddiscrete P))))
     (P_discrete (\<lambda>Z \<omega>. Option.bind (Z \<omega>) (\<lambda>k. P k \<omega>)))"
  using \<phi>_agree[OF dproj_discrete[of P]] by (simp add: \<phi>_discrete_SHP)

lemma \<phi>_dproj_test: "P_agree (\<phi> (dest_SHP (dproj (dtest H)))) (P_test H)"
  using \<phi>_agree[OF dproj_test[of H]] by (simp add: \<phi>_test)

lemma \<phi>_dproj_assign: "P_agree (\<phi> (dest_SHP (dproj (dassign \<sigma>)))) (P_assign \<sigma>)"
  using \<phi>_agree[OF dproj_discrete[of "\<lambda>k \<omega>. Some (\<sigma> k)"]]
  by (simp add: dassign_def SHP_assign_def[symmetric] \<phi>_assign)

lemma \<phi>_dproj_rand_assign:
  "P_agree (\<phi> (dest_SHP (dproj (drand_assign l X)))) (P_rand_assign l X)"
  using \<phi>_agree[OF dproj_discrete[of "\<lambda>k \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>))"]]
  by (simp add: drand_assign_def SHP_rand_assign_def[symmetric] \<phi>_rand_assign)

lemma \<phi>_dproj_seq:
  "P_agree (\<phi> (dest_SHP (dproj (\<alpha> ;\<^sub>D \<beta>))))
     (P_seq (\<phi> (dest_SHP (dproj \<alpha>))) (\<phi> (dest_SHP (dproj \<beta>))))"
  using \<phi>_agree[OF dproj_seq[of \<alpha> \<beta>]] by (simp add: \<phi>_seq)

lemma \<phi>_dproj_cond:
  "\<phi> (dest_SHP (dproj (dcond b \<alpha> \<beta>))) =
     P_cond b (\<phi> (dest_SHP (dproj \<alpha>))) (\<phi> (dest_SHP (dproj \<beta>)))"
  by (simp add: dproj_cond \<phi>_cond)

lemma \<phi>_dproj_pow:
  "P_agree (\<phi> (dest_SHP (dproj (dpow n \<alpha>)))) (P_pow n (\<phi> (dest_SHP (dproj \<alpha>))))"
  using \<phi>_agree[OF dagree_pow[of n \<alpha>]] by (simp add: \<phi>_pow)

lemma \<phi>_dproj_star:
  assumes "\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>"
  shows "P_agree (\<phi> (dest_SHP (dproj (dstar \<alpha>))))
     (\<phi> (dest_SHP (SHP_star (dproj \<alpha>))))"
  by (rule \<phi>_agree[OF dproj_star[OF assms]])

lemma \<phi>_dproj_dflow:
  "SHP_starts \<alpha> \<Longrightarrow> P_agree (\<phi> (dest_SHP (dproj (dflow \<alpha>)))) (\<phi> (dest_SHP \<alpha>))"
  by (rule \<phi>_agree[OF dproj_dflow])

subsection \<open> Diamonds \<close>

text \<open> The old diamond does not see the difference between agreeing programs, so the old
  rules for sequencing, conditionals and powers apply to the projections. \<close>

lemma fdia_agree: "dagree a b \<Longrightarrow> SdL_fdia a f = SdL_fdia b f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume ag: "dagree a b"
  have p: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> snd (dest_SHP b k \<omega>) \<Longrightarrow> fst (dest_SHP a k \<omega>) t = fst (dest_SHP b k \<omega>) t"
    using ag unfolding dagree_def by (auto simp: SHP_time.rep_eq SHP_process.rep_eq fun_eq_iff)
  have s: "snd (dest_SHP a k \<omega>) = snd (dest_SHP b k \<omega>)"
    using ag unfolding dagree_def by (auto simp: SHP_time.rep_eq fun_eq_iff)
  show "app_sdl (SdL_fdia a f) k \<omega> = app_sdl (SdL_fdia b f) k \<omega>"
    unfolding fdia_app s
    apply (rule arg_cong[where f=Sup])
    apply (auto simp: p)
    subgoal for t by (rule exI[of _ t]) (simp add: p)
    done
qed

lemma fdia_dproj_seq: "SdL_fdia (dproj (\<alpha> ;\<^sub>D \<beta>)) f = SdL_fdia (dproj \<alpha> ; dproj \<beta>) f"
  by (rule fdia_agree[OF dproj_seq])

lemma fdia_dproj_cond:
  "SdL_fdia (dproj (dcond b \<alpha> \<beta>)) f = SdL_fdia (SHP_cond b (dproj \<alpha>) (dproj \<beta>)) f"
  by (simp add: dproj_cond)

lemma fdia_dproj_pow: "SdL_fdia (dproj (dpow n \<alpha>)) f = SdL_fdia (SHP_pow n (dproj \<alpha>)) f"
  by (rule fdia_agree[OF dagree_pow])

text \<open> Platzer's diamond of the projection is the old diamond of @{text "dproj \<alpha>"}
  (@{thm [source] \<xi>_fdia}); it is below the superdense diamond for non-negative formulas
  (@{thm [source] dproj_le}), since the old diamond only sees the last micro-step at each time
  and counts undefined times as 0. \<close>

lemma platzer_fdia_le:
  assumes "0 \<le> f"
  shows "P_fdia (\<phi> (dest_SHP (dproj \<alpha>))) (\<xi> (app_sdl f)) Z \<omega> \<le> \<xi> (app_sdl (dfdia \<alpha> f)) Z \<omega>"
proof -
  have "P_fdia (\<phi> (dest_SHP (dproj \<alpha>))) (\<xi> (app_sdl f)) Z \<omega>
      = \<xi> (app_sdl (SdL_fdia (dproj \<alpha>) f)) Z \<omega>"
    by (simp add: \<xi>_fdia)
  also have "\<dots> \<le> \<xi> (app_sdl (dfdia \<alpha> f)) Z \<omega>"
    using \<xi>_less_eq[of "SdL_fdia (dproj \<alpha>) f" "dfdia \<alpha> f"] dproj_le[OF assms] by blast
  finally show ?thesis .
qed

subsection \<open> The projection is strictly below: @{text "x := 30 ; x := 20"} \<close>

context SdL_example
begin

text \<open> Old semantics: the run @{text "x := 30 ; x := 20"} takes no time, so the old diamond
  sees only its end state, where @{text "x = 20"}. \<close>

lemma old_two_assign:
  "app_sdl (SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> =
     app_sdl f ([x \<leadsto> 20] ([x \<leadsto> 30] k)) \<omega>"
proof -
  have a: "SHP_agree (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]))
      (SHP_assign [x \<leadsto> 30] ; SHP_assign [x \<leadsto> 20])"
  proof (rule SHP_agree_trans)
    show "SHP_agree (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) (dproj (dassign [x \<leadsto> 30]) ; dproj (dassign [x \<leadsto> 20]))"
      using dproj_seq[of "dassign [x \<leadsto> 30]" "dassign [x \<leadsto> 20]"] by (simp add: dagree_eq)
    show "SHP_agree (dproj (dassign [x \<leadsto> 30]) ; dproj (dassign [x \<leadsto> 20])) (SHP_assign [x \<leadsto> 30] ; SHP_assign [x \<leadsto> 20])"
      by (rule SHP_agree_seq) (simp_all add: dassign_def SHP_assign_def dproj_discrete[unfolded dagree_eq])
  qed
  have "SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f =
        SdL_fdia (SHP_assign [x \<leadsto> 30] ; SHP_assign [x \<leadsto> 20]) f"
    by (rule fdia_agree[OF a[folded dagree_eq]])
  moreover have "app_sdl (SdL_fdia (discrete_SHP (\<lambda>k \<omega>. Some ([x \<leadsto> 20] k))) f) k' \<omega> = app_sdl f ([x \<leadsto> 20] k') \<omega>" for k'
    using fun_cong[OF assign[of "[x \<leadsto> 20]" f k', unfolded SHP_assign_def]] by simp
  ultimately show ?thesis
    by (simp add: SHP_assign_def fdia_seq_discrete)
qed

text \<open> Superdense semantics: the diamond also sees the intermediate state, where
  @{text "x = 30"}. \<close>

lemma new_two_assign_ge:
  "app_sdl f ([x \<leadsto> 30] k) \<omega> \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
  by (simp add: dseq_eq sup_sdl_app dassign le_max_iff_disj)

lemma platzer_strict:
  defines "f \<equiv> SdL_fun (\<lambda>k. max 0 (get\<^bsub>x\<^esub> k))"
  shows "0 \<le> f"
    and "app_sdl (SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> = 20"
    and "30 \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    and "app_sdl (SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega>
       < app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
proof -
  show "0 \<le> f" unfolding f_def
    by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq le_max_iff_disj)
  show old: "app_sdl (SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega> = 20"
    unfolding f_def by (simp add: old_two_assign SdL_fun.rep_eq usubst_eval)
  show new: "30 \<le> app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    using new_two_assign_ge[of f k \<omega>] unfolding f_def by (simp add: SdL_fun.rep_eq usubst_eval)
  show "app_sdl (SdL_fdia (dproj (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20])) f) k \<omega>
       < app_sdl (dfdia (dassign [x \<leadsto> 30] ;\<^sub>D dassign [x \<leadsto> 20]) f) k \<omega>"
    unfolding old by (rule order_less_le_trans[OF _ new]) simp
qed

end

end

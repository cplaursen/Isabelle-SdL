theory SdL_Dense_box
  imports SdL_Dense_SDE
begin

section \<open> Boxes by duality for superdense programs \<close>

text \<open> PLAN.md, step 7.6b. Not in ROOT. The boxes are not new semantic primitives: they are
  the duals of the diamond @{const dfdia} and of the end modality @{const dfend} under
  the pointwise negation of formulas. So every rule below is derived from the diamond rules
  (@{thm [source] dmon}, @{thm [source] dseq_eq}, @{thm [source] dind}, @{text ddiff}).

  The box @{text "[\<alpha>] f"} is the infimum of @{text f} over the states the run visits (always
  including the initial one). The final-state box is the partial-correctness form: @{text f}
  in the end state, and top if the run does not end. \<close>

subsection \<open> Definitions \<close>

definition dfbox :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfbox \<alpha> f = - dfdia \<alpha> (- f)"

definition dfend_box :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfend_box \<alpha> f = - dfend \<alpha> (- f)"

lemma uminus_app: "app_sdl (- f) k \<omega> = - app_sdl f k \<omega>"
  by (simp add: uminus_sdl.rep_eq)

lemma inf_sdl_app: "app_sdl ((f :: ('a, 'b) sdl) \<sqinter> g) Z \<omega> = inf (app_sdl f Z \<omega>) (app_sdl g Z \<omega>)"
  by (simp add: inf_sdl.rep_eq min_def inf_ereal_def)

lemma uminus_uminus_sdl [simp]: "- (- (f :: ('a, 's) sdl)) = f"
  by (rule app_sdl_inject[THEN iffD1]) (simp add: fun_eq_iff uminus_app)

lemma uminus_sdl_le_iff: "(- (f :: ('a, 's) sdl) \<le> - g) \<longleftrightarrow> g \<le> f"
  by (auto simp: less_eq_sdl.rep_eq uminus_sdl.rep_eq le_fun_def)

lemma uminus_le_iff: "(- (f :: ('a, 's) sdl) \<le> g) \<longleftrightarrow> - g \<le> f"
  by (auto simp: less_eq_sdl.rep_eq uminus_sdl.rep_eq le_fun_def ereal_uminus_le_reorder)

lemma ereal_uminus_sup: "- sup (a :: ereal) b = inf (- a) (- b)"
  by (auto simp: sup_ereal_def inf_ereal_def max_def min_def ereal_uminus_le_reorder)

lemma ereal_uminus_max: "- max (a :: ereal) b = min (- a) (- b)"
  by (auto simp: max_def min_def ereal_uminus_le_reorder)

lemma dfdia_neg_app: "app_sdl (dfdia \<alpha> (- f)) k \<omega> = - app_sdl (dfbox \<alpha> f) k \<omega>"
  by (simp add: dfbox_def uminus_app)

lemma le_uminus_iff: "((f :: ('a, 's) sdl) \<le> - g) \<longleftrightarrow> g \<le> - f"
  by (metis uminus_uminus_sdl uminus_sdl_le_iff)

lemma dfbox_app: "app_sdl (dfbox \<alpha> f) k \<omega> = (\<Sqinter>v \<in> tr_states (dtr \<alpha> k \<omega>). app_sdl f v \<omega>)"
  by (simp add: dfbox_def uminus_app dfdia_app ereal_SUP_uminus_eq[symmetric] ereal_uminus_eq_reorder)

lemma dfend_box_app:
  "app_sdl (dfend_box \<alpha> f) k \<omega> = (case tr_fin (dtr \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<top>)"
  by (cases "tr_fin (dtr \<alpha> k \<omega>)")
     (simp_all add: dfend_box_def uminus_app dfend_app top_ereal_def bot_ereal_def)

subsection \<open> Duality \<close>

lemma dfdia_dual: "dfdia \<alpha> f = - dfbox \<alpha> (- f)"
  by (simp add: dfbox_def)

lemma dfend_dual: "dfend \<alpha> f = - dfend_box \<alpha> (- f)"
  by (simp add: dfend_box_def)

lemma dfbox_dual: "dfbox \<alpha> f = - dfdia \<alpha> (- f)"
  by (simp add: dfbox_def)

lemma dfend_box_dual: "dfend_box \<alpha> f = - dfend \<alpha> (- f)"
  by (simp add: dfend_box_def)

subsection \<open> Basic rules \<close>

text \<open> The box is below the formula, since the initial state is visited. \<close>

lemma dfbox_le: "dfbox \<alpha> f \<le> f"
  unfolding dfbox_def by (rule iffD1[OF uminus_le_iff dfdia_ge])

lemma dfbox_mono: "f \<le> g \<Longrightarrow> dfbox \<alpha> f \<le> dfbox \<alpha> g"
  unfolding dfbox_def using dmon[of "- g" "- f" \<alpha>] by (simp add: uminus_sdl_le_iff)

lemma dfend_box_mono: "f \<le> g \<Longrightarrow> dfend_box \<alpha> f \<le> dfend_box \<alpha> g"
  unfolding dfend_box_def using dmon_end[of "- g" "- f" \<alpha>] by (simp add: uminus_sdl_le_iff)

text \<open> The end box is above the box (partial against total correctness). \<close>

lemma dfbox_le_end_box: "dfbox \<alpha> f \<le> dfend_box \<alpha> f"
  unfolding dfbox_def dfend_box_def using dfend_le[of \<alpha> "- f"] by (simp add: uminus_sdl_le_iff)

subsection \<open> Sequence \<close>

lemma dfbox_seq: "dfbox (\<alpha> ;\<^sub>D \<beta>) f = dfbox \<alpha> f \<sqinter> dfend_box \<alpha> (dfbox \<beta> f)"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "app_sdl (dfbox (\<alpha> ;\<^sub>D \<beta>) f) k \<omega> = app_sdl (dfbox \<alpha> f \<sqinter> dfend_box \<alpha> (dfbox \<beta> f)) k \<omega>"
    by (cases "tr_fin (dtr \<alpha> k \<omega>)")
       (simp_all add: dfbox_def[of "\<alpha> ;\<^sub>D \<beta>"] inf_sdl_app uminus_app dseq_eq sup_sdl_app dfend_box_app dfend_app
          dfdia_neg_app bot_ereal_def top_ereal_def ereal_uminus_max ereal_uminus_sup)
qed

lemma dfend_box_seq: "dfend_box (\<alpha> ;\<^sub>D \<beta>) f = dfend_box \<alpha> (dfend_box \<beta> f)"
  unfolding dfend_box_def by (simp add: dfend_seq[symmetric]) 

subsection \<open> Tests, assignments, conditionals \<close>

lemma dfbox_test: "dfbox (dtest H) f = f"
  by (simp add: dfbox_def dtest)

lemma dfend_box_test: "app_sdl (dfend_box (dtest H) f) k \<omega> = (if H k then app_sdl f k \<omega> else \<top>)"
  by (simp add: dfend_box_def uminus_app dfend_test bot_ereal_def top_ereal_def)

lemma dfbox_discrete:
  "app_sdl (dfbox (ddiscrete P) f) k \<omega> =
   inf (app_sdl f k \<omega>) (case P k \<omega> of None \<Rightarrow> \<top> | Some k' \<Rightarrow> app_sdl f k' \<omega>)"
  by (cases "P k \<omega>")
     (simp_all add: dfbox_def uminus_app dfdia_discrete bot_ereal_def top_ereal_def ereal_uminus_sup ereal_uminus_max)

lemma dfbox_assign: "app_sdl (dfbox (dassign \<sigma>) f) k \<omega> = inf (app_sdl f k \<omega>) (app_sdl f (\<sigma> k) \<omega>)"
  by (simp add: dfbox_def uminus_app dassign ereal_uminus_sup ereal_uminus_max)

lemma dfend_box_assign: "app_sdl (dfend_box (dassign \<sigma>) f) k \<omega> = app_sdl f (\<sigma> k) \<omega>"
  by (simp add: dfend_box_def uminus_app dfend_assign)

lemma dfbox_cond: "app_sdl (dfbox (dcond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (dfbox \<alpha> f) k \<omega> else app_sdl (dfbox \<beta> f) k \<omega>)"
  by (simp add: dfbox_def uminus_app dcond)

lemma dfend_box_cond: "app_sdl (dfend_box (dcond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (dfend_box \<alpha> f) k \<omega> else app_sdl (dfend_box \<beta> f) k \<omega>)"
  by (simp add: dfend_box_app dcond.rep_eq)

subsection \<open> Iteration \<close>

lemma dfbox_pow_Suc:
  "dfbox (dpow (Suc n) \<alpha>) f = dfbox (dpow n \<alpha>) f \<sqinter> dfend_box (dpow n \<alpha>) (dfbox \<alpha> f)"
  by (simp add: dfbox_seq)

lemma dfbox_pow_antimono: "m \<le> n \<Longrightarrow> dfbox (dpow n \<alpha>) f \<le> dfbox (dpow m \<alpha>) f"
  by (rule SdL_leqI) (auto simp: dfbox_app intro!: INF_superset_mono dest: states_pow_mono)

lemma dfbox_pow_inv: "g \<le> dfbox \<alpha> g \<Longrightarrow> g \<le> dfbox (dpow n \<alpha>) g"
  unfolding dfbox_def by (rule iffD1[OF le_uminus_iff, OF dfdia_pow[OF iffD1[OF le_uminus_iff]]])

lemma dfbox_star: "app_sdl (dfbox (dstar \<alpha>) f) k \<omega> = (\<Sqinter>n. app_sdl (dfbox (dpow n \<alpha>) f) k \<omega>)"
  by (simp add: dfbox_def uminus_app dfdia_star_SUP ereal_INF_uminus_eq)

text \<open> Invariant rule, from @{thm [source] dind}. No sign condition. \<close>

lemma dfbox_ind: "g \<le> dfbox \<alpha> g \<Longrightarrow> g \<le> dfbox (dstar \<alpha>) g"
  unfolding dfbox_def by (rule iffD1[OF le_uminus_iff, OF dind[OF iffD1[OF le_uminus_iff]]])

subsection \<open> Measurability \<close>

context sdl_space
begin

lemma sdl_measurable_uminus: "sdl_measurable f \<Longrightarrow> sdl_measurable (- f)"
  unfolding sdl_measurable_def by (simp add: uminus_app split_beta' borel_measurable_uminus)

text \<open> The box is measurable when the diamond of the negated formula is. The side conditions
  are those of @{text dfdia_sdl_measurable} for @{text "- f"}. \<close>

lemma dfbox_sdl_measurable:
  assumes "dshp_measurable \<alpha>" "sdl_measurable (- f)" "dshp_rcont \<alpha> (- f)"
  shows "sdl_measurable (dfbox \<alpha> f)"
  unfolding dfbox_def by (rule sdl_measurable_uminus[OF dfdia_sdl_measurable[OF assms]])

lemma dfbox_borel_measurable:
  assumes "dshp_measurable \<alpha>" "sdl_measurable (- f)" "dshp_rcont \<alpha> (- f)" "k \<in> space S"
  shows "(\<lambda>\<omega>. app_sdl (dfbox \<alpha> f) k \<omega>) \<in> borel_measurable M"
  unfolding dfbox_def using dfdia_borel_measurable[OF assms] by (simp add: uminus_app)

end

subsection \<open> The box form of the differential rule \<close>

text \<open> Safety statements. The premises are those of @{text ddiff}, plus the measurability of the
  bad event (for a measurable run it follows from @{text dfbox_borel_measurable}),
  which turns the upper bound on the bad event into a lower bound on its complement. The
  box of @{text "- \<phi>"} is the negated diamond of @{text \<phi>}, so its value exceeds @{text "- k"}
  exactly when no visited state reaches @{text k}. \<close>

context sdl_brownian
begin

text \<open> Generic versions, for any program started in its initial state whose Ville property holds at the
  end state of the prefix. \<close>

theorem dbox_diff_gen:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
    by (rule ddiff_gen[OF st va k0 bd fnn0 de])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

theorem dbox_diff_safe_gen:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v)"
proof -
  have sub: "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>}
      \<subseteq> {\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v}"
  proof
    fix \<omega> assume om: "\<omega> \<in> {\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>}"
    then have oM: "\<omega> \<in> space M"
      and w: "- ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>" by simp_all
    have "\<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v"
    proof (rule ballI, rule ccontr)
      fix v assume v: "v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>)" "\<not> safe v"
      have "app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega> \<le> - ereal (\<phi> v)"
      proof -
        have e: "app_sdl (- SdL_fun \<phi>) v \<omega> = - ereal (\<phi> v)" by (simp add: uminus_app SdL_fun.rep_eq)
        show ?thesis unfolding dfbox_app using INF_lower[OF v(1), of "\<lambda>v. app_sdl (- SdL_fun \<phi>) v \<omega>"] e by simp
      qed
      then have "ereal (- k) < ereal (- \<phi> v)" using w by (metis less_le_trans uminus_ereal.simps(1))
      with unsafe[OF v(2)] show False by simp
    qed
    then show "\<omega> \<in> {\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v}" using oM by simp
  qed
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have "\<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>)
      \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dflow \<beta>) Z \<omega>). safe v)"
    by (rule finite_measure.finite_measure_mono[OF fm sub evs])
  moreover have "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>)"
    by (rule dbox_diff_gen[OF st va k0 bd fnn0 de ev])
  ultimately show ?thesis by linarith
qed

theorem dbox_diff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
    by (rule ddiff[OF assms(1-9)])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

text \<open> Safety: if every state with @{text "\<not> safe"} has @{text "\<phi> \<ge> k"}, then with probability at
  least @{text "1 - p"} every state the run visits is safe. \<close>

theorem dbox_diff_safe:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v)"
proof -
  have sub: "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>}
      \<subseteq> {\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v}"
  proof
    fix \<omega> assume om: "\<omega> \<in> {\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>}"
    then have oM: "\<omega> \<in> space M"
      and w: "- ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>" by simp_all
    have "\<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v"
    proof (rule ballI, rule ccontr)
      fix v assume v: "v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>)" "\<not> safe v"
      have "app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega> \<le> - ereal (\<phi> v)"
      proof -
        have e: "app_sdl (- SdL_fun \<phi>) v \<omega> = - ereal (\<phi> v)" by (simp add: uminus_app SdL_fun.rep_eq)
        show ?thesis unfolding dfbox_app using INF_lower[OF v(1), of "\<lambda>v. app_sdl (- SdL_fun \<phi>) v \<omega>"] e by simp
      qed
      then have "ereal (- k) < ereal (- \<phi> v)" using w by (metis less_le_trans uminus_ereal.simps(1))
      with unsafe[OF v(2)] show False by simp
    qed
    then show "\<omega> \<in> {\<omega>\<in>space M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v}" using oM by simp
  qed
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have "\<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)
      \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (dtr (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) Z \<omega>). safe v)"
    by (rule finite_measure.finite_measure_mono[OF fm sub evs])
  moreover have "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ;\<^sub>D dSDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
    by (rule dbox_diff[OF assms(1-8) _ ev]) (rule assms(9))
  ultimately show ?thesis by linarith
qed

end

end

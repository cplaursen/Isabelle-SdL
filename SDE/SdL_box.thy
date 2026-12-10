theory SdL_box
  imports SdL_SDE_Trace
begin

section \<open> Boxes by duality for superdense programs \<close>

text \<open> The boxes are not new semantic primitives: they are
  the duals of the diamond @{const SdL_fdia} and of the end modality @{const dfend} under
  the pointwise negation of formulas. So every rule below is derived from the diamond rules
  (@{thm [source] mon}, @{thm [source] seq_eq}, @{thm [source] ind}, @{text ddiff}).

  The box @{text "[\<alpha>] f"} is the infimum of @{text f} over the states the run visits (always
  including the initial one). The final-state box is the partial-correctness form: @{text f}
  in the end state, and top if the run does not end. \<close>

subsection \<open> Definitions \<close>

definition dfbox :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfbox \<alpha> f = - SdL_fdia \<alpha> (- f)"

definition dfend_box :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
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

lemma dfdia_neg_app: "app_sdl (SdL_fdia \<alpha> (- f)) k \<omega> = - app_sdl (dfbox \<alpha> f) k \<omega>"
  by (simp add: dfbox_def uminus_app)

lemma le_uminus_iff: "((f :: ('a, 's) sdl) \<le> - g) \<longleftrightarrow> g \<le> - f"
  by (metis uminus_uminus_sdl uminus_sdl_le_iff)

lemma dfbox_app: "app_sdl (dfbox \<alpha> f) k \<omega> = (\<Sqinter>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega>)"
  by (simp add: dfbox_def uminus_app dfdia_app ereal_SUP_uminus_eq[symmetric] ereal_uminus_eq_reorder)

lemma dfend_box_app:
  "app_sdl (dfend_box \<alpha> f) k \<omega> = (case tr_fin (SHP_trace \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<top>)"
  by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
     (simp_all add: dfend_box_def uminus_app dfend_app top_ereal_def bot_ereal_def)

subsection \<open> Duality \<close>

lemma dfdia_dual: "SdL_fdia \<alpha> f = - dfbox \<alpha> (- f)"
  by (simp add: dfbox_def)

lemma dfend_dual: "dfend \<alpha> f = - dfend_box \<alpha> (- f)"
  by (simp add: dfend_box_def)

lemma dfbox_dual: "dfbox \<alpha> f = - SdL_fdia \<alpha> (- f)"
  by (simp add: dfbox_def)

lemma dfend_box_dual: "dfend_box \<alpha> f = - dfend \<alpha> (- f)"
  by (simp add: dfend_box_def)

subsection \<open> Basic rules \<close>

text \<open> The box is below the formula, since the initial state is visited. \<close>

lemma dfbox_le: "dfbox \<alpha> f \<le> f"
  unfolding dfbox_def by (rule iffD1[OF uminus_le_iff dfdia_ge])

lemma dfbox_mono: "f \<le> g \<Longrightarrow> dfbox \<alpha> f \<le> dfbox \<alpha> g"
  unfolding dfbox_def using mon[of "- g" "- f" \<alpha>] by (simp add: uminus_sdl_le_iff)

lemma dfend_box_mono: "f \<le> g \<Longrightarrow> dfend_box \<alpha> f \<le> dfend_box \<alpha> g"
  unfolding dfend_box_def using dmon_end[of "- g" "- f" \<alpha>] by (simp add: uminus_sdl_le_iff)

text \<open> The end box is above the box (partial against total correctness). \<close>

lemma dfbox_le_end_box: "dfbox \<alpha> f \<le> dfend_box \<alpha> f"
  unfolding dfbox_def dfend_box_def using dfend_le[of \<alpha> "- f"] by (simp add: uminus_sdl_le_iff)

subsection \<open> Sequence \<close>

lemma dfbox_seq: "dfbox (\<alpha> ; \<beta>) f = dfbox \<alpha> f \<sqinter> dfend_box \<alpha> (dfbox \<beta> f)"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "app_sdl (dfbox (\<alpha> ; \<beta>) f) k \<omega> = app_sdl (dfbox \<alpha> f \<sqinter> dfend_box \<alpha> (dfbox \<beta> f)) k \<omega>"
    by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
       (simp_all add: dfbox_def[of "\<alpha> ; \<beta>"] inf_sdl_app uminus_app seq_eq sup_sdl_app dfend_box_app dfend_app
          dfdia_neg_app bot_ereal_def top_ereal_def ereal_uminus_max ereal_uminus_sup)
qed

lemma dfend_box_seq: "dfend_box (\<alpha> ; \<beta>) f = dfend_box \<alpha> (dfend_box \<beta> f)"
  unfolding dfend_box_def by (simp add: dfend_seq[symmetric]) 

subsection \<open> Tests, assignments, conditionals \<close>

lemma dfbox_test: "dfbox (SHP_test H) f = f"
  by (simp add: dfbox_def test)

lemma dfend_box_test: "app_sdl (dfend_box (SHP_test H) f) k \<omega> = (if H k then app_sdl f k \<omega> else \<top>)"
  by (simp add: dfend_box_def uminus_app dfend_test bot_ereal_def top_ereal_def)

lemma dfbox_discrete:
  "app_sdl (dfbox (discrete_SHP P) f) k \<omega> =
   inf (app_sdl f k \<omega>) (case P k \<omega> of None \<Rightarrow> \<top> | Some k' \<Rightarrow> app_sdl f k' \<omega>)"
  by (cases "P k \<omega>")
     (simp_all add: dfbox_def uminus_app dfdia_discrete bot_ereal_def top_ereal_def ereal_uminus_sup ereal_uminus_max)

lemma dfbox_assign: "app_sdl (dfbox (SHP_assign \<sigma>) f) k \<omega> = inf (app_sdl f k \<omega>) (app_sdl f (\<sigma> k) \<omega>)"
  by (simp add: dfbox_def uminus_app assign ereal_uminus_sup ereal_uminus_max)

lemma dfend_box_assign: "app_sdl (dfend_box (SHP_assign \<sigma>) f) k \<omega> = app_sdl f (\<sigma> k) \<omega>"
  by (simp add: dfend_box_def uminus_app dfend_assign)

lemma dfbox_cond: "app_sdl (dfbox (SHP_cond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (dfbox \<alpha> f) k \<omega> else app_sdl (dfbox \<beta> f) k \<omega>)"
  by (simp add: dfbox_def uminus_app dcond)

lemma dfend_box_cond: "app_sdl (dfend_box (SHP_cond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (dfend_box \<alpha> f) k \<omega> else app_sdl (dfend_box \<beta> f) k \<omega>)"
  by (simp add: dfend_box_app SHP_cond.rep_eq)

subsection \<open> Iteration \<close>

lemma dfbox_pow_Suc:
  "dfbox (SHP_pow (Suc n) \<alpha>) f = dfbox (SHP_pow n \<alpha>) f \<sqinter> dfend_box (SHP_pow n \<alpha>) (dfbox \<alpha> f)"
  by (simp add: dfbox_seq)

lemma dfbox_pow_antimono: "m \<le> n \<Longrightarrow> dfbox (SHP_pow n \<alpha>) f \<le> dfbox (SHP_pow m \<alpha>) f"
  by (rule SdL_leqI) (auto simp: dfbox_app intro!: INF_superset_mono dest: states_pow_mono)

lemma dfbox_pow_inv: "g \<le> dfbox \<alpha> g \<Longrightarrow> g \<le> dfbox (SHP_pow n \<alpha>) g"
  unfolding dfbox_def by (rule iffD1[OF le_uminus_iff, OF dfdia_pow[OF iffD1[OF le_uminus_iff]]])

lemma dfbox_star: "app_sdl (dfbox (SHP_star \<alpha>) f) k \<omega> = (\<Sqinter>n. app_sdl (dfbox (SHP_pow n \<alpha>) f) k \<omega>)"
  by (simp add: dfbox_def uminus_app dfdia_star_SUP ereal_INF_uminus_eq)

text \<open> Invariant rule, from @{thm [source] ind}. No sign condition. \<close>

lemma dfbox_ind: "g \<le> dfbox \<alpha> g \<Longrightarrow> g \<le> dfbox (SHP_star \<alpha>) g"
  unfolding dfbox_def by (rule iffD1[OF le_uminus_iff, OF ind[OF iffD1[OF le_uminus_iff]]])

subsection \<open> Measurability \<close>

context sdl_space
begin

lemma sdl_measurable_uminus: "sdl_measurable f \<Longrightarrow> sdl_measurable (- f)"
  unfolding sdl_measurable_def by (simp add: uminus_app split_beta' borel_measurable_uminus)

text \<open> The box is measurable when the diamond of the negated formula is. The side conditions
  are those of @{text dfdia_sdl_measurable} for @{text "- f"}. \<close>

lemma dfbox_sdl_measurable:
  assumes "shp_measurable \<alpha>" "sdl_measurable (- f)" "shp_rcont \<alpha> (- f)"
  shows "sdl_measurable (dfbox \<alpha> f)"
  unfolding dfbox_def by (rule sdl_measurable_uminus[OF dfdia_sdl_measurable[OF assms]])

lemma dfbox_borel_measurable:
  assumes "shp_measurable \<alpha>" "sdl_measurable (- f)" "shp_rcont \<alpha> (- f)" "k \<in> space S"
  shows "(\<lambda>\<omega>. app_sdl (dfbox \<alpha> f) k \<omega>) \<in> borel_measurable M"
  unfolding dfbox_def using dfdia_borel_measurable[OF assms] by (simp add: uminus_app)

text \<open> A safe set that is a sublevel set @{text "f \<le> c"} of a measurable formula that is right-continuous
  along the program is a measurable event. \<close>

lemma dfdia_sublevel_sets:
  assumes "shp_measurable \<alpha>" "sdl_measurable f" "shp_rcont \<alpha> f" "k \<in> space S"
  shows "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega> \<le> c} \<in> sets M"
proof -
  have "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega> \<le> c}
      = {\<omega>\<in>space M. app_sdl (SdL_fdia \<alpha> f) k \<omega> \<le> c}"
    by (auto simp: dfdia_app SUP_le_iff)
  also have "\<dots> \<in> sets M"
    using dfdia_borel_measurable[OF assms] by measurable
  finally show ?thesis .
qed

end

subsection \<open> The box form of the differential rule \<close>

text \<open> Safety statements. The premises are those of @{text ddiff}, plus the measurability of the
  bad event (for a measurable run it follows from @{text dfbox_borel_measurable}),
  which turns the upper bound on the bad event into a lower bound on its complement. The
  box of @{text "- \<phi>"} is the negated diamond of @{text \<phi>}, so its value exceeds @{text "- k"}
  exactly when no visited state reaches @{text k}.

  The @{text "_inner"} forms need no measurability premise at all: they give a measurable event of
  probability at least @{text "1 - p"} on which the statement holds, taking the complement of the
  measurable cover of the bad event from @{text ddiff_gen_cover}. The probability forms follow
  from them when the event itself is measurable, by monotonicity (@{text prob_inner_le}). The
  safety rules (@{text dbox_diff_safe_gen} and @{text dbox_diff_safe}) need only the measurability
  of the event that every visited state is safe. \<close>

lemma (in prob_space) prob_inner_le:
  assumes A: "A \<in> sets M" and AQ: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> Q \<omega>" and Q: "{\<omega>\<in>space M. Q \<omega>} \<in> sets M"
  shows "measure M A \<le> \<P>(\<omega> in M. Q \<omega>)"
  by (rule finite_measure_mono[OF _ Q]) (use AQ sets.sets_into_space[OF A] in blast)

context sdl_filtered
begin

text \<open> Generic versions, for any program started in its initial state whose Ville property holds at the
  end state of the prefix. \<close>

theorem dbox_diff_gen:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
    by (rule ddiff_gen[OF st va k0 bd fnn0 de])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ; dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

theorem dbox_diff_safe_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v)"
proof -
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "measure M B \<le> p"
    using ddiff_gen_cover[OF st va k0 bd fnn0] de by (metis (no_types, lifting))
  have "1 - p \<le> measure M (space M - B)"
    using prob_space.prob_compl[OF sdl_prob_space B(1)] B(3) by simp
  moreover have "\<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v" if \<omega>: "\<omega> \<in> space M - B" for \<omega>
  proof (rule ballI, rule ccontr)
    fix v assume v: "v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>)" "\<not> safe v"
    have "ereal k \<le> ereal (\<phi> v)" using unsafe[OF v(2)] by simp
    also have "\<dots> \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>"
      unfolding dfdia_app using SUP_upper[OF v(1), of "\<lambda>v. app_sdl (SdL_fun \<phi>) v \<omega>"]
      by (simp add: SdL_fun.rep_eq)
    finally show False using \<omega> B(2) by blast
  qed
  ultimately show ?thesis using B(1) by (intro bexI[of _ "space M - B"]) auto
qed

theorem dbox_diff_gen_inner:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. - ereal k < app_sdl (dfbox (\<alpha> ; dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  obtain B where B: "B \<in> sets M"
    "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "measure M B \<le> p"
    using ddiff_gen_cover[OF st va k0 bd fnn0] de by (metis (no_types, lifting))
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "1 - p \<le> measure M (space M - B)"
    using prob_space.prob_compl[OF sdl_prob_space B(1)] B(3) by simp
  moreover have "- ereal k < app_sdl (dfbox (\<alpha> ; dflow \<beta>) (- SdL_fun \<phi>)) Z \<omega>" if \<omega>: "\<omega> \<in> space M - B" for \<omega>
  proof -
    have "\<not> ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; dflow \<beta>) (SdL_fun \<phi>)) Z \<omega>" using \<omega> B(2) by blast
    then show ?thesis by (simp add: dfbox_def uminus_app h not_le)
  qed
  ultimately show ?thesis using B(1) by (intro bexI[of _ "space M - B"]) auto
qed

text \<open> The safety rule is the inner form under the measurability of the safe event. \<close>

theorem dbox_diff_safe_gen:
  assumes st: "SHP_starts_time \<beta>" and va: "ville_at \<beta> \<phi> Z'"
    and k0: "0 < k" and bd: "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" and fnn0: "0 \<le> SdL_fun \<phi>"
    and de: "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v)"
proof -
  have "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
      (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v)"
    by (rule dbox_diff_safe_gen_inner[OF st va k0 bd fnn0 de unsafe])
  then obtain A where A: "A \<in> sets M" "1 - p \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; dflow \<beta>) Z \<omega>). safe v"
    by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

end

context sdl_brownian
begin

theorem dbox_diff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and ev: "{\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have h: "(ereal (- k) < - a) = (a < ereal k)" for a by (cases a) simp_all
  have "\<P>(\<omega> in M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
    by (rule ddiff[OF assms(1-9)])
  moreover have "{\<omega>\<in>space M. - ereal k < app_sdl (dfbox (\<alpha> ; SDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>}
      = space M - {\<omega>\<in>space M. ereal k \<le> app_sdl (SdL_fdia (\<alpha> ; SDE1 x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>}"
    by (auto simp: dfbox_def uminus_app h not_le)
  ultimately show ?thesis
    using prob_space.prob_compl[OF sdl_prob_space ev] by (simp add: not_le)
qed

theorem dbox_diff_inner:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. - ereal k < app_sdl (dfbox (\<alpha> ; SDE1 x b \<sigma> H) (- SdL_fun \<phi>)) Z \<omega>)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_gen_inner[OF SDE_md_starts SDE1_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]]
          assms(5,6,7,9)])
qed

text \<open> Safety: if every state with @{text "\<not> safe"} has @{text "\<phi> \<ge> k"}, then with probability at
  least @{text "1 - p"} every state the run visits is safe. \<close>

theorem dbox_diff_safe_inner:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
  shows "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
    (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v)"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis unfolding SDE_def
    by (rule dbox_diff_safe_gen_inner[OF SDE_md_starts SDE1_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]]
          assms(5,6,7,9) unsafe])
qed

theorem dbox_diff_safe:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (SdL_fdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (SHP_trace \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
    and unsafe: "\<And>s. \<not> safe s \<Longrightarrow> k \<le> \<phi> s"
    and evs: "{\<omega>\<in>space M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v} \<in> sets M"
  shows "1 - p \<le> \<P>(\<omega> in M. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v)"
proof -
  have "\<exists>A\<in>sets M. 1 - p \<le> measure M A \<and>
      (\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v)"
    by (rule dbox_diff_safe_inner[OF assms(1-9) unsafe])
  then obtain A where A: "A \<in> sets M" "1 - p \<le> measure M A"
    "\<forall>\<omega>\<in>A. \<forall>v \<in> tr_states (SHP_trace (\<alpha> ; SDE1 x b \<sigma> H) Z \<omega>). safe v"
    by blast
  show ?thesis using A(2) prob_space.prob_inner_le[OF sdl_prob_space A(1) _ evs] A(3) by fastforce
qed

end

end

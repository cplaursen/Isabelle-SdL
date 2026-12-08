theory SdL_SDE_Scalar
  imports SdL_SDE_Ville_MD
begin

section \<open>The scalar rules on the Euclidean program\<close>

text \<open>After the switch the program @{text SDE} of the logic is the Euclidean one, and the scalar
  program of @{text SdL_SDE_sem} is @{text SDE_sc}. The scalar rules are stated on
  @{text SDE1}, the Euclidean program on a real coordinate with a scalar diffusion. This
  theory bridges the scalar side conditions (@{text sde_ok}, @{text sde_c2}, scalar @{text L}) to
  the Euclidean ones, shows @{locale sdl_brownian} to be a sublocale of @{locale sdl_sde}, and
  proves the scalar @{text diff} and @{text diff_random} on @{text SDE1}.\<close>

sublocale sdl_brownian \<subseteq> sde: sdl_sde W F S SDE_time
proof
  show "SHP_starts_time (SDE_time x b \<sigma> H)" for x :: "'v::euclidean_space \<Longrightarrow> 's" and b \<sigma> H
    by (rule SDE_md_starts)
  show "(\<langle>SDE_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> \<le> l"
    if "vwb_lens x" "sde_open x H"
       "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
       "H k" "0 \<le> l"
    for x :: "'v::euclidean_space \<Longrightarrow> 's" and H k f \<omega> l and b \<sigma>
    using that by (intro SDE_md_mon) auto
qed

context sdl_brownian
begin

lemma sde_ok_md_real:
  "sde_ok_md x b (\<lambda>k (_::unit). \<sigma> k) H k \<longleftrightarrow> sde_ok x b \<sigma> H k"
  by (simp add: sde_ok_md_def sde_ok_def sde_coeffs_md_real)

lemma L_md_real_le:
  assumes x: "vwb_lens x" and Hop: "sde_open x H" and c2: "sde_c2 x H \<phi>"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s (\<omega>::'o) \<le> 0"
    and Hs: "H s"
  shows "app_sdl (L_md x b (\<lambda>k (_::unit). \<sigma> k) (SdL_fun \<phi>)) s (\<omega>::'o) \<le> 0"
  by (subst L_md_real[OF x Hop c2 Hs]) (rule gen[OF Hs])

lemma SDE1_ville_at:
  assumes c2: "sde_c2 x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s \<omega> \<le> 0"
  shows "ville_at (SDE1_time x b \<sigma> H) \<phi> Z"
proof (cases "sde_ok_md x b (\<lambda>k (_::unit). \<sigma> k) H Z")
  case True
  then have x: "vwb_lens x" and op: "sde_open x H" by (simp_all add: sde_ok_md_def)
  show ?thesis
    by (rule SDE_md_ville_at[OF sde_c2_md_real[THEN iffD2, OF c2] nn L_md_real_le[OF x op c2 gen]])
next
  case False
  show ?thesis
    unfolding ville_at_def
  proof (intro allI impI)
    fix c :: real assume c: "0 < c"
    have eq: "\<And>\<omega>. (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> = ereal (\<phi> Z)"
      using SDE_md_not_ok_fdia[OF False] by (simp add: SdL_fun.rep_eq)
    show "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z"
    proof (cases "c \<le> \<phi> Z")
      case True
      have "c * measure M (space M) \<le> \<phi> Z"
        using True prob_space.prob_space[OF sdl_prob_space] by simp
      then show ?thesis by (intro bexI[of _ "space M"]) auto
    next
      case False
      then show ?thesis using eq nn by (intro bexI[of _ "{}"]) auto
    qed
  qed
qed

lemma SDE1_ville_random:
  assumes x: "vwb_lens x" and op: "sde_open x H" and c2: "sde_c2 x H \<phi>" and nn: "\<And>s. 0 \<le> \<phi> s"
    and gen: "\<And>s \<omega>. H s \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) s \<omega> \<le> 0"
  shows "ville_random (SDE1_time x b \<sigma> H) x \<phi> Z"
  by (rule SDE_md_ville_random[OF sde_c2_md_real[THEN iffD2, OF c2] nn L_md_real_le[OF x op c2 gen]])

lemma SDE1_mon:
  assumes "vwb_lens x" "H k" "0 \<le> l"
    and "\<And>v. v \<in> closure {u. H (put\<^bsub>x\<^esub> k u)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "(\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> \<le> l"
  using assms by (rule SDE_md_mon)

lemma SDE1_not_ok_fdia:
  "\<not> sde_ok x b \<sigma> H k \<Longrightarrow> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T f) k \<omega> = app_sdl f k \<omega>"
  by (rule SDE_md_not_ok_fdia) (simp add: sde_ok_md_real)

lemma SDE_md_rcont_c2:
  assumes c2: "sde_c2_md x H \<phi>"
  shows "shp_time_rcont (SDE_time x b \<sigma> H) (SdL_fun \<phi>)"
proof (rule SDE_md_rcont)
  fix k \<omega> assume Hk: "H k"
  have "continuous_on (closure {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    using c2 Hk by (simp add: sde_c2_md_def)
  then have "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<phi> (put\<^bsub>x\<^esub> k v))"
    by (rule continuous_on_subset) (rule closure_subset)
  then show "continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. app_sdl (SdL_fun \<phi>) (put\<^bsub>x\<^esub> k v) \<omega>)"
    by (simp add: SdL_fun.rep_eq continuous_on_ereal)
qed

text \<open>Ville's inequality on the Euclidean program for the scalar side conditions, with the generator
  bound only on the slice through the start state, as for the scalar @{text SDE_ville_aux}
  and @{text SDE_ville_random_aux}.\<close>

lemma SDE1_ville_random_aux:
  assumes x: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and op: "sde_open x H"
    and c2: "sde_c2 x H \<phi>" and c: "0 < c" and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow> app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) (\<omega>::'o) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)"
    and A: "A \<in> sets (ito_augment M F 0)" and AH: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> H (put\<^bsub>x\<^esub> Z (R \<omega>))"
    and bnd: "\<And>\<omega>. \<omega> \<in> A \<Longrightarrow> \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<le> B"
  shows "\<exists>E\<in>sets M. {\<omega>\<in>space M. \<omega> \<in> A \<and> ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z (R \<omega>)) \<omega>} \<subseteq> E
    \<and> c * measure M E \<le> (\<integral>\<omega>. indicator A \<omega> * \<phi> (put\<^bsub>x\<^esub> Z (R \<omega>)) \<partial>M)"
proof (rule SDE_md_ville_random_aux[OF x sde_c2_md_real[THEN iffD2, OF c2] c nn _ R A AH bnd])
  fix v and w :: 'o
  assume Hv: "H (put\<^bsub>x\<^esub> Z v)"
  show "app_sdl (L_md x b (\<lambda>k (_::unit). \<sigma> k) (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) w \<le> 0"
    by (subst L_md_real[OF x op c2 Hv]) (rule gen[OF Hv])
qed

lemma SDE1_ville_aux:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "\<exists>B\<in>sets M. {\<omega>\<in>space M. ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B \<and> c * measure M B \<le> \<phi> Z"
proof -
  have vwb: "vwb_lens x" and co: "sde_coeffs x b \<sigma> H" and Hop: "sde_open x H" and HZ: "H Z"
    using ok by (simp_all add: sde_ok_def)
  have m1: "measure M (space M) = 1"
    using prob_space.emeasure_space_1[OF sdl_prob_space] by (simp add: measure_def one_ennreal_def)
  interpret Aug: filtered_probability_space M "ito_augment M F"
    by (rule ito_augment_filtered_probability_space)
  have AM: "space M \<in> sets (ito_augment M F 0)" using sets.top[of "ito_augment M F 0"] by (simp add: Aug.space_F)
  have put_get: "put\<^bsub>x\<^esub> Z (get\<^bsub>x\<^esub> Z) = Z" using vwb by simp
  have R: "(\<lambda>_. get\<^bsub>x\<^esub> Z) \<in> borel_measurable (ito_augment M F 0)" by measurable
  have AH: "H (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w))" if "w \<in> space M" for w by (simp add: put_get HZ)
  have bnd: "\<phi> (put\<^bsub>x\<^esub> Z ((\<lambda>_. get\<^bsub>x\<^esub> Z) w)) \<le> \<phi> Z" if "w \<in> space M" for w by (simp add: put_get)
  show ?thesis using SDE1_ville_random_aux[OF vwb co Hop c2 c nn gen R AM AH bnd] by (simp add: put_get m1)
qed

lemma SDE1_ville:
  assumes ok: "sde_ok x b \<sigma> H Z" and c2: "sde_c2 x H \<phi>" and c: "0 < c"
    and nn: "\<And>k. 0 \<le> \<phi> k"
    and gen: "\<And>v \<omega>. H (put\<^bsub>x\<^esub> Z v) \<Longrightarrow>
       app_sdl (L x b \<sigma> (SdL_fun \<phi>)) (put\<^bsub>x\<^esub> Z v) \<omega> \<le> 0"
  shows "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> \<phi> Z"
proof -
  obtain B where B: "B \<in> sets M" "{\<omega>\<in>space M. ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>} \<subseteq> B"
    "c * measure M B \<le> \<phi> Z" using SDE1_ville_aux[OF ok c2 c nn gen] by blast
  have fm: "finite_measure M" by (rule prob_space.finite_measure[OF sdl_prob_space])
  have "c * \<P>(\<omega> in M. ereal c \<le> (\<langle>SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> c * measure M B"
    using c B by (intro mult_left_mono finite_measure.finite_measure_mono[OF fm _ B(1)]) auto
  then show ?thesis using B(3) by linarith
qed

theorem diff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "SHP_det_end \<alpha> Z Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_gen[OF SDE1_ville_at[OF assms(4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7,9)])
qed

theorem diff_random:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. (\<langle>\<alpha>\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and R: "R \<in> borel_measurable (ito_augment M F 0)" and A: "A \<in> sets (ito_augment M F 0)"
    and ends: "\<And>\<omega> Z''. SHP_ends_in \<alpha> Z \<omega> Z'' \<longleftrightarrow> \<omega> \<in> A \<and> Z'' = put\<^bsub>x\<^esub> Z' (R \<omega>)"
  shows "\<P>(\<omega> in M. ereal k \<le> (\<langle>\<alpha> ;\<^sub>T SDE1_time x b \<sigma> H\<rangle>\<^sub>T (SdL_fun \<phi>)) Z \<omega>) \<le> p"
proof -
  have nn': "\<And>s. 0 \<le> \<phi> s"
    using assms(7) by (auto simp add: less_eq_sdl.rep_eq zero_sdl.rep_eq le_fun_def SdL_fun.rep_eq)
  show ?thesis
    by (rule diff_random_gen[OF SDE1_ville_random[OF assms(1,3,4) nn' SdL_imp_L_le_0[OF assms(8)]] assms(5,6,7) R A ends])
qed

end

end

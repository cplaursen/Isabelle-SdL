theory SdL_SDE_MD
  imports SdL_SDE "Ito_Integral.Ito_Dynkin_Vector"
begin

section \<open>SDE calculus on Euclidean coordinate slices\<close>

text \<open>The diffusion is given by one column for each noise. All coefficients share
  one nonnegative Lipschitz constant on each compact subset of the slice; no growth condition
  is imposed.\<close>

definition sde_coeffs_md ::
  "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i::finite \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> bool) \<Rightarrow> bool" where
  "sde_coeffs_md x b \<sigma> H \<longleftrightarrow> (\<forall>k.
    continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) \<and>
    (\<forall>i. continuous_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)) \<and>
    (\<forall>C. compact C \<longrightarrow> C \<subseteq> {v. H (put\<^bsub>x\<^esub> k v)} \<longrightarrow>
      (\<exists>L. L-lipschitz_on C (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) \<and>
        (\<forall>i. L-lipschitz_on C (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)))))"

definition sde_ok_md :: "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow>
    ('s \<Rightarrow> 'i::finite \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> bool" where
  "sde_ok_md x b \<sigma> H k \<longleftrightarrow> vwb_lens x \<and> sde_coeffs_md x b \<sigma> H \<and> sde_open x H \<and> H k"

lemma sde_coeffs_md_global:
  assumes b: "\<And>k. K-lipschitz_on UNIV (\<lambda>v. b (put\<^bsub>x\<^esub> k v))"
    and s: "\<And>k i. K-lipschitz_on UNIV (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
  shows "sde_coeffs_md x b \<sigma> H"
  unfolding sde_coeffs_md_def
proof (intro allI conjI impI)
  fix k i C
  let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
  let ?b = "\<lambda>v. b (put\<^bsub>x\<^esub> k v)"
  let ?s = "\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i"
  have cb: "K-lipschitz_on A ?b" and cs: "K-lipschitz_on A (?s j)" for A j
    by (rule lipschitz_on_subset[OF b subset_UNIV], rule lipschitz_on_subset[OF s subset_UNIV])
  show "continuous_on ?G ?b" "continuous_on ?G (?s i)"
    by (rule lipschitz_on_continuous_on[OF cb], rule lipschitz_on_continuous_on[OF cs])
  show "\<exists>L. L-lipschitz_on C ?b \<and> (\<forall>i. L-lipschitz_on C (?s i))"
    using cb cs by blast
qed

lemma sde_coeffs_md_ito_lsde:
  assumes "sde_coeffs_md x b \<sigma> H"
  shows "ito_lsde_coeffs {v. H (put\<^bsub>x\<^esub> k v)}
    (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v) i)"
  using assms unfolding sde_coeffs_md_def ito_lsde_coeffs_def by blast

lemma sde_coeffs_md_real:
  "sde_coeffs_md x b (\<lambda>k (_::unit). \<sigma> k) H \<longleftrightarrow> sde_coeffs x b \<sigma> H"
proof
  assume "sde_coeffs_md x b (\<lambda>k (_::unit). \<sigma> k) H"
  then show "sde_coeffs x b \<sigma> H"
    unfolding sde_coeffs_md_def sde_coeffs_def lipschitz_on_def dist_real_def by fast
next
  assume scalar: "sde_coeffs x b \<sigma> H"
  show "sde_coeffs_md x b (\<lambda>k (_::unit). \<sigma> k) H"
    unfolding sde_coeffs_md_def
  proof (intro allI conjI impI)
    fix k
    let ?G = "{v. H (put\<^bsub>x\<^esub> k v)}"
    let ?b = "\<lambda>v. b (put\<^bsub>x\<^esub> k v)"
    let ?s = "\<lambda>v. \<sigma> (put\<^bsub>x\<^esub> k v)"
    show "continuous_on ?G ?b" "continuous_on ?G ?s"
      using scalar unfolding sde_coeffs_def by blast+
    fix C assume "compact C" "C \<subseteq> ?G"
    then obtain L where L: "\<forall>u\<in>C. \<forall>v\<in>C.
        \<bar>?b u - ?b v\<bar> \<le> L * \<bar>u - v\<bar> \<and> \<bar>?s u - ?s v\<bar> \<le> L * \<bar>u - v\<bar>"
      using scalar unfolding sde_coeffs_def by blast
    have le: "L * \<bar>u - v\<bar> \<le> max L 0 * \<bar>u - v\<bar>" for u v :: real
      by (rule mult_right_mono) auto
    show "\<exists>L. L-lipschitz_on C ?b \<and> (\<forall>i::unit. L-lipschitz_on C ?s)"
      using L le by (intro exI[of _ "max L 0"]) (simp add: lipschitz_on_def dist_real_def, meson order_trans)
  qed
qed

definition L_md ::
  "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> 'v) \<Rightarrow> ('s \<Rightarrow> 'i::finite \<Rightarrow> 'v) \<Rightarrow>
    ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
  "L_md x b \<sigma> f = mk_sdl (\<lambda>k \<omega>.
    let g = (\<lambda>v. real_of_ereal (app_sdl f (put\<^bsub>x\<^esub> k v) \<omega>)) in
    let Dg = blinfun_frechet_derivative g in
    ereal (ito_generator_md (\<lambda>v. b (put\<^bsub>x\<^esub> k v)) (\<lambda>i v. \<sigma> (put\<^bsub>x\<^esub> k v) i)
      Dg (blinfun_frechet_derivative Dg) (get\<^bsub>x\<^esub> k)))"

definition sde_c2_md ::
  "('v::euclidean_space \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> bool" where
  "sde_c2_md x H F \<longleftrightarrow> (\<forall>k. H k \<longrightarrow>
    (\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. F (put\<^bsub>x\<^esub> k v)) D D2) \<and>
    continuous_on (closure {v. H (put\<^bsub>x\<^esub> k v)}) (\<lambda>v. F (put\<^bsub>x\<^esub> k v)))"

lemma sde_c2_md_real:
  fixes x :: "real \<Longrightarrow> 's"
  shows "sde_c2_md x H F \<longleftrightarrow> sde_c2 x H F"
  unfolding sde_c2_md_def sde_c2_def
  by (meson ito_c2_on_md_imp_real ito_c2_on_md_real)

lemma L_md_SdL_fun_slice:
  assumes x: "vwb_lens x" and Hop: "sde_open x H"
    and c2: "ito_c2_on_md {u. H (put\<^bsub>x\<^esub> k u)} (\<lambda>u. F (put\<^bsub>x\<^esub> k u)) D D2"
    and v: "H (put\<^bsub>x\<^esub> k v)"
  shows "app_sdl (L_md x b \<sigma> (SdL_fun F)) (put\<^bsub>x\<^esub> k v) \<omega> =
    ereal (ito_generator_md (\<lambda>u. b (put\<^bsub>x\<^esub> k u)) (\<lambda>i u. \<sigma> (put\<^bsub>x\<^esub> k u) i) D D2 v)"
proof -
  let ?G = "{u. H (put\<^bsub>x\<^esub> k u)}"
  let ?g = "\<lambda>u. F (put\<^bsub>x\<^esub> k u)"
  let ?Dg = "blinfun_frechet_derivative ?g"
  have G: "open ?G" and vG: "v \<in> ?G" using Hop v by (auto simp: sde_open_def)
  have d1: "?Dg u = D u" if "u \<in> ?G" for u
    by (rule blinfun_frechet_derivative_eq[OF ito_c2_on_mdD(1)[OF c2 that]])
  have d2: "blinfun_frechet_derivative ?Dg v = D2 v"
    by (rule blinfun_frechet_derivative_eq)
      (rule has_derivative_transform_within_open[OF ito_c2_on_mdD(2)[OF c2 vG] G vG], simp add: d1)
  show ?thesis
    using x by (simp add: L_md_def mk_sdl_inverse SdL_fun.rep_eq Let_def ito_generator_md_def d1[OF vG] d2)
qed

lemma L_md_real:
  assumes x: "vwb_lens x" and Hop: "sde_open x H" and c2: "sde_c2 x H F" and Hk: "H k"
  shows "app_sdl (L_md x b (\<lambda>k (_::unit). \<sigma> k) (SdL_fun F)) k \<omega> =
    app_sdl (L x b \<sigma> (SdL_fun F)) k \<omega>"
proof -
  obtain f' f'' where c2k: "ito_c2_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. F (put\<^bsub>x\<^esub> k v)) f' f''"
    using c2 Hk unfolding sde_c2_def by blast
  have put_get: "put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k) = k" using x by simp
  have v: "H (put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k))" using Hk by (simp add: put_get)
  show ?thesis
    using L_md_SdL_fun_slice[OF x Hop ito_c2_on_md_real[OF c2k] v, of b "\<lambda>k (_::unit). \<sigma> k" \<omega>]
      L_SdL_fun_slice[OF x Hop c2k v, of b \<sigma> \<omega>]
    by (simp add: ito_generator_md_real put_get)
qed

end

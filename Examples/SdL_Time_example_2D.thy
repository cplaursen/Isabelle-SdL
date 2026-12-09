theory SdL_Time_example_2D
  imports SdL_Time_example "SdL_Fresh.SdL_SDE_Rules_MD"
begin

text \<open> The original two-dimensional example (MS.3): the program of the original development,
  @{text "dx = -x/2 dt - y dW, dy = -y/2 dt + x dW"}, as a vector SDE on the pair of lenses
  @{text "x +\<^sub>L y"}. See SOUNDNESS #40. \<close>

context SdL_Time_example
begin

lemma example_2d_lens: "vwb_lens (x +\<^sub>L y)"
  by (simp add: plus_vwb_lens)

lemma example_2d_get [simp]:
  "get\<^bsub>x\<^esub> (put\<^bsub>x +\<^sub>L y\<^esub> k v) = fst v" "get\<^bsub>y\<^esub> (put\<^bsub>x +\<^sub>L y\<^esub> k v) = snd v"
  using indeps vwbs by (simp_all add: lens_plus_def lens_indep_get split_beta)

lemma example_2d_phi_slice:
  "(x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v) = (v - 0) \<bullet> (v - 0)"
  by (simp add: inner_prod_def power2_eq_square)

lemma example_2d_H_slice: "{v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)} = {v. v \<bullet> v < 10}"
  by (simp add: inner_prod_def power2_eq_square)

end

context SdL_example_sde
begin

abbreviation example_b_2d :: "'s \<Rightarrow> real \<times> real" where
  "example_b_2d \<equiv> (\<lambda>s. (- get\<^bsub>x\<^esub> s / 2, - get\<^bsub>y\<^esub> s / 2))"

abbreviation example_\<sigma>_2d :: "'s \<Rightarrow> unit \<Rightarrow> real \<times> real" where
  "example_\<sigma>_2d \<equiv> (\<lambda>s _. (- get\<^bsub>y\<^esub> s, get\<^bsub>x\<^esub> s))"

abbreviation "example_SDE_2d \<equiv> SDE_time (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H"

definition "SHP_example_2d \<equiv> ((SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
  ;\<^sub>T SHP_assign_time [x \<leadsto> x/2])
  ;\<^sub>T example_SDE_2d)"

definition "SdL_system_2d \<equiv> \<langle>SHP_example_2d\<rangle>\<^sub>T (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"

lemma example_2d_coeffs: "sde_coeffs_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H"
proof (rule sde_coeffs_md_global[of 1])
  fix k i
  show "1-lipschitz_on UNIV (\<lambda>v. example_b_2d (put\<^bsub>x +\<^sub>L y\<^esub> k v))"
  proof -
    have e: "(\<lambda>v. example_b_2d (put\<^bsub>x +\<^sub>L y\<^esub> k v)) = (\<lambda>v. (- 1/2) *\<^sub>R v)"
      by (auto simp: fun_eq_iff)
    have "(1 * 1)-lipschitz_on UNIV (\<lambda>v::real \<times> real. (- 1/2) *\<^sub>R v)"
      by (rule lipschitz_on_cmult_upper[OF lipschitz_on_id]) simp
    then show ?thesis unfolding e by simp
  qed
  show "1-lipschitz_on UNIV (\<lambda>v. example_\<sigma>_2d (put\<^bsub>x +\<^sub>L y\<^esub> k v) i)"
    by (rule lipschitz_onI) (auto simp: dist_Pair_Pair dist_real_def add.commute power2_commute)
qed

lemma example_2d_open: "sde_open (x +\<^sub>L y) H"
  unfolding sde_open_def example_2d_H_slice by (intro allI open_Collect_less continuous_intros)

lemma example_2d_ok: "H k \<Longrightarrow> sde_ok_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H k"
  unfolding sde_ok_md_def using example_2d_lens example_2d_coeffs example_2d_open by blast

lemma example_2d_c2_on:
  "ito_c2_on_md {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)} (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v))
     (\<lambda>v. 2 *\<^sub>R blinfun_inner_left (v - 0)) (\<lambda>_. 2 *\<^sub>R Blinfun blinfun_inner_left)"
proof -
  have e: "(\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v)) = (\<lambda>v. (v - 0) \<bullet> (v - 0))"
    by (rule ext) (rule example_2d_phi_slice)
  show ?thesis unfolding e by (rule ito_c2_on_md_dist_sq)
qed

lemma example_2d_c2: "sde_c2_md (x +\<^sub>L y) H (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  unfolding sde_c2_md_def
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)} (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v)) D D2"
    by (intro exI) (rule example_2d_c2_on)
  show "continuous_on (closure {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)}) (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v))"
    unfolding example_2d_phi_slice by (intro continuous_intros)
qed

lemma example_2d_generator_eq:
  "H k \<Longrightarrow> app_sdl (L_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) k \<omega> = 0"
proof -
  assume Hk: "H k"
  have pg: "put\<^bsub>x +\<^sub>L y\<^esub> k (get\<^bsub>x +\<^sub>L y\<^esub> k) = k" using example_2d_lens by simp
  have "app_sdl (L_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (put\<^bsub>x +\<^sub>L y\<^esub> k (get\<^bsub>x +\<^sub>L y\<^esub> k)) \<omega> =
      ereal (ito_generator_md (\<lambda>u. example_b_2d (put\<^bsub>x +\<^sub>L y\<^esub> k u)) (\<lambda>i u. example_\<sigma>_2d (put\<^bsub>x +\<^sub>L y\<^esub> k u) i)
        (\<lambda>v. 2 *\<^sub>R blinfun_inner_left (v - 0)) (\<lambda>_. 2 *\<^sub>R Blinfun blinfun_inner_left) (get\<^bsub>x +\<^sub>L y\<^esub> k))"
    by (rule L_md_SdL_fun_slice[OF example_2d_lens example_2d_open example_2d_c2_on]) (simp only: pg Hk)
  also have "\<dots> = 0"
  proof -
    have bl: "blinfun_apply (Blinfun blinfun_inner_left) = (blinfun_inner_left :: real \<times> real \<Rightarrow> _)"
      by (rule Blinfun_inverse) (simp add: bounded_linear_blinfun_inner_left)
    have g: "get\<^bsub>x +\<^sub>L y\<^esub> k = (get\<^bsub>x\<^esub> k, get\<^bsub>y\<^esub> k)" by (simp add: lens_plus_def)
    show ?thesis
      by (simp add: ito_generator_md_def bl g blinfun.scaleR_left blinfun_inner_left.rep_eq inner_prod_def algebra_simps)
  qed
  finally show ?thesis by (simp add: pg zero_ereal_def)
qed

lemma example_2d_generator:
  "H \<longrightarrow>\<^sub>S L_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl (H \<longrightarrow>\<^sub>S L_md (x +\<^sub>L y) example_b_2d example_\<sigma>_2d (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "H k")
    case True
    then show ?thesis
      using example_2d_generator_eq[OF True, of \<omega>] True by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  next
    case False
    then show ?thesis by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

lemma example_2d:
  shows "\<P>(\<omega> in M. SdL_system_2d Z \<omega> \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> (\<langle>(SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
          ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]) ;\<^sub>T example_SDE_2d\<rangle>\<^sub>T ?f) Z \<omega>) \<le> 1/3"
  proof (rule diff_md[OF example_2d_c2 _ _ _ example_2d_generator example_det_end])
    show "0 < (1::real)" by simp
    show "0 \<le> ?f" by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix \<omega>
    show "(\<langle>SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]\<rangle>\<^sub>T ?f) Z \<omega> \<le> ereal (1 * (1/3))"
      by (rule example_step)
  qed
  then show ?thesis
    unfolding SdL_system_2d_def SHP_example_2d_def by (simp only: one_ereal_def[symmetric])
qed

end

end

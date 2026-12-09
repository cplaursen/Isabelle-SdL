theory SdL_example_2noise
  imports SdL_Fresh_example_2D "SdL_Fresh.SHP_Fresh_Multi_Model"
begin

section \<open>The example with two independent noises\<close>

text \<open>The first example that needs the several-driver rules (M9 of the design): two independent
  geometric noises,
  @{text "dx = -x dt + x dW_True"} and @{text "dy = -y dt + y dW_False"},
  as a vector SDE on the pair of lenses @{text "x +\<^sub>L y"} driven by a pair of independent Brownian
  motions (index type @{typ bool}). With @{text "V = x\<^sup>2 + y\<^sup>2"} the generator is
  @{text "L V = 2x(-x) + 2y(-y) + x\<^sup>2 + y\<^sup>2 = -V \<le> 0"}, so @{text V} is a nonnegative
  supermartingale on the domain @{text "V < 10"} and Ville's inequality bounds the probability
  that @{text "V"} reaches @{text 1}. The statements are those of @{text dexample_2d}
  and @{text dfexample_2d}: the precondition @{text "V \<le> 1/3"} at the initial state, then the test and
  the assignment @{text "x := x/2"} keep @{text "V \<le> 1/3"} (so @{text "V(0) \<cdot> 3 \<le> 1"}), and the bound is
  @{text "P(sup V \<ge> 1) \<le> 1/3"}.

  The locale @{text SdL_example_2noise} is satisfiable: @{text multi_fresh_model_sdl_multi_fresh}
  (@{text SHP_Fresh_Multi_Model}) interprets @{locale sdl_multi_fresh}, at @{typ bool} among
  other index types, on the canonical model of the product of Wiener space and the uniform
  stream, so the assumptions are not vacuous.\<close>

locale SdL_example_2noise = SdL_Time_example x y + sdl_multi_fresh M F W S \<theta> \<delta> U
  for x y :: "real \<Longrightarrow> 's::scene_space"
    and M :: "'a measure" and F :: "real \<Rightarrow> 'a measure"
    and W :: "bool \<Rightarrow> (real, 'a, real) stochastic_process"
    and S :: "'s measure" and \<theta> :: "real \<Rightarrow> 'a \<Rightarrow> 'a" and \<delta> :: "'a \<Rightarrow> 'a"
    and U :: "'a \<Rightarrow> real" +
  assumes get_x_meas [measurable]: "get\<^bsub>x\<^esub> \<in> borel_measurable S"
    and get_y_meas [measurable]: "get\<^bsub>y\<^esub> \<in> borel_measurable S"
    and put_x_meas: "(\<lambda>(k, v). put\<^bsub>x\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    and put_y_meas: "(\<lambda>(k, v). put\<^bsub>y\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
begin

subsection \<open>The coefficients\<close>

definition noise2_b :: "'s \<Rightarrow> real \<times> real" where
  "noise2_b \<equiv> \<lambda>s. (- get\<^bsub>x\<^esub> s, - get\<^bsub>y\<^esub> s)"

definition noise2_\<sigma> :: "'s \<Rightarrow> bool \<Rightarrow> real \<times> real" where
  "noise2_\<sigma> \<equiv> \<lambda>s (i::bool). if i then (get\<^bsub>x\<^esub> s, 0) else (0, get\<^bsub>y\<^esub> s)"

lemma noise2_slice:
  "noise2_b (put\<^bsub>x +\<^sub>L y\<^esub> k v) = - v"
  "noise2_\<sigma> (put\<^bsub>x +\<^sub>L y\<^esub> k v) i = (if i then (fst v, 0) else (0, snd v))"
  by (cases v; simp add: noise2_b_def noise2_\<sigma>_def)+

lemma noise2_coeffs: "sde_coeffs_md (x +\<^sub>L y) noise2_b noise2_\<sigma> H"
proof (rule sde_coeffs_md_global[of 1])
  fix k i
  show "1-lipschitz_on UNIV (\<lambda>v. noise2_b (put\<^bsub>x +\<^sub>L y\<^esub> k v))"
    by (rule lipschitz_onI) (simp_all add: noise2_slice dist_norm norm_minus_commute)
  show "1-lipschitz_on UNIV (\<lambda>v. noise2_\<sigma> (put\<^bsub>x +\<^sub>L y\<^esub> k v) i)"
    by (rule lipschitz_onI) (auto simp: noise2_slice dist_Pair_Pair dist_real_def)
qed

lemma noise2_open: "sde_open (x +\<^sub>L y) H"
  unfolding sde_open_def example_2d_H_slice by (intro allI open_Collect_less continuous_intros)

lemma noise2_ok: "H k \<Longrightarrow> sde_ok_md (x +\<^sub>L y) noise2_b noise2_\<sigma> H k"
  unfolding sde_ok_md_def using example_2d_lens noise2_coeffs noise2_open by blast

lemma noise2_c2_on:
  "ito_c2_on_md {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)} (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v))
     (\<lambda>v. 2 *\<^sub>R blinfun_inner_left (v - 0)) (\<lambda>_. 2 *\<^sub>R Blinfun blinfun_inner_left)"
proof -
  have e: "(\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v)) = (\<lambda>v. (v - 0) \<bullet> (v - 0))"
    by (rule ext) (rule example_2d_phi_slice)
  show ?thesis unfolding e by (rule ito_c2_on_md_dist_sq)
qed

lemma noise2_c2: "sde_c2_md (x +\<^sub>L y) H (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  unfolding sde_c2_md_def
proof (intro allI impI conjI)
  fix k
  show "\<exists>D D2. ito_c2_on_md {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)} (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v)) D D2"
    by (intro exI) (rule noise2_c2_on)
  show "continuous_on (closure {v. H (put\<^bsub>x +\<^sub>L y\<^esub> k v)}) (\<lambda>v. (x\<^sup>2 + y\<^sup>2)\<^sub>e (put\<^bsub>x +\<^sub>L y\<^esub> k v))"
    unfolding example_2d_phi_slice by (intro continuous_intros)
qed

subsection \<open>The generator of @{text "x\<^sup>2 + y\<^sup>2"}\<close>

lemma noise2_generator_eq:
  "H k \<Longrightarrow> app_sdl (L_md (x +\<^sub>L y) noise2_b noise2_\<sigma> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) k \<omega>
     = ereal (- (get\<^bsub>x\<^esub> k ^ 2 + get\<^bsub>y\<^esub> k ^ 2))"
proof -
  assume Hk: "H k"
  have pg: "put\<^bsub>x +\<^sub>L y\<^esub> k (get\<^bsub>x +\<^sub>L y\<^esub> k) = k" using example_2d_lens by simp
  have "app_sdl (L_md (x +\<^sub>L y) noise2_b noise2_\<sigma> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (put\<^bsub>x +\<^sub>L y\<^esub> k (get\<^bsub>x +\<^sub>L y\<^esub> k)) \<omega> =
      ereal (ito_generator_md (\<lambda>u. noise2_b (put\<^bsub>x +\<^sub>L y\<^esub> k u)) (\<lambda>i u. noise2_\<sigma> (put\<^bsub>x +\<^sub>L y\<^esub> k u) i)
        (\<lambda>v. 2 *\<^sub>R blinfun_inner_left (v - 0)) (\<lambda>_. 2 *\<^sub>R Blinfun blinfun_inner_left) (get\<^bsub>x +\<^sub>L y\<^esub> k))"
    by (rule L_md_SdL_fun_slice[OF example_2d_lens noise2_open noise2_c2_on]) (simp only: pg Hk)
  also have "\<dots> = ereal (- (get\<^bsub>x\<^esub> k ^ 2 + get\<^bsub>y\<^esub> k ^ 2))"
  proof -
    have bl: "blinfun_apply (Blinfun blinfun_inner_left) = (blinfun_inner_left :: real \<times> real \<Rightarrow> _)"
      by (rule Blinfun_inverse) (simp add: bounded_linear_blinfun_inner_left)
    have g: "get\<^bsub>x +\<^sub>L y\<^esub> k = (get\<^bsub>x\<^esub> k, get\<^bsub>y\<^esub> k)" by (simp add: lens_plus_def)
    show ?thesis
      by (simp add: ito_generator_md_def bl g noise2_slice blinfun.scaleR_left blinfun_inner_left.rep_eq
          inner_prod_def UNIV_bool power2_eq_square algebra_simps)
         (simp add: field_simps)
  qed
  finally show ?thesis by (simp add: pg)
qed

lemma noise2_generator:
  "H \<longrightarrow>\<^sub>S L_md (x +\<^sub>L y) noise2_b noise2_\<sigma> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) \<le> 0"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl (H \<longrightarrow>\<^sub>S L_md (x +\<^sub>L y) noise2_b noise2_\<sigma> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) k \<omega> \<le> app_sdl 0 k \<omega>"
  proof (cases "H k")
    case True
    then show ?thesis
      using noise2_generator_eq[OF True, of \<omega>]
      by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq zero_ereal_def)
  next
    case False
    then show ?thesis by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
  qed
qed

subsection \<open>Measurability of the data\<close>

lemma put_xy_meas: "(\<lambda>(k, v). put\<^bsub>x +\<^sub>L y\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
proof -
  have a: "(\<lambda>p. (fst p, snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    unfolding borel_prod[symmetric] by measurable
  have b: "(\<lambda>p. put\<^bsub>y\<^esub> (fst p) (snd (snd p :: real \<times> real))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF a put_y_meas] by (simp add: split_beta')
  have c: "(\<lambda>p. (put\<^bsub>y\<^esub> (fst p) (snd (snd p :: real \<times> real)), fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel"
    using b unfolding borel_prod[symmetric] by measurable
  have "(\<lambda>p. put\<^bsub>x\<^esub> (put\<^bsub>y\<^esub> (fst p) (snd (snd p :: real \<times> real))) (fst (snd p))) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
    using measurable_compose[OF c put_x_meas] by (simp add: split_beta')
  then show ?thesis by (simp add: lens_plus_def split_beta')
qed

lemma noise2_sde_meas: "sde_meas_md S (x +\<^sub>L y) noise2_b noise2_\<sigma> H"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(\<lambda>(k, v). put\<^bsub>x +\<^sub>L y\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_xy_meas)
  show "noise2_b \<in> borel_measurable S" unfolding noise2_b_def by measurable
  show "\<And>i. (\<lambda>k. noise2_\<sigma> k i) \<in> borel_measurable S"
    unfolding noise2_\<sigma>_def by (case_tac i; simp; measurable)
  show "{k \<in> space S. H k} \<in> sets S" by (simp add: expr_defs; measurable)
  show "get\<^bsub>x +\<^sub>L y\<^esub> \<in> borel_measurable S" by (simp add: lens_plus_def; measurable)
  have e: "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x +\<^sub>L y\<^esub> k u)})) = (\<lambda>p. infdist (snd p) (- {u::real \<times> real. u \<bullet> u < 10}))"
    by (simp add: example_2d_H_slice split_beta' inner_prod_def power2_eq_square)
  have "continuous_on UNIV (\<lambda>v::real \<times> real. infdist v (- {u. u \<bullet> u < 10}))"
    by (intro continuous_intros)
  then have "(\<lambda>v::real \<times> real. infdist v (- {u. u \<bullet> u < 10})) \<in> borel_measurable borel"
    by (rule borel_measurable_continuous_onI)
  then show "(\<lambda>(k, v). infdist v (- {u. H (put\<^bsub>x +\<^sub>L y\<^esub> k u)})) \<in> borel_measurable (S \<Otimes>\<^sub>M borel)"
    unfolding e by measurable
qed

lemma noise2_phi_meas: "(x\<^sup>2 + y\<^sup>2)\<^sub>e \<in> borel_measurable S"
  by (simp add: expr_defs; measurable)

lemma noise2_assign_meas: "(\<lambda>k. [x \<leadsto> x/2] k) \<in> S \<rightarrow>\<^sub>M S"
proof -
  have "(\<lambda>k. (k, get\<^bsub>x\<^esub> k / 2)) \<in> S \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M borel" by measurable
  from measurable_compose[OF this put_x_meas]
  have m: "(\<lambda>k. put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k / 2)) \<in> S \<rightarrow>\<^sub>M S" by (simp add: comp_def split_beta')
  have e: "(\<lambda>k. [x \<leadsto> x/2] k) = (\<lambda>k. put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k / 2))"
    by (rule ext) (simp add: subst_upd_def expr_defs)
  show ?thesis unfolding e by (rule m)
qed

subsection \<open>The superdense statement\<close>

definition "dSHP_example_2noise \<equiv>
  ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]) ; SDE (x +\<^sub>L y) noise2_b noise2_\<sigma> H)"

definition "dSdL_system_2noise \<equiv> SdL_fdia dSHP_example_2noise (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"

lemma dexample_2noise_end:
  "tr_fin (SHP_trace (SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]) Z \<omega>) = Some Z' \<Longrightarrow> Z' = [x \<leadsto> x/2] Z"
  by (auto simp: fin_dseq fin_dtest SHP_assign_def fin_ddiscrete split: if_splits)

theorem dexample_2noise:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "\<P>(\<omega> in M. dSdL_system_2noise Z \<omega> \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (SdL_fdia dSHP_example_2noise ?f) Z \<omega>) \<le> 1/3"
    unfolding dSHP_example_2noise_def
  proof (rule ddiff_md[OF noise2_c2 _ _ _ noise2_generator dexample_2noise_end])
    show "0 < (1::real)" by simp
    show "0 \<le> ?f" by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix \<omega>
    show "app_sdl (SdL_fdia (SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]) ?f) Z \<omega> \<le> ereal (1 * (1/3))"
      by (rule dexample_step[OF pre])
  qed
  then show ?thesis unfolding dSdL_system_2noise_def by (simp only: one_ereal_def[symmetric])
qed

subsection \<open>The fresh statement\<close>

definition "dfSHP_example_2noise \<equiv>
  ((dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; dfassign [x \<leadsto> x/2]) ; SDE_fresh (x +\<^sub>L y) noise2_b noise2_\<sigma> H)"

definition "dfSdL_system_2noise \<equiv> SdL_fdia dfSHP_example_2noise (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e))"

lemma dfexample_2noise_step:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "app_sdl (SdL_fdia (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; dfassign [x \<leadsto> x/2])
            (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e))) (Z, \<omega>) () \<le> ereal (1 * (1/3))"
proof -
  have H: "(x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e Z" using pre by simp
  show ?thesis
    using H pre zero_le_power2[of "get\<^bsub>x\<^esub> Z"]
    by (simp add: dftest_def dfassign_def dtest_seq assign SdL_fun.rep_eq subst_app_def usubst_eval
        power_divide)
qed

lemma dfexample_2noise_fresh_end:
  assumes Z: "Z \<in> space S"
  shows "\<exists>P. dfresh_end P (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; dfassign [x \<leadsto> x/2]) Z"
proof -
  have sp: "k \<in> space S \<Longrightarrow> [x \<leadsto> x/2] k \<in> space S" for k
    using measurable_space[OF noise2_assign_meas] by blast
  have fa: "dfresh_end (sigma (space M) {}) (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e) Z"
    unfolding dftest_def by (rule dfresh_end_test[OF Z])
  have fb: "\<And>k'. k' \<in> space S \<Longrightarrow> dfresh_end (sigma (space M) {}) (dfassign [x \<leadsto> x/2]) k'"
    by (rule dfresh_end_assign) (simp_all add: sp)
  show ?thesis
    using dfresh_end_seq[OF fa fb dfresh_meas_pos[OF dfresh_meas_assign[OF noise2_assign_meas]]] by blast
qed

theorem dfexample_2noise:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3" and Z: "Z \<in> space S"
  shows "\<P>(\<omega> in M. app_sdl dfSdL_system_2noise (Z, \<omega>) () \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  obtain P where fe: "dfresh_end P (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; dfassign [x \<leadsto> x/2]) Z"
    using dfexample_2noise_fresh_end[OF Z] by blast
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (SdL_fdia dfSHP_example_2noise (lift_sdl ?f)) (Z, \<omega>) ()) \<le> 1/3"
    unfolding dfSHP_example_2noise_def
  proof (rule dfresh_diff_md[OF noise2_c2 noise2_sde_meas noise2_phi_meas _ noise2_generator _ fe])
    show "\<And>s. 0 \<le> (x\<^sup>2 + y\<^sup>2)\<^sub>e s" by simp
    show "0 < (1::real)" by simp
    fix \<omega> assume "\<omega> \<in> space M"
    show "app_sdl (SdL_fdia (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; dfassign [x \<leadsto> x/2]) (lift_sdl ?f)) (Z, \<omega>) ()
        \<le> ereal (1 * (1/3))"
      by (rule dfexample_2noise_step[OF pre])
  qed
  then show ?thesis unfolding dfSdL_system_2noise_def by (simp only: one_ereal_def[symmetric])
qed

end

end

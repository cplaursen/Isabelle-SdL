theory SdL_Dense_Fresh_example_2D
  imports SdL_Dense_Fresh_example SdL_Dense_example_2D
begin

locale SdL_example_fresh_2d = SdL_example_fresh +
  assumes put_y_meas: "(\<lambda>(k, v). put\<^bsub>y\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S"
begin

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

lemma example_2d_sde_meas: "sde_meas_md S (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H"
  unfolding sde_meas_md_def
proof (intro conjI allI)
  show "(\<lambda>(k, v). put\<^bsub>x +\<^sub>L y\<^esub> k v) \<in> S \<Otimes>\<^sub>M borel \<rightarrow>\<^sub>M S" by (rule put_xy_meas)
  show "example_b_2d \<in> borel_measurable S" by measurable
  show "\<And>i. (\<lambda>k. example_\<sigma>_2d k i) \<in> borel_measurable S" by measurable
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

definition "dfSHP_example_2d \<equiv>
  ((dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) ;\<^sub>D dSDE_fresh (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H)"

definition "dfSdL_system_2d \<equiv> dfdia dfSHP_example_2d (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e))"

theorem dfexample_2d:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3" and Z: "Z \<in> space S"
  shows "\<P>(\<omega> in M. app_sdl dfSdL_system_2d (Z, \<omega>) () \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  obtain P where fe: "dfresh_end P (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) Z"
    using dfexample_fresh_end[OF Z] by blast
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (dfdia dfSHP_example_2d (lift_sdl ?f)) (Z, \<omega>) ()) \<le> 1/3"
    unfolding dfSHP_example_2d_def
  proof (rule dfresh_diff_md[OF example_2d_c2 example_2d_sde_meas example_phi_meas _ example_2d_generator _ fe])
    show "\<And>s. 0 \<le> (x\<^sup>2 + y\<^sup>2)\<^sub>e s" by simp
    show "0 < (1::real)" by simp
    fix \<omega> assume "\<omega> \<in> space M"
    show "app_sdl (dfdia (dftest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dfassign [x \<leadsto> x/2]) (lift_sdl ?f)) (Z, \<omega>) ()
        \<le> ereal (1 * (1/3))"
      by (rule dfexample_step[OF pre])
  qed
  then show ?thesis unfolding dfSdL_system_2d_def by (simp only: one_ereal_def[symmetric])
qed

lemma dfexample_2d_fails:
  assumes "1 \<le> get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2"
  shows "\<P>(\<omega> in M. app_sdl dfSdL_system_2d (Z, \<omega>) () \<ge> 1) = 1"
proof -
  have "{\<omega> \<in> space M. 1 \<le> app_sdl dfSdL_system_2d (Z, \<omega>) ()} = space M"
  proof (intro equalityI subsetI)
    fix \<omega> assume "\<omega> \<in> space M"
    have "app_sdl (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (Z, \<omega>) () \<le> app_sdl dfSdL_system_2d (Z, \<omega>) ()"
      unfolding dfSdL_system_2d_def by (rule sdl_le_app[OF dfdia_ge])
    moreover have "(1::ereal) \<le> app_sdl (lift_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) (Z, \<omega>) ()"
      using assms by (simp add: SdL_fun.rep_eq one_ereal_def)
    ultimately show "\<omega> \<in> {\<omega> \<in> space M. 1 \<le> app_sdl dfSdL_system_2d (Z, \<omega>) ()}"
      using \<open>\<omega> \<in> space M\<close> by (auto dest: order_trans)
  qed auto
  then show ?thesis
    by (simp add: prob_space.prob_space[OF sdl_prob_space])
qed

end

end

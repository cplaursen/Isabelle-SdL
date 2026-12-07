theory SdL_Dense_example_2D
  imports SdL_Dense_example SdL_Time_example_2D
begin

context SdL_example_sde
begin

definition "dSHP_example_2d \<equiv>
  ((dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) ;\<^sub>D dSDE (x +\<^sub>L y) example_b_2d example_\<sigma>_2d H)"

definition "dSdL_system_2d \<equiv> dfdia dSHP_example_2d (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"

lemma dexample_2d:
  assumes pre: "get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2 \<le> 1/3"
  shows "\<P>(\<omega> in M. dSdL_system_2d Z \<omega> \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> app_sdl (dfdia dSHP_example_2d ?f) Z \<omega>) \<le> 1/3"
    unfolding dSHP_example_2d_def
  proof (rule ddiff_md[OF example_2d_c2 _ _ _ example_2d_generator dexample_end])
    show "0 < (1::real)" by simp
    show "0 \<le> ?f" by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix \<omega>
    show "app_sdl (dfdia (dtest (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>D dassign [x \<leadsto> x/2]) ?f) Z \<omega> \<le> ereal (1 * (1/3))"
      by (rule dexample_step[OF pre])
  qed
  then show ?thesis unfolding dSdL_system_2d_def by (simp only: one_ereal_def[symmetric])
qed

lemma dexample_2d_fails:
  assumes "1 \<le> get\<^bsub>x\<^esub> Z ^ 2 + get\<^bsub>y\<^esub> Z ^ 2"
  shows "\<P>(\<omega> in M. dSdL_system_2d Z \<omega> \<ge> 1) = 1"
proof -
  have "{\<omega> \<in> space M. 1 \<le> dSdL_system_2d Z \<omega>} = space M"
  proof (intro equalityI subsetI)
    fix \<omega> assume "\<omega> \<in> space M"
    have "app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega> \<le> dSdL_system_2d Z \<omega>"
      unfolding dSdL_system_2d_def by (rule sdl_le_app[OF dfdia_ge])
    moreover have "(1::ereal) \<le> app_sdl (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e) Z \<omega>"
      using assms by (simp add: SdL_fun.rep_eq one_ereal_def)
    ultimately show "\<omega> \<in> {\<omega> \<in> space M. 1 \<le> dSdL_system_2d Z \<omega>}"
      using \<open>\<omega> \<in> space M\<close> by (auto dest: order_trans)
  qed auto
  then show ?thesis
    by (simp add: prob_space.prob_space[OF sdl_prob_space])
qed

end

end

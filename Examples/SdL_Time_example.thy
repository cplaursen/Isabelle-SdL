theory SdL_Time_example
  imports "SdL_SDE.SdL_SDE_Scalar"
begin

dataspace SdL_Time_example =
  variables
    x :: real
    y :: real

context SdL_Time_example
begin

abbreviation "H \<equiv> (x\<^sup>2 + y\<^sup>2 < 10)\<^sub>e"

end

context SdL_Time_example begin

lemma fdia_seq_discrete:
  "SdL_fdia_time (SHP_seq_time (discrete_SHP_time P) \<beta>) f k \<omega>
    = (case P k \<omega> of None \<Rightarrow> 0 | Some k' \<Rightarrow> SdL_fdia_time \<beta> f k' \<omega>)"
  apply (cases "P k \<omega>")
  apply (auto simp: SdL_fdia_time.rep_eq SHP_seq_time.rep_eq discrete_SHP_time.rep_eq case_prod_beta)
  apply (rule Sup_eqI)
  apply auto
  apply (rule arg_cong[where f=Sup])
  apply (auto simp: not_less)
  done

lemma example_step:
  "(\<langle>SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]\<rangle>\<^sub>T
      (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) Z \<omega> \<le> ereal (1 * (1/3))"
  unfolding SHP_test_time_def
  apply (simp add: fdia_seq_discrete assign_time SdL_fun.rep_eq)
  apply (simp add: subst_app_def usubst_eval power_divide)
  apply (insert zero_le_power2[of "get\<^bsub>x\<^esub> Z"])
  apply linarith
  done

end

text \<open> The example in a probabilistic setting with SDE semantics. \<close>

locale SdL_example_sde = SdL_Time_example x y + sdl_brownian W F S
  for x y :: "real \<Longrightarrow> 's::scene_space"
    and W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
begin

text \<open> Scalar version of the original two-dimensional SDE
  @{text "dx = -x/2 dt - y dW, dy = -y/2 dt + x dW"}: only @{term x} moves, by
  @{text "dx = -x/2 dt + x dW"}, so that the generator of @{text "x\<^sup>2 + y\<^sup>2"} is still 0. \<close>

abbreviation "example_SDE \<equiv> SDE1_time x (- $x / 2)\<^sub>e ($x)\<^sub>e H"

definition "SHP_example \<equiv> ((SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
  ;\<^sub>T SHP_assign_time [x \<leadsto> x/2])
  ;\<^sub>T example_SDE)"

definition "SdL_system \<equiv> \<langle>SHP_example\<rangle>\<^sub>T (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"

lemma example_coeffs: "sde_coeffs x (- $x / 2)\<^sub>e ($x)\<^sub>e H"
  by (rule sde_coeffs_global[of 1]) simp_all

lemma example_open: "sde_open x H"
  unfolding sde_open_def by (simp, intro allI open_Collect_less continuous_intros)

lemma example_c2: "sde_c2 x H (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  \<comment> \<open>Along a slice, v \<mapsto> v^2 + c: f' = 2v, f'' = 2 (ito_c2_on_def, derivative_eq_intros).\<close>
  unfolding sde_c2_def
  apply (intro allI impI conjI)
   apply (rule exI[of _ "\<lambda>v. 2 * v"], rule exI[of _ "\<lambda>_. 2"], unfold ito_c2_on_def, intro conjI ballI)
      apply (auto intro!: derivative_eq_intros)[1]
     apply (auto intro!: derivative_eq_intros)[1]
    apply (auto intro!: continuous_intros)[1]
  apply (auto intro!: continuous_intros)[1]
  done

lemma example_c2_on:
  "ito_c2_on {v. H (put\<^bsub>x\<^esub> k v)} (\<lambda>v. ((x\<^sup>2 + y\<^sup>2)\<^sub>e) (put\<^bsub>x\<^esub> k v)) (\<lambda>v. 2 * v) (\<lambda>_. 2)"
  unfolding ito_c2_on_def
  apply (intro conjI ballI)
    apply (auto intro!: derivative_eq_intros)[1]
   apply (auto intro!: derivative_eq_intros)[1]
  apply (auto intro!: continuous_intros)[1]
  done

lemma example_det_end:
  "SHP_det_end (SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]) Z ([x \<leadsto> x/2] Z)"
  by (rule SHP_det_end_seq[OF SHP_det_end_test SHP_det_end_assign])

lemma example:
  shows "\<P>(\<omega> in M. SdL_system Z \<omega> \<ge> 1) \<le> 1/3"
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> SdL_fdia_time ((SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
          ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]) ;\<^sub>T example_SDE) ?f Z \<omega>) \<le> 1/3"
  proof (rule diff)
    show "vwb_lens x" by simp
    show "sde_coeffs x (- $x / 2)\<^sub>e ($x)\<^sub>e H" by (rule example_coeffs)
    show "sde_open x H" by (rule example_open)
    show "sde_c2 x H (x\<^sup>2 + y\<^sup>2)\<^sub>e" by (rule example_c2)
    show "SHP_det_end (SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]) Z ([x \<leadsto> x/2] Z)"
      by (rule example_det_end)
    show "0 < (1::real)"
      by simp
    show "0 \<le> ?f"
      by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix \<omega>
    show "(\<langle>SHP_test_time (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;\<^sub>T SHP_assign_time [x \<leadsto> x/2]\<rangle>\<^sub>T ?f) Z \<omega>
          \<le> ereal (1 * (1/3))"
      by (rule example_step)
    show "H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e ?f \<le> 0"
      \<comment> \<open> Generator of x^2 + y^2: -x/2 * 2x + x^2 * 2 / 2 = 0, via L_SdL_fun_slice. \<close>
    proof (rule SdL_leqI)
      fix k \<omega>
      show "app_sdl (H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e ?f) k \<omega> \<le> app_sdl 0 k \<omega>"
      proof (cases "H k")
        case True
        have "app_sdl (L x (- $x / 2)\<^sub>e ($x)\<^sub>e ?f) (put\<^bsub>x\<^esub> k (get\<^bsub>x\<^esub> k)) \<omega> =
            ereal (ito_generator (\<lambda>u. (- $x / 2)\<^sub>e (put\<^bsub>x\<^esub> k u)) (\<lambda>u. ($x)\<^sub>e (put\<^bsub>x\<^esub> k u))
              (\<lambda>v. 2 * v) (\<lambda>_. 2) (get\<^bsub>x\<^esub> k))"
          by (rule L_SdL_fun_slice[OF _ example_open example_c2_on]) (use True in simp_all)
        also have "\<dots> = 0" by (simp add: ito_generator_def power2_eq_square)
        finally show ?thesis
          using True by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
      next
        case False
        then show ?thesis
          by (simp add: SdL_imp_def times_sdl.rep_eq iverson.rep_eq zero_sdl.rep_eq)
      qed
    qed
  qed
  then show ?thesis
    unfolding SdL_system_def SHP_example_def
    by (simp only: one_ereal_def[symmetric])
qed

end
end

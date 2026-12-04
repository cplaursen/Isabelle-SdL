theory SdL_example
  imports SdL_SDE_sem
begin

text_raw \<open>\DefineSnippet{SdL_example_dataspace}{\<close>
dataspace SdL_example =
  variables
    x :: real
    y :: real
text_raw \<open>}%EndSnippet\<close>

context SdL_example
begin

text_raw \<open>\DefineSnippet{SdL_example_H}{\<close>
abbreviation "H \<equiv> (x\<^sup>2 + y\<^sup>2 < 10)\<^sub>e"
text_raw \<open>}%EndSnippet\<close>

end

context SdL_example begin

lemma fdia_seq_discrete:
  "SdL_fdia (SHP_seq (discrete_SHP P) \<beta>) f k \<omega>
    = (case P k \<omega> of None \<Rightarrow> 0 | Some k' \<Rightarrow> SdL_fdia \<beta> f k' \<omega>)"
  apply (cases "P k \<omega>")
  apply (auto simp: SdL_fdia.rep_eq SHP_seq.rep_eq discrete_SHP.rep_eq case_prod_beta)
  apply (rule Sup_eqI)
  apply auto
  apply (rule arg_cong[where f=Sup])
  apply (auto simp: not_less)
  done

lemma example_step:
  "(\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]\<rangle>
      (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)) Z \<omega> \<le> ereal (1 * (1/3))"
  unfolding SHP_test_def
  apply (simp add: fdia_seq_discrete assign SdL_fun.rep_eq)
  apply (simp add: subst_app_def usubst_eval power_divide)
  apply (insert zero_le_power2[of "get\<^bsub>x\<^esub> Z"])
  apply linarith
  done

end

text \<open> The example in a probabilistic setting with SDE semantics. \<close>

locale SdL_example_sde = SdL_example x y + sdl_brownian W F S
  for x y :: "real \<Longrightarrow> 's::scene_space"
    and W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
begin

text \<open> Scalar version of the original two-dimensional SDE
  @{text "dx = -x/2 dt - y dW, dy = -y/2 dt + x dW"}: only @{term x} moves, by
  @{text "dx = -x/2 dt + x dW"}, so that the generator of @{text "x\<^sup>2 + y\<^sup>2"} is still 0. \<close>

text_raw \<open>\DefineSnippet{SdL_example_sde}{\<close>
abbreviation "example_SDE \<equiv> SDE x (- $x / 2)\<^sub>e ($x)\<^sub>e H"
text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{SdL_example_SHP}{\<close>
definition "SHP_example \<equiv> ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
  ; SHP_assign [x \<leadsto> x/2])
  ; example_SDE)"
text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{SdL_example_SdL}{\<close>
definition "SdL_system \<equiv> \<langle>SHP_example\<rangle> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"
text_raw \<open>}%EndSnippet\<close>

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
  "SHP_det_end (SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]) Z ([x \<leadsto> x/2] Z)"
  by (rule SHP_det_end_seq[OF SHP_det_end_test SHP_det_end_assign])

text_raw \<open>\DefineSnippet{SdL_example_proof}{\<close>
lemma example:
  shows "\<P>(\<omega> in M. SdL_system Z \<omega> \<ge> 1) \<le> 1/3"
text_raw \<open>}%EndSnippet\<close>
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> SdL_fdia ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
          ; SHP_assign [x \<leadsto> x/2]) ; example_SDE) ?f Z \<omega>) \<le> 1/3"
  proof (rule diff)
    show "vwb_lens x" by simp
    show "sde_coeffs x (- $x / 2)\<^sub>e ($x)\<^sub>e H" by (rule example_coeffs)
    show "sde_open x H" by (rule example_open)
    show "sde_c2 x H (x\<^sup>2 + y\<^sup>2)\<^sub>e" by (rule example_c2)
    show "SHP_det_end (SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]) Z ([x \<leadsto> x/2] Z)"
      by (rule example_det_end)
    show "0 < (1::real)"
      by simp
    text_raw \<open>\DefineSnippet{SdL_example_subgoal_1}{\<close>
    show "0 \<le> ?f"
    text_raw \<open>}%EndSnippet\<close>
      by (rule SdL_leqI) (simp add: SdL_fun.rep_eq zero_sdl.rep_eq)
    fix \<omega>
    text_raw \<open>\DefineSnippet{SdL_example_subgoal_2}{\<close>
    show "(\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]\<rangle> ?f) Z \<omega>
          \<le> ereal (1 * (1/3))"
    text_raw \<open>}%EndSnippet\<close>
      by (rule example_step)
    text_raw \<open>\DefineSnippet{SdL_example_subgoal_3}{\<close>
    show "H \<longrightarrow>\<^sub>S L x (- $x / 2)\<^sub>e ($x)\<^sub>e ?f \<le> 0"
    text_raw \<open>}%EndSnippet\<close>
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

theory SdL_example
  imports SdL_SDE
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

locale SdL_example_sde = SdL_example x y + sdl_diff W F S SDE
  for x y :: "real \<Longrightarrow> 's::scene_space"
    and W :: "(real, 'a, real) stochastic_process" and F :: "real \<Rightarrow> 'a measure"
    and S :: "'s measure"
    and SDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp"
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
      sorry \<comment> \<open> needs a definition of the generator @{const L} (Phase 4) \<close>
  qed
  then show ?thesis
    unfolding SdL_system_def SHP_example_def
    by (simp only: one_ereal_def[symmetric])
qed

end
end

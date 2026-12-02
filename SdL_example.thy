theory SdL_example
  imports SdL_prob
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

text_raw \<open>\DefineSnippet{SdL_example_sde}{\<close>
abbreviation "example_SDE \<equiv> SDE
    (\<lambda>_. [x \<leadsto> -x/2, y \<leadsto> -y/2])
    (\<lambda>_ _ _. [x \<leadsto> -y, y \<leadsto> x])
    H"
  text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{SdL_example_SHP}{\<close>
definition "SHP_example \<equiv> ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e 
  ; SHP_assign [x \<leadsto> x/2])
  ; example_SDE)"
  text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{SdL_example_SdL}{\<close>
definition "SdL_system \<equiv> \<langle>SHP_example\<rangle> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"
text_raw \<open>}%EndSnippet\<close>
(* definition "L \<equiv> undefined" *)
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

text_raw \<open>\DefineSnippet{SdL_example_proof}{\<close>
lemma example:
  assumes "prob_space M"
  shows "\<P>(\<omega> in M. SdL_system Z \<omega> \<ge> 1) \<le> 1/3"
text_raw \<open>}%EndSnippet\<close>
proof -
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  have "\<P>(\<omega> in M. ereal 1 \<le> SdL_fdia ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e
          ; SHP_assign [x \<leadsto> x/2]) ; example_SDE) ?f Z \<omega>) \<le> 1/3"
  proof (rule diff[OF assms])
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
    show "H \<longrightarrow>\<^sub>S L (\<lambda>_. [x \<leadsto> - $x / 2, y \<leadsto> - $y / 2])
                    (\<lambda>_ _ _. [x \<leadsto> - $y, y \<leadsto> $x]) ?f \<le> 0"
    text_raw \<open>}%EndSnippet\<close>
      sorry \<comment> \<open> needs a definition of the generator @{const L} (Phase 4) \<close>
  qed
  then show ?thesis
    unfolding SdL_system_def SHP_example_def
    by (simp only: one_ereal_def[symmetric])
qed

end
end

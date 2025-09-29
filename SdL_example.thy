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

text_raw \<open>\DefineSnippet{SdL_example_proof}{\<close>
lemma example:
  assumes "prob_space M"
  shows "\<P>(x in M. SdL_system Z x \<ge> 1) \<le> 1/3"
  unfolding SdL_system_def SHP_example_def
proof (rule prob_space.diff'[OF assms])
  text_raw \<open>}%EndSnippet\<close>
  text_raw \<open>\DefineSnippet{SdL_example_subgoal_1}{\<close>
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  show "0 \<le> H \<longrightarrow>\<^sub>S ?f"
  text_raw \<open>}%EndSnippet\<close>
    apply (rule SdL_imp_ge_0)
    apply transfer
    by (auto simp: le_fun_def split: option.split)
  fix \<omega>
  text_raw \<open>\DefineSnippet{SdL_example_subgoal_2_step_1}{\<close>
  have "\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ; SHP_assign [x \<leadsto> x/2]\<rangle>(H \<longrightarrow>\<^sub>S ?f) \<le> 
  \<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (SdL_imp H ?f \<squnion> \<langle>SHP_assign [x \<leadsto> x/2]\<rangle> SdL_imp H ?f)"
    by (rule seq)
  text_raw \<open>}%EndSnippet\<close>

  text_raw \<open>\DefineSnippet{SdL_example_subgoal_2_step_2}{\<close>
  also have "... \<le> \<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (H \<longrightarrow>\<^sub>S ?f)"
    apply (simp add: test)
    apply (insert indeps vwbs)
    unfolding SdL_imp_def apply (subst assign')
    apply transfer
    apply (expr_auto add: le_fun_def field_simps)
    done
  text_raw \<open>}%EndSnippet\<close>
  text_raw \<open>\DefineSnippet{SdL_example_subgoal_2_step_3}{\<close>
  finally have *: "\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1 / 3)\<^sub>e 
                  ; SHP_assign [x \<leadsto> x / 2]\<rangle> H \<longrightarrow>\<^sub>S ?f
  \<le> \<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1 / 3)\<^sub>e\<rangle> H \<longrightarrow>\<^sub>S ?f" .
  text_raw \<open>}%EndSnippet\<close>
  text_raw \<open>\DefineSnippet{SdL_example_subgoal_2_step_4}{\<close>
  moreover have "\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (H \<longrightarrow>\<^sub>S ?f) Z \<omega> \<le> 1 * (1/3)"
    apply (simp add: test SdL_imp_def)
    apply transfer
    apply auto
    done
  text_raw \<open>}%EndSnippet\<close>
  text_raw \<open>\DefineSnippet{SdL_example_subgoal_2_step_5}{\<close>
  ultimately show "(\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1 / 3)\<^sub>e 
    ; SHP_assign [x \<leadsto> x / 2]\<rangle> (H \<longrightarrow>\<^sub>S ?f)) Z \<omega> \<le> 1 * (1 / 3)"
    unfolding less_eq_sdl.rep_eq le_fun_def apply auto[1]
    apply (erule allE[where x=Z])
    apply (erule allE[where x=\<omega>])
    by linarith
  text_raw \<open>}%EndSnippet\<close>

  text_raw \<open>\DefineSnippet{SdL_example_subgoal_3}{\<close>
  show "(H \<longrightarrow>\<^sub>S L (\<lambda>_. [x \<leadsto> - $x / 2, y \<leadsto> - $y / 2])
         (\<lambda>_ _ _. [x \<leadsto> - $y, y \<leadsto> $x])
         (SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e))
       \<le> 0"
  text_raw \<open>}%EndSnippet\<close>
  proof
    have "L (\<lambda>_. [x \<leadsto> - $x / 2, y \<leadsto> - $y / 2]) (\<lambda>_ _ _. [x \<leadsto> - $y, y \<leadsto> $x]) (SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e) =
        undefined"
      sorry
    then show "L (\<lambda>_. [x \<leadsto> - $x / 2, y \<leadsto> - $y / 2]) (\<lambda>_ _ _. [x \<leadsto> - $y, y \<leadsto> $x]) (SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e) \<le> 0"
      sorry
  qed
qed

end
end

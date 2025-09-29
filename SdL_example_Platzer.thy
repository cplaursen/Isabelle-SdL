theory SdL_example_Platzer
  imports SdL_prob_Platzer
begin

dataspace SdL_example =
  variables
    x :: real
    y :: real

context SdL_example
begin

abbreviation "H \<equiv> (x\<^sup>2 + y\<^sup>2 < 10)\<^sub>e"

abbreviation "Ex_SDE \<equiv> SDE (\<lambda>_. [x \<leadsto> -x/2, y \<leadsto> -y/2]) (\<lambda>_ _ _. [x \<leadsto> -y, y \<leadsto> x]) H"
definition "SHP_example \<equiv> ((SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;; SHP_assign [x \<leadsto> x/2]) ;;
  Ex_SDE)"

definition "SdL_system \<equiv> \<langle>SHP_example\<rangle> (SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e)"
(* definition "L \<equiv> undefined" *)
end


lemma transfer_sdl_sup_left [transfer_rule]:
  shows "Transfer.Rel (rel_fun (pcr_sdl (=) (=)) (rel_fun (=) (pcr_sdl (=) (=)))) (\<lambda>f g Z \<omega>. f Z \<omega> \<squnion> app_sdl g Z \<omega>) (\<squnion>)"
  apply (intro Rel_abs)
  apply (simp add: Transfer.Rel_def)
  sorry


context SdL_example begin

lemma example:
  assumes "prob_space M"
  shows "\<P>(x in M. SdL_system Z x \<ge> 1) \<le> 1/3"
  unfolding SdL_system_def SHP_example_def
proof (rule prob_space.diff'[OF assms])
  let ?f = "SdL_fun (x\<^sup>2 + y\<^sup>2)\<^sub>e"
  show "0 \<le> SdL_imp H ?f"
    apply (rule SdL_imp_ge_0)
    apply transfer
    by (auto simp: le_fun_def split: option.split)
  fix \<omega>
  have "\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e ;; SHP_assign [x \<leadsto> x/2]\<rangle>(H \<longrightarrow>\<^sub>S ?f) \<le> 
  \<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (SdL_imp H ?f \<squnion> \<langle>SHP_assign [x \<leadsto> x/2]\<rangle> SdL_imp H ?f)"
    by (rule seq)
  also have "... \<le> \<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (SdL_imp H ?f)"
    apply (simp add: assign' test)
    apply (insert indeps vwbs)
    unfolding SdL_imp_def apply transfer
     defer
    apply (rule transfer_sdl_sup_left)
    apply (subst mk_sdl_inverse)
     apply (intro CollectI wb_SdL_I)
      apply auto
    apply (expr_auto add: le_fun_def field_simps)
    apply subst_eval
    apply (simp add: field_simps)
    done
  finally have *: "\<langle>SHP_test (($x)\<^sup>2 + ($y)\<^sup>2 \<le> 1 / 3)\<^sub>e ;; SHP_assign [x \<leadsto> $x / 2]\<rangle> H \<longrightarrow>\<^sub>S SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e
  \<le> \<langle>SHP_test (($x)\<^sup>2 + ($y)\<^sup>2 \<le> 1 / 3)\<^sub>e\<rangle> H \<longrightarrow>\<^sub>S SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e" .
  moreover have "\<langle>SHP_test (x\<^sup>2 + y\<^sup>2 \<le> 1/3)\<^sub>e\<rangle> (SdL_imp H ?f) Z \<omega> \<le> 1 * (1/3)"
    apply (simp add: test SdL_imp_def)
    apply transfer
    apply auto
    done
  ultimately show "(\<langle>SHP_test (($x)\<^sup>2 + ($y)\<^sup>2 \<le> 1 / 3)\<^sub>e ;; SHP_assign [x \<leadsto> $x / 2]\<rangle>
         (SdL_imp H (SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e))) Z \<omega> \<le> 1 * (1 / 3)"
    unfolding less_eq_sdl.rep_eq le_fun_def apply auto[1]
    apply (erule allE[where x=Z])
    apply (erule allE[where x=\<omega>])
    by linarith

  show "H \<longrightarrow>\<^sub>S L (\<lambda>_. [x \<leadsto> - $x / 2, y \<leadsto> - $y / 2]) (\<lambda>_ _ _. [x \<leadsto> - $y, y \<leadsto> $x]) (SdL_fun (($x)\<^sup>2 + ($y)\<^sup>2)\<^sub>e) \<le> 0"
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

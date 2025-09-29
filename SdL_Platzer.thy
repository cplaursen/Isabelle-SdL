theory SdL_Platzer
  imports SHP_Platzer
begin

section \<open> SdL \<close>
text \<open> First condition maps undefined states to 0, second stipulates that f may only apply Z to \<omega> \<close>

definition \<zeta> :: "(('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> real" where
"\<zeta> f k \<omega> = f (\<lambda>x \<in> {\<omega>}. Some k) \<omega>"

text_raw \<open>\DefineSnippet{wb_SdL_bij}{\<close>
definition wb_SdL :: "(('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> bool" where
"wb_SdL f = (\<forall>Z \<omega>. (Z \<omega> = None \<longrightarrow> f Z \<omega> = 0) \<and>
            f Z \<omega> = f (\<lambda>x\<in>{\<omega>}. Z x) \<omega>)"

definition \<xi> :: "('s \<Rightarrow> 'a \<Rightarrow> real) \<Rightarrow> ('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> real" where
"\<xi> f Z \<omega> = (case Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>)"

lemma wb_SdL_bij: "bij_betw \<xi> UNIV (Collect wb_SdL)"
text_raw \<open>}%EndSnippet\<close>
  apply (rule bij_betwI[where g=\<zeta>])
  unfolding \<xi>_def wb_SdL_def \<zeta>_def apply simp_all
  apply (auto split: option.split intro!: ext)
  apply (metis (mono_tags) restrict_ext singletonD)
  done
lemma wb_SdL_I[intro]:
  assumes "\<And>Z \<omega>. Z \<omega> = None \<Longrightarrow> f Z \<omega> = 0"
      and "\<And>Z \<omega>. f Z \<omega> = f (restrict Z {\<omega>}) \<omega>"
  shows "wb_SdL f"
  unfolding wb_SdL_def using assms by auto

lemma wb_SdL_D1: "wb_SdL f \<Longrightarrow> Z \<omega> = None \<Longrightarrow> f Z \<omega> = 0"
  by (metis wb_SdL_def)

lemma wb_SdL_D2: "wb_SdL f \<Longrightarrow> f Z \<omega> = f (restrict Z {\<omega>}) \<omega>"
  unfolding wb_SdL_def by blast

typedef ('a, 's) sdl = "{f :: ('a \<rightharpoonup> 's) \<Rightarrow> 'a \<Rightarrow> real. wb_SdL f}"
  morphisms app_sdl mk_sdl
  by (auto intro: exI[where x="\<lambda> _ _. 0"])

setup_lifting type_definition_sdl

declare [[coercion app_sdl]]

lemma wb_app_sdl[simp]: "wb_SdL (app_sdl f)"
  using app_sdl by auto

lemma app_sdl_eqI: "(\<And>Z \<omega>. app_sdl f Z \<omega> = app_sdl g Z \<omega>) \<Longrightarrow> f = g"
  using app_sdl_inject by blast

lemma app_sdl_None[simp]: "P Z \<omega> = None \<Longrightarrow> app_sdl f (P Z) \<omega> = 0"
  by (metis app_sdl mem_Collect_eq wb_SdL_D1)

instantiation sdl :: (type, type) order begin

lift_definition less_eq_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
"\<lambda>f g. \<forall>Z. f Z \<le> g Z" .

lift_definition less_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
"\<lambda>f g. f \<le> g \<and> (\<exists>Z \<omega>. f Z \<omega> < g Z \<omega>)" .

instance proof
  fix x :: "('a, 'b) sdl"
  show "x \<le> x" by (transfer, auto)
  fix y :: "('a, 'b) sdl"
  show "x < y = (x \<le> y \<and> \<not> y \<le> x)"
    by (transfer, smt (verit, ccfv_SIG) le_fun_def)
  show "x \<le> y \<Longrightarrow> y \<le> x \<Longrightarrow> x = y"
    by (transfer, auto simp add: antisym le_fun_def)
  fix z
  show "x \<le> y \<Longrightarrow> y \<le> z \<Longrightarrow> x \<le> z"
    apply transfer
    using order_trans by fast
qed
end

lemma SdL_leqI:
  fixes f g :: "('a, 'b) sdl"
  shows "(\<And>Z \<omega>. f Z \<omega> \<le> g Z \<omega>) \<Longrightarrow> f \<le> g"
  by (transfer, simp add: le_fun_def)

instantiation sdl :: (type, type) lattice begin

lift_definition inf_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>f g Z \<omega>. min (f Z \<omega>) (g Z \<omega>)"
  by (simp add: wb_SdL_def)

lift_definition sup_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>f g Z \<omega>. max (f Z \<omega>) (g Z \<omega>)"
  by (simp add: wb_SdL_def)

instance
  by (intro_classes; transfer; simp add: inf_sdl.rep_eq sup_sdl.rep_eq le_fun_def)
end

instantiation sdl :: (type, type) real_vector begin

lift_definition uminus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is "\<lambda>f Z \<omega>. - f Z \<omega>"
  by (simp add: wb_SdL_def)

lift_definition zero_sdl :: "('a, 'b) sdl" is "\<lambda>Z \<omega>. 0"
  by blast

lift_definition minus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>f g Z \<omega>. f Z \<omega> - g Z \<omega>"
  by (simp add: wb_SdL_def)

lift_definition plus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>f g Z \<omega>. f Z \<omega> + g Z \<omega>"
  by (simp add: wb_SdL_def)

lift_definition scaleR_sdl :: "real \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>r f Z \<omega>. r * f Z \<omega>"
  by (simp add: wb_SdL_def)

instance
  by (intro_classes; transfer, simp add: field_simps)
end

instantiation sdl :: (type, type) ring begin

lift_definition times_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
"\<lambda>f g Z \<omega>. f Z \<omega> * g Z \<omega>"
  by (simp add: wb_SdL_def)

instance
  by (intro_classes; transfer, simp add: field_simps)
end

lift_definition SdL_fun :: "('s \<Rightarrow> real) \<Rightarrow> ('a, 's) sdl" is
"\<lambda> P Z \<omega>. (case Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> P x)"
  by (simp add: wb_SdL_def)

lift_definition iverson :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl" is
"\<lambda>H Z \<omega>. if map_option H (Z \<omega>) = Some True then 1 else 0"
  by (simp add: wb_SdL_def)

definition SdL_imp :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" (infix "(\<longrightarrow>\<^sub>S)" 55) where
"H \<longrightarrow>\<^sub>S f = iverson H * f"

lemma SdL_imp_ge_0 [intro]: "0 \<le> f \<Longrightarrow> 0 \<le> SdL_imp H f"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

lemma SdL_imp_le_0 [intro]: "f \<le> 0 \<Longrightarrow> SdL_imp H f \<le> 0"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

lift_definition SdL_fdia :: "('a, 's) shp \<Rightarrow> ('a,'s) sdl \<Rightarrow> ('a, 's) sdl" is
"\<lambda> \<alpha> f Z \<omega>. (\<Squnion> {f (fst (\<alpha> Z) t) \<omega> | t. 0 \<le> t \<and> t \<le> snd (\<alpha> Z) \<omega>})"
proof (rule wb_SdL_I, goal_cases)
  case (1 \<alpha> f Z \<omega>)
  then have process_None: "fst (\<alpha> Z) t \<omega> = None" for t
    by (simp add: wb_SHP_D1)
  then have "\<Squnion> {f (fst (\<alpha> Z) t) \<omega> |t. 0 \<le> t \<and> t \<le> snd (\<alpha> Z) \<omega>} = \<Squnion> {0 | t. 0 \<le> t \<and> t \<le> snd (\<alpha> Z) \<omega>}"
    apply (intro arg_cong[where f = Sup] Collect_cong)
    by (simp add: 1 process_None wb_SdL_D1)
  also have "... = 0"
    using 1(1) by (auto intro!: cSup_eq_maximum)
  finally show ?case .
next
  case (2 \<alpha> f Z \<omega>)
  then show ?case
    apply (simp add: setcompr_eq_image)
    apply (intro SUP_cong Collect_cong)
     apply safe
    apply (metis wb_SHP_D4)
     apply (metis wb_SHP_D4)
    apply (smt (verit, ccfv_SIG) restrict_ext singleton_iff wb_SHP_D3 wb_SdL_D2)
    done
qed

syntax "_fdia" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("\<langle>_\<rangle> _")
translations "_fdia \<alpha> f" == "CONST SdL_fdia \<alpha> f"

lemma fdia_discrete: 
  assumes "wb_discrete_SHP P"
  shows "SdL_fdia (discrete_SHP P) f Z \<omega> = (case P Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f (P Z) \<omega>)"
proof -
  have 1: "{f (SHP_process (discrete_SHP P) Z t) \<omega> |t. 0 \<le> t \<and> t \<le> 0} = {f (SHP_process (discrete_SHP P) Z 0) \<omega>}"
    by auto
  have "SdL_fdia (discrete_SHP P) f Z \<omega> = \<Squnion> {f (SHP_process (discrete_SHP P) Z t) \<omega> |t. 0 \<le> t \<and> t \<le> 0}"
    apply transfer'
    by (auto intro: arg_cong[where f=Sup] Collect_cong simp: discrete_SHP.rep_eq)
  also with 1 have "... = f (SHP_process (discrete_SHP P) Z 0) \<omega>"
    by simp
  also have "... = (case P Z \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f (P Z) \<omega>)"
    by (simp add: assms split: option.splits)
  finally show ?thesis .
qed

lemma fdia_mono: "f \<le> g \<Longrightarrow> SdL_fdia \<alpha> f \<le> SdL_fdia \<alpha> g"
  apply (rule SdL_leqI)
  unfolding less_eq_sdl_def apply transfer
  apply (rule cSup_mono)
    apply auto[1]
    (* Need to specify that SHS can't diverge for the bdd_above proof obligation*)
  unfolding bdd_above_def
  oops

axiomatization where
  seq: "SdL_fdia (SHP_seq \<alpha> \<beta>) f \<le> SdL_fdia \<alpha> (f \<squnion> SdL_fdia \<beta> f)" and
    seq': "f \<le> SdL_fdia \<beta> f \<Longrightarrow> SdL_fdia (SHP_seq \<alpha> \<beta>) f \<le> SdL_fdia \<alpha> (SdL_fdia \<beta> f)" and
    seq_cont: "SdL_fdia (SHP_seq \<alpha> \<beta>) f \<le> SdL_fdia \<alpha> (SdL_fdia \<beta> f)" and (* if \<beta> continuous at 0 a.s. *)
    scale: "SdL_fdia \<alpha> (l *\<^sub>R f) = l *\<^sub>R SdL_fdia \<alpha> f" and
    pos: "0 \<le> f \<Longrightarrow> 0 \<le> SdL_fdia \<alpha> f" and
    mon: "f \<le> g \<Longrightarrow> SdL_fdia \<alpha> f \<le> SdL_fdia \<alpha> g" and
    mon': "(case Z \<omega> of None \<Rightarrow> False | Some x \<Rightarrow> H x \<longrightarrow> f Z \<omega> \<le> l) 
       \<Longrightarrow> (SdL_fdia (SDE b s H :: ('a, 'b) shp) f) Z \<omega> \<le> l" and
    ind: "SdL_fdia \<alpha> g \<le> g \<Longrightarrow> SdL_fdia (SHP_star \<alpha>) g \<le> g"

lemma test: "SdL_fdia (SHP_test H) f = SdL_imp H f"
  apply (simp add: SHP_test_def fdia_discrete SdL_imp_def)
  apply (rule app_sdl_eqI)
  apply (simp add: fdia_discrete)
  apply transfer
   apply (auto simp add: wb_SdL_def split: option.split)
  by (smt (verit, best) bind.bind_lunit restrict_ext singletonD)

lemma assign: "SdL_fdia (SHP_assign \<sigma>) f Z \<omega> = f (\<lambda>\<omega>. map_option \<sigma> (Z \<omega>)) \<omega>"
  apply (simp add: SHP_assign_def fdia_discrete)
  apply transfer
  apply (simp split: option.split add: wb_SdL_D1)
  done

lemma assign': "SdL_fdia (SHP_assign \<sigma>) f = mk_sdl (\<lambda>Z \<omega>. f (\<lambda>\<omega>. map_option \<sigma> (Z \<omega>)) \<omega>)"
  apply (subst app_sdl_inject[symmetric])
  apply (subst mk_sdl_inverse)
   apply (auto simp: wb_SdL_D1 intro!: CollectI wb_SdL_I)
  apply (smt (verit, best) restrict_ext singleton_iff wb_SdL_D2 wb_app_sdl)
  using assign apply fastforce
  done

end

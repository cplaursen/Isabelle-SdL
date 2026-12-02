theory SdL
  imports SHP
begin

text_raw \<open>\DefineSnippet{sdl_typedef}{\<close>
typedef ('a, 's) sdl = "UNIV :: ('s \<Rightarrow> 'a \<Rightarrow> ereal) set"
  morphisms app_sdl mk_sdl
  by simp
text_raw \<open>}%EndSnippet\<close>

setup_lifting type_definition_sdl

declare [[coercion app_sdl]]

text_raw \<open>\DefineSnippet{order_sdl}{\<close>
instantiation sdl :: (type, type) order begin

lift_definition less_eq_sdl ::
  "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
  "\<lambda>f g. \<forall>Z. f Z \<le> g Z" .

lift_definition less_sdl ::
  "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
  "\<lambda>f g. f \<le> g \<and> (\<exists>Z \<omega>. f Z \<omega> < g Z \<omega>)" .
text_raw \<open>}%EndSnippet\<close>

instance proof
  fix x :: "('a, 'b) sdl"
  show "x \<le> x" by (transfer, auto)
  fix y :: "('a, 'b) sdl"
  show "x < y = (x \<le> y \<and> \<not> y \<le> x)"
    by (transfer, auto simp: le_fun_def not_le)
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

text_raw \<open>\DefineSnippet{lattice_sdl}{\<close>
instantiation sdl :: (type, type) lattice begin

lift_definition inf_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. min (f Z \<omega>) (g Z \<omega>)" .

lift_definition sup_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. max (f Z \<omega>) (g Z \<omega>)" .
text_raw \<open>}%EndSnippet\<close>

instance
  by (intro_classes; transfer; simp add: inf_sdl.rep_eq sup_sdl.rep_eq le_fun_def)
end

text_raw \<open>\DefineSnippet{real_vector_sdl}{\<close>
instantiation sdl :: (type, type) "{zero, one, plus, minus, uminus, times, scaleR}" begin

lift_definition uminus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is "\<lambda>f Z \<omega>. - f Z \<omega>" .

lift_definition zero_sdl :: "('a, 'b) sdl" is "\<lambda>Z \<omega>. 0" .

lift_definition one_sdl :: "('a, 'b) sdl" is "\<lambda>Z \<omega>. 1" .

lift_definition minus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. f Z \<omega> - g Z \<omega>" .

lift_definition plus_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. f Z \<omega> + g Z \<omega>" .

lift_definition times_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. f Z \<omega> * g Z \<omega>" .

lift_definition scaleR_sdl :: "real \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>r f Z \<omega>. ereal r * f Z \<omega>" .
text_raw \<open>}%EndSnippet\<close>

instance ..
end

text \<open> Formulas are @{typ ereal}-valued so that suprema always exist and diamonds
  nest; this loses the vector-space and ring structure of the real-valued version,
  but keeps the pointwise operations. \<close>

lift_definition SdL_fun :: "('s \<Rightarrow> real) \<Rightarrow> ('a, 's) sdl" is
  "\<lambda>P k _. ereal (P k)" .

text_raw \<open>\DefineSnippet{iverson}{\<close>
lift_definition iverson :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl" is
  "\<lambda>H k \<omega>. if H k = True then 1 else 0" .
text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{SdL_imp}{\<close>
definition SdL_imp :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" (infix "(\<longrightarrow>\<^sub>S)" 55) where
  "H \<longrightarrow>\<^sub>S f = iverson H * f"
text_raw \<open>}%EndSnippet\<close>

lemma SdL_imp_ge_0 [intro]: "0 \<le> f \<Longrightarrow> 0 \<le> SdL_imp H f"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

lemma SdL_imp_le_0 [intro]: "f \<le> 0 \<Longrightarrow> SdL_imp H f \<le> 0"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

text_raw \<open>\DefineSnippet{SdL_fdia}{\<close>
lift_definition SdL_fdia :: "('a, 's) shp \<Rightarrow> ('a,'s) sdl \<Rightarrow> ('a, 's) sdl" is
  "\<lambda> \<alpha> f k \<omega>. (\<Squnion> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)})" .
text_raw \<open>}%EndSnippet\<close>

syntax "_fdia" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("\<langle>_\<rangle> _")
translations "_fdia \<alpha> f" == "CONST SdL_fdia \<alpha> f"

lemma fdia_discrete_app:
  "SdL_fdia (discrete_SHP P) f k \<omega> = (case P k \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>)"
  apply transfer
  apply (simp add: discrete_SHP.rep_eq)
  apply (rule Sup_eqI)
   apply auto
  done

lemma fdia_discrete:
  "SdL_fdia (discrete_SHP P) f = mk_sdl (\<lambda>k \<omega>. (case P k \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>))"
  by (simp add: app_sdl_inject[symmetric] mk_sdl_inverse fdia_discrete_app fun_eq_iff)

subsection \<open> Pathwise rules \<close>

lemma mon: "f \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle> f \<le> \<langle>\<alpha>\<rangle> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume fg: "f \<le> g"
  have fg': "\<And>v w. f v w \<le> g v w"
    using fg by (simp add: less_eq_sdl.rep_eq le_fun_def)
  show "\<langle>\<alpha>\<rangle> f k \<omega> \<le> \<langle>\<alpha>\<rangle> g k \<omega>"
    unfolding SdL_fdia.rep_eq
  proof (rule Sup_mono)
    fix x assume "x \<in> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
    then obtain t where t: "0 \<le> t" "ereal t \<le> snd (\<alpha> k \<omega>)"
      and x: "x = (case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0)" by blast
    show "\<exists>y\<in>{(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}. x \<le> y"
    proof (rule bexI[of _ "case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0"])
      show "x \<le> (case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0)"
        using x fg' by (auto split: option.splits)
      show "(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0) \<in> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
        using t by blast
    qed
  qed
qed

lemma pos: "0 \<le> f \<Longrightarrow> 0 \<le> \<langle>\<alpha>\<rangle> f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume f0: "0 \<le> f"
  have f0': "\<And>v w. 0 \<le> f v w"
    using f0 by (simp add: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq)
  have T: "0 \<le> snd ((\<alpha> :: ('a,'b) shp) k \<omega>)"
    using SHP_time_nonneg[of \<alpha> k \<omega>] by (simp add: SHP_time.rep_eq)
  show "(0 :: ('a,'b) sdl) k \<omega> \<le> \<langle>\<alpha>\<rangle> f k \<omega>"
    unfolding SdL_fdia.rep_eq zero_sdl.rep_eq
  proof (rule Sup_upper2)
    show "(case fst (\<alpha> k \<omega>) 0 of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) \<in> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
      using T by (intro CollectI exI[of _ 0] conjI refl) (simp_all add: zero_ereal_def)
    show "0 \<le> (case fst (\<alpha> k \<omega>) 0 of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0)"
      using f0' by (auto split: option.splits)
  qed
qed

lemma scale: "0 \<le> s \<Longrightarrow> \<langle>\<alpha>\<rangle> (s *\<^sub>R f) = s *\<^sub>R \<langle>\<alpha>\<rangle> f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume s: "0 \<le> s"
  have T: "0 \<le> snd ((\<alpha> :: ('a,'b) shp) k \<omega>)"
    using SHP_time_nonneg[of \<alpha> k \<omega>] by (simp add: SHP_time.rep_eq)
  have eq: "{(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> ereal s * f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}
      = (*) (ereal s) ` {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
    unfolding setcompr_eq_image image_image
    by (rule image_cong[OF refl]) (auto split: option.splits)
  have ne: "{(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)} \<noteq> {}"
    using T by (auto intro: exI[of _ 0] simp: zero_ereal_def)
  show "\<langle>\<alpha>\<rangle> (s *\<^sub>R f) k \<omega> = (s *\<^sub>R \<langle>\<alpha>\<rangle> f) k \<omega>"
    unfolding SdL_fdia.rep_eq scaleR_sdl.rep_eq
    apply (subst eq)
    using Sup_ereal_mult_left'[OF ne s, of id] s by (simp add: image_image)
qed

text \<open> A program \<^emph>\<open>starts\<close> if its process at time 0 is its initial state.
  SDEs start; assignments and failing tests do not. \<close>

definition SHP_starts :: "('a, 's) shp \<Rightarrow> bool" where
"SHP_starts \<alpha> \<longleftrightarrow> (\<forall>k \<omega>. SHP_process \<alpha> k 0 \<omega> = Some k)"

text_raw \<open>\DefineSnippet{SdL_axioms}{\<close>
axiomatization where
  seq: "\<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (f \<squnion> \<langle>\<beta>\<rangle> f)" and
  seq': "f \<le> \<langle>\<beta>\<rangle> f \<Longrightarrow>  \<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (\<langle>\<beta>\<rangle> f)" and
  ind: "0 \<le> g \<Longrightarrow> (\<langle>\<alpha>\<rangle> g) \<le> g \<Longrightarrow> (\<langle>SHP_star \<alpha>\<rangle> g) \<le> g" and
  SDE_starts: "SHP_starts (SDE b \<sigma> H)"

text \<open> Separate block: its @{class topological_space} sort constraint must not
  restrict the state type of the other axioms. \<close>
axiomatization where
  mon': "(\<And>s. s \<in> closure (Collect (H :: 's::topological_space \<Rightarrow> bool)) \<Longrightarrow> app_sdl f s \<omega> \<le> l)
       \<Longrightarrow> H k \<Longrightarrow> 0 \<le> l \<Longrightarrow> (\<langle>(SDE b \<sigma> H) :: ('a, 's) shp\<rangle> f) k \<omega> \<le> l"
text_raw \<open>}%EndSnippet\<close>

lemma test: "\<langle>SHP_test H\<rangle> f = H \<longrightarrow>\<^sub>S f"
  apply (simp add: SHP_test_def SdL_imp_def)
  apply (subst fdia_discrete)
  apply transfer
  apply auto
  done

lemma assign: "(\<langle>SHP_assign \<sigma>\<rangle> f) k = f (\<sigma> k)"
  unfolding SHP_assign_def fdia_discrete by (transfer, auto)

lemma assign': "(\<langle>SHP_assign \<sigma>\<rangle> f) = mk_sdl (\<lambda>k. f (\<sigma> k))"
  unfolding SHP_assign_def fdia_discrete by simp

end

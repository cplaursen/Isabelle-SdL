theory SdL_Formula
  imports SHP_Time
begin

typedef ('a, 's) sdl = "UNIV :: ('s \<Rightarrow> 'a \<Rightarrow> ereal) set"
  morphisms app_sdl mk_sdl
  by simp

setup_lifting type_definition_sdl

declare [[coercion app_sdl]]

instantiation sdl :: (type, type) order begin

lift_definition less_eq_sdl ::
  "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
  "\<lambda>f g. \<forall>Z. f Z \<le> g Z" .

lift_definition less_sdl ::
  "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> bool" is
  "\<lambda>f g. f \<le> g \<and> (\<exists>Z \<omega>. f Z \<omega> < g Z \<omega>)" .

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

instantiation sdl :: (type, type) lattice begin

lift_definition inf_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. min (f Z \<omega>) (g Z \<omega>)" .

lift_definition sup_sdl :: "('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl \<Rightarrow> ('a, 'b) sdl" is
  "\<lambda>f g Z \<omega>. max (f Z \<omega>) (g Z \<omega>)" .

instance
  by (intro_classes; transfer; simp add: inf_sdl.rep_eq sup_sdl.rep_eq le_fun_def)
end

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

instance ..
end

text \<open> Formulas are @{typ ereal}-valued so that suprema always exist and diamonds
  nest; this loses the vector-space and ring structure of the real-valued version,
  but keeps the pointwise operations. \<close>

lift_definition SdL_fun :: "('s \<Rightarrow> real) \<Rightarrow> ('a, 's) sdl" is
  "\<lambda>P k _. ereal (P k)" .

lift_definition iverson :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl" is
  "\<lambda>H k \<omega>. if H k = True then 1 else 0" .

definition SdL_imp :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" (infix "(\<longrightarrow>\<^sub>S)" 55) where
  "H \<longrightarrow>\<^sub>S f = iverson H * f"

lemma SdL_imp_ge_0 [intro]: "0 \<le> f \<Longrightarrow> 0 \<le> SdL_imp H f"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

lemma SdL_imp_le_0 [intro]: "f \<le> 0 \<Longrightarrow> SdL_imp H f \<le> 0"
  unfolding SdL_imp_def apply transfer
  by (auto simp add: map_fun_def le_fun_def)

lemma sup_sdl_app: "app_sdl ((f :: ('a, 'b) sdl) \<squnion> g) Z \<omega> = sup (f Z \<omega>) (g Z \<omega>)"
  by (simp add: sup_sdl.rep_eq max_def sup_ereal_def)

lemma sdl_le_app: "(f :: ('a, 's) sdl) \<le> g \<Longrightarrow> app_sdl f k \<omega> \<le> app_sdl g k \<omega>"
  by (simp add: less_eq_sdl.rep_eq le_fun_def)

end

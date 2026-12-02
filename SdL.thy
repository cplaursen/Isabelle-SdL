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

lemma fdia_app: "\<langle>\<alpha>\<rangle> g k \<omega> = \<Squnion> {(case fst (dest_SHP \<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP \<alpha> k \<omega>)}"
  by (simp add: SdL_fdia.rep_eq)

lemma sup_sdl_app: "app_sdl ((f :: ('a, 'b) sdl) \<squnion> g) Z \<omega> = sup (f Z \<omega>) (g Z \<omega>)"
  by (simp add: sup_sdl.rep_eq max_def sup_ereal_def)

lemma seq: "\<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (f \<squnion> \<langle>\<beta>\<rangle> f)"
proof (rule SdL_leqI)
  fix k \<omega>
  obtain p s where ps: "dest_SHP \<alpha> k \<omega> = (p, s)" by (cases "dest_SHP \<alpha> k \<omega>")
  have s0: "0 \<le> s"
    using SHP_time_nonneg[of \<alpha> k \<omega>] ps by (simp add: SHP_time.rep_eq)
  define G where "G = (\<lambda>v. sup (f v \<omega>) (\<langle>\<beta>\<rangle> f v \<omega>))"
  define A where "A = {(case p t of Some v \<Rightarrow> G v | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> s}"
  have rhs: "\<langle>\<alpha>\<rangle> (f \<squnion> \<langle>\<beta>\<rangle> f) k \<omega> = \<Squnion> A"
    unfolding fdia_app[of \<alpha> _ k \<omega>] A_def G_def ps
    by (simp only: sup_sdl_app fst_conv snd_conv)
  have G_ge: "\<And>v. f v \<omega> \<le> G v" "\<And>v. \<langle>\<beta>\<rangle> f v \<omega> \<le> G v" by (simp_all add: G_def)
  have Aup: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> s \<Longrightarrow> (case p t of Some v \<Rightarrow> G v | None \<Rightarrow> 0) \<le> \<Squnion> A"
    by (rule Sup_upper) (auto simp: A_def)
  show "\<langle>\<alpha> ; \<beta>\<rangle> f k \<omega> \<le> \<langle>\<alpha>\<rangle> (f \<squnion> \<langle>\<beta>\<rangle> f) k \<omega>"
    unfolding rhs fdia_app[of "\<alpha> ; \<beta>" _ k \<omega>] SHP_seq.rep_eq ps
    apply (rule Sup_least)
    apply (clarsimp simp: Let_def)
    apply (intro conjI impI)
    subgoal for t
      apply (rule order_trans[OF _ Aup[of t]])
        apply (auto split: option.splits intro: G_ge(1) less_imp_le)
      done
    subgoal for t
    proof -
      assume t0: "0 \<le> t" and tle: "ereal t \<le> s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP \<beta> k' \<omega>))"
        and ns: "\<not> ereal t < s"
      define s' where "s' = real_of_ereal s"
      have se: "s = ereal s'"
        using ns s0 unfolding s'_def by (cases s) auto
      have s't: "s' \<le> t" using ns se by simp
      have s'0: "0 \<le> s'" using s0 se by simp
      have Au: "(case p s' of Some v \<Rightarrow> G v | None \<Rightarrow> 0) \<le> \<Squnion> A"
        by (rule Aup[OF s'0]) (simp add: se)
      show "(case (case p s' of None \<Rightarrow> None | Some k' \<Rightarrow> fst (dest_SHP \<beta> k' \<omega>) (t - s')) of None \<Rightarrow> 0 | Some v \<Rightarrow> f v \<omega>) \<le> \<Squnion> A"
        unfolding s'_def[symmetric]
      proof (cases "p s'")
        case None
        then show ?thesis using Au by simp
      next
        case (Some k')
        have "0 \<le> t - s'" using s't by simp
        moreover have "ereal (t - s') \<le> snd (dest_SHP \<beta> k' \<omega>)"
        proof -
          have T0: "0 \<le> snd (dest_SHP \<beta> k' \<omega>)"
            using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
          have tle': "ereal t \<le> ereal s' + snd (dest_SHP \<beta> k' \<omega>)"
            using tle Some se unfolding s'_def[symmetric] by simp
          show ?thesis
            using tle' T0 by (cases "snd (dest_SHP \<beta> k' \<omega>)") (auto simp: field_simps)
        qed
        ultimately have "(case fst (dest_SHP \<beta> k' \<omega>) (t - s') of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) \<le> \<langle>\<beta>\<rangle> f k' \<omega>"
          unfolding fdia_app[of \<beta> f k' \<omega>] by (intro Sup_upper) auto
        also have "\<dots> \<le> G k'" by (rule G_ge)
        also have "\<dots> \<le> \<Squnion> A" using Au Some by simp
        finally show ?thesis using Some by (auto split: option.splits)
      qed
    qed
    done
qed

lemma seq': "f \<le> \<langle>\<beta>\<rangle> f \<Longrightarrow> \<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (\<langle>\<beta>\<rangle> f)"
  by (rule order_trans[OF seq mon[OF sup_least[OF _ order_refl]]])

lemma starts_fdia_ge: "SHP_starts \<beta> \<Longrightarrow> f \<le> \<langle>\<beta>\<rangle> f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume st: "SHP_starts \<beta>"
  have T: "0 \<le> snd (dest_SHP \<beta> k \<omega>)"
    using SHP_time_nonneg[of \<beta> k \<omega>] by (simp add: SHP_time.rep_eq)
  have p0: "fst (dest_SHP \<beta> k \<omega>) 0 = Some k"
    using st unfolding SHP_starts_def by (simp add: SHP_process.rep_eq)
  show "f k \<omega> \<le> \<langle>\<beta>\<rangle> f k \<omega>"
    unfolding fdia_app[of \<beta> f k \<omega>]
    by (rule Sup_upper2[where u = "f k \<omega>"]) (use T p0 in \<open>auto simp: zero_ereal_def intro!: exI[of _ 0]\<close>)
qed

lemma seq_starts: "SHP_starts \<beta> \<Longrightarrow> \<langle>\<alpha> ; \<beta>\<rangle> f \<le> \<langle>\<alpha>\<rangle> (\<langle>\<beta>\<rangle> f)"
  by (rule seq'[OF starts_fdia_ge])

lemma fdia_pow: "\<langle>\<alpha>\<rangle> g \<le> g \<Longrightarrow> \<langle>SHP_pow n \<alpha>\<rangle> g \<le> g"
proof (induction n)
  case 0
  show ?case
    by (rule SdL_leqI) (simp add: SHP_test_def fdia_discrete_app)
next
  case (Suc n)
  have "\<langle>\<alpha> ; SHP_pow n \<alpha>\<rangle> g \<le> \<langle>\<alpha>\<rangle> (g \<squnion> \<langle>SHP_pow n \<alpha>\<rangle> g)" by (rule seq)
  also have "\<dots> \<le> \<langle>\<alpha>\<rangle> g" by (rule mon) (use Suc in \<open>simp add: sup_least\<close>)
  also have "\<dots> \<le> g" by fact
  finally show ?case by simp
qed

text \<open> The premise @{term "0 \<le> g"} covers a Zeno limit, where the loop is undefined. \<close>

lemma ind: "0 \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle> g \<le> g \<Longrightarrow> \<langle>SHP_star \<alpha>\<rangle> g \<le> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume g0: "0 \<le> g" and step: "\<langle>\<alpha>\<rangle> g \<le> g"
  have g0': "0 \<le> g k \<omega>" using g0 by (simp add: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq)
  have gp: "\<And>m. \<langle>SHP_pow m \<alpha>\<rangle> g k \<omega> \<le> g k \<omega>"
  proof -
    fix m
    have "\<langle>SHP_pow m \<alpha>\<rangle> g \<le> g" by (rule fdia_pow[OF step])
    then show "\<langle>SHP_pow m \<alpha>\<rangle> g k \<omega> \<le> g k \<omega>" by (simp add: less_eq_sdl.rep_eq le_fun_def)
  qed
  have key: "\<And>tt :: real. 0 \<le> tt \<Longrightarrow> (case (if \<exists>n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>
          then SHP_process (SHP_pow (LEAST n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k tt \<omega> else None)
          of None \<Rightarrow> 0 | Some v \<Rightarrow> g v \<omega>) \<le> g k \<omega>"
  proof -
    fix tt :: real assume t0: "0 \<le> tt"
    show "(case (if \<exists>n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>
          then SHP_process (SHP_pow (LEAST n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k tt \<omega> else None)
          of None \<Rightarrow> 0 | Some v \<Rightarrow> g v \<omega>) \<le> g k \<omega>"
    proof (cases "\<exists>n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>")
      case True
      define n0 where "n0 = (LEAST n. ereal tt \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>)"
      have n0: "ereal tt \<le> SHP_time (SHP_pow n0 \<alpha>) k \<omega>"
        unfolding n0_def using True by (rule LeastI_ex)
      have "(case SHP_process (SHP_pow n0 \<alpha>) k tt \<omega> of None \<Rightarrow> 0 | Some v \<Rightarrow> g v \<omega>) \<le> \<langle>SHP_pow n0 \<alpha>\<rangle> g k \<omega>"
        unfolding fdia_app[of "SHP_pow n0 \<alpha>" g k \<omega>]
        using t0 n0 by (intro Sup_upper CollectI exI[of _ tt] conjI) (simp_all add: SHP_process.rep_eq SHP_time.rep_eq)
      also have "\<dots> \<le> g k \<omega>" by (rule gp)
      finally show ?thesis using True unfolding n0_def[symmetric] by simp
    next
      case False
      then show ?thesis using g0' by simp
    qed
  qed
  show "\<langle>SHP_star \<alpha>\<rangle> g k \<omega> \<le> g k \<omega>"
    unfolding fdia_app[of "SHP_star \<alpha>" g k \<omega>] SHP_star_rep
    apply (simp only: fst_conv snd_conv)
    by (rule Sup_least) (blast intro: key)
qed

text_raw \<open>\DefineSnippet{SdL_axioms}{\<close>
axiomatization where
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

theory SdL_Time
  imports SdL_Formula
begin

lift_definition SdL_fdia_time :: "('a, 's) shp_time \<Rightarrow> ('a,'s) sdl \<Rightarrow> ('a, 's) sdl" is
  "\<lambda> \<alpha> f k \<omega>. (\<Squnion> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)})" .

syntax "_fdia_time" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("\<langle>_\<rangle>\<^sub>T _")
translations "_fdia_time \<alpha> f" == "CONST SdL_fdia_time \<alpha> f"

lemma fdia_discrete_app:
  "SdL_fdia_time (discrete_SHP_time P) f k \<omega> = (case P k \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>)"
  apply transfer
  apply (simp add: discrete_SHP_time.rep_eq)
  apply (rule Sup_eqI)
   apply auto
  done

lemma fdia_discrete:
  "SdL_fdia_time (discrete_SHP_time P) f = mk_sdl (\<lambda>k \<omega>. (case P k \<omega> of None \<Rightarrow> 0 | Some x \<Rightarrow> f x \<omega>))"
  by (simp add: app_sdl_inject[symmetric] mk_sdl_inverse fdia_discrete_app fun_eq_iff)

subsection \<open> Pathwise rules \<close>

lemma mon_time: "f \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume fg: "f \<le> g"
  have fg': "\<And>v w. f v w \<le> g v w"
    using fg by (simp add: less_eq_sdl.rep_eq le_fun_def)
  show "\<langle>\<alpha>\<rangle>\<^sub>T f k \<omega> \<le> \<langle>\<alpha>\<rangle>\<^sub>T g k \<omega>"
    unfolding SdL_fdia_time.rep_eq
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

lemma pos_time: "0 \<le> f \<Longrightarrow> 0 \<le> \<langle>\<alpha>\<rangle>\<^sub>T f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume f0: "0 \<le> f"
  have f0': "\<And>v w. 0 \<le> f v w"
    using f0 by (simp add: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq)
  have T: "0 \<le> snd ((\<alpha> :: ('a,'b) shp_time) k \<omega>)"
    using SHP_time_nonneg[of \<alpha> k \<omega>] by (simp add: SHP_time.rep_eq)
  show "(0 :: ('a,'b) sdl) k \<omega> \<le> \<langle>\<alpha>\<rangle>\<^sub>T f k \<omega>"
    unfolding SdL_fdia_time.rep_eq zero_sdl.rep_eq
  proof (rule Sup_upper2)
    show "(case fst (\<alpha> k \<omega>) 0 of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) \<in> {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
      using T by (intro CollectI exI[of _ 0] conjI refl) (simp_all add: zero_ereal_def)
    show "0 \<le> (case fst (\<alpha> k \<omega>) 0 of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0)"
      using f0' by (auto split: option.splits)
  qed
qed

lemma scale_time: "0 \<le> s \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T (s *\<^sub>R f) = s *\<^sub>R \<langle>\<alpha>\<rangle>\<^sub>T f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume s: "0 \<le> s"
  have T: "0 \<le> snd ((\<alpha> :: ('a,'b) shp_time) k \<omega>)"
    using SHP_time_nonneg[of \<alpha> k \<omega>] by (simp add: SHP_time.rep_eq)
  have eq: "{(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> ereal s * f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}
      = (*) (ereal s) ` {(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)}"
    unfolding setcompr_eq_image image_image
    by (rule image_cong[OF refl]) (auto split: option.splits)
  have ne: "{(case fst (\<alpha> k \<omega>) t of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> snd (\<alpha> k \<omega>)} \<noteq> {}"
    using T by (auto intro: exI[of _ 0] simp: zero_ereal_def)
  show "\<langle>\<alpha>\<rangle>\<^sub>T (s *\<^sub>R f) k \<omega> = (s *\<^sub>R \<langle>\<alpha>\<rangle>\<^sub>T f) k \<omega>"
    unfolding SdL_fdia_time.rep_eq scaleR_sdl.rep_eq
    apply (subst eq)
    using Sup_ereal_mult_left'[OF ne s, of id] s by (simp add: image_image)
qed

lemma fdia_app: "\<langle>\<alpha>\<rangle>\<^sub>T g k \<omega> = \<Squnion> {(case fst (dest_SHP_time \<alpha> k \<omega>) t of Some v \<Rightarrow> g v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP_time \<alpha> k \<omega>)}"
  by (simp add: SdL_fdia_time.rep_eq)

lemma seq_time: "\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T (f \<squnion> \<langle>\<beta>\<rangle>\<^sub>T f)"
proof (rule SdL_leqI)
  fix k \<omega>
  obtain p s where ps: "dest_SHP_time \<alpha> k \<omega> = (p, s)" by (cases "dest_SHP_time \<alpha> k \<omega>")
  have s0: "0 \<le> s"
    using SHP_time_nonneg[of \<alpha> k \<omega>] ps by (simp add: SHP_time.rep_eq)
  define G where "G = (\<lambda>v. sup (f v \<omega>) (\<langle>\<beta>\<rangle>\<^sub>T f v \<omega>))"
  define A where "A = {(case p t of Some v \<Rightarrow> G v | None \<Rightarrow> 0) | t. 0 \<le> t \<and> ereal t \<le> s}"
  have rhs: "\<langle>\<alpha>\<rangle>\<^sub>T (f \<squnion> \<langle>\<beta>\<rangle>\<^sub>T f) k \<omega> = \<Squnion> A"
    unfolding fdia_app[of \<alpha> _ k \<omega>] A_def G_def ps
    by (simp only: sup_sdl_app fst_conv snd_conv)
  have G_ge: "\<And>v. f v \<omega> \<le> G v" "\<And>v. \<langle>\<beta>\<rangle>\<^sub>T f v \<omega> \<le> G v" by (simp_all add: G_def)
  have Aup: "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> s \<Longrightarrow> (case p t of Some v \<Rightarrow> G v | None \<Rightarrow> 0) \<le> \<Squnion> A"
    by (rule Sup_upper) (auto simp: A_def)
  show "\<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f k \<omega> \<le> \<langle>\<alpha>\<rangle>\<^sub>T (f \<squnion> \<langle>\<beta>\<rangle>\<^sub>T f) k \<omega>"
    unfolding rhs fdia_app[of "\<alpha> ;\<^sub>T \<beta>" _ k \<omega>] SHP_seq_time.rep_eq ps
    apply (rule Sup_least)
    apply (clarsimp simp: Let_def)
    apply (intro conjI impI)
    subgoal for t
      apply (rule order_trans[OF _ Aup[of t]])
        apply (auto split: option.splits intro: G_ge(1) less_imp_le)
      done
    subgoal for t
    proof -
      assume t0: "0 \<le> t" and tle: "ereal t \<le> s + (case p (real_of_ereal s) of None \<Rightarrow> 0 | Some k' \<Rightarrow> snd (dest_SHP_time \<beta> k' \<omega>))"
        and ns: "\<not> ereal t < s"
      define s' where "s' = real_of_ereal s"
      have se: "s = ereal s'"
        using ns s0 unfolding s'_def by (cases s) auto
      have s't: "s' \<le> t" using ns se by simp
      have s'0: "0 \<le> s'" using s0 se by simp
      have Au: "(case p s' of Some v \<Rightarrow> G v | None \<Rightarrow> 0) \<le> \<Squnion> A"
        by (rule Aup[OF s'0]) (simp add: se)
      show "(case (case p s' of None \<Rightarrow> None | Some k' \<Rightarrow> fst (dest_SHP_time \<beta> k' \<omega>) (t - s')) of None \<Rightarrow> 0 | Some v \<Rightarrow> f v \<omega>) \<le> \<Squnion> A"
        unfolding s'_def[symmetric]
      proof (cases "p s'")
        case None
        then show ?thesis using Au by simp
      next
        case (Some k')
        have "0 \<le> t - s'" using s't by simp
        moreover have "ereal (t - s') \<le> snd (dest_SHP_time \<beta> k' \<omega>)"
        proof -
          have T0: "0 \<le> snd (dest_SHP_time \<beta> k' \<omega>)"
            using SHP_time_nonneg[of \<beta> k' \<omega>] by (simp add: SHP_time.rep_eq)
          have tle': "ereal t \<le> ereal s' + snd (dest_SHP_time \<beta> k' \<omega>)"
            using tle Some se unfolding s'_def[symmetric] by simp
          show ?thesis
            using tle' T0 by (cases "snd (dest_SHP_time \<beta> k' \<omega>)") (auto simp: field_simps)
        qed
        ultimately have "(case fst (dest_SHP_time \<beta> k' \<omega>) (t - s') of Some v \<Rightarrow> f v \<omega> | None \<Rightarrow> 0) \<le> \<langle>\<beta>\<rangle>\<^sub>T f k' \<omega>"
          unfolding fdia_app[of \<beta> f k' \<omega>] by (intro Sup_upper) auto
        also have "\<dots> \<le> G k'" by (rule G_ge)
        also have "\<dots> \<le> \<Squnion> A" using Au Some by simp
        finally show ?thesis using Some by (auto split: option.splits)
      qed
    qed
    done
qed

lemma seq': "f \<le> \<langle>\<beta>\<rangle>\<^sub>T f \<Longrightarrow> \<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T (\<langle>\<beta>\<rangle>\<^sub>T f)"
  by (rule order_trans[OF seq_time mon_time[OF sup_least[OF _ order_refl]]])

lemma starts_fdia_ge: "SHP_starts_time \<beta> \<Longrightarrow> f \<le> \<langle>\<beta>\<rangle>\<^sub>T f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume st: "SHP_starts_time \<beta>"
  have T: "0 \<le> snd (dest_SHP_time \<beta> k \<omega>)"
    using SHP_time_nonneg[of \<beta> k \<omega>] by (simp add: SHP_time.rep_eq)
  have p0: "fst (dest_SHP_time \<beta> k \<omega>) 0 = Some k"
    using st unfolding SHP_starts_time_def by (simp add: SHP_process.rep_eq)
  show "f k \<omega> \<le> \<langle>\<beta>\<rangle>\<^sub>T f k \<omega>"
    unfolding fdia_app[of \<beta> f k \<omega>]
    by (rule Sup_upper2[where u = "f k \<omega>"]) (use T p0 in \<open>auto simp: zero_ereal_def intro!: exI[of _ 0]\<close>)
qed

lemma seq_starts: "SHP_starts_time \<beta> \<Longrightarrow> \<langle>\<alpha> ;\<^sub>T \<beta>\<rangle>\<^sub>T f \<le> \<langle>\<alpha>\<rangle>\<^sub>T (\<langle>\<beta>\<rangle>\<^sub>T f)"
  by (rule seq'[OF starts_fdia_ge])

lemma fdia_pow: "\<langle>\<alpha>\<rangle>\<^sub>T g \<le> g \<Longrightarrow> \<langle>SHP_pow_time n \<alpha>\<rangle>\<^sub>T g \<le> g"
proof (induction n)
  case 0
  show ?case
    by (rule SdL_leqI) (simp add: SHP_test_time_def fdia_discrete_app)
next
  case (Suc n)
  have "\<langle>\<alpha> ;\<^sub>T SHP_pow_time n \<alpha>\<rangle>\<^sub>T g \<le> \<langle>\<alpha>\<rangle>\<^sub>T (g \<squnion> \<langle>SHP_pow_time n \<alpha>\<rangle>\<^sub>T g)" by (rule seq_time)
  also have "\<dots> \<le> \<langle>\<alpha>\<rangle>\<^sub>T g" by (rule mon_time) (use Suc in \<open>simp add: sup_least\<close>)
  also have "\<dots> \<le> g" by fact
  finally show ?case by simp
qed

text \<open> The premise @{term "0 \<le> g"} covers a Zeno limit, where the loop is undefined. \<close>

lemma ind_time: "0 \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle>\<^sub>T g \<le> g \<Longrightarrow> \<langle>SHP_star_time \<alpha>\<rangle>\<^sub>T g \<le> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume g0: "0 \<le> g" and step: "\<langle>\<alpha>\<rangle>\<^sub>T g \<le> g"
  have g0': "0 \<le> g k \<omega>" using g0 by (simp add: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq)
  have gp: "\<And>m. \<langle>SHP_pow_time m \<alpha>\<rangle>\<^sub>T g k \<omega> \<le> g k \<omega>"
  proof -
    fix m
    have "\<langle>SHP_pow_time m \<alpha>\<rangle>\<^sub>T g \<le> g" by (rule fdia_pow[OF step])
    then show "\<langle>SHP_pow_time m \<alpha>\<rangle>\<^sub>T g k \<omega> \<le> g k \<omega>" by (simp add: less_eq_sdl.rep_eq le_fun_def)
  qed
  have key: "(case SHP_process (SHP_star_time \<alpha>) k tt \<omega> of None \<Rightarrow> 0 | Some v \<Rightarrow> g v \<omega>) \<le> g k \<omega>"
    if t0: "0 \<le> tt" for tt :: real
    using SHP_process_star_cases[of \<alpha> k tt \<omega>]
  proof (elim disjE exE conjE)
    assume "SHP_process (SHP_star_time \<alpha>) k tt \<omega> = None"
    then show ?thesis using g0' by simp
  next
    fix n0 assume n0: "ereal tt \<le> SHP_time (SHP_pow_time n0 \<alpha>) k \<omega>"
      and eq: "SHP_process (SHP_star_time \<alpha>) k tt \<omega> = SHP_process (SHP_pow_time n0 \<alpha>) k tt \<omega>"
    have "(case SHP_process (SHP_pow_time n0 \<alpha>) k tt \<omega> of None \<Rightarrow> 0 | Some v \<Rightarrow> g v \<omega>) \<le> \<langle>SHP_pow_time n0 \<alpha>\<rangle>\<^sub>T g k \<omega>"
      unfolding fdia_app[of "SHP_pow_time n0 \<alpha>" g k \<omega>]
      using t0 n0 by (intro Sup_upper CollectI exI[of _ tt] conjI) (simp_all add: SHP_process.rep_eq SHP_time.rep_eq)
    also have "\<dots> \<le> g k \<omega>" by (rule gp)
    finally show ?thesis unfolding eq .
  qed
  show "\<langle>SHP_star_time \<alpha>\<rangle>\<^sub>T g k \<omega> \<le> g k \<omega>"
    unfolding fdia_app[of "SHP_star_time \<alpha>" g k \<omega>]
    by (rule Sup_least) (use key in \<open>auto simp: SHP_process.rep_eq SHP_time.rep_eq\<close>)
qed

lemma test_time: "\<langle>SHP_test_time H\<rangle>\<^sub>T f = H \<longrightarrow>\<^sub>S f"
  apply (simp add: SHP_test_time_def SdL_imp_def)
  apply (subst fdia_discrete)
  apply transfer
  apply auto
  done

lemma assign_time: "(\<langle>SHP_assign_time \<sigma>\<rangle>\<^sub>T f) k = f (\<sigma> k)"
  unfolding SHP_assign_time_def fdia_discrete by (transfer, auto)

lemma assign': "(\<langle>SHP_assign_time \<sigma>\<rangle>\<^sub>T f) = mk_sdl (\<lambda>k. f (\<sigma> k))"
  unfolding SHP_assign_time_def fdia_discrete by simp

end

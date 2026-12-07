theory SHP_Fresh_Star
  imports SHP_Fresh SdL_SDE_Fresh_MD
begin

section \<open> Iteration and fresh randomness \<close>

text \<open> Fresh ends of the loop (PLAN.md, Phase 6, "Star and fresh randomness: options";
  SOUNDNESS.md entries 20 to 22). Not in ROOT.

  @{const SHP_star} ends where its body blocks: at the final time it is in the state after the
  last iteration actually taken. The previous definition, which took the least power attaining the
  final time, is @{text SHP_star_orig} below. It looked ahead at later iterations, which read the
  outcome that the loop then hands on, so fresh ends were not preserved. The two coincide when
  every instantaneous run of the body blocks (@{text SHP_star_eq_orig}). The change also repairs
  instantaneous while loops: the previous iteration of a test followed by an assignment, run in
  zero time, ended in its initial state, whereas @{const SHP_star} ends in the state after the
  last iteration. \<close>

subsection \<open> The previous definition of iteration \<close>

text \<open> The definition of @{const SHP_star} before SOUNDNESS.md entry 21, kept for comparison. At a
  final stop time reached by instantaneous iterations it follows the least power that attains
  that time, so it can discard the effect of trailing instantaneous iterations. \<close>

definition SHP_star_orig :: "('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_star_orig \<alpha> \<equiv> mk_SHP (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"

lemma SHP_star_orig_rep:
  "dest_SHP (SHP_star_orig \<alpha>) = (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"
  unfolding SHP_star_orig_def
proof (rule mk_SHP_inverse, simp, rule wb_SHP_I, simp)
  fix k \<omega>
  have "0 \<le> SHP_time (SHP_pow 0 \<alpha>) k \<omega>" by simp
  also have "\<dots> \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" by (rule SUP_upper) simp
  finally show "0 \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" .
qed

lemma SHP_process_star_orig:
  "SHP_process (SHP_star_orig \<alpha>) k t \<omega> =
   (if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
    then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
    else if \<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>
    then SHP_process (SHP_pow (LEAST n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
    else None)"
  by (simp add: SHP_process.rep_eq SHP_star_orig_rep)

lemma SHP_time_star_orig: "SHP_time (SHP_star_orig \<alpha>) k \<omega> = (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)"
  by (simp add: SHP_time.rep_eq SHP_star_orig_rep)

subsection \<open> Pathwise rules \<close>

text \<open> The diamond of a loop is bounded by the diamonds of the powers. This is the form in
  which a loop bound is reduced to iterations, each of which is fresh
  (@{thm [source] sdl_fresh.fresh_end_pow}). It holds for both loops. \<close>

lemma fdia_le_SUP_pow_cases:
  assumes f0: "0 \<le> f"
    and cases: "\<And>t. SHP_process \<beta> k t \<omega> = None \<or>
      (\<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega> \<and> SHP_process \<beta> k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>)"
  shows "app_sdl (SdL_fdia \<beta> f) k \<omega> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
proof -
  have p0: "0 \<le> \<langle>SHP_pow 0 \<alpha>\<rangle> f k \<omega>"
    using pos[OF f0, of "SHP_pow 0 \<alpha>"] by (simp add: less_eq_sdl.rep_eq le_fun_def zero_sdl.rep_eq)
  have key: "(case SHP_process \<beta> k t \<omega> of None \<Rightarrow> 0 | Some v \<Rightarrow> f v \<omega>) \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
    if t0: "0 \<le> t" for t
    using cases[of t]
  proof (elim disjE exE conjE)
    assume "SHP_process \<beta> k t \<omega> = None"
    then show ?thesis using p0 by (simp add: SUP_upper2[of 0])
  next
    fix n assume n: "ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega>"
      and eq: "SHP_process \<beta> k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>"
    have "(case SHP_process (SHP_pow n \<alpha>) k t \<omega> of None \<Rightarrow> 0 | Some v \<Rightarrow> f v \<omega>) \<le> \<langle>SHP_pow n \<alpha>\<rangle> f k \<omega>"
      unfolding fdia_app[of "SHP_pow n \<alpha>" f k \<omega>]
      using t0 n by (intro Sup_upper CollectI exI[of _ t] conjI) (simp_all add: SHP_process.rep_eq SHP_time.rep_eq)
    also have "\<dots> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)" by (rule SUP_upper) simp
    finally show ?thesis unfolding eq .
  qed
  show ?thesis
    unfolding fdia_app[of \<beta> f k \<omega>]
    by (rule Sup_least) (use key in \<open>auto simp: SHP_process.rep_eq\<close>)
qed

lemma fdia_star_le_SUP_pow: "0 \<le> f \<Longrightarrow> app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
  by (rule fdia_le_SUP_pow_cases[OF _ SHP_process_star_cases])

subsection \<open> Sequential composition: associativity and powers \<close>

lemma SHP_eqI:
  "(\<And>k \<omega>. SHP_time \<alpha> k \<omega> = SHP_time \<beta> k \<omega>) \<Longrightarrow> (\<And>k t \<omega>. SHP_process \<alpha> k t \<omega> = SHP_process \<beta> k t \<omega>) \<Longrightarrow> \<alpha> = \<beta>"
  by (rule dest_SHP_inject[THEN iffD1]) (auto simp: fun_eq_iff SHP_time.rep_eq SHP_process.rep_eq prod_eq_iff)

lemma SHP_time_seq_assoc: "SHP_time ((\<alpha> ; \<beta>) ; \<gamma>) k \<omega> = SHP_time (\<alpha> ; (\<beta> ; \<gamma>)) k \<omega>"
proof -
  show "SHP_time ((\<alpha> ; \<beta>) ; \<gamma>) k \<omega> = SHP_time (\<alpha> ; (\<beta> ; \<gamma>)) k \<omega>"
  proof (cases "SHP_time \<alpha> k \<omega>")
    case PInf
    then show ?thesis by (simp add: SHP_time_seq)
  next
    case MInf
    then show ?thesis using SHP_time_nonneg[of \<alpha> k \<omega>] by simp
  next
    case (real a)
    show ?thesis
    proof (cases "SHP_process \<alpha> k a \<omega>")
      case None
      then show ?thesis using real by (simp add: SHP_time_seq SHP_process_seq)
    next
      case (Some k1)
      show ?thesis
      proof (cases "SHP_time \<beta> k1 \<omega>")
        case PInf
        then show ?thesis using real Some by (simp add: SHP_time_seq SHP_process_seq)
      next
        case MInf
        then show ?thesis using SHP_time_nonneg[of \<beta> k1 \<omega>] by simp
      next
        case (real b)
        have b0: "0 \<le> b" using SHP_time_nonneg[of \<beta> k1 \<omega>] real by simp
        show ?thesis using \<open>SHP_time \<alpha> k \<omega> = ereal a\<close> Some real b0
          by (simp add: SHP_time_seq SHP_process_seq add.assoc[symmetric] split: option.split)
      qed
    qed
  qed
qed

lemma SHP_process_seq_assoc: "SHP_process ((\<alpha> ; \<beta>) ; \<gamma>) k t \<omega> = SHP_process (\<alpha> ; (\<beta> ; \<gamma>)) k t \<omega>"
proof -
  show "SHP_process ((\<alpha> ; \<beta>) ; \<gamma>) k t \<omega> = SHP_process (\<alpha> ; (\<beta> ; \<gamma>)) k t \<omega>"
  proof (cases "SHP_time \<alpha> k \<omega>")
    case PInf
    then show ?thesis by (simp add: SHP_time_seq SHP_process_seq)
  next
    case MInf
    then show ?thesis using SHP_time_nonneg[of \<alpha> k \<omega>] by simp
  next
    case (real a)
    show ?thesis
    proof (cases "SHP_process \<alpha> k a \<omega>")
      case None
      then show ?thesis using real by (simp add: SHP_time_seq SHP_process_seq)
    next
      case (Some k1)
      show ?thesis
      proof (cases "SHP_time \<beta> k1 \<omega>")
        case PInf
        then show ?thesis using real Some by (simp add: SHP_time_seq SHP_process_seq)
      next
        case MInf
        then show ?thesis using SHP_time_nonneg[of \<beta> k1 \<omega>] by simp
      next
        case (real b)
        have b0: "0 \<le> b" using SHP_time_nonneg[of \<beta> k1 \<omega>] real by simp
        show ?thesis using \<open>SHP_time \<alpha> k \<omega> = ereal a\<close> Some real b0
          by (auto simp: SHP_time_seq SHP_process_seq diff_diff_eq split: option.split)
      qed
    qed
  qed
qed

lemma SHP_seq_assoc: "(\<alpha> ; \<beta>) ; \<gamma> = \<alpha> ; (\<beta> ; \<gamma>)"
  by (rule SHP_eqI[OF SHP_time_seq_assoc SHP_process_seq_assoc])

text \<open> Two programs agree if they have the same stop times and the same states up to them.
  Outside this range a process is arbitrary, so the powers of a program can be built from
  either end only up to agreement. \<close>

definition SHP_agree :: "('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> bool" where
"SHP_agree \<alpha> \<beta> \<longleftrightarrow> (\<forall>k \<omega>. SHP_time \<alpha> k \<omega> = SHP_time \<beta> k \<omega> \<and>
   (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time \<alpha> k \<omega> \<longrightarrow> SHP_process \<alpha> k t \<omega> = SHP_process \<beta> k t \<omega>))"

lemma SHP_agree_refl: "SHP_agree \<alpha> \<alpha>"
  by (simp add: SHP_agree_def)

lemma SHP_agree_trans: "SHP_agree \<alpha> \<beta> \<Longrightarrow> SHP_agree \<beta> \<gamma> \<Longrightarrow> SHP_agree \<alpha> \<gamma>"
  by (simp add: SHP_agree_def)

lemma SHP_agree_seq:
  assumes A: "SHP_agree \<alpha> \<alpha>'" and B: "SHP_agree \<beta> \<beta>'"
  shows "SHP_agree (\<alpha> ; \<beta>) (\<alpha>' ; \<beta>')"
  unfolding SHP_agree_def
proof (intro allI conjI impI)
  fix k \<omega>
  have Ta: "SHP_time \<alpha>' k \<omega> = SHP_time \<alpha> k \<omega>" using A by (simp add: SHP_agree_def)
  have Tb: "\<And>k'. SHP_time \<beta>' k' \<omega> = SHP_time \<beta> k' \<omega>" using B by (simp add: SHP_agree_def)
  have Pb: "\<And>k' s. 0 \<le> s \<Longrightarrow> ereal s \<le> SHP_time \<beta> k' \<omega> \<Longrightarrow> SHP_process \<beta>' k' s \<omega> = SHP_process \<beta> k' s \<omega>"
    using B by (simp add: SHP_agree_def)
  have Pa: "\<And>s. 0 \<le> s \<Longrightarrow> ereal s \<le> SHP_time \<alpha> k \<omega> \<Longrightarrow> SHP_process \<alpha>' k s \<omega> = SHP_process \<alpha> k s \<omega>"
    using A by (simp add: SHP_agree_def)
  show "SHP_time (\<alpha> ; \<beta>) k \<omega> = SHP_time (\<alpha>' ; \<beta>') k \<omega>"
  proof (cases "SHP_time \<alpha> k \<omega>")
    case (real a)
    have a0: "0 \<le> a" using SHP_time_nonneg[of \<alpha> k \<omega>] real by simp
    show ?thesis using real a0 Pa[of a] by (simp add: SHP_time_seq Ta Tb split: option.split)
  qed (use SHP_time_nonneg[of \<alpha> k \<omega>] in \<open>simp_all add: SHP_time_seq Ta\<close>)
  fix t :: real
  assume t0: "0 \<le> t" and tle: "ereal t \<le> SHP_time (\<alpha> ; \<beta>) k \<omega>"
  show "SHP_process (\<alpha> ; \<beta>) k t \<omega> = SHP_process (\<alpha>' ; \<beta>') k t \<omega>"
  proof (cases "SHP_time \<alpha> k \<omega>")
    case (real a)
    have a0: "0 \<le> a" using SHP_time_nonneg[of \<alpha> k \<omega>] real by simp
    show ?thesis
    proof (cases "t < a")
      case True
      then show ?thesis using real t0 Pa[of t] by (simp add: SHP_process_seq Ta)
    next
      case False
      show ?thesis
      proof (cases "SHP_process \<alpha> k a \<omega>")
        case None
        then show ?thesis using real False a0 Pa[of a] by (simp add: SHP_process_seq Ta)
      next
        case (Some k1)
        have "ereal (t - a) \<le> SHP_time \<beta> k1 \<omega>"
          using tle real Some False by (cases "SHP_time \<beta> k1 \<omega>") (simp_all add: SHP_time_seq)
        then show ?thesis using real False a0 Pa[of a] Some Pb[of "t - a" k1]
          by (simp add: SHP_process_seq Ta)
      qed
    qed
  qed (use SHP_time_nonneg[of \<alpha> k \<omega>] t0 Pa[of t] in \<open>simp_all add: SHP_process_seq Ta\<close>)
qed

lemma SHP_agree_skip_seq: "SHP_agree (SHP_pow 0 \<alpha> ; \<beta>) \<beta>"
  by (simp add: SHP_agree_def SHP_test_def SHP_time_seq SHP_process_seq)

lemma SHP_agree_seq_skip: "SHP_agree (\<beta> ; SHP_pow 0 \<alpha>) \<beta>"
  unfolding SHP_agree_def
proof (intro allI conjI impI)
  fix k \<omega>
  show "SHP_time (\<beta> ; SHP_pow 0 \<alpha>) k \<omega> = SHP_time \<beta> k \<omega>"
    by (simp add: SHP_test_def SHP_time_seq split: option.split)
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (\<beta> ; SHP_pow 0 \<alpha>) k \<omega>"
  then have "ereal t \<le> SHP_time \<beta> k \<omega>" by (simp add: SHP_test_def SHP_time_seq split: option.splits)
  then show "SHP_process (\<beta> ; SHP_pow 0 \<alpha>) k t \<omega> = SHP_process \<beta> k t \<omega>"
    by (cases "SHP_time \<beta> k \<omega>") (auto simp: SHP_test_def SHP_process_seq split: option.split)
qed

text \<open> A power is the previous power followed by one more iteration, up to agreement. \<close>

lemma SHP_pow_snoc: "SHP_agree (SHP_pow (Suc n) \<alpha>) (SHP_pow n \<alpha> ; \<alpha>)"
proof (induction n)
  case 0
  have "SHP_agree (\<alpha> ; SHP_pow 0 \<alpha>) \<alpha>" by (rule SHP_agree_seq_skip)
  moreover have "SHP_agree \<alpha> (SHP_pow 0 \<alpha> ; \<alpha>)"
    using SHP_agree_skip_seq[of \<alpha> \<alpha>] by (simp add: SHP_agree_def)
  ultimately show ?case by (simp add: SHP_agree_trans)
next
  case (Suc n)
  have "SHP_agree (\<alpha> ; SHP_pow (Suc n) \<alpha>) (\<alpha> ; (SHP_pow n \<alpha> ; \<alpha>))"
    by (rule SHP_agree_seq[OF SHP_agree_refl Suc.IH])
  then show ?case by (simp add: SHP_seq_assoc)
qed

lemma SHP_time_pow_Suc:
  "SHP_time (SHP_pow (Suc n) \<alpha>) k \<omega> = SHP_time (SHP_pow n \<alpha> ; \<alpha>) k \<omega>"
  using SHP_pow_snoc[of n \<alpha>] by (simp add: SHP_agree_def)

lemma SHP_process_pow_Suc:
  "0 \<le> t \<Longrightarrow> ereal t \<le> SHP_time (SHP_pow (Suc n) \<alpha>) k \<omega> \<Longrightarrow>
   SHP_process (SHP_pow (Suc n) \<alpha>) k t \<omega> = SHP_process (SHP_pow n \<alpha> ; \<alpha>) k t \<omega>"
  using SHP_pow_snoc[of n \<alpha>] by (simp add: SHP_agree_def)

lemma SHP_time_pow_mono: "SHP_time (SHP_pow n \<alpha>) k \<omega> \<le> SHP_time (SHP_pow (Suc n) \<alpha>) k \<omega>"
  unfolding SHP_time_pow_Suc SHP_time_seq
  by (rule add_increasing2) (auto split: option.split)

text \<open> When every instantaneous run of the body blocks, the loops coincide: the least
  power attaining the final time is then the last power taken. \<close>

lemma SHP_star_eq_star:
  assumes zb: "\<And>k \<omega>. SHP_time \<alpha> k \<omega> = 0 \<Longrightarrow> SHP_blocks \<alpha> k \<omega>"
  shows "SHP_star \<alpha> = SHP_star_orig \<alpha>"
proof (rule SHP_eqI)
  fix k \<omega>
  show "SHP_time (SHP_star \<alpha>) k \<omega> = SHP_time (SHP_star_orig \<alpha>) k \<omega>" by (simp add: SHP_time_star SHP_time_star_orig)
next
  fix k t \<omega>
  define \<tau> where "\<tau> n = SHP_time (SHP_pow n \<alpha>) k \<omega>" for n
  define p where "p n = SHP_process (SHP_pow n \<alpha>) k t \<omega>" for n
  show "SHP_process (SHP_star \<alpha>) k t \<omega> = SHP_process (SHP_star_orig \<alpha>) k t \<omega>"
  proof (cases "\<exists>n. ereal t < \<tau> n")
    case True
    then show ?thesis by (simp add: SHP_process_star SHP_process_star_orig \<tau>_def)
  next
    case nlt: False
    have t0: "0 \<le> t"
    proof (rule ccontr)
      assume "\<not> 0 \<le> t"
      then have "ereal t < \<tau> 0" by (simp add: \<tau>_def SHP_test_def)
      with nlt show False by blast
    qed
    show ?thesis
    proof (cases "\<exists>n. ereal t \<le> \<tau> n")
      case False
      then have "\<not> (\<exists>n. loop_last \<alpha> k \<omega> t n)" by (auto simp: loop_last_def \<tau>_def)
      with nlt False show ?thesis by (auto simp: SHP_process_star SHP_process_star_orig \<tau>_def)
    next
      case True
      define n0 where "n0 = (LEAST n. ereal t \<le> \<tau> n)"
      have n0: "ereal t \<le> \<tau> n0" unfolding n0_def using True by (rule LeastI_ex)
      have mono: "\<tau> m \<le> \<tau> n" if "m \<le> n" for m n
        using that
      proof (induction n)
        case (Suc n)
        show ?case
        proof (cases "m = Suc n")
          case False
          then have "\<tau> m \<le> \<tau> n" using Suc by simp
          also have "\<dots> \<le> \<tau> (Suc n)" unfolding \<tau>_def by (rule SHP_time_pow_mono)
          finally show ?thesis .
        qed simp
      qed simp
      have eq: "\<tau> m = ereal t" if "n0 \<le> m" for m
        using mono[OF that] n0 nlt by (metis antisym not_le)
      have star: "SHP_process (SHP_star_orig \<alpha>) k t \<omega> = p n0"
        using nlt True by (simp add: SHP_process_star_orig \<tau>_def p_def n0_def)
      have step: "p (Suc m) = (case p m of None \<Rightarrow> None | Some e \<Rightarrow> SHP_process \<alpha> e 0 \<omega>)"
        if m: "n0 \<le> m" for m
      proof -
        have tm: "\<tau> m = ereal t" "\<tau> (Suc m) = ereal t" using eq m by auto
        have "p (Suc m) = SHP_process (SHP_pow m \<alpha> ; \<alpha>) k t \<omega>"
          using SHP_process_pow_Suc[OF t0, of m \<alpha> k \<omega>] tm by (simp add: p_def \<tau>_def del: SHP_pow.simps)
        then show ?thesis
          using tm by (simp add: SHP_process_seq p_def \<tau>_def del: SHP_pow.simps split: option.split)
      qed
      have stept: "SHP_time \<alpha> e \<omega> = 0" if m: "n0 \<le> m" and pe: "p m = Some e" for m e
      proof -
        have tm: "\<tau> m = ereal t" "\<tau> (Suc m) = ereal t" using eq m by auto
        have "SHP_time (SHP_pow m \<alpha> ; \<alpha>) k \<omega> = ereal t"
          using tm SHP_time_pow_Suc[of m \<alpha> k \<omega>] by (simp add: \<tau>_def del: SHP_pow.simps)
        then show ?thesis
          using tm pe SHP_time_nonneg[of \<alpha> e \<omega>]
          by (cases "SHP_time \<alpha> e \<omega>") (auto simp: SHP_time_seq p_def \<tau>_def simp del: SHP_pow.simps)
      qed
      have none: "p (Suc m) = None" if "n0 \<le> m" for m
      proof (cases "p m")
        case None
        then show ?thesis using step[OF that] by simp
      next
        case (Some e)
        have "SHP_blocks \<alpha> e \<omega>" by (rule zb[OF stept[OF that Some]])
        then show ?thesis using step[OF that] Some by (simp add: SHP_blocks_def)
      qed
      have ll: "loop_last \<alpha> k \<omega> t m \<longleftrightarrow> m = n0 \<and> p n0 \<noteq> None" for m
      proof
        assume l: "loop_last \<alpha> k \<omega> t m"
        then have "n0 \<le> m" unfolding n0_def loop_last_def \<tau>_def by (auto intro: Least_le)
        moreover have "m \<le> n0"
        proof (rule ccontr)
          assume "\<not> m \<le> n0"
          then obtain m' where "m = Suc m'" "n0 \<le> m'" by (cases m) auto
          then show False using l none by (simp add: loop_last_def p_def del: SHP_pow.simps)
        qed
        ultimately show "m = n0 \<and> p n0 \<noteq> None" using l by (simp add: loop_last_def p_def)
      next
        assume "m = n0 \<and> p n0 \<noteq> None"
        then show "loop_last \<alpha> k \<omega> t m"
          using n0 eq[of "Suc n0"] none[of n0] by (simp add: loop_last_def p_def \<tau>_def del: SHP_pow.simps)
      qed
      show ?thesis
      proof (cases "p n0 = None")
        case True
        then show ?thesis using nlt ll star by (auto simp: SHP_process_star \<tau>_def)
      next
        case False
        have "(LEAST m. loop_last \<alpha> k \<omega> t m) = n0" using False by (simp add: ll Least_equality)
        moreover have "\<exists>m. loop_last \<alpha> k \<omega> t m" using False ll by blast
        ultimately show ?thesis using nlt star by (simp add: SHP_process_star \<tau>_def p_def)
      qed
    qed
  qed
qed

subsection \<open> Where the loop ends \<close>

text \<open> The stop times of the powers increase, and a power is not changed by later iterations
  before its own stop time. \<close>

lemma SHP_time_pow_le:
  assumes "m \<le> j" shows "SHP_time (SHP_pow m \<alpha>) k \<omega> \<le> SHP_time (SHP_pow j \<alpha>) k \<omega>"
  using assms
proof (induction j)
  case (Suc j)
  show ?case
  proof (cases "m = Suc j")
    case False
    then have "SHP_time (SHP_pow m \<alpha>) k \<omega> \<le> SHP_time (SHP_pow j \<alpha>) k \<omega>" using Suc by simp
    also have "\<dots> \<le> SHP_time (SHP_pow (Suc j) \<alpha>) k \<omega>" by (rule SHP_time_pow_mono)
    finally show ?thesis .
  qed simp
qed simp

lemma SHP_pow_stable:
  assumes t0: "0 \<le> t" and tm: "ereal t < SHP_time (SHP_pow m \<alpha>) k \<omega>" and mj: "m \<le> j"
  shows "SHP_process (SHP_pow j \<alpha>) k t \<omega> = SHP_process (SHP_pow m \<alpha>) k t \<omega>"
  using mj
proof (induction j)
  case (Suc j)
  show ?case
  proof (cases "m = Suc j")
    case False
    then have mj': "m \<le> j" using Suc.prems by simp
    have IH: "SHP_process (SHP_pow j \<alpha>) k t \<omega> = SHP_process (SHP_pow m \<alpha>) k t \<omega>" using Suc.IH[OF mj'] .
    have lt: "ereal t < SHP_time (SHP_pow j \<alpha>) k \<omega>"
      using tm SHP_time_pow_le[OF mj', of \<alpha> k \<omega>] by (rule less_le_trans)
    have le: "ereal t \<le> SHP_time (SHP_pow (Suc j) \<alpha>) k \<omega>"
      using lt SHP_time_pow_mono[of j \<alpha> k \<omega>] by (meson less_imp_le order_trans)
    have "SHP_process (SHP_pow (Suc j) \<alpha>) k t \<omega> = SHP_process (SHP_pow j \<alpha> ; \<alpha>) k t \<omega>"
      by (rule SHP_process_pow_Suc[OF t0 le])
    also have "\<dots> = SHP_process (SHP_pow j \<alpha>) k t \<omega>" using lt by (simp add: SHP_process_seq del: SHP_pow.simps)
    finally show ?thesis using IH by (rule trans)
  qed simp
qed simp

text \<open> If the @{term n}-th power ends in a state from which the body blocks, then every later
  power stops at the same time and is undefined there, and the loop ends exactly there, in the
  same state. \<close>

lemma SHP_star_blocked:
  assumes tn: "SHP_time (SHP_pow n \<alpha>) k \<omega> = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) k \<tau> \<omega> = Some e" and bl: "SHP_blocks \<alpha> e \<omega>"
  shows blocked_time: "n \<le> m \<Longrightarrow> SHP_time (SHP_pow m \<alpha>) k \<omega> = ereal \<tau>"
    and blocked_none: "n < m \<Longrightarrow> SHP_process (SHP_pow m \<alpha>) k \<tau> \<omega> = None"
    and blocked_loop_time: "SHP_time (SHP_star \<alpha>) k \<omega> = ereal \<tau>"
    and blocked_loop_process:
      "0 \<le> t \<Longrightarrow> ereal t \<le> ereal \<tau> \<Longrightarrow> SHP_process (SHP_star \<alpha>) k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>"
proof -
  have t0: "0 \<le> \<tau>" using SHP_time_nonneg[of "SHP_pow n \<alpha>" k \<omega>] tn by simp
  have z: "SHP_time \<alpha> e \<omega> = 0" "SHP_process \<alpha> e 0 \<omega> = None" using bl by (simp_all add: SHP_blocks_def)
  have key: "n \<le> m \<Longrightarrow> SHP_time (SHP_pow m \<alpha>) k \<omega> = ereal \<tau> \<and> (n < m \<longrightarrow> SHP_process (SHP_pow m \<alpha>) k \<tau> \<omega> = None)" for m
  proof (induction m)
    case 0
    then show ?case using tn by simp
  next
    case (Suc j)
    show ?case
    proof (cases "n = Suc j")
      case True
      then show ?thesis using tn by simp
    next
      case False
      then have nj: "n \<le> j" using Suc.prems by simp
      from Suc.IH[OF nj] have tj: "SHP_time (SHP_pow j \<alpha>) k \<omega> = ereal \<tau>"
        and pj: "n < j \<longrightarrow> SHP_process (SHP_pow j \<alpha>) k \<tau> \<omega> = None" by auto
      have pj2: "SHP_process (SHP_pow j \<alpha>) k \<tau> \<omega> = None \<or> SHP_process (SHP_pow j \<alpha>) k \<tau> \<omega> = Some e"
        using pj pn nj by (cases "n = j") auto
      have tS: "SHP_time (SHP_pow (Suc j) \<alpha>) k \<omega> = ereal \<tau>"
        using pj2 tj z by (auto simp: SHP_time_pow_Suc SHP_time_seq simp del: SHP_pow.simps)
      have "SHP_process (SHP_pow (Suc j) \<alpha>) k \<tau> \<omega> = SHP_process (SHP_pow j \<alpha> ; \<alpha>) k \<tau> \<omega>"
        by (rule SHP_process_pow_Suc[OF t0]) (simp add: tS del: SHP_pow.simps)
      also have "\<dots> = None" using pj2 tj z by (auto simp: SHP_process_seq simp del: SHP_pow.simps)
      finally show ?thesis using tS by simp
    qed
  qed
  have bt: "n \<le> m \<Longrightarrow> SHP_time (SHP_pow m \<alpha>) k \<omega> = ereal \<tau>" for m using key by blast
  have bn: "n < m \<Longrightarrow> SHP_process (SHP_pow m \<alpha>) k \<tau> \<omega> = None" for m using key by auto
  show "n \<le> m \<Longrightarrow> SHP_time (SHP_pow m \<alpha>) k \<omega> = ereal \<tau>" by (rule bt)
  show "n < m \<Longrightarrow> SHP_process (SHP_pow m \<alpha>) k \<tau> \<omega> = None" by (rule bn)
  have Tle: "SHP_time (SHP_pow m \<alpha>) k \<omega> \<le> ereal \<tau>" for m
  proof (cases "n \<le> m")
    case True
    then show ?thesis using key by simp
  next
    case False
    then show ?thesis using SHP_time_pow_le[of m n \<alpha> k \<omega>] tn by simp
  qed
  show lt: "SHP_time (SHP_star \<alpha>) k \<omega> = ereal \<tau>"
    unfolding SHP_time_star by (rule antisym) (use Tle tn in \<open>auto intro: SUP_least SUP_upper2[of n]\<close>)
  fix t :: real
  assume t: "0 \<le> t" and tle: "ereal t \<le> ereal \<tau>"
  show "SHP_process (SHP_star \<alpha>) k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>"
  proof (cases "t < \<tau>")
    case True
    have ex: "\<exists>m. ereal t < SHP_time (SHP_pow m \<alpha>) k \<omega>" using True tn by (intro exI[of _ n]) simp
    define m0 where "m0 = (LEAST m. ereal t < SHP_time (SHP_pow m \<alpha>) k \<omega>)"
    have m0: "ereal t < SHP_time (SHP_pow m0 \<alpha>) k \<omega>" unfolding m0_def by (rule LeastI_ex[OF ex])
    have m0n: "m0 \<le> n" unfolding m0_def by (rule Least_le) (use True tn in simp)
    show ?thesis
      using ex SHP_pow_stable[OF t m0 m0n] by (simp add: SHP_process_star m0_def[symmetric])
  next
    case False
    with tle have teq: "t = \<tau>" by simp
    have nolt: "\<not> (\<exists>m. ereal \<tau> < SHP_time (SHP_pow m \<alpha>) k \<omega>)" using Tle by (auto simp: not_less)
    have ll: "loop_last \<alpha> k \<omega> \<tau> m \<longleftrightarrow> m = n" for m
    proof
      assume l: "loop_last \<alpha> k \<omega> \<tau> m"
      show "m = n"
      proof (rule ccontr)
        assume ne: "m \<noteq> n"
        show False
        proof (cases "n < m")
          case True
          then show False using l bn[OF True] by (simp add: loop_last_def del: SHP_pow.simps)
        next
          case False
          with ne have mn: "Suc m \<le> n" by simp
          have a: "ereal \<tau> \<le> SHP_time (SHP_pow (Suc m) \<alpha>) k \<omega>" using l unfolding loop_last_def by blast
          have T: "SHP_time (SHP_pow j \<alpha>) k \<omega> = ereal \<tau>" if "Suc m \<le> j" for j
            by (rule antisym[OF Tle]) (rule order_trans[OF a SHP_time_pow_le[OF that]])
          have N: "SHP_process (SHP_pow j \<alpha>) k \<tau> \<omega> = None" if "Suc m \<le> j" for j
            using that
          proof (induction j)
            case 0 then show ?case by simp
          next
            case (Suc j)
            show ?case
            proof (cases "Suc m = Suc j")
              case True then show ?thesis using l by (simp add: loop_last_def)
            next
              case False
              then have mj: "Suc m \<le> j" using Suc.prems by simp
              have tj: "SHP_time (SHP_pow j \<alpha>) k \<omega> = ereal \<tau>" and tS: "SHP_time (SHP_pow (Suc j) \<alpha>) k \<omega> = ereal \<tau>"
                using T[OF mj] T[OF Suc.prems] by blast+
              have "SHP_process (SHP_pow (Suc j) \<alpha>) k \<tau> \<omega> = SHP_process (SHP_pow j \<alpha> ; \<alpha>) k \<tau> \<omega>"
                by (rule SHP_process_pow_Suc[OF t0]) (simp add: tS del: SHP_pow.simps)
              also have "\<dots> = None" using Suc.IH[OF mj] tj by (simp add: SHP_process_seq del: SHP_pow.simps)
              finally show ?thesis .
            qed
          qed
          show False using N[OF mn] pn by simp
        qed
      qed
    next
      assume "m = n"
      then show "loop_last \<alpha> k \<omega> \<tau> m"
        using tn pn bn[of "Suc n"] bt[of "Suc n"]
        by (simp add: loop_last_def del: SHP_pow.simps)
    qed
    have "(LEAST m. loop_last \<alpha> k \<omega> \<tau> m) = n" using ll by (simp add: Least_equality)
    moreover have "\<exists>m. loop_last \<alpha> k \<omega> \<tau> m" using ll by blast
    ultimately show ?thesis using nolt teq by (simp add: SHP_process_star)
  qed
qed

text \<open> Conversely, if the loop is defined at its finite final time, some power ends there in
  a state from which the body blocks. \<close>

lemma SHP_star_ends:
  assumes lt: "SHP_time (SHP_star \<alpha>) k \<omega> = ereal \<tau>" and ps: "SHP_process (SHP_star \<alpha>) k \<tau> \<omega> \<noteq> None"
  shows "\<exists>n e. SHP_time (SHP_pow n \<alpha>) k \<omega> = ereal \<tau> \<and> SHP_process (SHP_pow n \<alpha>) k \<tau> \<omega> = Some e \<and> SHP_blocks \<alpha> e \<omega>"
proof -
  have t0: "0 \<le> \<tau>" using SHP_time_nonneg[of "SHP_star \<alpha>" k \<omega>] lt by simp
  have Tle: "SHP_time (SHP_pow m \<alpha>) k \<omega> \<le> ereal \<tau>" for m
    using lt unfolding SHP_time_star by (metis SUP_upper UNIV_I)
  have nolt: "\<not> (\<exists>m. ereal \<tau> < SHP_time (SHP_pow m \<alpha>) k \<omega>)" using Tle by (auto simp: not_less)
  have ex: "\<exists>m. loop_last \<alpha> k \<omega> \<tau> m"
  proof (rule ccontr)
    assume nex: "\<not> (\<exists>m. loop_last \<alpha> k \<omega> \<tau> m)"
    have "SHP_process (SHP_star \<alpha>) k \<tau> \<omega> = None"
      unfolding SHP_process_star by (simp add: nolt nex)
    then show False using ps by simp
  qed
  define m0 where "m0 = (LEAST m. loop_last \<alpha> k \<omega> \<tau> m)"
  have l: "loop_last \<alpha> k \<omega> \<tau> m0" unfolding m0_def by (rule LeastI_ex[OF ex])
  then obtain e where pe: "SHP_process (SHP_pow m0 \<alpha>) k \<tau> \<omega> = Some e"
    by (auto simp: loop_last_def)
  have T0: "SHP_time (SHP_pow m0 \<alpha>) k \<omega> = ereal \<tau>" using l Tle[of m0] by (auto simp: loop_last_def intro: antisym)
  have T1: "SHP_time (SHP_pow (Suc m0) \<alpha>) k \<omega> = ereal \<tau>" using l Tle[of "Suc m0"] by (auto simp: loop_last_def intro: antisym simp del: SHP_pow.simps)
  have P1: "SHP_process (SHP_pow (Suc m0) \<alpha>) k \<tau> \<omega> = None" using l by (simp add: loop_last_def del: SHP_pow.simps)
  have "SHP_process (SHP_pow (Suc m0) \<alpha>) k \<tau> \<omega> = SHP_process (SHP_pow m0 \<alpha> ; \<alpha>) k \<tau> \<omega>"
    by (rule SHP_process_pow_Suc[OF t0]) (simp add: T1 del: SHP_pow.simps)
  then have "SHP_process \<alpha> e 0 \<omega> = None" using P1 pe T0 by (simp add: SHP_process_seq del: SHP_pow.simps)
  moreover have "SHP_time \<alpha> e \<omega> = 0"
  proof -
    have "ereal \<tau> = SHP_time (SHP_pow m0 \<alpha> ; \<alpha>) k \<omega>" using T1 SHP_time_pow_Suc[of m0 \<alpha> k \<omega>] by (simp del: SHP_pow.simps)
    then have "ereal \<tau> = ereal \<tau> + SHP_time \<alpha> e \<omega>" using pe T0 by (simp add: SHP_time_seq del: SHP_pow.simps)
    moreover have "0 \<le> SHP_time \<alpha> e \<omega>" by simp
    ultimately show ?thesis by (cases "SHP_time \<alpha> e \<omega>") auto
  qed
  ultimately have "SHP_blocks \<alpha> e \<omega>" by (simp add: SHP_blocks_def)
  then show ?thesis using T0 pe by blast
qed

subsection \<open> Fresh ends of the loop \<close>

context sdl_fresh
begin

text \<open> Blocking reads only the state. A test of the state followed by a body that does not
  block at once (the body of a while loop @{text "SHP_star (?b ; \<beta>) ; ?\<not>b"}) satisfies this. \<close>

definition blocks_by_state :: "('a, 's) fshp \<Rightarrow> bool" where
"blocks_by_state \<alpha> \<longleftrightarrow> (\<forall>k \<omega> \<omega>'. SHP_blocks \<alpha> (k, \<omega>) () \<longleftrightarrow> SHP_blocks \<alpha> (k, \<omega>') ())"

lemma blocks_by_state_test:
  "blocks_by_state (SHP_test (\<lambda>z. H (fst z)))"
  by (simp add: blocks_by_state_def SHP_blocks_def SHP_test_def)

text \<open> Pathwise core of @{text fresh_end_star}: the loop ends exactly when some power ends
  in an extended state from which the body blocks, and then it ends where that power ends.
  Sketch: as in @{thm [source] SHP_star_eq_star}, by @{thm [source] SHP_pow_snoc}; once a
  power is undefined at the final time, so are all later ones, so the power with
  @{const loop_last} is unique. \<close>

lemma ends_iff:
  "ends \<alpha> k \<omega> \<longleftrightarrow> (\<exists>\<tau> e. SHP_time \<alpha> (k, \<omega>) () = ereal \<tau> \<and> SHP_process \<alpha> (k, \<omega>) \<tau> () = Some e)"
proof
  assume "ends \<alpha> k \<omega>"
  then show "\<exists>\<tau> e. SHP_time \<alpha> (k, \<omega>) () = ereal \<tau> \<and> SHP_process \<alpha> (k, \<omega>) \<tau> () = Some e"
    using SHP_time_nonneg[of \<alpha> "(k, \<omega>)" "()"]
    by (cases "SHP_time \<alpha> (k, \<omega>) ()"; cases "SHP_process \<alpha> (k, \<omega>) (real_of_ereal (SHP_time \<alpha> (k, \<omega>) ())) ()")
       (auto simp: ends_def)
next
  assume "\<exists>\<tau> e. SHP_time \<alpha> (k, \<omega>) () = ereal \<tau> \<and> SHP_process \<alpha> (k, \<omega>) \<tau> () = Some e"
  then show "ends \<alpha> k \<omega>" by (auto simp: ends_def)
qed

lemma end_eq:
  assumes "SHP_time \<alpha> (k, \<omega>) () = ereal \<tau>" "SHP_process \<alpha> (k, \<omega>) \<tau> () = Some e"
  shows "end_state \<alpha> k \<omega> = fst e" "end_outcome \<alpha> k \<omega> = snd e"
  using assms by (simp_all add: end_state_def end_outcome_def)

lemma ends_loop:
  "ends (SHP_star \<alpha>) k \<omega> \<longleftrightarrow>
   (\<exists>n. ends (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ())"
proof
  assume "ends (SHP_star \<alpha>) k \<omega>"
  then obtain \<tau> e where lt: "SHP_time (SHP_star \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and ps: "SHP_process (SHP_star \<alpha>) (k, \<omega>) \<tau> () = Some e" by (auto simp: ends_iff)
  from SHP_star_ends[OF lt] ps obtain n e' where
    tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e'" and bl: "SHP_blocks \<alpha> e' ()" by auto
  show "\<exists>n. ends (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
    using tn pn bl by (intro exI[of _ n]) (auto simp: ends_iff end_eq[OF tn pn])
next
  assume "\<exists>n. ends (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
  then obtain n \<tau> e where tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e"
    and bl: "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
    by (auto simp: ends_iff)
  have bl': "SHP_blocks \<alpha> e ()" using bl end_eq[OF tn pn] by simp
  have "SHP_process (SHP_star \<alpha>) (k, \<omega>) \<tau> () = Some e"
    using SHP_star_blocked(4)[OF tn pn bl', of \<tau>] SHP_time_nonneg[of "SHP_pow n \<alpha>" "(k, \<omega>)" "()"] tn pn by simp
  then show "ends (SHP_star \<alpha>) k \<omega>" using SHP_star_blocked(3)[OF tn pn bl'] by (auto simp: ends_iff)
qed

lemma end_loop:
  assumes "ends (SHP_pow n \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
  shows "SHP_time (SHP_star \<alpha>) (k, \<omega>) () = SHP_time (SHP_pow n \<alpha>) (k, \<omega>) ()"
    and "end_state (SHP_star \<alpha>) k \<omega> = end_state (SHP_pow n \<alpha>) k \<omega>"
    and "end_outcome (SHP_star \<alpha>) k \<omega> = end_outcome (SHP_pow n \<alpha>) k \<omega>"
proof -
  from assms(1) obtain \<tau> e where tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e" by (auto simp: ends_iff)
  have bl': "SHP_blocks \<alpha> e ()" using assms(2) end_eq[OF tn pn] by simp
  have t0: "0 \<le> \<tau>" using SHP_time_nonneg[of "SHP_pow n \<alpha>" "(k, \<omega>)" "()"] tn by simp
  have lt: "SHP_time (SHP_star \<alpha>) (k, \<omega>) () = ereal \<tau>" by (rule SHP_star_blocked(3)[OF tn pn bl'])
  have lp: "SHP_process (SHP_star \<alpha>) (k, \<omega>) \<tau> () = Some e"
    using SHP_star_blocked(4)[OF tn pn bl' t0] pn by simp
  show "SHP_time (SHP_star \<alpha>) (k, \<omega>) () = SHP_time (SHP_pow n \<alpha>) (k, \<omega>) ()" using lt tn by simp
  show "end_state (SHP_star \<alpha>) k \<omega> = end_state (SHP_pow n \<alpha>) k \<omega>"
    using end_eq[OF lt lp] end_eq[OF tn pn] by simp
  show "end_outcome (SHP_star \<alpha>) k \<omega> = end_outcome (SHP_pow n \<alpha>) k \<omega>"
    using end_eq[OF lt lp] end_eq[OF tn pn] by simp
qed

lemma SHP_star_process_neg: "t < 0 \<Longrightarrow> SHP_process (SHP_star \<alpha>) k t \<omega> = Some k"
proof -
  assume t: "t < 0"
  have P0: "ereal t < SHP_time (SHP_pow 0 \<alpha>) k \<omega>" using t by (simp add: SHP_test_def)
  then have L0: "(LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) = 0" by (intro Least_equality) simp_all
  have ex: "\<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>" using P0 by blast
  show ?thesis by (simp only: SHP_process_star ex L0 if_True) (simp add: SHP_test_def)
qed

lemma blocked_data:
  assumes "ends (SHP_pow n \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
  shows "\<exists>\<tau> e. SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau> \<and> SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e \<and>
    SHP_blocks \<alpha> e ()"
proof -
  from assms(1) obtain \<tau> e where tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e" by (auto simp: ends_iff)
  have "SHP_blocks \<alpha> e ()" using assms(2) end_eq[OF tn pn] by simp
  with tn pn show ?thesis by blast
qed

text \<open> The last power taken is unique. \<close>

lemma blocked_unique:
  assumes "ends (SHP_pow n \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
    and "ends (SHP_pow m \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow m \<alpha>) k \<omega>, end_outcome (SHP_pow m \<alpha>) k \<omega>) ()"
  shows "m = n"
proof (rule ccontr)
  assume ne: "m \<noteq> n"
  have *: False if A: "ends (SHP_pow n \<alpha>) k \<omega>" "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
    and Bm: "ends (SHP_pow m \<alpha>) k \<omega>" and mn: "n < m" for n m
  proof -
    obtain \<tau> e where tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
      and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e" and bl: "SHP_blocks \<alpha> e ()"
      using blocked_data[OF A] by blast
    obtain \<tau>' e' where tm: "SHP_time (SHP_pow m \<alpha>) (k, \<omega>) () = ereal \<tau>'"
      and pm: "SHP_process (SHP_pow m \<alpha>) (k, \<omega>) \<tau>' () = Some e'" using Bm by (auto simp: ends_iff)
    have "ereal \<tau>' = ereal \<tau>" using tm SHP_star_blocked(1)[OF tn pn bl, of m] mn by simp
    then show False using pm SHP_star_blocked(2)[OF tn pn bl mn] by simp
  qed
  show False
  proof (cases "n < m")
    case True
    then show ?thesis using * assms by blast
  next
    case False
    with ne have "m < n" by simp
    then show ?thesis using * assms by blast
  qed
qed

lemma traj_loop_blocked:
  assumes "ends (SHP_pow n \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
    and t: "0 \<le> t"
  shows "(if ereal t \<le> SHP_time (SHP_star \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_star \<alpha>) (k, \<omega>) t ()) else None) =
         (if ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t ()) else None)"
proof -
  obtain \<tau> e where tn: "SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () = ereal \<tau>"
    and pn: "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) \<tau> () = Some e" and bl: "SHP_blocks \<alpha> e ()"
    using blocked_data[OF assms(1,2)] by blast
  have lt: "SHP_time (SHP_star \<alpha>) (k, \<omega>) () = ereal \<tau>" by (rule SHP_star_blocked(3)[OF tn pn bl])
  show ?thesis
  proof (cases "ereal t \<le> ereal \<tau>")
    case True
    then show ?thesis using SHP_star_blocked(4)[OF tn pn bl t] lt tn by simp
  qed (simp add: lt tn)
qed

text \<open> The main statement. Sketch. Choose pasts @{text "P n"} of the powers from @{term k}
  that increase with @{term n}: @{text "SHP_pow (Suc n) \<alpha> = SHP_pow n \<alpha> ; \<alpha>"}, and
  @{thm [source] fresh_end_seq} records that the past of the prefix is contained in the
  past of the composite. Let @{text Stk} be the set of states from which the body blocks, at any outcome. It is in @{term "sets S"} as a section of a set that is
  measurable by @{term "fresh_meas \<alpha>"}. Let @{text N} be the least @{term n} such that the
  @{term n}-th power ends in a state in @{text Stk}. Then
  \<^item> the loop ends exactly on @{text "{N < \<infinity>}"}, and on @{text "{N = n}"} its stop time, its
    trajectory and its end point are those of the @{term n}-th power;
  \<^item> @{text "{N = n} \<in> P n"}, since it is decided by the end states of the first
    @{term n} powers;
  \<^item> the past of the loop is the stopped sigma-algebra: the events @{text A} of the
    join of all @{text "P n"} with @{text "A \<inter> {N = n} \<in> P n"} for every @{term n}. The stop
    time and the trajectory of the loop are measurable for it (on @{text "{N = \<infinity>}"} they
    are built from countably many powers);
  \<^item> independence: for @{text A} in this past, the probability of @{text A}, the loop ending,
    and the end outcome lying in @{text B} is the sum over @{term n} of the same for the
    @{term n}-th power on @{text "A \<inter> {N = n}"}, which factorises by the fresh end of
    that power.
  Without @{term "blocks_by_state \<alpha>"} the statement is false: with the body
  @{text "?(U \<le> 1/2) ; draw"} from any state, the loop ends, before the blocking iteration,
  in an outcome with @{text "U > 1/2"}. \<close>

lemma fresh_end_star:
  assumes fa: "\<And>k'. k' \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<alpha> k'" and ma: "fresh_meas \<alpha>"
    and bs: "blocks_by_state \<alpha>" and k: "k \<in> space S"
  shows "\<exists>R. fresh_end R (SHP_star \<alpha>) k"
proof -
  have Mp: "prob_space M" by unfold_locales
  then have fM: "finite_measure M" by (rule prob_space.finite_measure)
  obtain \<omega>0 where \<omega>0: "\<omega>0 \<in> space M" using prob_space.not_empty[OF Mp] by blast
  have ml: "fresh_meas (SHP_star \<alpha>)" by (rule fresh_meas_star[OF ma])
  define loop where "loop = SHP_star \<alpha>"
  have mloop: "fresh_meas loop" using ml by (simp add: loop_def)
  define Rn where "Rn n = (SOME P. fresh_end P (SHP_pow n \<alpha>) k)" for n
  have Rn: "fresh_end (Rn n) (SHP_pow n \<alpha>) k" for n
    using fresh_end_pow[OF fa ma k, of n] unfolding Rn_def by (rule someI_ex)
  have subRn: "subalgebra M (Rn n)"
    and endsRn: "{\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega>} \<in> sets (Rn n)"
    and timeRn: "(\<lambda>\<omega>. SHP_time (SHP_pow n \<alpha>) (k, \<omega>) ()) \<in> borel_measurable (Rn n)"
    and optRn: "(\<lambda>\<omega>. if ends (SHP_pow n \<alpha>) k \<omega> then Some (end_state (SHP_pow n \<alpha>) k \<omega>) else None) \<in> Rn n \<rightarrow>\<^sub>M option_measure S"
    and trajRn: "\<And>t. (\<lambda>\<omega>. if ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t ()) else None)
        \<in> Rn n \<rightarrow>\<^sub>M option_measure S"
    and spRn: "\<And>\<omega>. \<omega> \<in> space M \<Longrightarrow> ends (SHP_pow n \<alpha>) k \<omega> \<Longrightarrow> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> space M"
    and measRn: "\<And>B. B \<in> sets M \<Longrightarrow> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B} \<in> sets M"
    and indRn: "\<And>A B. A \<in> sets (Rn n) \<Longrightarrow> B \<in> sets M \<Longrightarrow>
        measure M (A \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B})
        = measure M (A \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega>}) * measure M B" for n
    using Rn[of n] unfolding fresh_end_def by blast+
  have spR_n: "space (Rn n) = space M" and setsRn_M: "sets (Rn n) \<subseteq> sets M" for n
    using subRn[of n] by (auto simp: subalgebra_def)
  have kw: "(\<lambda>\<omega>. (k, \<omega>)) \<in> M \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
    by (rule measurable_Pair[OF measurable_const[OF k] measurable_ident_sets[OF refl]])
  \<comment> \<open> The states from which the body blocks. \<close>
  have blk_meas: "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_blocks \<alpha> z ()} \<in> sets (S \<Otimes>\<^sub>M M)"
  proof -
    have T: "(\<lambda>z. SHP_time \<alpha> z ()) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" by (rule fresh_meas_time[OF ma])
    have z0: "(\<lambda>z. (0 :: real, z)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)" by measurable
    from measurable_compose[OF z0 fresh_meas_process[OF ma]]
    have P: "(\<lambda>z. SHP_process \<alpha> z 0 ()) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)" by simp
    have "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_time \<alpha> z () = 0} \<in> sets (S \<Otimes>\<^sub>M M)" using T by measurable
    moreover have "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_process \<alpha> z 0 () = None} \<in> sets (S \<Otimes>\<^sub>M M)"
      by (rule pred_None_option_measure[OF P])
    ultimately have "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_time \<alpha> z () = 0} \<inter> {z \<in> space (S \<Otimes>\<^sub>M M). SHP_process \<alpha> z 0 () = None}
        \<in> sets (S \<Otimes>\<^sub>M M)" by (rule sets.Int)
    moreover have "{z \<in> space (S \<Otimes>\<^sub>M M). SHP_blocks \<alpha> z ()} =
        {z \<in> space (S \<Otimes>\<^sub>M M). SHP_time \<alpha> z () = 0} \<inter> {z \<in> space (S \<Otimes>\<^sub>M M). SHP_process \<alpha> z 0 () = None}"
      by (auto simp: SHP_blocks_def)
    ultimately show ?thesis by simp
  qed
  define Stk where "Stk = {x \<in> space S. SHP_blocks \<alpha> (x, \<omega>0) ()}"
  have Stk: "Stk \<in> sets S"
  proof -
    have "(\<lambda>x. (x, \<omega>0)) \<in> S \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
      by (rule measurable_Pair[OF measurable_ident_sets[OF refl] measurable_const[OF \<omega>0]])
    from measurable_sets[OF this blk_meas]
    have "(\<lambda>x. (x, \<omega>0)) -` {z \<in> space (S \<Otimes>\<^sub>M M). SHP_blocks \<alpha> z ()} \<inter> space S \<in> sets S" .
    moreover have "(\<lambda>x. (x, \<omega>0)) -` {z \<in> space (S \<Otimes>\<^sub>M M). SHP_blocks \<alpha> z ()} \<inter> space S = Stk"
      using \<omega>0 by (auto simp: Stk_def space_pair_measure)
    ultimately show ?thesis by simp
  qed
  have SomeStk: "Some ` Stk \<in> sets (option_measure S)"
    using Stk sets.sets_into_space[OF Stk] by (auto simp: sets_option_measure space_option_measure vimage_def image_def)
  have blk_iff: "SHP_blocks \<alpha> (x, y) () \<longleftrightarrow> x \<in> Stk" if "x \<in> space S" for x y
    using bs that unfolding blocks_by_state_def Stk_def by blast
  have es_sp: "end_state (SHP_pow n \<alpha>) k \<omega> \<in> space S" if "\<omega> \<in> space M" "ends (SHP_pow n \<alpha>) k \<omega>" for n \<omega>
    using measurable_space[OF optRn[of n], of \<omega>] that spR_n by (auto simp: space_option_measure)
  \<comment> \<open> The events where the n-th power is the last one taken. \<close>
  define Bn where "Bn n = {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and>
      SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()}" for n
  have Bn_R: "Bn n \<in> sets (Rn n)" for n
  proof -
    have "Bn n = (\<lambda>\<omega>. if ends (SHP_pow n \<alpha>) k \<omega> then Some (end_state (SHP_pow n \<alpha>) k \<omega>) else None) -` (Some ` Stk) \<inter> space (Rn n)"
      using es_sp blk_iff by (auto simp: Bn_def spR_n split: if_splits)
    then show ?thesis using measurable_sets[OF optRn SomeStk] by simp
  qed
  have Bn_M: "Bn n \<in> sets M" for n using Bn_R setsRn_M by blast
  have Bn_sp: "Bn n \<subseteq> space M" for n by (auto simp: Bn_def)
  have Bn_ends: "\<omega> \<in> Bn n \<Longrightarrow> ends (SHP_pow n \<alpha>) k \<omega>" for n \<omega> by (simp add: Bn_def)
  have Bn_disj: "disjoint_family Bn"
    unfolding disjoint_family_on_def
  proof (intro ballI impI, rule equalityI, rule subsetI)
    fix m n x assume mn: "m \<noteq> n" and x: "x \<in> Bn m \<inter> Bn n"
    then show "x \<in> {}" using blocked_unique[of m \<alpha> k x n] by (auto simp: Bn_def)
  qed simp
  have ends_Bn: "ends loop k \<omega> \<longleftrightarrow> (\<exists>n. \<omega> \<in> Bn n)" if "\<omega> \<in> space M" for \<omega>
    using that by (auto simp: Bn_def loop_def ends_loop)
  have loop_time: "\<omega> \<in> Bn n \<Longrightarrow> SHP_time loop (k, \<omega>) () = SHP_time (SHP_pow n \<alpha>) (k, \<omega>) ()" for n \<omega>
    unfolding loop_def Bn_def by (rule end_loop(1)) auto
  have loop_es: "\<omega> \<in> Bn n \<Longrightarrow> end_state loop k \<omega> = end_state (SHP_pow n \<alpha>) k \<omega>" for n \<omega>
    unfolding loop_def Bn_def by (rule end_loop(2)) auto
  have loop_eo: "\<omega> \<in> Bn n \<Longrightarrow> end_outcome loop k \<omega> = end_outcome (SHP_pow n \<alpha>) k \<omega>" for n \<omega>
    unfolding loop_def Bn_def by (rule end_loop(3)) auto
  \<comment> \<open> The stopped past. \<close>
  define \<A> where "\<A> = {A \<in> sets M. \<forall>n. A \<inter> Bn n \<in> sets (Rn n)}"
  have sa: "sigma_algebra (space M) \<A>"
    unfolding sigma_algebra_iff2
  proof (intro conjI ballI allI impI)
    show "\<A> \<subseteq> Pow (space M)" using sets.sets_into_space by (auto simp: \<A>_def)
    show "{} \<in> \<A>" by (simp add: \<A>_def)
    fix A assume A: "A \<in> \<A>"
    then show "space M - A \<in> \<A>"
    proof -
      have "(space M - A) \<inter> Bn n = Bn n - (A \<inter> Bn n)" for n using Bn_sp[of n] by auto
      then show ?thesis using A Bn_R by (auto simp: \<A>_def intro!: sets.Diff)
    qed
  next
    fix A :: "nat \<Rightarrow> 'a set" assume A: "range A \<subseteq> \<A>"
    have AM: "A i \<in> sets M" and An: "\<And>n. A i \<inter> Bn n \<in> sets (Rn n)" for i using A by (auto simp: \<A>_def)
    have "\<Union> (range A) \<inter> Bn n \<in> sets (Rn n)" for n
    proof -
      have "\<Union> (range A) \<inter> Bn n = (\<Union>i. A i \<inter> Bn n)" by blast
      moreover have "(\<Union>i. A i \<inter> Bn n) \<in> sets (Rn n)" by (rule sets.countable_UN) (use An in auto)
      ultimately show ?thesis by simp
    qed
    moreover have "\<Union> (range A) \<in> sets M" by (rule sets.countable_UN) (use AM in auto)
    ultimately show "\<Union> (range A) \<in> \<A>" by (simp add: \<A>_def)
  qed
  define R where "R = measure_of (space M) \<A> (\<lambda>_. 0)"
  have setsR: "sets R = \<A>" unfolding R_def by (rule sigma_algebra.sets_measure_of_eq[OF sa])
  have spR: "space R = space M" unfolding R_def by (rule sigma_algebra.space_measure_of_eq[OF sa])
  have subR: "subalgebra M R" using setsR spR by (auto simp: subalgebra_def \<A>_def)
  have RA: "A \<in> sets R \<Longrightarrow> A \<in> sets M \<and> (\<forall>n. A \<inter> Bn n \<in> sets (Rn n))" for A by (simp add: setsR \<A>_def)
  have stopped: "f \<in> R \<rightarrow>\<^sub>M K"
    if hf: "f \<in> M \<rightarrow>\<^sub>M K" and hn: "\<And>n. \<exists>g. g \<in> Rn n \<rightarrow>\<^sub>M K \<and> (\<forall>\<omega> \<in> Bn n. f \<omega> = g \<omega>)" for f :: "'a \<Rightarrow> 'c" and K
  proof (rule measurableI)
    fix x assume "x \<in> space R"
    then show "f x \<in> space K" using measurable_space[OF hf] spR by simp
  next
    fix X assume X: "X \<in> sets K"
    have FM: "f -` X \<inter> space M \<in> sets M" using hf X by (rule measurable_sets)
    have "(f -` X \<inter> space M) \<inter> Bn n \<in> sets (Rn n)" for n
    proof -
      obtain g where g: "g \<in> Rn n \<rightarrow>\<^sub>M K" and fg: "\<forall>\<omega> \<in> Bn n. f \<omega> = g \<omega>" using hn[of n] by blast
      have "(f -` X \<inter> space M) \<inter> Bn n = (g -` X \<inter> space (Rn n)) \<inter> Bn n"
        using fg Bn_sp[of n] spR_n by auto
      then show ?thesis using measurable_sets[OF g X] Bn_R by (simp add: sets.Int)
    qed
    then show "f -` X \<inter> space R \<in> sets R" using FM by (simp add: setsR spR \<A>_def)
  qed
  \<comment> \<open> Measurability of the loop, from its joint measurability. \<close>
  have timeM: "(\<lambda>\<omega>. SHP_time loop (k, \<omega>) ()) \<in> borel_measurable M"
    using measurable_compose[OF kw fresh_meas_time[OF mloop]] by (simp add: o_def)
  have optM: "(\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>) else None) \<in> M \<rightarrow>\<^sub>M option_measure S"
  proof -
    from measurable_compose[OF kw fresh_meas_end[OF mloop]]
    have "(\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>, end_outcome loop k \<omega>) else None) \<in> M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)"
      by (simp only: o_def fst_conv snd_conv)
    note h = measurable_compose[OF this measurable_map_option_measure[OF measurable_fst]]
    have "(map_option fst \<circ> (\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>, end_outcome loop k \<omega>) else None))
        \<in> M \<rightarrow>\<^sub>M option_measure S" using h unfolding o_def by simp
    moreover have "(map_option fst \<circ> (\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>, end_outcome loop k \<omega>) else None)) =
        (\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>) else None)" by (auto simp: fun_eq_iff)
    ultimately show ?thesis by simp
  qed
  have trajM: "(\<lambda>\<omega>. if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None)
      \<in> M \<rightarrow>\<^sub>M option_measure S" for t
  proof -
    have tk: "(\<lambda>\<omega>. (t, (k, \<omega>))) \<in> M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
      by (rule measurable_Pair[OF measurable_const kw]) simp
    from measurable_compose[OF tk fresh_meas_process[OF mloop]]
    have P: "(\<lambda>\<omega>. SHP_process loop (k, \<omega>) t ()) \<in> M \<rightarrow>\<^sub>M option_measure (S \<Otimes>\<^sub>M M)" by (simp add: o_def)
    from measurable_compose[OF P measurable_map_option_measure[OF measurable_fst]]
    have P': "(\<lambda>\<omega>. map_option fst (SHP_process loop (k, \<omega>) t ())) \<in> M \<rightarrow>\<^sub>M option_measure S" by (simp add: o_def)
    have pr: "{\<omega> \<in> space M. ereal t \<le> SHP_time loop (k, \<omega>) ()} \<in> sets M" using timeM by measurable
    show ?thesis using P' pr by (intro measurable_If) (auto simp: space_option_measure)
  qed
  have c_time: "(\<lambda>\<omega>. SHP_time loop (k, \<omega>) ()) \<in> borel_measurable R"
    by (rule stopped[OF timeM]) (use timeRn loop_time in \<open>blast\<close>)
  have c_opt: "(\<lambda>\<omega>. if ends loop k \<omega> then Some (end_state loop k \<omega>) else None) \<in> R \<rightarrow>\<^sub>M option_measure S"
  proof (rule stopped[OF optM])
    fix n
    show "\<exists>g. g \<in> Rn n \<rightarrow>\<^sub>M option_measure S \<and>
        (\<forall>\<omega> \<in> Bn n. (if ends loop k \<omega> then Some (end_state loop k \<omega>) else None) = g \<omega>)"
    proof (rule exI[of _ "\<lambda>\<omega>. if ends (SHP_pow n \<alpha>) k \<omega> then Some (end_state (SHP_pow n \<alpha>) k \<omega>) else None"],
           intro conjI ballI)
      show "(\<lambda>\<omega>. if ends (SHP_pow n \<alpha>) k \<omega> then Some (end_state (SHP_pow n \<alpha>) k \<omega>) else None) \<in> Rn n \<rightarrow>\<^sub>M option_measure S"
        by (rule optRn)
      fix \<omega> assume \<omega>: "\<omega> \<in> Bn n"
      then have "ends loop k \<omega>" using ends_Bn Bn_sp by blast
      then show "(if ends loop k \<omega> then Some (end_state loop k \<omega>) else None) =
          (if ends (SHP_pow n \<alpha>) k \<omega> then Some (end_state (SHP_pow n \<alpha>) k \<omega>) else None)"
        using \<omega> Bn_ends loop_es by simp
    qed
  qed
  have c_traj: "(\<lambda>\<omega>. if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None)
      \<in> R \<rightarrow>\<^sub>M option_measure S" for t
  proof (cases "t < 0")
    case True
    have "(\<lambda>\<omega>. if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None)
        = (\<lambda>_. Some k)"
    proof (rule ext)
      fix \<omega>
      have "ereal t \<le> SHP_time loop (k, \<omega>) ()"
        by (rule order_trans[OF _ SHP_time_nonneg]) (use True in simp)
      moreover have "SHP_process loop (k, \<omega>) t () = Some (k, \<omega>)" using SHP_star_process_neg[OF True] by (simp add: loop_def)
      ultimately show "(if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None) = Some k"
        by simp
    qed
    then show ?thesis using k by (auto intro!: measurable_const simp: space_option_measure)
  next
    case False
    then have t0: "0 \<le> t" by simp
    show ?thesis
    proof (rule stopped[OF trajM])
      fix n
      show "\<exists>g. g \<in> Rn n \<rightarrow>\<^sub>M option_measure S \<and>
          (\<forall>\<omega> \<in> Bn n. (if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None) = g \<omega>)"
      proof (rule exI[of _ "\<lambda>\<omega>. if ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t ()) else None"],
             intro conjI ballI)
        show "(\<lambda>\<omega>. if ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t ()) else None)
            \<in> Rn n \<rightarrow>\<^sub>M option_measure S" by (rule trajRn)
        fix \<omega> assume \<omega>: "\<omega> \<in> Bn n"
        then have \<omega>': "ends (SHP_pow n \<alpha>) k \<omega>"
          "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()" by (simp_all add: Bn_def)
        show "(if ereal t \<le> SHP_time loop (k, \<omega>) () then map_option fst (SHP_process loop (k, \<omega>) t ()) else None) =
            (if ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) () then map_option fst (SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t ()) else None)"
          unfolding loop_def by (rule traj_loop_blocked[OF \<omega>' t0])
      qed
    qed
  qed
  have c_ends: "{\<omega> \<in> space M. ends loop k \<omega>} \<in> sets R"
  proof -
    have eq: "{\<omega> \<in> space M. ends loop k \<omega>} = (\<Union>n. Bn n)" using ends_Bn Bn_sp by blast
    have "(\<Union>n. Bn n) \<in> sets M" using Bn_M by (intro sets.countable_UN) auto
    moreover have "(\<Union>n. Bn n) \<inter> Bn m \<in> sets (Rn m)" for m
    proof -
      have "(\<Union>n. Bn n) \<inter> Bn m = Bn m" by blast
      then show ?thesis using Bn_R by simp
    qed
    ultimately show ?thesis unfolding eq by (simp add: setsR \<A>_def)
  qed
  have c_sp: "\<forall>\<omega> \<in> space M. ends loop k \<omega> \<longrightarrow> end_outcome loop k \<omega> \<in> space M"
  proof (intro ballI impI)
    fix \<omega> assume \<omega>: "\<omega> \<in> space M" "ends loop k \<omega>"
    then obtain n where "\<omega> \<in> Bn n" using ends_Bn by blast
    then show "end_outcome loop k \<omega> \<in> space M" using loop_eo spRn \<omega> Bn_ends by simp
  qed
  have c_meas: "\<forall>B \<in> sets M. {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B} \<in> sets M"
  proof (intro ballI)
    fix B assume B: "B \<in> sets M"
    have "{\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B} =
        (\<Union>n. Bn n \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B})"
    proof (rule set_eqI, rule iffI)
      fix \<omega> assume "\<omega> \<in> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B}"
      then obtain n where "\<omega> \<in> Bn n" "\<omega> \<in> space M" "end_outcome loop k \<omega> \<in> B" using ends_Bn by blast
      then show "\<omega> \<in> (\<Union>n. Bn n \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B})"
        using loop_eo Bn_ends by auto
    next
      fix \<omega> assume "\<omega> \<in> (\<Union>n. Bn n \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B})"
      then obtain n where "\<omega> \<in> Bn n" "\<omega> \<in> space M" "end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B" by auto
      then show "\<omega> \<in> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B}"
        using loop_eo ends_Bn by auto
    qed
    then show "{\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B} \<in> sets M"
      using Bn_M measRn[OF B] by (auto intro!: sets.countable_UN sets.Int)
  qed
  have c_ind: "\<forall>A \<in> sets R. \<forall>B \<in> sets M.
      measure M (A \<inter> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B})
      = measure M (A \<inter> {\<omega> \<in> space M. ends loop k \<omega>}) * measure M B"
  proof (intro ballI)
    fix A B assume A: "A \<in> sets R" and B: "B \<in> sets M"
    have AM: "A \<in> sets M" and An: "\<And>n. A \<inter> Bn n \<in> sets (Rn n)" using RA[OF A] by blast+
    have Asp: "A \<subseteq> space M" using AM by (rule sets.sets_into_space)
    define a where "a n = A \<inter> Bn n" for n
    define L where "L n = a n \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega> \<and> end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B}" for n
    have aM: "a n \<in> sets M" for n using An setsRn_M by (auto simp: a_def)
    have LM: "L n \<in> sets M" for n unfolding L_def using aM measRn[OF B] by (auto intro!: sets.Int)
    have disj_a: "disjoint_family a" using Bn_disj by (auto simp: disjoint_family_on_def a_def)
    have disj_L: "disjoint_family L" using disj_a by (auto simp: disjoint_family_on_def L_def)
    have eq1: "A \<inter> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B} = (\<Union>n. L n)"
    proof (rule set_eqI, rule iffI)
      fix \<omega> assume "\<omega> \<in> A \<inter> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B}"
      then obtain n where "\<omega> \<in> A" "\<omega> \<in> Bn n" "\<omega> \<in> space M" "end_outcome loop k \<omega> \<in> B" using ends_Bn by blast
      then show "\<omega> \<in> (\<Union>n. L n)" using loop_eo Bn_ends by (auto simp: L_def a_def)
    next
      fix \<omega> assume "\<omega> \<in> (\<Union>n. L n)"
      then obtain n where "\<omega> \<in> A" "\<omega> \<in> Bn n" "\<omega> \<in> space M" "end_outcome (SHP_pow n \<alpha>) k \<omega> \<in> B" by (auto simp: L_def a_def)
      then show "\<omega> \<in> A \<inter> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B}"
        using loop_eo ends_Bn by auto
    qed
    have eq2: "A \<inter> {\<omega> \<in> space M. ends loop k \<omega>} = (\<Union>n. a n)"
      using ends_Bn Asp by (auto simp: a_def)
    have Ln: "measure M (L n) = measure M (a n) * measure M B" for n
    proof -
      have "a n \<inter> {\<omega> \<in> space M. ends (SHP_pow n \<alpha>) k \<omega>} = a n"
        using Bn_ends Bn_sp by (auto simp: a_def)
      then show ?thesis using indRn[OF An[of n] B] by (simp add: L_def a_def)
    qed
    have s1: "(\<lambda>n. measure M (L n)) sums measure M (\<Union>n. L n)"
      by (rule finite_measure.finite_measure_UNION[OF fM]) (use LM disj_L in auto)
    have s2: "(\<lambda>n. measure M (a n)) sums measure M (\<Union>n. a n)"
      by (rule finite_measure.finite_measure_UNION[OF fM]) (use aM disj_a in auto)
    have s3: "(\<lambda>n. measure M (L n)) sums (measure M (\<Union>n. a n) * measure M B)"
      unfolding Ln by (rule sums_mult2[OF s2])
    show "measure M (A \<inter> {\<omega> \<in> space M. ends loop k \<omega> \<and> end_outcome loop k \<omega> \<in> B}) =
        measure M (A \<inter> {\<omega> \<in> space M. ends loop k \<omega>}) * measure M B"
      unfolding eq1 eq2 by (rule sums_unique2[OF s1 s3])
  qed
  have "fresh_end R loop k"
    unfolding fresh_end_def using subR c_ends c_time c_opt c_traj c_sp c_meas c_ind by blast
  then show ?thesis unfolding loop_def ..
qed

end

end

theory SHP_Fresh_Star
  imports SHP_Fresh
begin

section \<open> Iteration and fresh randomness (prototype) \<close>

text \<open> Design prototype for PLAN.md, Phase 6, "Star and fresh randomness: options";
  SOUNDNESS.md entry 20. Not in ROOT.

  @{const SHP_star} ends, at a stop time reached by instantaneous iterations, in the
  least power that attains it. The decision to end there looks ahead at later
  iterations, which read the outcome that the loop then hands on, so fresh ends are
  not preserved. The recommended fix, @{term SHP_loop} below, changes only the state at
  the final time: the loop ends where its body blocks, in the state after the last
  iteration actually taken. A final instant with infinitely many instantaneous
  iterations that never block has no last iteration and is undefined, like a Zeno
  limit. Before the final time @{term SHP_loop} and @{const SHP_star} agree, and they
  agree everywhere when every instantaneous run of the body blocks
  (@{text SHP_loop_eq_star}). In the witness of SOUNDNESS.md entry 20 the body never
  blocks, so the new loop never ends. The change also repairs instantaneous while loops:
  @{const SHP_star} of a test followed by an assignment, iterated in zero time, ends in its
  initial state, whereas @{term SHP_loop} ends in the state after the last iteration. \<close>

subsection \<open> Iteration that ends where the body blocks \<close>

text \<open> The body blocks if it stops at once without a state. \<close>

definition SHP_blocks :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"SHP_blocks \<alpha> k \<omega> \<longleftrightarrow> SHP_time \<alpha> k \<omega> = 0 \<and> SHP_process \<alpha> k 0 \<omega> = None"

text \<open> At time @{term t}, the @{term n}-th power is the last one taken: it reaches @{term t}
  with a state, and the next power reaches @{term t} without one. \<close>

definition loop_last :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
"loop_last \<alpha> k \<omega> t n \<longleftrightarrow>
   ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega> \<and> SHP_process (SHP_pow n \<alpha>) k t \<omega> \<noteq> None \<and>
   ereal t \<le> SHP_time (SHP_pow (Suc n) \<alpha>) k \<omega> \<and> SHP_process (SHP_pow (Suc n) \<alpha>) k t \<omega> = None"

definition SHP_loop :: "('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_loop \<alpha> \<equiv> mk_SHP (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. loop_last \<alpha> k \<omega> t n
         then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"

lemma SHP_loop_rep:
  "dest_SHP (SHP_loop \<alpha>) = (\<lambda>k \<omega>.
   (\<lambda>t. if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
         then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
         else if \<exists>n. loop_last \<alpha> k \<omega> t n
         then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
         else None,
    \<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>))"
  unfolding SHP_loop_def
proof (rule mk_SHP_inverse, simp, rule wb_SHP_I, simp)
  fix k \<omega>
  have "0 \<le> SHP_time (SHP_pow 0 \<alpha>) k \<omega>" by simp
  also have "\<dots> \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" by (rule SUP_upper) simp
  finally show "0 \<le> (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)" .
qed

lemma SHP_process_loop:
  "SHP_process (SHP_loop \<alpha>) k t \<omega> =
   (if \<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>
    then SHP_process (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k t \<omega>
    else if \<exists>n. loop_last \<alpha> k \<omega> t n
    then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> k \<omega> t n) \<alpha>) k t \<omega>
    else None)"
  by (simp add: SHP_process.rep_eq SHP_loop_rep)

lemma SHP_time_loop: "SHP_time (SHP_loop \<alpha>) k \<omega> = (\<Squnion>n. SHP_time (SHP_pow n \<alpha>) k \<omega>)"
  by (simp add: SHP_time.rep_eq SHP_loop_rep)

lemma SHP_time_loop_star: "SHP_time (SHP_loop \<alpha>) = SHP_time (SHP_star \<alpha>)"
  by (simp add: fun_eq_iff SHP_time_loop SHP_time_star)

text \<open> Before the final time the two loops agree. \<close>

lemma SHP_process_loop_below:
  assumes "ereal t < SHP_time (SHP_loop \<alpha>) k \<omega>"
  shows "SHP_process (SHP_loop \<alpha>) k t \<omega> = SHP_process (SHP_star \<alpha>) k t \<omega>"
proof -
  have "\<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>"
    using assms by (simp add: SHP_time_loop less_SUP_iff)
  then show ?thesis by (simp add: SHP_process_loop SHP_process_star)
qed

text \<open> As for @{const SHP_star}: the state of the loop is the state of a power reaching the
  same time, or undefined. So every rule proved from @{thm [source] SHP_process_star_cases}
  carries over unchanged. \<close>

lemma SHP_process_loop_cases:
  "SHP_process (SHP_loop \<alpha>) k t \<omega> = None \<or>
   (\<exists>n. ereal t \<le> SHP_time (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_process (SHP_loop \<alpha>) k t \<omega> = SHP_process (SHP_pow n \<alpha>) k t \<omega>)"
proof (cases "\<exists>n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>")
  case True
  then have "ereal t < SHP_time (SHP_pow (LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>) \<alpha>) k \<omega>"
    by (rule LeastI_ex)
  with True show ?thesis
    by (auto simp: SHP_process_loop intro!: exI[of _ "LEAST n. ereal t < SHP_time (SHP_pow n \<alpha>) k \<omega>"])
next
  case F: False
  show ?thesis
  proof (cases "\<exists>n. loop_last \<alpha> k \<omega> t n")
    case True
    then have "loop_last \<alpha> k \<omega> t (LEAST n. loop_last \<alpha> k \<omega> t n)"
      by (rule LeastI_ex)
    with F True show ?thesis
      by (auto simp: SHP_process_loop loop_last_def intro!: exI[of _ "LEAST n. loop_last \<alpha> k \<omega> t n"])
  next
    case False
    have "SHP_process (SHP_loop \<alpha>) k t \<omega> = None"
      unfolding SHP_process_loop using F False by presburger
    then show ?thesis ..
  qed
qed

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

lemma fdia_loop_le_SUP_pow: "0 \<le> f \<Longrightarrow> app_sdl (SdL_fdia (SHP_loop \<alpha>) f) k \<omega> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
  by (rule fdia_le_SUP_pow_cases[OF _ SHP_process_loop_cases])

lemma fdia_star_le_SUP_pow: "0 \<le> f \<Longrightarrow> app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
  by (rule fdia_le_SUP_pow_cases[OF _ SHP_process_star_cases])

text \<open> @{thm [source] ind} for the new loop, with the same statement. \<close>

lemma loop_ind: "0 \<le> g \<Longrightarrow> \<langle>\<alpha>\<rangle> g \<le> g \<Longrightarrow> \<langle>SHP_loop \<alpha>\<rangle> g \<le> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume g0: "0 \<le> g" and step: "\<langle>\<alpha>\<rangle> g \<le> g"
  have "\<langle>SHP_pow n \<alpha>\<rangle> g k \<omega> \<le> g k \<omega>" for n
    using fdia_pow[OF step, of n] by (simp add: less_eq_sdl.rep_eq le_fun_def)
  then have "(\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) g) k \<omega>) \<le> g k \<omega>" by (rule SUP_least)
  with fdia_loop_le_SUP_pow[OF g0] show "\<langle>SHP_loop \<alpha>\<rangle> g k \<omega> \<le> g k \<omega>" by (rule order_trans)
qed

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

lemma SHP_loop_eq_star:
  assumes zb: "\<And>k \<omega>. SHP_time \<alpha> k \<omega> = 0 \<Longrightarrow> SHP_blocks \<alpha> k \<omega>"
  shows "SHP_loop \<alpha> = SHP_star \<alpha>"
proof (rule SHP_eqI)
  fix k \<omega>
  show "SHP_time (SHP_loop \<alpha>) k \<omega> = SHP_time (SHP_star \<alpha>) k \<omega>" by (simp add: SHP_time_loop_star)
next
  fix k t \<omega>
  define \<tau> where "\<tau> n = SHP_time (SHP_pow n \<alpha>) k \<omega>" for n
  define p where "p n = SHP_process (SHP_pow n \<alpha>) k t \<omega>" for n
  show "SHP_process (SHP_loop \<alpha>) k t \<omega> = SHP_process (SHP_star \<alpha>) k t \<omega>"
  proof (cases "\<exists>n. ereal t < \<tau> n")
    case True
    then show ?thesis by (simp add: SHP_process_loop SHP_process_star \<tau>_def)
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
      with nlt False show ?thesis by (auto simp: SHP_process_loop SHP_process_star \<tau>_def)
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
      have star: "SHP_process (SHP_star \<alpha>) k t \<omega> = p n0"
        using nlt True by (simp add: SHP_process_star \<tau>_def p_def n0_def)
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
        then show ?thesis using nlt ll star by (auto simp: SHP_process_loop \<tau>_def)
      next
        case False
        have "(LEAST m. loop_last \<alpha> k \<omega> t m) = n0" using False by (simp add: ll Least_equality)
        moreover have "\<exists>m. loop_last \<alpha> k \<omega> t m" using False ll by blast
        ultimately show ?thesis using nlt star by (simp add: SHP_process_loop \<tau>_def p_def)
      qed
    qed
  qed
qed

subsection \<open> Joint measurability \<close>

context sdl_space
begin

lemma shp_measurable_loop:
  assumes a: "shp_measurable \<alpha>"
  shows "shp_measurable (SHP_loop \<alpha>)"
proof -
  define PM where "PM = (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
  have T: "(\<lambda>x. SHP_time (SHP_pow n \<alpha>) (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for n
    using shp_measurable_pow[OF a, of n] unfolding shp_measurable_def by (simp add: split_def)
  have P: "(\<lambda>x. SHP_process (SHP_pow n \<alpha>) (fst (snd x)) (fst x) (snd (snd x))) \<in> PM \<rightarrow>\<^sub>M option_measure S" for n
    using shp_measurable_pow[OF a, of n] unfolding shp_measurable_def PM_def by (simp add: split_def)
  have T': "(\<lambda>x. SHP_time (SHP_pow n \<alpha>) (fst (snd x)) (snd (snd x))) \<in> borel_measurable PM" for n
    unfolding PM_def using measurable_compose[OF measurable_snd[of "borel :: real measure" "S \<Otimes>\<^sub>M M"] T[of n]] by simp
  have tm: "(\<lambda>x. ereal (fst x)) \<in> borel_measurable PM"
    unfolding PM_def by measurable
  have Lt: "Measurable.pred PM (\<lambda>x. ereal (fst x) < SHP_time (SHP_pow n \<alpha>) (fst (snd x)) (snd (snd x)))" for n
    using tm T' by measurable
  have Le: "Measurable.pred PM (\<lambda>x. ereal (fst x) \<le> SHP_time (SHP_pow n \<alpha>) (fst (snd x)) (snd (snd x)))" for n
    using tm T' by measurable
  have NN: "Measurable.pred PM (\<lambda>x. SHP_process (SHP_pow n \<alpha>) (fst (snd x)) (fst x) (snd (snd x)) = None)" for n
    unfolding pred_def by (rule pred_None_option_measure[OF P])
  have LL: "Measurable.pred PM (\<lambda>x. loop_last \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n)" for n
    unfolding loop_last_def using Le[of n] Le[of "Suc n"] NN[of n] NN[of "Suc n"] by measurable
  have sel: "(\<lambda>x. SHP_process (SHP_pow (N x) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))) \<in> PM \<rightarrow>\<^sub>M option_measure S"
    if N: "N \<in> PM \<rightarrow>\<^sub>M count_space UNIV" for N
    by (rule measurable_compose_countable'[OF P N]) simp
  show ?thesis
    unfolding shp_measurable_def
  proof (intro conjI)
    show "(\<lambda>(k, \<omega>). SHP_time (SHP_loop \<alpha>) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      using T by (simp add: SHP_time_loop split_def)
    have "(\<lambda>x. if \<exists>n. ereal (fst x) < SHP_time (SHP_pow n \<alpha>) (fst (snd x)) (snd (snd x))
          then SHP_process (SHP_pow (LEAST n. ereal (fst x) < SHP_time (SHP_pow n \<alpha>) (fst (snd x)) (snd (snd x))) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))
          else if \<exists>n. loop_last \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n
          then SHP_process (SHP_pow (LEAST n. loop_last \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))
          else None) \<in> PM \<rightarrow>\<^sub>M option_measure S"
      using Lt LL by (intro measurable_If sel measurable_Least measurable_const) (auto simp: space_option_measure)
    then show "(\<lambda>(t, (k, \<omega>)). SHP_process (SHP_loop \<alpha>) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      unfolding PM_def by (simp add: SHP_process_loop split_def)
  qed
qed

end

subsection \<open> Fresh ends of the loop \<close>

context sdl_fresh
begin

text \<open> Blocking reads only the state. A test of the state followed by a body that does not
  block at once (the body of a while loop @{text "SHP_loop (?b ; \<beta>) ; ?\<not>b"}) satisfies this. \<close>

definition blocks_by_state :: "('a, 's) fshp \<Rightarrow> bool" where
"blocks_by_state \<alpha> \<longleftrightarrow> (\<forall>k \<omega> \<omega>'. SHP_blocks \<alpha> (k, \<omega>) () \<longleftrightarrow> SHP_blocks \<alpha> (k, \<omega>') ())"

lemma blocks_by_state_test:
  "blocks_by_state (SHP_test (\<lambda>z. H (fst z)))"
  by (simp add: blocks_by_state_def SHP_blocks_def SHP_test_def)

lemma fresh_meas_loop: "fresh_meas \<alpha> \<Longrightarrow> fresh_meas (SHP_loop \<alpha>)"
  unfolding fresh_meas_def by (rule sdl_space.shp_measurable_loop[OF sdl_space_unit])

lemma consumes_loop:
  assumes A: "consumes \<alpha>"
  shows "consumes (SHP_loop \<alpha>)"
  unfolding consumes_def
proof (intro allI impI)
  fix k \<omega> t k' \<omega>' u
  assume t: "0 \<le> t" and st: "SHP_process (SHP_loop \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')"
  from SHP_process_loop_cases[of \<alpha> "(k, \<omega>)" t u] st obtain n where
    "ereal t \<le> SHP_time (SHP_pow n \<alpha>) (k, \<omega>) u"
    "SHP_process (SHP_pow n \<alpha>) (k, \<omega>) t u = Some (k', \<omega>')" by auto
  then show "\<exists>n. \<omega>' = consume t n \<omega>" by (rule consumesD[OF consumes_pow[OF A] t])
qed

text \<open> Pathwise core of @{text fresh_end_loop}: the loop ends exactly when some power ends
  in an extended state from which the body blocks, and then it ends where that power ends.
  Sketch: as in @{thm [source] SHP_loop_eq_star}, by @{thm [source] SHP_pow_snoc}; once a
  power is undefined at the final time, so are all later ones, so the power with
  @{const loop_last} is unique. \<close>

lemma ends_loop:
  "ends (SHP_loop \<alpha>) k \<omega> \<longleftrightarrow>
   (\<exists>n. ends (SHP_pow n \<alpha>) k \<omega> \<and>
        SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ())"
  sorry

lemma end_loop:
  assumes "ends (SHP_pow n \<alpha>) k \<omega>"
    and "SHP_blocks \<alpha> (end_state (SHP_pow n \<alpha>) k \<omega>, end_outcome (SHP_pow n \<alpha>) k \<omega>) ()"
  shows "SHP_time (SHP_loop \<alpha>) (k, \<omega>) () = SHP_time (SHP_pow n \<alpha>) (k, \<omega>) ()"
    and "end_state (SHP_loop \<alpha>) k \<omega> = end_state (SHP_pow n \<alpha>) k \<omega>"
    and "end_outcome (SHP_loop \<alpha>) k \<omega> = end_outcome (SHP_pow n \<alpha>) k \<omega>"
  sorry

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

lemma fresh_end_loop:
  assumes fa: "\<And>k'. k' \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<alpha> k'" and ma: "fresh_meas \<alpha>"
    and bs: "blocks_by_state \<alpha>" and k: "k \<in> space S"
  shows "\<exists>R. fresh_end R (SHP_loop \<alpha>) k"
  sorry

text \<open> The restricted rule for the existing iteration (option (ii) of PLAN.md): if moreover
  every instantaneous run of the body blocks, the two loops coincide. \<close>

lemma fresh_end_star:
  assumes fa: "\<And>k'. k' \<in> space S \<Longrightarrow> \<exists>P. fresh_end P \<alpha> k'" and ma: "fresh_meas \<alpha>"
    and bs: "blocks_by_state \<alpha>" and k: "k \<in> space S"
    and zb: "\<And>z u. SHP_time \<alpha> z u = 0 \<Longrightarrow> SHP_blocks \<alpha> z u"
  shows "\<exists>R. fresh_end R (SHP_star \<alpha>) k"
  using fresh_end_loop[OF fa ma bs k] SHP_loop_eq_star[of \<alpha>, OF zb] by simp

end

end

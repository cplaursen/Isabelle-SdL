theory SdL
  imports SHP "SdL_Time.SdL_Time"
begin

section \<open> The superdense diamond \<close>

text \<open> The diamond @{text SdL_fdia} of a trace program is the supremum of the formula over
  every state the run passes through, so it also sees the initial state and the zero-time
  steps; the end modality @{text dfend} reads the end state, and is bottom if the run does
  not end. The rules below are the trace counterparts of those of @{text SdL_Time}. \<close>

subsection \<open> The diamond and the end modality \<close>

text \<open> The diamond is the supremum of the formula over every state the run passes through.
  The set is never empty, so no default value for undefined times is needed. \<close>

definition SdL_fdia :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"SdL_fdia \<alpha> f = mk_sdl (\<lambda>k \<omega>. \<Squnion>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega>)"

text \<open> The end modality, the quantitative form of the non-temporal diamond of dTL: the value
  of the formula in the end state, and bottom if the run does not end. \<close>

definition dfend :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfend \<alpha> f = mk_sdl (\<lambda>k \<omega>. case tr_fin (SHP_trace \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<bottom>)"

lemma dfdia_app: "app_sdl (SdL_fdia \<alpha> f) k \<omega> = (\<Squnion>v \<in> tr_states (SHP_trace \<alpha> k \<omega>). app_sdl f v \<omega>)"
  by (simp add: SdL_fdia_def mk_sdl_inverse)

lemma dfend_app:
  "app_sdl (dfend \<alpha> f) k \<omega> = (case tr_fin (SHP_trace \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<bottom>)"
  by (simp add: dfend_def mk_sdl_inverse)

lemma dfdia_ge: "f \<le> SdL_fdia \<alpha> f"
  by (rule SdL_leqI, unfold dfdia_app, rule SUP_upper, rule wf_trace_start[OF wf_dtr])

lemma mon: "f \<le> g \<Longrightarrow> SdL_fdia \<alpha> f \<le> SdL_fdia \<alpha> g"
  by (rule SdL_leqI, unfold dfdia_app, rule SUP_mono', rule sdl_le_app)

lemma pos: "0 \<le> f \<Longrightarrow> 0 \<le> SdL_fdia \<alpha> f"
  using dfdia_ge order_trans by blast

lemma scale: "0 \<le> s \<Longrightarrow> SdL_fdia \<alpha> (s *\<^sub>R f) = s *\<^sub>R SdL_fdia \<alpha> f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume s: "0 \<le> s"
  have ne: "tr_states (SHP_trace \<alpha> k \<omega>) \<noteq> {}" using wf_trace_start[OF wf_dtr, of k \<alpha> \<omega>] by blast
  show "app_sdl (SdL_fdia \<alpha> (s *\<^sub>R f)) k \<omega> = app_sdl (s *\<^sub>R SdL_fdia \<alpha> f) k \<omega>"
    unfolding dfdia_app scaleR_sdl.rep_eq
    using Sup_ereal_mult_left'[OF ne s, of "\<lambda>v. app_sdl f v \<omega>"] by simp
qed

lemma dfend_le: "dfend \<alpha> f \<le> SdL_fdia \<alpha> f"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl (dfend \<alpha> f) k \<omega> \<le> app_sdl (SdL_fdia \<alpha> f) k \<omega>"
  proof (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
    case (Some k')
    then show ?thesis
      using SUP_upper[OF wf_trace_fin[OF wf_dtr Some], of "\<lambda>v. app_sdl f v \<omega>"]
      unfolding dfend_app dfdia_app by simp
  qed (simp add: dfend_app)
qed

lemma dmon_end: "f \<le> g \<Longrightarrow> dfend \<alpha> f \<le> dfend \<alpha> g"
  by (rule SdL_leqI) (auto simp: dfend_app sdl_le_app split: option.split)

syntax "_fdia" :: "logic \<Rightarrow> logic \<Rightarrow> logic" ("\<langle>_\<rangle> _")
translations "_fdia \<alpha> f" == "CONST SdL_fdia \<alpha> f"

subsection \<open> Pathwise rules \<close>

text \<open> The exact sequencing rule, the quantitative form of the dTL axiom for the temporal
  box of a sequential composition. \<close>

lemma seq_eq: "SdL_fdia (\<alpha> ; \<beta>) f = SdL_fdia \<alpha> f \<squnion> dfend \<alpha> (SdL_fdia \<beta> f)"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "app_sdl (SdL_fdia (\<alpha> ; \<beta>) f) k \<omega> = app_sdl (SdL_fdia \<alpha> f \<squnion> dfend \<alpha> (SdL_fdia \<beta> f)) k \<omega>"
    by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
       (simp_all add: dfdia_app dfend_app sup_sdl_app states_dseq SUP_union)
qed

lemma seq: "SdL_fdia (\<alpha> ; \<beta>) f \<le> SdL_fdia \<alpha> (f \<squnion> SdL_fdia \<beta> f)"
proof -
  have "SdL_fdia \<alpha> f \<le> SdL_fdia \<alpha> (f \<squnion> SdL_fdia \<beta> f)" by (rule mon) simp
  moreover have "dfend \<alpha> (SdL_fdia \<beta> f) \<le> SdL_fdia \<alpha> (f \<squnion> SdL_fdia \<beta> f)"
    by (rule order_trans[OF dfend_le mon]) simp
  ultimately show ?thesis unfolding seq_eq by (rule sup_least)
qed

text \<open> Every run starts with its initial state, so @{text seq_cont} (SOUNDNESS.md, entry 9)
  holds without side conditions. \<close>

lemma seq_cont: "SdL_fdia (\<alpha> ; \<beta>) f \<le> SdL_fdia \<alpha> (SdL_fdia \<beta> f)"
  using seq[of \<alpha> \<beta> f] by (simp add: sup_absorb2[OF dfdia_ge])

lemma test: "SdL_fdia (SHP_test H) f = f"
  by (rule app_sdl_inject[THEN iffD1]) (simp add: fun_eq_iff dfdia_app states_dtest)

lemma dfend_test: "app_sdl (dfend (SHP_test H) f) k \<omega> = (if H k then app_sdl f k \<omega> else \<bottom>)"
  by (simp add: dfend_app fin_dtest)

lemma dtest_seq: "app_sdl (SdL_fdia (SHP_test H ; \<alpha>) f) k \<omega> =
  (if H k then app_sdl (SdL_fdia \<alpha> f) k \<omega> else app_sdl f k \<omega>)"
  using sdl_le_app[OF dfdia_ge[of f \<alpha>], of k \<omega>]
  by (simp add: seq_eq sup_sdl_app test dfend_test sup_absorb2)

lemma dfdia_discrete:
  "app_sdl (SdL_fdia (discrete_SHP P) f) k \<omega> =
   sup (app_sdl f k \<omega>) (case P k \<omega> of None \<Rightarrow> \<bottom> | Some k' \<Rightarrow> app_sdl f k' \<omega>)"
  by (cases "P k \<omega>") (simp_all add: dfdia_app states_ddiscrete)

lemma assign: "app_sdl (SdL_fdia (SHP_assign \<sigma>) f) k \<omega> = sup (app_sdl f k \<omega>) (app_sdl f (\<sigma> k) \<omega>)"
  by (simp add: SHP_assign_def dfdia_discrete)

lemma dfend_assign: "app_sdl (dfend (SHP_assign \<sigma>) f) k \<omega> = app_sdl f (\<sigma> k) \<omega>"
  by (simp add: SHP_assign_def dfend_app fin_ddiscrete)

lemma dfend_seq: "dfend (\<alpha> ; \<beta>) f = dfend \<alpha> (dfend \<beta> f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff dfend_app fin_dseq split: option.split)

subsection \<open> Conditionals \<close>

lemma dcond: "app_sdl (SdL_fdia (SHP_cond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (SdL_fdia \<alpha> f) k \<omega> else app_sdl (SdL_fdia \<beta> f) k \<omega>)"
  by (simp add: dfdia_app SHP_cond.rep_eq)

lemma dfdia_pow: "SdL_fdia \<alpha> g \<le> g \<Longrightarrow> SdL_fdia (SHP_pow n \<alpha>) g \<le> g"
proof (induction n)
  case 0
  show ?case by (simp add: test)
next
  case (Suc n)
  have "SdL_fdia (SHP_pow n \<alpha> ; \<alpha>) g \<le> SdL_fdia (SHP_pow n \<alpha>) (g \<squnion> SdL_fdia \<alpha> g)" by (rule seq)
  also have "\<dots> = SdL_fdia (SHP_pow n \<alpha>) g" using Suc.prems by (simp add: sup_absorb1)
  also have "\<dots> \<le> g" using Suc by simp
  finally show ?case by simp
qed

text \<open> Induction needs no sign condition (compare SOUNDNESS.md, entry 11): positions past a
  Zeno limit are not positions of the trace. \<close>

lemma ind: "SdL_fdia \<alpha> g \<le> g \<Longrightarrow> SdL_fdia (SHP_star \<alpha>) g \<le> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume step: "SdL_fdia \<alpha> g \<le> g"
  show "app_sdl (SdL_fdia (SHP_star \<alpha>) g) k \<omega> \<le> app_sdl g k \<omega>"
    unfolding dfdia_app
  proof (rule SUP_least)
    fix v assume "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
    then obtain n where n: "v \<in> tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>)" by (blast dest: states_dstar)
    have "app_sdl g v \<omega> \<le> app_sdl (SdL_fdia (SHP_pow n \<alpha>) g) k \<omega>"
      unfolding dfdia_app using n by (rule SUP_upper)
    also have "\<dots> \<le> app_sdl g k \<omega>" by (rule sdl_le_app[OF dfdia_pow[OF step]])
    finally show "app_sdl g v \<omega> \<le> app_sdl g k \<omega>" .
  qed
qed

text \<open> With an idle iteration the loop sees the states of the powers up to the one that took
  the first idle iteration, and no others. \<close>

lemma states_pow_star_idle:
  assumes ex: "\<exists>m. didle \<alpha> k \<omega> m"
  shows "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
    "tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>) = tr_states (SHP_trace (SHP_pow (Suc (LEAST m. didle \<alpha> k \<omega> m)) \<alpha>) k \<omega>)"
proof -
  define m where "m = (LEAST m. didle \<alpha> k \<omega> m)"
  have d: "didle \<alpha> k \<omega> m" unfolding m_def by (rule LeastI_ex[OF ex])
  have lt: "\<And>m'. m' < m \<Longrightarrow> \<not> didle \<alpha> k \<omega> m'" unfolding m_def by (rule not_less_Least)
  have st: "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>" by (rule dstar_idle[OF d lt])
  then show "tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>) = tr_states (SHP_trace (SHP_pow (Suc (LEAST m. didle \<alpha> k \<omega> m)) \<alpha>) k \<omega>)"
    by (simp add: m_def)
  show "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
  proof (cases "n \<le> Suc m")
    case True
    then show ?thesis unfolding st by (rule states_pow_mono)
  next
    case False
    then show ?thesis unfolding st by (intro states_pow_idle[OF d]) simp
  qed
qed

lemma dfdia_star_SUP: "app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega> = (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
proof (rule antisym)
  show "app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)"
    unfolding dfdia_app[of "SHP_star \<alpha>" f k \<omega>]
  proof (rule SUP_least)
    fix v assume "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
    then obtain n where "v \<in> tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>)" by (blast dest: states_dstar)
    then have "app_sdl f v \<omega> \<le> app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>" unfolding dfdia_app by (rule SUP_upper)
    also have "\<dots> \<le> (\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>)" by (rule SUP_upper) simp
    finally show "app_sdl f v \<omega> \<le> \<dots>" .
  qed
next
  have sub: "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)" for n
  proof (cases "\<exists>N. dlast \<alpha> k \<omega> N")
    case True
    define N where "N = (LEAST N. dlast \<alpha> k \<omega> N)"
    have N: "dlast \<alpha> k \<omega> N" unfolding N_def by (rule LeastI_ex[OF True])
    have st: "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow N \<alpha>) k \<omega>"
      using True by (simp add: dstar_rep star_trace_def N_def dstop_dlast)
    show ?thesis unfolding st
    proof (cases "n \<le> N")
      case True
      then show "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow N \<alpha>) k \<omega>)"
        by (rule states_pow_mono)
    next
      case False
      then show "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow N \<alpha>) k \<omega>)"
        by (intro states_pow_last[OF N]) simp
    qed
  next
    case nolast: False
    show ?thesis
    proof (cases "\<exists>m. didle \<alpha> k \<omega> m")
      case True
      show ?thesis by (rule states_pow_star_idle[OF True])
    next
      case nodidle: False
      then have False: "\<not> (\<exists>n. dstop \<alpha> k \<omega> n)" using nolast star_trace_no_didle by metis
      show ?thesis
    proof
      fix v assume "v \<in> tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
      then obtain j s where p: "tr_pos (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j s" "tr_seg (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j s = Some v"
        unfolding tr_states_def by blast
      have jn: "enat j \<le> tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>)" using p(1) by (simp add: tr_pos_def)
      define m where "m = (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
      have jm: "enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" unfolding m_def by (rule LeastI[of "\<lambda>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" n, OF jn])
      have mn: "m \<le> n" unfolding m_def by (rule Least_le[of "\<lambda>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" n, OF jn])
      have e1: "tr_seg (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
        and e2: "tr_dur (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
        using pow_prefix[OF mn jm] by blast+
      have ex: "\<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" using jn by blast
      have st: "SHP_trace (SHP_star \<alpha>) k \<omega> = star_trace \<alpha> k \<omega>" by (simp add: dstar_rep)
      have sg: "tr_seg (star_trace \<alpha> k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
        and du: "tr_dur (star_trace \<alpha> k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
        using ex False by (simp_all add: star_trace_def m_def)
      have ln: "tr_len (star_trace \<alpha> k \<omega>) = (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
        using False by (simp add: star_trace_def)
      have "tr_pos (star_trace \<alpha> k \<omega>) j s"
        using p(1) jn unfolding tr_pos_def ln du e2[symmetric] by (auto intro: SUP_upper2[of n _ _ ] order_trans)
      moreover have "tr_seg (star_trace \<alpha> k \<omega>) j s = Some v" using p(2) sg e1 by simp
      ultimately show "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
        unfolding st tr_states_def by blast
    qed
    qed
  qed
  show "(\<Squnion>n. app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega>) \<le> app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega>"
  proof (rule SUP_least)
    fix n :: nat
    assume "n \<in> UNIV"
    show "app_sdl (SdL_fdia (SHP_pow n \<alpha>) f) k \<omega> \<le> app_sdl (SdL_fdia (SHP_star \<alpha>) f) k \<omega>"
      unfolding dfdia_app by (rule SUP_subset_mono[OF sub]) simp
  qed
qed

text \<open> An idle body ends the loop at once, in the state it keeps (SOUNDNESS.md, entry 44). Before
  the change @{text "skip*"} did not end, so @{text "dfend (skip*) f"} was the least element. \<close>

lemma dfend_star_idle:
  "SHP_idles \<alpha> k \<omega> \<Longrightarrow> app_sdl (dfend (SHP_star \<alpha>) f) k \<omega> = app_sdl f k \<omega>"
  by (simp add: dfend_app star_idles_at_once(2))

lemma dfend_skip_star: "app_sdl (dfend (SHP_star SHP_skip) f) k \<omega> = app_sdl f k \<omega>"
  by (rule dfend_star_idle[OF idles_skip])

subsection \<open> Continuous evolution \<close>

text \<open> For non-negative formulas the diamond of the embedded program is the old diamond. The
  old diamond also counts undefined times, with value 0, which the initial state dominates. \<close>

lemma dfdia_dflow:
  assumes st: "SHP_starts_time \<alpha>" and f0: "0 \<le> f"
  shows "SdL_fdia (dflow \<alpha>) f = SdL_fdia_time \<alpha> f"
proof (rule app_sdl_inject[THEN iffD1], intro ext antisym)
  fix k \<omega>
  have p0: "SHP_process \<alpha> k 0 \<omega> = Some k" using st by (simp add: SHP_starts_time_def)
  have T: "0 \<le> SHP_time \<alpha> k \<omega>" by simp
  define A where "A = {(case fst (dest_SHP_time \<alpha> k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP_time \<alpha> k \<omega>)}"
  have old: "app_sdl (SdL_fdia_time \<alpha> f) k \<omega> = \<Squnion>A" unfolding A_def by (rule fdia_app)
  have Aup: "(case SHP_process \<alpha> k t \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> \<Squnion>A"
    if "0 \<le> t" "ereal t \<le> SHP_time \<alpha> k \<omega>" for t
    using that by (intro Sup_upper) (auto simp: A_def SHP_process.rep_eq SHP_time.rep_eq)
  show "app_sdl (SdL_fdia (dflow \<alpha>) f) k \<omega> \<le> app_sdl (SdL_fdia_time \<alpha> f) k \<omega>"
    unfolding dfdia_app states_dflow[OF st] old
  proof (rule SUP_least, safe)
    fix v s assume "0 \<le> s" "ereal s \<le> SHP_time \<alpha> k \<omega>" "SHP_process \<alpha> k s \<omega> = Some v"
    then show "app_sdl f v \<omega> \<le> \<Squnion>A" using Aup[of s] by simp
  qed
  have kin: "k \<in> tr_states (SHP_trace (dflow \<alpha>) k \<omega>)" by (rule wf_trace_start[OF wf_dtr])
  have fk: "0 \<le> app_sdl f k \<omega>" using sdl_le_app[OF f0] by (simp add: zero_sdl.rep_eq)
  show "app_sdl (SdL_fdia_time \<alpha> f) k \<omega> \<le> app_sdl (SdL_fdia (dflow \<alpha>) f) k \<omega>"
    unfolding old dfdia_app
  proof (rule Sup_least)
    fix x assume "x \<in> A"
    then obtain t where t: "0 \<le> t" "ereal t \<le> SHP_time \<alpha> k \<omega>"
      and x: "x = (case SHP_process \<alpha> k t \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)"
      by (auto simp: A_def SHP_process.rep_eq SHP_time.rep_eq)
    show "x \<le> (\<Squnion>v \<in> tr_states (SHP_trace (dflow \<alpha>) k \<omega>). app_sdl f v \<omega>)"
    proof (cases "SHP_process \<alpha> k t \<omega>")
      case None
      then show ?thesis using x fk by (auto intro: SUP_upper2[OF kin])
    next
      case (Some v)
      then have "v \<in> tr_states (SHP_trace (dflow \<alpha>) k \<omega>)" using t by (auto simp: states_dflow[OF st])
      then show ?thesis using x Some by (auto intro: SUP_upper)
    qed
  qed
qed

subsection \<open> Fresh randomness \<close>

text \<open> Probabilistic choice now also shows the state before the draw. \<close>

lemma dfdia_foplus:
  "app_sdl (SdL_fdia (dfoplus V \<delta> p \<alpha> \<beta>) f) (k, \<omega>) u =
   sup (app_sdl f (k, \<omega>) u)
       (if V \<omega> \<le> p then app_sdl (SdL_fdia \<alpha> f) (k, \<delta> \<omega>) u else app_sdl (SdL_fdia \<beta> f) (k, \<delta> \<omega>) u)"
proof -
  have draw: "app_sdl (SdL_fdia (ddraw \<delta> ; \<gamma>) f) (k, \<omega>) () =
    sup (app_sdl f (k, \<omega>) ()) (app_sdl (SdL_fdia \<gamma> f) (k, \<delta> \<omega>) ())" for \<gamma>
    using sdl_le_app[OF dfdia_ge[of f \<gamma>], of "(k, \<delta> \<omega>)" "()"]
    by (simp add: seq_eq sup_sdl_app ddraw_def dfdia_discrete dfend_app fin_ddiscrete
                  sup_assoc sup_absorb2) (simp add: max.assoc max.absorb2)
  show ?thesis by (cases u) (simp add: dfoplus_def dcond draw)
qed

lemma dfdia_frand_assign:
  "app_sdl (SdL_fdia (dfrand_assign V \<delta> l X) f) (k, \<omega>) u =
   sup (app_sdl f (k, \<omega>) u) (app_sdl f (put\<^bsub>l\<^esub> k (X (V \<omega>)), \<delta> \<omega>) u)"
  by (simp add: dfrand_assign_def dfdia_discrete)

end

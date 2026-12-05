theory SHP_Dense
  imports SdL_SDE_sem
begin

section \<open> Superdense time: programs as traces of segments (prototype) \<close>

text \<open> Design prototype for PLAN.md, Phase 7 (Decision 13). Not in ROOT.

  A run is a trace in the sense of Platzer's differential temporal dynamic logic (dTL): a
  sequence of segments. Segment j has a duration and a trajectory over relative time
  in the closed interval from 0 to its duration. Discrete steps are point segments, a
  continuous evolution (an SDE) is one segment, and sequential composition appends the
  segments of the second program after those of the first. A position is a pair (j, s)
  of a segment index and a relative time; its superdense time is (t + s, j), where t is
  the sum of the durations of the earlier segments. So zero-time steps are separate
  positions, and the diamond, a supremum over all positions, sees every state the run
  passes through, including the initial one.

  Besides the segments, a trace records its index of the last segment (an extended
  natural; infinite for a run with infinitely many segments) and its end state, if the run
  ends. A run that does not end has either blocked (a failed test, the error state of dTL)
  or diverged (explosion, a Zeno limit, or running forever). \<close>

subsection \<open> Traces \<close>

datatype 's trace = Trace
  (tr_seg: "nat \<Rightarrow> real \<Rightarrow> 's option")
  (tr_dur: "nat \<Rightarrow> ereal")
  (tr_len: enat)
  (tr_fin: "'s option")

definition tr_pos :: "'s trace \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> bool" where
"tr_pos \<tau> j s \<longleftrightarrow> enat j \<le> tr_len \<tau> \<and> 0 \<le> s \<and> ereal s \<le> tr_dur \<tau> j"

text \<open> The states the run passes through. \<close>

definition tr_states :: "'s trace \<Rightarrow> 's set" where
"tr_states \<tau> = {v. \<exists>j s. tr_pos \<tau> j s \<and> tr_seg \<tau> j s = Some v}"

text \<open> Well-formedness from the initial state k: the first position holds k, durations are
  non-negative, and an end state is the state at the end of the last segment. \<close>

definition wf_trace :: "'s \<Rightarrow> 's trace \<Rightarrow> bool" where
"wf_trace k \<tau> \<longleftrightarrow> tr_seg \<tau> 0 0 = Some k \<and> (\<forall>j. 0 \<le> tr_dur \<tau> j) \<and>
   (\<forall>k'. tr_fin \<tau> = Some k' \<longrightarrow>
      (\<exists>n d. tr_len \<tau> = enat n \<and> tr_dur \<tau> n = ereal d \<and> tr_seg \<tau> n d = Some k'))"

lemma wf_trace_start: "wf_trace k \<tau> \<Longrightarrow> k \<in> tr_states \<tau>"
  unfolding wf_trace_def tr_states_def tr_pos_def
  by (rule CollectI, rule exI[of _ 0], rule exI[of _ 0])
     (simp add: zero_ereal_def[symmetric] zero_enat_def[symmetric])

lemma wf_trace_fin: "wf_trace k \<tau> \<Longrightarrow> tr_fin \<tau> = Some k' \<Longrightarrow> k' \<in> tr_states \<tau>"
proof -
  assume wf: "wf_trace k \<tau>" and f: "tr_fin \<tau> = Some k'"
  then obtain n d where n: "tr_len \<tau> = enat n" "tr_dur \<tau> n = ereal d" "tr_seg \<tau> n d = Some k'"
    unfolding wf_trace_def by blast
  have "0 \<le> tr_dur \<tau> n" using wf unfolding wf_trace_def by blast
  then have "0 \<le> d" using n(2) by simp
  then show ?thesis using n unfolding tr_states_def tr_pos_def
    by (auto intro!: exI[of _ n] exI[of _ d])
qed

subsection \<open> Programs \<close>

typedef ('a, 's) dshp = "{\<alpha> :: 's \<Rightarrow> 'a \<Rightarrow> 's trace. \<forall>k \<omega>. wf_trace k (\<alpha> k \<omega>)}"
  morphisms dtr mk_dshp
  by (rule exI[of _ "\<lambda>k \<omega>. Trace (\<lambda>_ _. Some k) (\<lambda>_. 0) 0 (Some k)"])
     (auto simp: wf_trace_def zero_enat_def zero_ereal_def)

setup_lifting type_definition_dshp

lemma wf_dtr: "wf_trace k (dtr \<alpha> k \<omega>)"
  using dtr[of \<alpha>] by auto

subsection \<open> The diamond and the end modality \<close>

text \<open> The diamond is the supremum of the formula over every state the run passes through.
  The set is never empty, so no default value for undefined times is needed. \<close>

definition dfdia :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfdia \<alpha> f = mk_sdl (\<lambda>k \<omega>. \<Squnion>v \<in> tr_states (dtr \<alpha> k \<omega>). app_sdl f v \<omega>)"

text \<open> The end modality, the quantitative form of the non-temporal diamond of dTL: the value
  of the formula in the end state, and bottom if the run does not end. \<close>

definition dfend :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"dfend \<alpha> f = mk_sdl (\<lambda>k \<omega>. case tr_fin (dtr \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<bottom>)"

lemma dfdia_app: "app_sdl (dfdia \<alpha> f) k \<omega> = (\<Squnion>v \<in> tr_states (dtr \<alpha> k \<omega>). app_sdl f v \<omega>)"
  by (simp add: dfdia_def mk_sdl_inverse)

lemma dfend_app:
  "app_sdl (dfend \<alpha> f) k \<omega> = (case tr_fin (dtr \<alpha> k \<omega>) of Some k' \<Rightarrow> app_sdl f k' \<omega> | None \<Rightarrow> \<bottom>)"
  by (simp add: dfend_def mk_sdl_inverse)

lemma sdl_le_app: "(f :: ('a, 's) sdl) \<le> g \<Longrightarrow> app_sdl f k \<omega> \<le> app_sdl g k \<omega>"
  by (simp add: less_eq_sdl.rep_eq le_fun_def)

lemma dfdia_ge: "f \<le> dfdia \<alpha> f"
  by (rule SdL_leqI, unfold dfdia_app, rule SUP_upper, rule wf_trace_start[OF wf_dtr])

lemma dmon: "f \<le> g \<Longrightarrow> dfdia \<alpha> f \<le> dfdia \<alpha> g"
  by (rule SdL_leqI, unfold dfdia_app, rule SUP_mono', rule sdl_le_app)

lemma dpos: "0 \<le> f \<Longrightarrow> 0 \<le> dfdia \<alpha> f"
  using dfdia_ge order_trans by blast

lemma dscale: "0 \<le> s \<Longrightarrow> dfdia \<alpha> (s *\<^sub>R f) = s *\<^sub>R dfdia \<alpha> f"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  assume s: "0 \<le> s"
  have ne: "tr_states (dtr \<alpha> k \<omega>) \<noteq> {}" using wf_trace_start[OF wf_dtr, of k \<alpha> \<omega>] by blast
  show "app_sdl (dfdia \<alpha> (s *\<^sub>R f)) k \<omega> = app_sdl (s *\<^sub>R dfdia \<alpha> f) k \<omega>"
    unfolding dfdia_app scaleR_sdl.rep_eq
    using Sup_ereal_mult_left'[OF ne s, of "\<lambda>v. app_sdl f v \<omega>"] by simp
qed

lemma dfend_le: "dfend \<alpha> f \<le> dfdia \<alpha> f"
proof (rule SdL_leqI)
  fix k \<omega>
  show "app_sdl (dfend \<alpha> f) k \<omega> \<le> app_sdl (dfdia \<alpha> f) k \<omega>"
  proof (cases "tr_fin (dtr \<alpha> k \<omega>)")
    case (Some k')
    then show ?thesis
      using SUP_upper[OF wf_trace_fin[OF wf_dtr Some], of "\<lambda>v. app_sdl f v \<omega>"]
      unfolding dfend_app dfdia_app by simp
  qed (simp add: dfend_app)
qed

lemma dmon_end: "f \<le> g \<Longrightarrow> dfend \<alpha> f \<le> dfend \<alpha> g"
  by (rule SdL_leqI) (auto simp: dfend_app sdl_le_app split: option.split)

subsection \<open> Discrete steps and tests \<close>

text \<open> A test does not move: its trace is the initial point, and it ends there if the
  guard holds (dTL: the trace of a test is the initial point, followed by the error state
  if the guard fails). \<close>

lift_definition dtest :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) dshp" is
  "\<lambda>H k \<omega>. Trace (\<lambda>j s. if j = 0 then Some k else None) (\<lambda>_. 0) 0 (if H k then Some k else None)"
  by (auto simp: wf_trace_def zero_enat_def zero_ereal_def)

abbreviation dskip :: "('a, 's) dshp" where
"dskip \<equiv> dtest (\<lambda>_. True)"

text \<open> A discrete step adds a point segment with the new state; if it is undefined, the
  run blocks at its initial point. \<close>

lift_definition ddiscrete :: "('s \<Rightarrow> 'a \<Rightarrow> 's option) \<Rightarrow> ('a, 's) dshp" is
  "\<lambda>P k \<omega>. Trace (\<lambda>j s. if j = 0 then Some k else if j = 1 then P k \<omega> else None) (\<lambda>_. 0)
     (if P k \<omega> = None then 0 else 1) (P k \<omega>)"
  by (auto simp: wf_trace_def zero_ereal_def one_enat_def)

definition dassign :: "'s subst \<Rightarrow> ('a, 's) dshp" where
"dassign \<sigma> = ddiscrete (\<lambda>k \<omega>. Some (\<sigma> k))"

definition drand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a, 's) dshp" where
"drand_assign l X = ddiscrete (\<lambda>k \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>)))"

lemma states_dtest: "tr_states (dtr (dtest H) k \<omega>) = {k}"
proof -
  have "tr_pos (dtr (dtest H) k \<omega>) j s \<longleftrightarrow> j = 0 \<and> s = 0" for j s
    by (auto simp: tr_pos_def dtest.rep_eq zero_enat_def zero_ereal_def)
  then show ?thesis by (auto simp: tr_states_def dtest.rep_eq)
qed

lemma fin_dtest: "tr_fin (dtr (dtest H) k \<omega>) = (if H k then Some k else None)"
  by (simp add: dtest.rep_eq)

lemma states_ddiscrete:
  "tr_states (dtr (ddiscrete P) k \<omega>) = insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
proof -
  have pos: "tr_pos (dtr (ddiscrete P) k \<omega>) j s \<longleftrightarrow> s = 0 \<and> (j = 0 \<or> (j = 1 \<and> P k \<omega> \<noteq> None))"
    for j s
    by (cases "P k \<omega>")
       (auto simp: tr_pos_def ddiscrete.rep_eq zero_enat_def one_enat_def zero_ereal_def)
  have seg: "tr_seg (dtr (ddiscrete P) k \<omega>) j s =
      (if j = 0 then Some k else if j = 1 then P k \<omega> else None)" for j s
    by (simp add: ddiscrete.rep_eq)
  show ?thesis
  proof (intro set_eqI iffI)
    fix v assume "v \<in> tr_states (dtr (ddiscrete P) k \<omega>)"
    then obtain j s where "tr_pos (dtr (ddiscrete P) k \<omega>) j s" "tr_seg (dtr (ddiscrete P) k \<omega>) j s = Some v"
      unfolding tr_states_def by blast
    then show "v \<in> insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
      unfolding pos seg by (auto split: option.split if_splits)
  next
    fix v assume v: "v \<in> insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
    show "v \<in> tr_states (dtr (ddiscrete P) k \<omega>)"
    proof (cases "v = k")
      case True
      then show ?thesis unfolding tr_states_def
        by (intro CollectI exI[of _ 0] conjI) (simp_all add: pos seg)
    next
      case False
      then have "P k \<omega> = Some v" using v by (auto split: option.splits)
      then show ?thesis unfolding tr_states_def
        by (intro CollectI exI[of _ 1] exI[of _ 0] conjI) (simp_all add: pos seg)
    qed
  qed
qed

lemma fin_ddiscrete: "tr_fin (dtr (ddiscrete P) k \<omega>) = P k \<omega>"
  by (simp add: ddiscrete.rep_eq)

subsection \<open> Sequential composition \<close>

text \<open> If the first run ends, after its last segment n come the segments of the second
  run, started in the end state. The junction state therefore appears twice, at the end
  of segment n and at the start of segment n + 1, as in dTL. Indices shift by a random but
  countable amount; times are never shifted, since they are relative to their segment. \<close>

definition seq_trace :: "'s trace \<Rightarrow> ('s \<Rightarrow> 's trace) \<Rightarrow> 's trace" where
"seq_trace \<tau> \<rho> = (case tr_fin \<tau> of None \<Rightarrow> \<tau> | Some k' \<Rightarrow>
   (let n = the_enat (tr_len \<tau>) in
    Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))))"

lemma seq_trace_Some:
  assumes "wf_trace k \<tau>" "tr_fin \<tau> = Some k'"
  obtains n d where "tr_len \<tau> = enat n" "tr_dur \<tau> n = ereal d" "tr_seg \<tau> n d = Some k'"
    "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))"
proof -
  from assms obtain n d where n: "tr_len \<tau> = enat n" "tr_dur \<tau> n = ereal d" "tr_seg \<tau> n d = Some k'"
    unfolding wf_trace_def by blast
  then show ?thesis using that by (simp add: seq_trace_def assms(2))
qed

lemma wf_seq_trace:
  assumes \<tau>: "wf_trace k \<tau>" and \<rho>: "\<And>k'. wf_trace k' (\<rho> k')"
  shows "wf_trace k (seq_trace \<tau> \<rho>)"
proof (cases "tr_fin \<tau>")
  case None
  then show ?thesis using \<tau> by (simp add: seq_trace_def)
next
  case (Some k')
  from seq_trace_Some[OF \<tau> Some] obtain n d where n: "tr_len \<tau> = enat n" "tr_dur \<tau> n = ereal d" "tr_seg \<tau> n d = Some k'"
    and eq: "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))" .
  have fin: "\<exists>n' d'. enat (Suc n) + tr_len (\<rho> k') = enat n' \<and>
      (if n' \<le> n then tr_dur \<tau> n' else tr_dur (\<rho> k') (n' - Suc n)) = ereal d' \<and>
      (if n' \<le> n then tr_seg \<tau> n' else tr_seg (\<rho> k') (n' - Suc n)) d' = Some k''"
    if "tr_fin (\<rho> k') = Some k''" for k''
  proof -
    from \<rho>[of k'] that obtain m d' where m: "tr_len (\<rho> k') = enat m" "tr_dur (\<rho> k') m = ereal d'"
      "tr_seg (\<rho> k') m d' = Some k''" unfolding wf_trace_def by blast
    then show ?thesis by (intro exI[of _ "Suc n + m"] exI[of _ d']) simp
  qed
  show ?thesis
    using \<tau> \<rho>[of k'] fin unfolding eq wf_trace_def by auto
qed

lift_definition dseq :: "('a, 's) dshp \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp" (infixl ";\<^sub>D" 65) is
  "\<lambda>\<alpha> \<beta> k \<omega>. seq_trace (\<alpha> k \<omega>) (\<lambda>k'. \<beta> k' \<omega>)"
  by (auto intro: wf_seq_trace)

text \<open> The states of a composite run: those of the first run, and, if it ends, those of the
  second run from its end state. \<close>

lemma states_seq_trace:
  assumes wf: "wf_trace k \<tau>"
  shows "tr_states (seq_trace \<tau> \<rho>) =
    tr_states \<tau> \<union> (case tr_fin \<tau> of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (\<rho> k'))"
proof (cases "tr_fin \<tau>")
  case None
  then show ?thesis by (simp add: seq_trace_def)
next
  case (Some k')
  from seq_trace_Some[OF wf Some] obtain n d where n: "tr_len \<tau> = enat n" "tr_dur \<tau> n = ereal d" "tr_seg \<tau> n d = Some k'"
    and eq: "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))" .
  have len: "enat j \<le> enat (Suc n) + tr_len (\<rho> k') \<longleftrightarrow> j \<le> n \<or> (n < j \<and> enat (j - Suc n) \<le> tr_len (\<rho> k'))"
    for j by (cases "tr_len (\<rho> k')") auto
  show ?thesis
  proof (intro set_eqI iffI)
    fix v assume "v \<in> tr_states (seq_trace \<tau> \<rho>)"
    then obtain j s where p: "tr_pos (seq_trace \<tau> \<rho>) j s" "tr_seg (seq_trace \<tau> \<rho>) j s = Some v"
      unfolding tr_states_def by blast
    show "v \<in> tr_states \<tau> \<union> (case tr_fin \<tau> of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (\<rho> k'))"
    proof (cases "j \<le> n")
      case True
      then have "tr_pos \<tau> j s" "tr_seg \<tau> j s = Some v" using p n by (auto simp: eq tr_pos_def)
      then show ?thesis unfolding tr_states_def by blast
    next
      case False
      then have "tr_pos (\<rho> k') (j - Suc n) s" "tr_seg (\<rho> k') (j - Suc n) s = Some v"
        using p by (auto simp: eq tr_pos_def len)
      then show ?thesis unfolding tr_states_def Some by auto
    qed
  next
    fix v assume "v \<in> tr_states \<tau> \<union> (case tr_fin \<tau> of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (\<rho> k'))"
    then show "v \<in> tr_states (seq_trace \<tau> \<rho>)"
    proof
      assume "v \<in> tr_states \<tau>"
      then obtain j s where p: "tr_pos \<tau> j s" "tr_seg \<tau> j s = Some v"
        unfolding tr_states_def by blast
      then have j: "j \<le> n" using n by (simp add: tr_pos_def)
      have "tr_pos (seq_trace \<tau> \<rho>) j s" "tr_seg (seq_trace \<tau> \<rho>) j s = Some v"
        using p j by (auto simp: eq tr_pos_def len)
      then show ?thesis unfolding tr_states_def by blast
    next
      assume "v \<in> (case tr_fin \<tau> of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (\<rho> k'))"
      then obtain i s where p: "tr_pos (\<rho> k') i s" "tr_seg (\<rho> k') i s = Some v"
        unfolding tr_states_def Some by auto
      have "tr_pos (seq_trace \<tau> \<rho>) (i + Suc n) s" "tr_seg (seq_trace \<tau> \<rho>) (i + Suc n) s = Some v"
        using p by (auto simp: eq tr_pos_def len)
      then show ?thesis unfolding tr_states_def by blast
    qed
  qed
qed

lemma states_dseq:
  "tr_states (dtr (\<alpha> ;\<^sub>D \<beta>) k \<omega>) = tr_states (dtr \<alpha> k \<omega>) \<union>
     (case tr_fin (dtr \<alpha> k \<omega>) of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (dtr \<beta> k' \<omega>))"
  by (simp add: dseq.rep_eq states_seq_trace[OF wf_dtr])

lemma fin_dseq:
  "tr_fin (dtr (\<alpha> ;\<^sub>D \<beta>) k \<omega>) =
     (case tr_fin (dtr \<alpha> k \<omega>) of None \<Rightarrow> None | Some k' \<Rightarrow> tr_fin (dtr \<beta> k' \<omega>))"
  by (cases "tr_fin (dtr \<alpha> k \<omega>)")
     (auto simp: dseq.rep_eq seq_trace_def Let_def)

subsection \<open> Pathwise rules \<close>

text \<open> The exact sequencing rule, the quantitative form of the dTL axiom for the temporal
  box of a sequential composition. \<close>

lemma dseq_eq: "dfdia (\<alpha> ;\<^sub>D \<beta>) f = dfdia \<alpha> f \<squnion> dfend \<alpha> (dfdia \<beta> f)"
proof (rule app_sdl_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "app_sdl (dfdia (\<alpha> ;\<^sub>D \<beta>) f) k \<omega> = app_sdl (dfdia \<alpha> f \<squnion> dfend \<alpha> (dfdia \<beta> f)) k \<omega>"
    by (cases "tr_fin (dtr \<alpha> k \<omega>)")
       (simp_all add: dfdia_app dfend_app sup_sdl_app states_dseq SUP_union)
qed

lemma dseq: "dfdia (\<alpha> ;\<^sub>D \<beta>) f \<le> dfdia \<alpha> (f \<squnion> dfdia \<beta> f)"
proof -
  have "dfdia \<alpha> f \<le> dfdia \<alpha> (f \<squnion> dfdia \<beta> f)" by (rule dmon) simp
  moreover have "dfend \<alpha> (dfdia \<beta> f) \<le> dfdia \<alpha> (f \<squnion> dfdia \<beta> f)"
    by (rule order_trans[OF dfend_le dmon]) simp
  ultimately show ?thesis unfolding dseq_eq by (rule sup_least)
qed

text \<open> Every run starts with its initial state, so @{text seq_cont} (SOUNDNESS.md, entry 9)
  holds without side conditions. \<close>

lemma dseq_cont: "dfdia (\<alpha> ;\<^sub>D \<beta>) f \<le> dfdia \<alpha> (dfdia \<beta> f)"
  using dseq[of \<alpha> \<beta> f] by (simp add: sup_absorb2[OF dfdia_ge])

lemma dtest: "dfdia (dtest H) f = f"
  by (rule app_sdl_inject[THEN iffD1]) (simp add: fun_eq_iff dfdia_app states_dtest)

lemma dfend_test: "app_sdl (dfend (dtest H) f) k \<omega> = (if H k then app_sdl f k \<omega> else \<bottom>)"
  by (simp add: dfend_app fin_dtest)

lemma dtest_seq: "app_sdl (dfdia (dtest H ;\<^sub>D \<alpha>) f) k \<omega> =
  (if H k then app_sdl (dfdia \<alpha> f) k \<omega> else app_sdl f k \<omega>)"
  using sdl_le_app[OF dfdia_ge[of f \<alpha>], of k \<omega>]
  by (simp add: dseq_eq sup_sdl_app dtest dfend_test sup_absorb2)

lemma dfdia_discrete:
  "app_sdl (dfdia (ddiscrete P) f) k \<omega> =
   sup (app_sdl f k \<omega>) (case P k \<omega> of None \<Rightarrow> \<bottom> | Some k' \<Rightarrow> app_sdl f k' \<omega>)"
  by (cases "P k \<omega>") (simp_all add: dfdia_app states_ddiscrete)

lemma dassign: "app_sdl (dfdia (dassign \<sigma>) f) k \<omega> = sup (app_sdl f k \<omega>) (app_sdl f (\<sigma> k) \<omega>)"
  by (simp add: dassign_def dfdia_discrete)

lemma dfend_assign: "app_sdl (dfend (dassign \<sigma>) f) k \<omega> = app_sdl f (\<sigma> k) \<omega>"
  by (simp add: dassign_def dfend_app fin_ddiscrete)

lemma dfend_seq: "dfend (\<alpha> ;\<^sub>D \<beta>) f = dfend \<alpha> (dfend \<beta> f)"
  by (rule app_sdl_inject[THEN iffD1])
     (auto simp: fun_eq_iff dfend_app fin_dseq split: option.split)

subsection \<open> Conditionals and the old probabilistic choice \<close>

lift_definition dcond :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp" is
  "\<lambda>b \<alpha> \<beta> k. if b k then \<alpha> k else \<beta> k"
  by auto

text \<open> The choice on the global uniform @{const U} (SOUNDNESS.md, entry 14), kept until the
  migration to fresh randomness removes it. \<close>

lift_definition doplus :: "real \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp" is
  "\<lambda>x \<alpha> \<beta> k \<omega>. if U \<omega> \<le> x then \<alpha> k \<omega> else \<beta> k \<omega>"
  by auto

lemma dcond: "app_sdl (dfdia (dcond b \<alpha> \<beta>) f) k \<omega> =
  (if b k then app_sdl (dfdia \<alpha> f) k \<omega> else app_sdl (dfdia \<beta> f) k \<omega>)"
  by (simp add: dfdia_app dcond.rep_eq)

subsection \<open> Iteration \<close>

text \<open> Powers are built from the left, so each power extends the previous one. \<close>

primrec dpow :: "nat \<Rightarrow> ('a, 's) dshp \<Rightarrow> ('a, 's) dshp" where
"dpow 0 \<alpha> = dskip" |
"dpow (Suc n) \<alpha> = dpow n \<alpha> ;\<^sub>D \<alpha>"

text \<open> The body blocks at once: its trace is its initial point, and it does not end. \<close>

definition dblocks :: "('a, 's) dshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"dblocks \<alpha> k \<omega> \<longleftrightarrow> tr_len (dtr \<alpha> k \<omega>) = 0 \<and> tr_dur (dtr \<alpha> k \<omega>) 0 = 0 \<and> tr_fin (dtr \<alpha> k \<omega>) = None"

text \<open> The n-th power is the last iteration taken: it ends, and the body blocks at once from
  its end state. \<close>

definition dlast :: "('a, 's) dshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" where
"dlast \<alpha> k \<omega> n \<longleftrightarrow> (\<exists>k'. tr_fin (dtr (dpow n \<alpha>) k \<omega>) = Some k' \<and> dblocks \<alpha> k' \<omega>)"

text \<open> The loop ends after the last iteration taken (Decision 10), at its last micro-step.
  Otherwise it is the limit of its powers: segment j is that of any power reaching it (the
  least one, by the prefix property), and the loop does not end. This covers a body that
  blocks after making progress, divergence within an iteration, and infinitely many
  iterations. Every iteration adds at least one segment, so an idle loop has infinitely many
  point segments at time 0 and does not end (SOUNDNESS.md, entry 22). \<close>

definition star_trace :: "('a, 's) dshp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's trace" where
"star_trace \<alpha> k \<omega> =
  (if \<exists>n. dlast \<alpha> k \<omega> n then dtr (dpow (LEAST n. dlast \<alpha> k \<omega> n) \<alpha>) k \<omega>
   else Trace
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)
          then tr_seg (dtr (dpow (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else (\<lambda>_. None))
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)
          then tr_dur (dtr (dpow (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else 0)
     (\<Squnion>m. tr_len (dtr (dpow m \<alpha>) k \<omega>)) None)"

lemma wf_star_trace: "wf_trace k (star_trace \<alpha> k \<omega>)"
proof (cases "\<exists>n. dlast \<alpha> k \<omega> n")
  case True
  then show ?thesis by (simp add: star_trace_def wf_dtr)
next
  case False
  have ex0: "\<exists>m. enat 0 \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)"
    by (simp add: zero_enat_def[symmetric])
  have "tr_seg (dtr (dpow m \<alpha>) k \<omega>) 0 0 = Some k" "0 \<le> tr_dur (dtr (dpow m \<alpha>) k \<omega>) j" for m j
    using wf_dtr[of k "dpow m \<alpha>" \<omega>] unfolding wf_trace_def by blast+
  then show ?thesis
    using ex0 unfolding star_trace_def if_not_P[OF False] wf_trace_def by simp
qed

definition dstar :: "('a, 's) dshp \<Rightarrow> ('a, 's) dshp" where
"dstar \<alpha> = mk_dshp (star_trace \<alpha>)"

lemma dstar_rep: "dtr (dstar \<alpha>) = star_trace \<alpha>"
  unfolding dstar_def by (rule mk_dshp_inverse) (simp add: wf_star_trace)

lemma states_dstar: "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>) \<Longrightarrow> \<exists>n. v \<in> tr_states (dtr (dpow n \<alpha>) k \<omega>)"
proof (cases "\<exists>n. dlast \<alpha> k \<omega> n")
  case True
  assume "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>)"
  then show ?thesis using True by (auto simp: dstar_rep star_trace_def)
next
  case False
  assume "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>)"
  then obtain j s where p: "tr_pos (star_trace \<alpha> k \<omega>) j s" "tr_seg (star_trace \<alpha> k \<omega>) j s = Some v"
    unfolding tr_states_def dstar_rep by blast
  have ex: "\<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)"
    using p(2) False by (auto simp: star_trace_def split: if_splits)
  define m where "m = (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>))"
  have jm: "enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)"
    unfolding m_def by (rule LeastI_ex[OF ex])
  have "tr_pos (dtr (dpow m \<alpha>) k \<omega>) j s" "tr_seg (dtr (dpow m \<alpha>) k \<omega>) j s = Some v"
    using p False ex jm by (auto simp: star_trace_def tr_pos_def m_def[symmetric])
  then show ?thesis unfolding tr_states_def by blast
qed

lemma dfdia_pow: "dfdia \<alpha> g \<le> g \<Longrightarrow> dfdia (dpow n \<alpha>) g \<le> g"
proof (induction n)
  case 0
  show ?case by (simp add: dtest)
next
  case (Suc n)
  have "dfdia (dpow n \<alpha> ;\<^sub>D \<alpha>) g \<le> dfdia (dpow n \<alpha>) (g \<squnion> dfdia \<alpha> g)" by (rule dseq)
  also have "\<dots> = dfdia (dpow n \<alpha>) g" using Suc.prems by (simp add: sup_absorb1)
  also have "\<dots> \<le> g" using Suc by simp
  finally show ?case by simp
qed

text \<open> Induction needs no sign condition (compare SOUNDNESS.md, entry 11): positions past a
  Zeno limit are not positions of the trace. \<close>

lemma dind: "dfdia \<alpha> g \<le> g \<Longrightarrow> dfdia (dstar \<alpha>) g \<le> g"
proof (rule SdL_leqI)
  fix k \<omega>
  assume step: "dfdia \<alpha> g \<le> g"
  show "app_sdl (dfdia (dstar \<alpha>) g) k \<omega> \<le> app_sdl g k \<omega>"
    unfolding dfdia_app
  proof (rule SUP_least)
    fix v assume "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>)"
    then obtain n where n: "v \<in> tr_states (dtr (dpow n \<alpha>) k \<omega>)" by (blast dest: states_dstar)
    have "app_sdl g v \<omega> \<le> app_sdl (dfdia (dpow n \<alpha>) g) k \<omega>"
      unfolding dfdia_app using n by (rule SUP_upper)
    also have "\<dots> \<le> app_sdl g k \<omega>" by (rule sdl_le_app[OF dfdia_pow[OF step]])
    finally show "app_sdl g v \<omega> \<le> app_sdl g k \<omega>" .
  qed
qed

text \<open> The loop sees exactly the states of its powers. Sketch: for the inclusion of the
  powers, by the prefix property (the n+1-th power agrees with the n-th on its segments,
  from @{const seq_trace}), and a power past the last iteration taken only adds the end
  state of that iteration, repeated. The other inclusion is @{thm [source] states_dstar}. \<close>

lemma dfdia_star_SUP: "app_sdl (dfdia (dstar \<alpha>) f) k \<omega> = (\<Squnion>n. app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>)"
  sorry

subsection \<open> Continuous evolution \<close>

text \<open> A program of the time-only semantics of @{text SHP} that starts in its initial state
  (an SDE) becomes one segment. Otherwise the run blocks at once. This embeds the whole SDE
  theory of @{text SdL_SDE_sem} unchanged. \<close>

definition flow_trace :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's trace" where
"flow_trace \<alpha> k \<omega> = (if SHP_process \<alpha> k 0 \<omega> = Some k
   then Trace (\<lambda>j s. if j = 0 then SHP_process \<alpha> k s \<omega> else None)
              (\<lambda>j. if j = 0 then SHP_time \<alpha> k \<omega> else 0) 0
              (if SHP_time \<alpha> k \<omega> = \<infinity> then None
               else SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>)
   else Trace (\<lambda>j s. if j = 0 then Some k else None) (\<lambda>_. 0) 0 None)"

lift_definition dflow :: "('a, 's) shp \<Rightarrow> ('a, 's) dshp" is flow_trace
proof -
  fix \<alpha> :: "('a, 's) shp" and k \<omega>
  have T: "0 \<le> SHP_time \<alpha> k \<omega>" by simp
  show "wf_trace k (flow_trace \<alpha> k \<omega>)"
  proof (cases "SHP_process \<alpha> k 0 \<omega> = Some k")
    case True
    have fin: "\<exists>d. SHP_time \<alpha> k \<omega> = ereal d \<and> SHP_process \<alpha> k d \<omega> = Some k'"
      if "SHP_time \<alpha> k \<omega> \<noteq> \<infinity>" "SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega> = Some k'" for k'
      using that T by (cases "SHP_time \<alpha> k \<omega>") auto
    show ?thesis
      using True T fin unfolding flow_trace_def wf_trace_def by (auto simp: zero_enat_def)
  next
    case False
    then show ?thesis by (simp add: flow_trace_def wf_trace_def)
  qed
qed

lemma states_dflow:
  assumes "SHP_starts \<alpha>"
  shows "tr_states (dtr (dflow \<alpha>) k \<omega>) =
    {v. \<exists>s. 0 \<le> s \<and> ereal s \<le> SHP_time \<alpha> k \<omega> \<and> SHP_process \<alpha> k s \<omega> = Some v}"
  using assms
  by (auto simp: SHP_starts_def dflow.rep_eq flow_trace_def tr_states_def tr_pos_def
           zero_enat_def[symmetric] split: if_splits)

text \<open> For non-negative formulas the diamond of the embedded program is the old diamond. The
  old diamond also counts undefined times, with value 0, which the initial state dominates. \<close>

lemma dfdia_dflow:
  assumes st: "SHP_starts \<alpha>" and f0: "0 \<le> f"
  shows "dfdia (dflow \<alpha>) f = SdL_fdia \<alpha> f"
proof (rule app_sdl_inject[THEN iffD1], intro ext antisym)
  fix k \<omega>
  have p0: "SHP_process \<alpha> k 0 \<omega> = Some k" using st by (simp add: SHP_starts_def)
  have T: "0 \<le> SHP_time \<alpha> k \<omega>" by simp
  define A where "A = {(case fst (dest_SHP \<alpha> k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP \<alpha> k \<omega>)}"
  have old: "app_sdl (SdL_fdia \<alpha> f) k \<omega> = \<Squnion>A" unfolding A_def by (rule fdia_app)
  have Aup: "(case SHP_process \<alpha> k t \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0) \<le> \<Squnion>A"
    if "0 \<le> t" "ereal t \<le> SHP_time \<alpha> k \<omega>" for t
    using that by (intro Sup_upper) (auto simp: A_def SHP_process.rep_eq SHP_time.rep_eq)
  show "app_sdl (dfdia (dflow \<alpha>) f) k \<omega> \<le> app_sdl (SdL_fdia \<alpha> f) k \<omega>"
    unfolding dfdia_app states_dflow[OF st] old
  proof (rule SUP_least, safe)
    fix v s assume "0 \<le> s" "ereal s \<le> SHP_time \<alpha> k \<omega>" "SHP_process \<alpha> k s \<omega> = Some v"
    then show "app_sdl f v \<omega> \<le> \<Squnion>A" using Aup[of s] by simp
  qed
  have kin: "k \<in> tr_states (dtr (dflow \<alpha>) k \<omega>)" by (rule wf_trace_start[OF wf_dtr])
  have fk: "0 \<le> app_sdl f k \<omega>" using sdl_le_app[OF f0] by (simp add: zero_sdl.rep_eq)
  show "app_sdl (SdL_fdia \<alpha> f) k \<omega> \<le> app_sdl (dfdia (dflow \<alpha>) f) k \<omega>"
    unfolding old dfdia_app
  proof (rule Sup_least)
    fix x assume "x \<in> A"
    then obtain t where t: "0 \<le> t" "ereal t \<le> SHP_time \<alpha> k \<omega>"
      and x: "x = (case SHP_process \<alpha> k t \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)"
      by (auto simp: A_def SHP_process.rep_eq SHP_time.rep_eq)
    show "x \<le> (\<Squnion>v \<in> tr_states (dtr (dflow \<alpha>) k \<omega>). app_sdl f v \<omega>)"
    proof (cases "SHP_process \<alpha> k t \<omega>")
      case None
      then show ?thesis using x fk by (auto intro: SUP_upper2[OF kin])
    next
      case (Some v)
      then have "v \<in> tr_states (dtr (dflow \<alpha>) k \<omega>)" using t by (auto simp: states_dflow[OF st])
      then show ?thesis using x Some by (auto intro: SUP_upper)
    qed
  qed
qed

context sdl_brownian
begin

text \<open> The SDE is the embedding of the SDE of @{text SdL_SDE_sem}: one segment, which ends
  at the exit time when the path has a left limit there. \<close>

definition dSDE :: "(real \<Longrightarrow> 's) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> real) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) dshp" where
"dSDE x b \<sigma> H = dflow (SDE x b \<sigma> H)"

lemma dfdia_dSDE: "vwb_lens x \<Longrightarrow> 0 \<le> f \<Longrightarrow> dfdia (dSDE x b \<sigma> H) f = \<langle>SDE x b \<sigma> H\<rangle> f"
  unfolding dSDE_def by (rule dfdia_dflow[OF SDE_starts])

text \<open> @{text "mon'"} without the condition on the sign of the bound: undefined times no
  longer contribute 0. Sketch: the states are those of the SDE path up to the exit
  (@{thm [source] states_dflow}), all in the closure of the slice (as in
  @{thm [source] SDE_mon}); if the data are not admissible the only state is k. \<close>

lemma dSDE_mon:
  assumes "vwb_lens x" "sde_open x H" "H k"
    and "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (dfdia (dSDE x b \<sigma> H) f) k \<omega> \<le> l"
  sorry

text \<open> The differential rule after a prefix with a deterministic end state. The statement is
  that of @{thm [source] diff}; the premise on the prefix now also bounds the initial state
  and the intermediate zero-time states. Sketch: by @{thm [source] dseq_eq} the event is
  inside the event that the prefix ends in Z' and the SDE from Z' exceeds k, since the prefix
  contributes at most k p, which is less than k when p is less than 1. On that event the
  diamond of the SDE is the old one (@{thm [source] dfdia_dSDE}), bounded by
  @{thm [source] SDE_ville} as in the proof of @{thm [source] diff}. \<close>

theorem ddiff:
  assumes "vwb_lens x" "sde_coeffs x b \<sigma> H" "sde_open x H" "sde_c2 x H \<phi>"
    and "0 < k" "\<And>\<omega>. app_sdl (dfdia \<alpha> (SdL_fun \<phi>)) Z \<omega> \<le> ereal (k * p)" "0 \<le> SdL_fun \<phi>"
    and "H \<longrightarrow>\<^sub>S L x b \<sigma> (SdL_fun \<phi>) \<le> 0"
    and "\<And>\<omega> Z''. tr_fin (dtr \<alpha> Z \<omega>) = Some Z'' \<Longrightarrow> Z'' = Z'"
  shows "\<P>(\<omega> in M. ereal k \<le> app_sdl (dfdia (\<alpha> ;\<^sub>D dSDE x b \<sigma> H) (SdL_fun \<phi>)) Z \<omega>) \<le> p"
  sorry

end

subsection \<open> Fresh randomness \<close>

text \<open> The skew product of Decision 9 at the new type: programs over the state and the
  remaining outcome, with trivial outer outcome. A draw is a discrete step, so it occupies
  its own position. \<close>

type_synonym ('a, 's) fdshp = "(unit, 's \<times> 'a) dshp"

definition ddraw :: "('a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) fdshp" where
"ddraw \<delta> = ddiscrete (\<lambda>k\<omega> _. Some (fst k\<omega>, \<delta> (snd k\<omega>)))"

definition dfoplus :: "('a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> real \<Rightarrow> ('a, 's) fdshp \<Rightarrow> ('a, 's) fdshp \<Rightarrow> ('a, 's) fdshp" where
"dfoplus V \<delta> p \<alpha> \<beta> = dcond (\<lambda>k\<omega>. V (snd k\<omega>) \<le> p) (ddraw \<delta> ;\<^sub>D \<alpha>) (ddraw \<delta> ;\<^sub>D \<beta>)"

definition dfrand_assign :: "('a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Longrightarrow> 's) \<Rightarrow> (real \<Rightarrow> 'b) \<Rightarrow> ('a, 's) fdshp" where
"dfrand_assign V \<delta> l X = ddiscrete (\<lambda>k\<omega> _. Some (put\<^bsub>l\<^esub> (fst k\<omega>) (X (V (snd k\<omega>))), \<delta> (snd k\<omega>)))"

text \<open> A clocked program (the fresh SDE is @{text "dclocked \<theta> (SDE x b \<sigma> H)"}): one segment,
  whose outcome at relative time s is the initial one shifted by s. This is the embedding of
  @{text "clocked \<theta> \<alpha>"} of @{text SHP_Fresh}, inlined here so that the prototype does not
  import that theory. \<close>

definition dclocked :: "(real \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) fdshp" where
"dclocked \<theta> \<alpha> = dflow (mk_SHP (\<lambda>k\<omega> _.
   ((\<lambda>t. map_option (\<lambda>k'. (k', \<theta> t (snd k\<omega>))) (SHP_process \<alpha> (fst k\<omega>) t (snd k\<omega>))),
    SHP_time \<alpha> (fst k\<omega>) (snd k\<omega>))))"

text \<open> Probabilistic choice now also shows the state before the draw. \<close>

lemma dfdia_foplus:
  "app_sdl (dfdia (dfoplus V \<delta> p \<alpha> \<beta>) f) (k, \<omega>) u =
   sup (app_sdl f (k, \<omega>) u)
       (if V \<omega> \<le> p then app_sdl (dfdia \<alpha> f) (k, \<delta> \<omega>) u else app_sdl (dfdia \<beta> f) (k, \<delta> \<omega>) u)"
proof -
  have draw: "app_sdl (dfdia (ddraw \<delta> ;\<^sub>D \<gamma>) f) (k, \<omega>) () =
    sup (app_sdl f (k, \<omega>) ()) (app_sdl (dfdia \<gamma> f) (k, \<delta> \<omega>) ())" for \<gamma>
    using sdl_le_app[OF dfdia_ge[of f \<gamma>], of "(k, \<delta> \<omega>)" "()"]
    by (simp add: dseq_eq sup_sdl_app ddraw_def dfdia_discrete dfend_app fin_ddiscrete
                  sup_assoc sup_absorb2) (simp add: max.assoc max.absorb2)
  show ?thesis by (cases u) (simp add: dfoplus_def dcond draw)
qed

lemma dfdia_frand_assign:
  "app_sdl (dfdia (dfrand_assign V \<delta> l X) f) (k, \<omega>) u =
   sup (app_sdl f (k, \<omega>) u) (app_sdl f (put\<^bsub>l\<^esub> k (X (V \<omega>)), \<delta> \<omega>) u)"
  by (simp add: dfrand_assign_def dfdia_discrete)

subsection \<open> Measurability \<close>

text \<open> The value of a formula at a position of segment j; bottom where the trajectory is
  undefined. \<close>

definition dval :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> ereal" where
"dval \<alpha> f k \<omega> j s = (case tr_seg (dtr \<alpha> k \<omega>) j s of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> \<bottom>)"

context sdl_space
begin

text \<open> Measurability is per segment: the number of segments, each duration, each segment's
  trajectory (jointly in relative time, state and outcome) and the end state. Since
  sequential composition shifts only indices, its closure needs no measurability at random
  times. \<close>

definition dshp_measurable :: "('a, 's) dshp \<Rightarrow> bool" where
"dshp_measurable \<alpha> \<longleftrightarrow>
   (\<lambda>(k, \<omega>). tr_len (dtr \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV \<and>
   (\<forall>j. (\<lambda>(k, \<omega>). tr_dur (dtr \<alpha> k \<omega>) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)) \<and>
   (\<forall>j. (\<lambda>(s, (k, \<omega>)). tr_seg (dtr \<alpha> k \<omega>) j s) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S) \<and>
   (\<lambda>(k, \<omega>). tr_fin (dtr \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"

end

definition dshp_rcont :: "('a, 's) dshp \<Rightarrow> ('a, 's) sdl \<Rightarrow> bool" where
"dshp_rcont \<alpha> f \<longleftrightarrow> (\<forall>k \<omega> j s. enat j \<le> tr_len (dtr \<alpha> k \<omega>) \<longrightarrow> 0 \<le> s \<longrightarrow>
   ereal s < tr_dur (dtr \<alpha> k \<omega>) j \<longrightarrow> continuous (at_right s) (dval \<alpha> f k \<omega> j))"

context sdl_space
begin

text \<open> Sketch: the diamond is the supremum over the countably many segments j up to the
  last one of the maximum of the value at the end of segment j and the supremum over
  rational times below its duration (@{thm [source] fdia_measurable}, per segment). \<close>

lemma dfdia_borel_measurable:
  assumes "dshp_measurable \<alpha>" "sdl_measurable f" "dshp_rcont \<alpha> f" "k \<in> space S"
  shows "(\<lambda>\<omega>. app_sdl (dfdia \<alpha> f) k \<omega>) \<in> borel_measurable M"
  sorry

text \<open> Sketch: for segment j, split on the countably many values n of the first run's last
  index: if j is at most n, the first run's segment; otherwise the second run's segment
  j - n - 1 at the same relative time, composed with the measurable end state
  (@{thm [source] measurable_case_option_measure}). \<close>

lemma dshp_measurable_seq:
  "dshp_measurable \<alpha> \<Longrightarrow> dshp_measurable \<beta> \<Longrightarrow> dshp_measurable (\<alpha> ;\<^sub>D \<beta>)"
  sorry

lemma dshp_measurable_star: "dshp_measurable \<alpha> \<Longrightarrow> dshp_measurable (dstar \<alpha>)"
  sorry

lemma dshp_measurable_dflow: "SHP_starts \<alpha> \<Longrightarrow> shp_measurable \<alpha> \<Longrightarrow> dshp_measurable (dflow \<alpha>)"
  sorry

end

subsection \<open> Projection to the time-only semantics \<close>

text \<open> Start time of segment j, and the total duration. \<close>

definition tr_start :: "'s trace \<Rightarrow> nat \<Rightarrow> ereal" where
"tr_start \<tau> j = (\<Sum>i<j. tr_dur \<tau> i)"

definition tr_total :: "'s trace \<Rightarrow> ereal" where
"tr_total \<tau> = (\<Squnion>j \<in> {j. enat j \<le> tr_len \<tau>}. tr_start \<tau> j + tr_dur \<tau> j)"

text \<open> The last segment that has started by time t. \<close>

definition tr_last_at :: "'s trace \<Rightarrow> real \<Rightarrow> nat \<Rightarrow> bool" where
"tr_last_at \<tau> t j \<longleftrightarrow> enat j \<le> tr_len \<tau> \<and> tr_start \<tau> j \<le> ereal t \<and>
   (\<forall>i. enat i \<le> tr_len \<tau> \<longrightarrow> tr_start \<tau> i \<le> ereal t \<longrightarrow> i \<le> j)"

text \<open> The projection keeps, at each time, the state at the last micro-step, and at the
  total duration the end state. This is the time-only semantics of @{text SHP}. \<close>

definition proj_trace :: "'s trace \<Rightarrow> (real \<Rightarrow> 's option) \<times> ereal" where
"proj_trace \<tau> = ((\<lambda>t. if ereal t = tr_total \<tau> then tr_fin \<tau>
    else if \<exists>j. tr_last_at \<tau> t j
    then tr_seg \<tau> (THE j. tr_last_at \<tau> t j) (t - real_of_ereal (tr_start \<tau> (THE j. tr_last_at \<tau> t j)))
    else None), tr_total \<tau>)"

definition dproj :: "('a, 's) dshp \<Rightarrow> ('a, 's) shp" where
"dproj \<alpha> = mk_SHP (\<lambda>k \<omega>. proj_trace (dtr \<alpha> k \<omega>))"

text \<open> Agreement up to the stop time (as @{text SHP_agree} of @{text SHP_Fresh_Star}). \<close>

definition dagree :: "('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> bool" where
"dagree \<alpha> \<beta> \<longleftrightarrow> (\<forall>k \<omega>. SHP_time \<alpha> k \<omega> = SHP_time \<beta> k \<omega> \<and>
   (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time \<alpha> k \<omega> \<longrightarrow> SHP_process \<alpha> k t \<omega> = SHP_process \<beta> k t \<omega>))"

text \<open> The projection is a homomorphism up to agreement, and the old diamond is a lower bound
  for non-negative formulas: it sees only the last micro-step at each time, and counts
  undefined times as 0. Sketches: unfold @{const proj_trace}; for sequencing, positions of the
  second run start at the first run's total duration; for the star, a zero-time run of the
  body that blocks must block at once, since otherwise the old loop ends where the new one is
  stuck (for example the body x := 1 followed by a failing test). \<close>

lemma dproj_discrete: "dagree (dproj (ddiscrete P)) (discrete_SHP P)"
  sorry

lemma dproj_test: "dagree (dproj (dtest H)) (SHP_test H)"
  sorry

lemma dproj_dflow: "SHP_starts \<alpha> \<Longrightarrow> dagree (dproj (dflow \<alpha>)) \<alpha>"
  sorry

lemma dproj_seq: "dagree (dproj (\<alpha> ;\<^sub>D \<beta>)) (dproj \<alpha> ; dproj \<beta>)"
  sorry

lemma dproj_cond: "dproj (dcond b \<alpha> \<beta>) = SHP_cond b (dproj \<alpha>) (dproj \<beta>)"
  sorry

lemma dproj_star:
  "(\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>) \<Longrightarrow>
   dagree (dproj (dstar \<alpha>)) (SHP_star (dproj \<alpha>))"
  sorry

lemma dproj_le: "0 \<le> f \<Longrightarrow> SdL_fdia (dproj \<alpha>) f \<le> dfdia \<alpha> f"
  sorry

end

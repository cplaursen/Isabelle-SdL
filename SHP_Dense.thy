theory SHP_Dense
  imports SHP_Fresh_Star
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

text \<open> Sequential composition is exactly associative: both bracketings shift the indices
  of the third run by the number of segments of the first two. \<close>

lemma seq_trace_assoc:
  assumes \<tau>: "wf_trace k \<tau>" and \<rho>: "\<And>k'. wf_trace k' (\<rho> k')"
  shows "seq_trace (seq_trace \<tau> \<rho>) \<sigma> = seq_trace \<tau> (\<lambda>k'. seq_trace (\<rho> k') \<sigma>)"
proof (cases "tr_fin \<tau>")
  case None
  then show ?thesis by (simp add: seq_trace_def)
next
  case (Some k')
  from seq_trace_Some[OF \<tau> Some, of \<rho>] obtain n where n: "tr_len \<tau> = enat n"
    and eq: "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))" by blast
  show ?thesis
  proof (cases "tr_fin (\<rho> k')")
    case None note nf = this
    have R: "seq_trace (\<rho> k') \<sigma> = \<rho> k'" using nf by (simp add: seq_trace_def)
    have fN: "tr_fin (seq_trace \<tau> \<rho>) = None" using Some nf by (simp add: eq)
    show ?thesis using Some
      apply (simp add: seq_trace_def[of "seq_trace \<tau> \<rho>"] fN)
      apply (simp add: seq_trace_def[of \<tau>] Some)
      apply (subst R)
      apply (simp only: R)
      done
  next
    case (Some k'')
    from seq_trace_Some[OF \<rho>[of k'] Some, of \<sigma>] obtain m where m: "tr_len (\<rho> k') = enat m"
      and eq2: "seq_trace (\<rho> k') \<sigma> = Trace (\<lambda>j. if j \<le> m then tr_seg (\<rho> k') j else tr_seg (\<sigma> k'') (j - Suc m))
          (\<lambda>j. if j \<le> m then tr_dur (\<rho> k') j else tr_dur (\<sigma> k'') (j - Suc m))
          (enat (Suc m) + tr_len (\<sigma> k'')) (tr_fin (\<sigma> k''))" by blast
    have t1: "tr_fin \<tau> = Some k'" using \<open>tr_fin \<tau> = Some k'\<close> .
    have len: "enat (Suc n) + (enat (Suc m) + tr_len (\<sigma> k'')) = enat (Suc (Suc n + m)) + tr_len (\<sigma> k'')"
      by (cases "tr_len (\<sigma> k'')") (auto simp: eSuc_enat)
    have wf1: "wf_trace k (seq_trace \<tau> \<rho>)" by (rule wf_seq_trace[OF \<tau> \<rho>])
    have fin1: "tr_fin (seq_trace \<tau> \<rho>) = Some k''" by (simp add: eq Some)
    from seq_trace_Some[OF wf1 fin1, of \<sigma>] obtain p where p: "tr_len (seq_trace \<tau> \<rho>) = enat p"
      and eq3: "seq_trace (seq_trace \<tau> \<rho>) \<sigma> = Trace
          (\<lambda>j. if j \<le> p then tr_seg (seq_trace \<tau> \<rho>) j else tr_seg (\<sigma> k'') (j - Suc p))
          (\<lambda>j. if j \<le> p then tr_dur (seq_trace \<tau> \<rho>) j else tr_dur (\<sigma> k'') (j - Suc p))
          (enat (Suc p) + tr_len (\<sigma> k'')) (tr_fin (\<sigma> k''))" by blast
    have pe: "p = Suc n + m" using p by (simp add: eq m eSuc_enat plus_1_eSuc)
    from seq_trace_Some[OF \<tau> t1, of "\<lambda>k'. seq_trace (\<rho> k') \<sigma>"] obtain n2 where
      eq4: "seq_trace \<tau> (\<lambda>k'. seq_trace (\<rho> k') \<sigma>) = Trace
          (\<lambda>j. if j \<le> n2 then tr_seg \<tau> j else tr_seg (seq_trace (\<rho> k') \<sigma>) (j - Suc n2))
          (\<lambda>j. if j \<le> n2 then tr_dur \<tau> j else tr_dur (seq_trace (\<rho> k') \<sigma>) (j - Suc n2))
          (enat (Suc n2) + tr_len (seq_trace (\<rho> k') \<sigma>)) (tr_fin (seq_trace (\<rho> k') \<sigma>))"
      and "tr_len \<tau> = enat n2" by blast
    then have n2: "n2 = n" using n by simp
    show ?thesis
      unfolding eq3 eq4 n2 pe
      by (simp add: eq eq2 fun_eq_iff len add.assoc) (auto simp: eq2 fun_eq_iff add.assoc)
  qed
qed

lemma dseq_assoc: "(\<alpha> ;\<^sub>D \<beta>) ;\<^sub>D \<gamma> = \<alpha> ;\<^sub>D (\<beta> ;\<^sub>D \<gamma>)"
proof (rule dtr_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "dtr ((\<alpha> ;\<^sub>D \<beta>) ;\<^sub>D \<gamma>) k \<omega> = dtr (\<alpha> ;\<^sub>D (\<beta> ;\<^sub>D \<gamma>)) k \<omega>"
    by (simp add: dseq.rep_eq seq_trace_assoc[OF wf_dtr wf_dtr])
qed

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

lemma seq_trace_prefix:
  assumes "wf_trace k \<tau>" "enat j \<le> tr_len \<tau>"
  shows "tr_seg (seq_trace \<tau> \<rho>) j = tr_seg \<tau> j" "tr_dur (seq_trace \<tau> \<rho>) j = tr_dur \<tau> j"
    "tr_len \<tau> \<le> tr_len (seq_trace \<tau> \<rho>)"
proof -
  have "tr_seg (seq_trace \<tau> \<rho>) j = tr_seg \<tau> j \<and> tr_dur (seq_trace \<tau> \<rho>) j = tr_dur \<tau> j"
  proof (cases "tr_fin \<tau>")
    case None
    then show ?thesis by (simp add: seq_trace_def)
  next
    case (Some k')
    from seq_trace_Some[OF assms(1) Some, of \<rho>] obtain n where n: "tr_len \<tau> = enat n"
      and eq: "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))" by blast
    then show ?thesis using assms(2) n by simp
  qed
  then show "tr_seg (seq_trace \<tau> \<rho>) j = tr_seg \<tau> j" "tr_dur (seq_trace \<tau> \<rho>) j = tr_dur \<tau> j" by simp_all
  show "tr_len \<tau> \<le> tr_len (seq_trace \<tau> \<rho>)"
  proof (cases "tr_fin \<tau>")
    case None
    then show ?thesis by (simp add: seq_trace_def)
  next
    case (Some k')
    from seq_trace_Some[OF assms(1) Some, of \<rho>] obtain n where n: "tr_len \<tau> = enat n"
      and eq: "seq_trace \<tau> \<rho> = Trace (\<lambda>j. if j \<le> n then tr_seg \<tau> j else tr_seg (\<rho> k') (j - Suc n))
          (\<lambda>j. if j \<le> n then tr_dur \<tau> j else tr_dur (\<rho> k') (j - Suc n))
          (enat (Suc n) + tr_len (\<rho> k')) (tr_fin (\<rho> k'))" by blast
    show ?thesis unfolding eq n by (cases "tr_len (\<rho> k')") (auto simp: eSuc_enat)
  qed
qed

lemma dtr_pow_Suc: "dtr (dpow (Suc n) \<alpha>) k \<omega> = seq_trace (dtr (dpow n \<alpha>) k \<omega>) (\<lambda>k'. dtr \<alpha> k' \<omega>)"
  by (simp add: dseq.rep_eq)

text \<open> The powers extend each other: a segment of the m-th power, with m at most n, is the
  same segment of the n-th power. \<close>

lemma pow_prefix:
  assumes "m \<le> n" "enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)"
  shows "tr_seg (dtr (dpow n \<alpha>) k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j"
    "tr_dur (dtr (dpow n \<alpha>) k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
    "tr_len (dtr (dpow m \<alpha>) k \<omega>) \<le> tr_len (dtr (dpow n \<alpha>) k \<omega>)"
proof -
  have "tr_seg (dtr (dpow n \<alpha>) k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j \<and>
      tr_dur (dtr (dpow n \<alpha>) k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j \<and>
      tr_len (dtr (dpow m \<alpha>) k \<omega>) \<le> tr_len (dtr (dpow n \<alpha>) k \<omega>)"
    using assms(1)
  proof (induction n rule: dec_induct)
    case base
    then show ?case by simp
  next
    case (step n)
    have l: "enat j \<le> tr_len (dtr (dpow n \<alpha>) k \<omega>)" using step.IH assms(2) by (meson order_trans)
    note P = seq_trace_prefix[OF wf_dtr l, of "\<lambda>k'. dtr \<alpha> k' \<omega>"]
    show ?case unfolding dtr_pow_Suc using step.IH P by (metis order_trans)
  qed
  then show "tr_seg (dtr (dpow n \<alpha>) k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j"
    "tr_dur (dtr (dpow n \<alpha>) k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
    "tr_len (dtr (dpow m \<alpha>) k \<omega>) \<le> tr_len (dtr (dpow n \<alpha>) k \<omega>)" by simp_all
qed

lemma states_pow_Suc: "tr_states (dtr (dpow n \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow (Suc n) \<alpha>) k \<omega>)"
  unfolding dtr_pow_Suc states_seq_trace[OF wf_dtr[of k "dpow n \<alpha>" \<omega>]] by blast

lemma states_pow_mono: "m \<le> n \<Longrightarrow> tr_states (dtr (dpow m \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow n \<alpha>) k \<omega>)"
proof (induction n rule: dec_induct)
  case base
  show ?case by simp
next
  case (step n)
  then show ?case using states_pow_Suc[of n \<alpha> k \<omega>] by blast
qed

lemma states_dblocks:
  "dblocks \<alpha> k \<omega> \<Longrightarrow> tr_states (dtr \<alpha> k \<omega>) = {k}"
proof (rule set_eqI)
  fix v
  assume b: "dblocks \<alpha> k \<omega>"
  have s0: "tr_seg (dtr \<alpha> k \<omega>) 0 0 = Some k" using wf_dtr[of k \<alpha> \<omega>] unfolding wf_trace_def by blast
  have p: "tr_pos (dtr \<alpha> k \<omega>) j s \<Longrightarrow> j = 0 \<and> s = 0" for j s
    using b by (auto simp: dblocks_def tr_pos_def zero_enat_def zero_ereal_def)
  show "v \<in> tr_states (dtr \<alpha> k \<omega>) \<longleftrightarrow> v \<in> {k}"
  proof
    assume "v \<in> tr_states (dtr \<alpha> k \<omega>)"
    then obtain j s where tp: "tr_pos (dtr \<alpha> k \<omega>) j s" and sg: "tr_seg (dtr \<alpha> k \<omega>) j s = Some v"
      unfolding tr_states_def by blast
    from p[OF tp] have "j = 0" "s = 0" by simp_all
    then show "v \<in> {k}" using sg s0 by simp
  next
    assume "v \<in> {k}"
    then show "v \<in> tr_states (dtr \<alpha> k \<omega>)" using wf_trace_start[OF wf_dtr] by simp
  qed
qed

text \<open> Past the last iteration taken the powers add nothing. \<close>

lemma states_pow_last:
  assumes "dlast \<alpha> k \<omega> N" "N \<le> n"
  shows "tr_states (dtr (dpow n \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow N \<alpha>) k \<omega>)"
proof -
  from assms(1) obtain k' where f: "tr_fin (dtr (dpow N \<alpha>) k \<omega>) = Some k'" and b: "dblocks \<alpha> k' \<omega>"
    unfolding dlast_def by blast
  have f1: "tr_fin (dtr (dpow (Suc N) \<alpha>) k \<omega>) = None"
    using f b by (simp add: fin_dseq dblocks_def)
  have s1: "tr_states (dtr (dpow (Suc N) \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow N \<alpha>) k \<omega>)"
    using f states_dblocks[OF b] wf_trace_fin[OF wf_dtr f]
    by (simp add: states_dseq)
  have key: "tr_fin (dtr (dpow (Suc N + i) \<alpha>) k \<omega>) = None \<and>
        tr_states (dtr (dpow (Suc N + i) \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow N \<alpha>) k \<omega>)" for i
  proof (induction i)
    case 0
    then show ?case using f1 s1 by simp
  next
    case (Suc i)
    then show ?case by (simp add: fin_dseq states_dseq)
  qed
  show ?thesis
  proof (cases "n = N")
    case True
    then show ?thesis by simp
  next
    case False
    then have "Suc N \<le> n" using assms(2) by simp
    then obtain i where "n = Suc N + i" by (auto dest: le_Suc_ex)
    then show ?thesis using key[of i] by blast
  qed
qed

lemma dfdia_star_SUP: "app_sdl (dfdia (dstar \<alpha>) f) k \<omega> = (\<Squnion>n. app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>)"
proof (rule antisym)
  show "app_sdl (dfdia (dstar \<alpha>) f) k \<omega> \<le> (\<Squnion>n. app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>)"
    unfolding dfdia_app[of "dstar \<alpha>" f k \<omega>]
  proof (rule SUP_least)
    fix v assume "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>)"
    then obtain n where "v \<in> tr_states (dtr (dpow n \<alpha>) k \<omega>)" by (blast dest: states_dstar)
    then have "app_sdl f v \<omega> \<le> app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>" unfolding dfdia_app by (rule SUP_upper)
    also have "\<dots> \<le> (\<Squnion>n. app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>)" by (rule SUP_upper) simp
    finally show "app_sdl f v \<omega> \<le> \<dots>" .
  qed
next
  have sub: "tr_states (dtr (dpow n \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dstar \<alpha>) k \<omega>)" for n
  proof (cases "\<exists>N. dlast \<alpha> k \<omega> N")
    case True
    define N where "N = (LEAST N. dlast \<alpha> k \<omega> N)"
    have N: "dlast \<alpha> k \<omega> N" unfolding N_def by (rule LeastI_ex[OF True])
    have st: "dtr (dstar \<alpha>) k \<omega> = dtr (dpow N \<alpha>) k \<omega>" using True by (simp add: dstar_rep star_trace_def N_def)
    show ?thesis unfolding st
    proof (cases "n \<le> N")
      case True
      then show "tr_states (dtr (dpow n \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow N \<alpha>) k \<omega>)"
        by (rule states_pow_mono)
    next
      case False
      then show "tr_states (dtr (dpow n \<alpha>) k \<omega>) \<subseteq> tr_states (dtr (dpow N \<alpha>) k \<omega>)"
        by (intro states_pow_last[OF N]) simp
    qed
  next
    case False
    show ?thesis
    proof
      fix v assume "v \<in> tr_states (dtr (dpow n \<alpha>) k \<omega>)"
      then obtain j s where p: "tr_pos (dtr (dpow n \<alpha>) k \<omega>) j s" "tr_seg (dtr (dpow n \<alpha>) k \<omega>) j s = Some v"
        unfolding tr_states_def by blast
      have jn: "enat j \<le> tr_len (dtr (dpow n \<alpha>) k \<omega>)" using p(1) by (simp add: tr_pos_def)
      define m where "m = (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>))"
      have jm: "enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" unfolding m_def by (rule LeastI[of "\<lambda>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" n, OF jn])
      have mn: "m \<le> n" unfolding m_def by (rule Least_le[of "\<lambda>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" n, OF jn])
      have e1: "tr_seg (dtr (dpow n \<alpha>) k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j"
        and e2: "tr_dur (dtr (dpow n \<alpha>) k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
        using pow_prefix[OF mn jm] by blast+
      have ex: "\<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" using jn by blast
      have st: "dtr (dstar \<alpha>) k \<omega> = star_trace \<alpha> k \<omega>" by (simp add: dstar_rep)
      have sg: "tr_seg (star_trace \<alpha> k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j"
        and du: "tr_dur (star_trace \<alpha> k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
        using ex False by (simp_all add: star_trace_def m_def)
      have ln: "tr_len (star_trace \<alpha> k \<omega>) = (\<Squnion>m. tr_len (dtr (dpow m \<alpha>) k \<omega>))"
        using False by (simp add: star_trace_def)
      have "tr_pos (star_trace \<alpha> k \<omega>) j s"
        using p(1) jn unfolding tr_pos_def ln du e2[symmetric] by (auto intro: SUP_upper2[of n _ _ ] order_trans)
      moreover have "tr_seg (star_trace \<alpha> k \<omega>) j s = Some v" using p(2) sg e1 by simp
      ultimately show "v \<in> tr_states (dtr (dstar \<alpha>) k \<omega>)"
        unfolding st tr_states_def by blast
    qed
  qed
  show "(\<Squnion>n. app_sdl (dfdia (dpow n \<alpha>) f) k \<omega>) \<le> app_sdl (dfdia (dstar \<alpha>) f) k \<omega>"
  proof (rule SUP_least)
    fix n :: nat
    assume "n \<in> UNIV"
    show "app_sdl (dfdia (dpow n \<alpha>) f) k \<omega> \<le> app_sdl (dfdia (dstar \<alpha>) f) k \<omega>"
      unfolding dfdia_app by (rule SUP_subset_mono[OF sub]) simp
  qed
qed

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
    and f: "\<And>v. v \<in> closure {v. H (put\<^bsub>x\<^esub> k v)} \<Longrightarrow> app_sdl f (put\<^bsub>x\<^esub> k v) \<omega> \<le> l"
  shows "app_sdl (dfdia (dSDE x b \<sigma> H) f) k \<omega> \<le> l"
  unfolding dfdia_app dSDE_def states_dflow[OF SDE_starts[OF assms(1)]]
proof (rule SUP_least, safe)
  fix t v
  assume t: "0 \<le> t" "SHP_process (SDE x b \<sigma> H) k t \<omega> = Some v"
  show "app_sdl f v \<omega> \<le> l"
  proof (cases "sde_ok x b \<sigma> H k")
    case True
    have "sde_path x b \<sigma> H k t \<omega> \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using sde_ok_props[OF True] t(1) by (simp add: sde_sol_props_def)
    then show ?thesis
      using t(2) True f by (auto simp: SHP_process_SDE split: if_splits)
  next
    case False
    have "get\<^bsub>x\<^esub> k \<in> closure {v. H (put\<^bsub>x\<^esub> k v)}"
      using assms(1,3) by (intro closure_subset[THEN subsetD]) simp
    then have "app_sdl f k \<omega> \<le> l"
      using f[of "get\<^bsub>x\<^esub> k"] assms(1) by simp
    then show ?thesis
      using False t(2) by (auto simp: SHP_process_SDE split: if_splits)
  qed
qed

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

lemma tr_start_0 [simp]: "tr_start \<tau> 0 = 0"
  by (simp add: tr_start_def)

lemma tr_start_Suc: "tr_start \<tau> (Suc j) = tr_start \<tau> j + tr_dur \<tau> j"
  by (simp add: tr_start_def)

lemma tr_start_nonneg: "\<forall>j. 0 \<le> tr_dur \<tau> j \<Longrightarrow> 0 \<le> tr_start \<tau> j"
  unfolding tr_start_def by (intro sum_nonneg) simp

lemma tr_start_mono: assumes "\<forall>j. 0 \<le> tr_dur \<tau> j" "i \<le> j" shows "tr_start \<tau> i \<le> tr_start \<tau> j"
  using assms(2)
proof (induction j rule: dec_induct)
  case base
  show ?case by simp
next
  case (step n)
  have "tr_start \<tau> n \<le> tr_start \<tau> (Suc n)" using assms(1) by (simp add: tr_start_Suc add_increasing2)
  with step.IH show ?case by simp
qed

lemma tr_total_ge:
  assumes "wf_trace k \<tau>" "enat j \<le> tr_len \<tau>"
  shows "tr_start \<tau> j + tr_dur \<tau> j \<le> tr_total \<tau>"
  unfolding tr_total_def using assms(2) by (intro SUP_upper) simp

lemma tr_total_nonneg:
  assumes "wf_trace k \<tau>"
  shows "0 \<le> tr_total \<tau>"
proof -
  have d: "\<forall>j. 0 \<le> tr_dur \<tau> j" using assms unfolding wf_trace_def by blast
  have "0 \<le> tr_start \<tau> 0 + tr_dur \<tau> 0" using d by simp
  also have "\<dots> \<le> tr_total \<tau>" by (rule tr_total_ge[OF assms]) (simp add: zero_enat_def[symmetric])
  finally show ?thesis .
qed

lemma tr_total_fin:
  assumes wf: "wf_trace k \<tau>" and n: "tr_len \<tau> = enat n"
  shows "tr_total \<tau> = tr_start \<tau> n + tr_dur \<tau> n"
proof (rule antisym)
  have d: "\<forall>j. 0 \<le> tr_dur \<tau> j" using wf unfolding wf_trace_def by blast
  show "tr_total \<tau> \<le> tr_start \<tau> n + tr_dur \<tau> n"
    unfolding tr_total_def
  proof (rule SUP_least)
    fix j assume "j \<in> {j. enat j \<le> tr_len \<tau>}"
    then have j: "j \<le> n" using n by simp
    show "tr_start \<tau> j + tr_dur \<tau> j \<le> tr_start \<tau> n + tr_dur \<tau> n"
    proof (cases "j = n")
      case True
      then show ?thesis by simp
    next
      case False
      have "tr_start \<tau> j + tr_dur \<tau> j = tr_start \<tau> (Suc j)" by (simp add: tr_start_Suc)
      also have "\<dots> \<le> tr_start \<tau> n" using tr_start_mono[OF d, of "Suc j" n] j False by simp
      also have "\<dots> \<le> tr_start \<tau> n + tr_dur \<tau> n" using d by (simp add: add_increasing2)
      finally show ?thesis .
    qed
  qed
  show "tr_start \<tau> n + tr_dur \<tau> n \<le> tr_total \<tau>" by (rule tr_total_ge[OF wf]) (simp add: n)
qed

lemma dproj_rep: "dest_SHP (dproj \<alpha>) = (\<lambda>k \<omega>. proj_trace (dtr \<alpha> k \<omega>))"
  unfolding dproj_def
proof (rule mk_SHP_inverse, simp, rule wb_SHP_I)
  fix k \<omega>
  show "0 \<le> snd (proj_trace (dtr \<alpha> k \<omega>))"
    by (simp add: proj_trace_def tr_total_nonneg[OF wf_dtr])
qed

lemma SHP_process_dproj: "SHP_process (dproj \<alpha>) k t \<omega> = fst (proj_trace (dtr \<alpha> k \<omega>)) t"
  by (simp add: SHP_process.rep_eq dproj_rep)

lemma SHP_time_dproj: "SHP_time (dproj \<alpha>) k \<omega> = tr_total (dtr \<alpha> k \<omega>)"
  by (simp add: SHP_time.rep_eq dproj_rep proj_trace_def)

text \<open> A trace of zero duration projects to its end state. \<close>

lemma proj_zero:
  assumes wf: "wf_trace k \<tau>" and z: "\<forall>j. tr_dur \<tau> j = 0"
  shows "tr_total \<tau> = 0" "fst (proj_trace \<tau>) 0 = tr_fin \<tau>"
proof -
  have s0: "tr_start \<tau> j = 0" for j using z by (simp add: tr_start_def)
  have ne: "{j. enat j \<le> tr_len \<tau>} \<noteq> {}" by (auto intro!: exI[of _ 0] simp: zero_enat_def[symmetric])
  show "tr_total \<tau> = 0" using z s0 ne by (simp add: tr_total_def)
  then show "fst (proj_trace \<tau>) 0 = tr_fin \<tau>" by (simp add: proj_trace_def zero_ereal_def)
qed

lemma dproj_discrete: "dagree (dproj (ddiscrete P)) (discrete_SHP P)"
  unfolding dagree_def
proof (intro allI conjI impI)
  fix k \<omega>
  have z: "\<forall>j. tr_dur (dtr (ddiscrete P) k \<omega>) j = 0" by (simp add: ddiscrete.rep_eq)
  note pz = proj_zero[OF wf_dtr z]
  show "SHP_time (dproj (ddiscrete P)) k \<omega> = SHP_time (discrete_SHP P) k \<omega>"
    by (simp add: SHP_time_dproj pz(1))
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (dproj (ddiscrete P)) k \<omega>"
  then have "t = 0" by (simp add: SHP_time_dproj pz(1) zero_ereal_def)
  then show "SHP_process (dproj (ddiscrete P)) k t \<omega> = SHP_process (discrete_SHP P) k t \<omega>"
    by (simp add: SHP_process_dproj pz(2) fin_ddiscrete)
qed

lemma dproj_test: "dagree (dproj (dtest H)) (SHP_test H)"
  unfolding dagree_def SHP_test_def
proof (intro allI conjI impI)
  fix k \<omega>
  have z: "\<forall>j. tr_dur (dtr (dtest H) k \<omega>) j = 0" by (simp add: dtest.rep_eq)
  note pz = proj_zero[OF wf_dtr z]
  show "SHP_time (dproj (dtest H)) k \<omega> = SHP_time (discrete_SHP (\<lambda>x \<omega>. if H x then Some x else None)) k \<omega>"
    by (simp add: SHP_time_dproj pz(1))
  fix t :: real
  assume "0 \<le> t" "ereal t \<le> SHP_time (dproj (dtest H)) k \<omega>"
  then have "t = 0" by (simp add: SHP_time_dproj pz(1) zero_ereal_def)
  then show "SHP_process (dproj (dtest H)) k t \<omega> = SHP_process (discrete_SHP (\<lambda>x \<omega>. if H x then Some x else None)) k t \<omega>"
    by (simp add: SHP_process_dproj pz(2) fin_dtest)
qed

lemma dproj_dflow: "SHP_starts \<alpha> \<Longrightarrow> dagree (dproj (dflow \<alpha>)) \<alpha>"
  unfolding dagree_def
proof (intro allI conjI impI)
  assume st: "SHP_starts \<alpha>"
  fix k \<omega>
  have p0: "SHP_process \<alpha> k 0 \<omega> = Some k" using st by (simp add: SHP_starts_def)
  have tr: "dtr (dflow \<alpha>) k \<omega> = Trace (\<lambda>j s. if j = 0 then SHP_process \<alpha> k s \<omega> else None)
              (\<lambda>j. if j = 0 then SHP_time \<alpha> k \<omega> else 0) 0
              (if SHP_time \<alpha> k \<omega> = \<infinity> then None
               else SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>)"
    using p0 by (simp add: dflow.rep_eq flow_trace_def)
  have tot: "tr_total (dtr (dflow \<alpha>) k \<omega>) = SHP_time \<alpha> k \<omega>"
    by (subst tr_total_fin[OF wf_dtr[of k "dflow \<alpha>" \<omega>], of 0]) (simp_all add: tr zero_enat_def[symmetric])
  show "SHP_time (dproj (dflow \<alpha>)) k \<omega> = SHP_time \<alpha> k \<omega>" by (simp add: SHP_time_dproj tot)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (dproj (dflow \<alpha>)) k \<omega>"
  have tT: "ereal t \<le> SHP_time \<alpha> k \<omega>" using t(2) by (simp add: SHP_time_dproj tot)
  show "SHP_process (dproj (dflow \<alpha>)) k t \<omega> = SHP_process \<alpha> k t \<omega>"
  proof (cases "ereal t = SHP_time \<alpha> k \<omega>")
    case True
    then have Teq: "SHP_time \<alpha> k \<omega> = ereal t" by simp
    have eqt: "ereal t = tr_total (dtr (dflow \<alpha>) k \<omega>)" using tot Teq by simp
    have fin: "tr_fin (dtr (dflow \<alpha>) k \<omega>) = SHP_process \<alpha> k t \<omega>" by (simp add: tr Teq)
    show ?thesis by (simp add: SHP_process_dproj proj_trace_def eqt[symmetric] fin)
  next
    case False
    have la: "tr_last_at (dtr (dflow \<alpha>) k \<omega>) t j \<longleftrightarrow> j = 0" for j
      using t(1) by (auto simp: tr tr_last_at_def zero_enat_def)
    have the: "(THE j. tr_last_at (dtr (dflow \<alpha>) k \<omega>) t j) = 0" unfolding la by simp
    have ne: "ereal t \<noteq> tr_total (dtr (dflow \<alpha>) k \<omega>)" using False tot by simp
    have ex: "\<exists>j. tr_last_at (dtr (dflow \<alpha>) k \<omega>) t j" using la by blast
    have sg: "tr_seg (dtr (dflow \<alpha>) k \<omega>) 0 s = SHP_process \<alpha> k s \<omega>" for s by (simp add: tr)
    show ?thesis using ne ex by (simp add: SHP_process_dproj proj_trace_def the sg)
  qed
qed

subsection \<open> Projection of sequential composition \<close>

text \<open> If the first run ends in k' with last index n, the composite agrees with it up to index
  n + 1 and then continues with the second run, shifted by n + 1 segments and by the total
  duration T of the first run. \<close>

lemma seq_trace_fields:
  assumes "wf_trace k \<tau>" "tr_fin \<tau> = Some k'" "tr_len \<tau> = enat n"
  shows "tr_seg (seq_trace \<tau> R) j = (if j \<le> n then tr_seg \<tau> j else tr_seg (R k') (j - Suc n))"
    "tr_dur (seq_trace \<tau> R) j = (if j \<le> n then tr_dur \<tau> j else tr_dur (R k') (j - Suc n))"
    "tr_len (seq_trace \<tau> R) = enat (Suc n) + tr_len (R k')"
    "tr_fin (seq_trace \<tau> R) = tr_fin (R k')"
proof -
  from seq_trace_Some[OF assms(1,2), of R] obtain n' where n': "tr_len \<tau> = enat n'"
    and eq: "seq_trace \<tau> R = Trace (\<lambda>j. if j \<le> n' then tr_seg \<tau> j else tr_seg (R k') (j - Suc n'))
          (\<lambda>j. if j \<le> n' then tr_dur \<tau> j else tr_dur (R k') (j - Suc n'))
          (enat (Suc n') + tr_len (R k')) (tr_fin (R k'))" by blast
  have "n' = n" using n' assms(3) by simp
  then show "tr_seg (seq_trace \<tau> R) j = (if j \<le> n then tr_seg \<tau> j else tr_seg (R k') (j - Suc n))"
    "tr_dur (seq_trace \<tau> R) j = (if j \<le> n then tr_dur \<tau> j else tr_dur (R k') (j - Suc n))"
    "tr_len (seq_trace \<tau> R) = enat (Suc n) + tr_len (R k')"
    "tr_fin (seq_trace \<tau> R) = tr_fin (R k')" using eq by simp_all
qed

lemma seq_start_le:
  assumes "wf_trace k \<tau>" "tr_fin \<tau> = Some k'" "tr_len \<tau> = enat n" "j \<le> Suc n"
  shows "tr_start (seq_trace \<tau> R) j = tr_start \<tau> j"
  unfolding tr_start_def using seq_trace_fields(2)[OF assms(1-3)] assms(4)
  by (intro sum.cong) auto

lemma seq_start_shift:
  assumes "wf_trace k \<tau>" "tr_fin \<tau> = Some k'" "tr_len \<tau> = enat n"
  shows "tr_start (seq_trace \<tau> R) (Suc n + i) = tr_total \<tau> + tr_start (R k') i"
proof (induction i)
  case 0
  have "tr_start (seq_trace \<tau> R) (Suc n) = tr_start \<tau> (Suc n)" by (rule seq_start_le[OF assms]) simp
  then show ?case by (simp add: tr_total_fin[OF assms(1,3)] tr_start_Suc)
next
  case (Suc i)
  have "tr_start (seq_trace \<tau> R) (Suc n + Suc i) = tr_start (seq_trace \<tau> R) (Suc n + i) + tr_dur (seq_trace \<tau> R) (Suc n + i)"
    by (simp add: tr_start_Suc)
  also have "\<dots> = tr_total \<tau> + tr_start (R k') i + tr_dur (R k') i"
    using Suc seq_trace_fields(2)[OF assms] by simp
  also have "\<dots> = tr_total \<tau> + tr_start (R k') (Suc i)" by (simp add: tr_start_Suc add.assoc)
  finally show ?case .
qed

lemma seq_start_shift2:
  assumes "wf_trace k \<tau>" "tr_fin \<tau> = Some k'" "tr_len \<tau> = enat n"
  shows "tr_start (seq_trace \<tau> R) (Suc (n + i)) = tr_total \<tau> + tr_start (R k') i"
  using seq_start_shift[OF assms, of R i] by simp

lemma seq_total:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')"
  shows "tr_total (seq_trace \<tau> R) = tr_total \<tau> + tr_total (R k')"
proof -
  have wf': "wf_trace k (seq_trace \<tau> R)" by (rule wf_seq_trace[OF wf wR])
  have T0: "0 \<le> tr_total \<tau>" by (rule tr_total_nonneg[OF wf])
  have T1: "0 \<le> tr_total (R k')" by (rule tr_total_nonneg[OF wR])
  have pos: "enat (Suc n + i) \<le> tr_len (seq_trace \<tau> R) \<longleftrightarrow> enat i \<le> tr_len (R k')" for i
    unfolding seq_trace_fields(3)[OF wf fin n] by (cases "tr_len (R k')") auto
  have trm: "tr_start (seq_trace \<tau> R) (Suc n + i) + tr_dur (seq_trace \<tau> R) (Suc n + i) =
      tr_total \<tau> + (tr_start (R k') i + tr_dur (R k') i)" for i
    by (subst seq_start_shift[OF wf fin n]) (simp add: seq_trace_fields(2)[OF wf fin n] add.assoc)
  show ?thesis
  proof (rule antisym)
    show "tr_total (seq_trace \<tau> R) \<le> tr_total \<tau> + tr_total (R k')"
      unfolding tr_total_def[of "seq_trace \<tau> R"]
    proof (rule SUP_least)
      fix j assume "j \<in> {j. enat j \<le> tr_len (seq_trace \<tau> R)}"
      then have j: "enat j \<le> tr_len (seq_trace \<tau> R)" by simp
      show "tr_start (seq_trace \<tau> R) j + tr_dur (seq_trace \<tau> R) j \<le> tr_total \<tau> + tr_total (R k')"
      proof (cases "j \<le> n")
        case True
        have "tr_start (seq_trace \<tau> R) j + tr_dur (seq_trace \<tau> R) j = tr_start \<tau> j + tr_dur \<tau> j"
          using True seq_start_le[OF wf fin n, of j R] seq_trace_fields(2)[OF wf fin n] by simp
        also have "\<dots> \<le> tr_total \<tau>" by (rule tr_total_ge[OF wf]) (simp add: n True)
        also have "\<dots> \<le> tr_total \<tau> + tr_total (R k')" using T1 by (simp add: add_increasing2)
        finally show ?thesis .
      next
        case False
        then obtain i where i: "j = Suc n + i" by (metis Suc_le_eq le_Suc_ex nat_le_linear not_less_eq_eq)
        have "enat i \<le> tr_len (R k')" using j i pos by simp
        then have "tr_start (R k') i + tr_dur (R k') i \<le> tr_total (R k')" by (rule tr_total_ge[OF wR])
        then show ?thesis unfolding i trm by (rule add_left_mono)
      qed
    qed
    have ne: "{i. enat i \<le> tr_len (R k')} \<noteq> {}" by (auto intro!: exI[of _ 0] simp: zero_enat_def[symmetric])
    have "tr_total \<tau> + tr_total (R k') = (\<Squnion>i\<in>{i. enat i \<le> tr_len (R k')}. tr_total \<tau> + (tr_start (R k') i + tr_dur (R k') i))"
      unfolding tr_total_def[of "R k'"] by (rule SUP_ereal_add_right[symmetric]) (use ne T0 in auto)
    also have "\<dots> \<le> tr_total (seq_trace \<tau> R)"
    proof (rule SUP_least)
      fix i assume "i \<in> {i. enat i \<le> tr_len (R k')}"
      then have "enat (Suc n + i) \<le> tr_len (seq_trace \<tau> R)" using pos by simp
      from tr_total_ge[OF wf' this] show "tr_total \<tau> + (tr_start (R k') i + tr_dur (R k') i) \<le> tr_total (seq_trace \<tau> R)"
        unfolding trm .
    qed
    finally show "tr_total \<tau> + tr_total (R k') \<le> tr_total (seq_trace \<tau> R)" .
  qed
qed

lemma ereal_add_le_iff_real: "0 \<le> x \<Longrightarrow> ereal r + x \<le> ereal t \<longleftrightarrow> x \<le> ereal (t - r)"
  by (cases x) auto

text \<open> Before the end of the first run the composite has the same last segments. \<close>

lemma seq_last_at_lt:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and t: "ereal t < tr_total \<tau>"
  shows "tr_last_at (seq_trace \<tau> R) t = tr_last_at \<tau> t"
proof -
  have wf': "wf_trace k (seq_trace \<tau> R)" by (rule wf_seq_trace[OF wf wR])
  have d': "\<forall>j. 0 \<le> tr_dur (seq_trace \<tau> R) j" using wf' unfolding wf_trace_def by blast
  have T: "tr_start (seq_trace \<tau> R) (Suc n) = tr_total \<tau>"
    using seq_start_le[OF wf fin n, of "Suc n" R] by (simp add: tr_total_fin[OF wf n] tr_start_Suc)
  have big: "i \<le> n" if "tr_start (seq_trace \<tau> R) i \<le> ereal t" for i
  proof (rule ccontr)
    assume "\<not> i \<le> n"
    then have "tr_start (seq_trace \<tau> R) (Suc n) \<le> tr_start (seq_trace \<tau> R) i"
      by (intro tr_start_mono[OF d']) simp
    then have "tr_total \<tau> \<le> ereal t" using T that by (metis order_trans)
    with t show False by (simp add: not_le[symmetric])
  qed
  have lenle: "i \<le> n \<Longrightarrow> enat i \<le> tr_len (seq_trace \<tau> R)" for i
    unfolding seq_trace_fields(3)[OF wf fin n] by (cases "tr_len (R k')") auto
  have ss: "i \<le> n \<Longrightarrow> tr_start (seq_trace \<tau> R) i = tr_start \<tau> i" for i
    by (rule seq_start_le[OF wf fin n]) simp
  show ?thesis
  proof (intro ext iffI)
    fix j assume L: "tr_last_at (seq_trace \<tau> R) t j"
    then have sj: "tr_start (seq_trace \<tau> R) j \<le> ereal t" unfolding tr_last_at_def by blast
    have jn: "j \<le> n" by (rule big[OF sj])
    have mx: "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "\<And>i. enat i \<le> tr_len \<tau> \<Longrightarrow> tr_start \<tau> i \<le> ereal t \<Longrightarrow> i \<le> j"
    proof -
      fix i assume a: "enat i \<le> tr_len \<tau>" and b: "tr_start \<tau> i \<le> ereal t"
      have in': "i \<le> n" using a n by simp
      show "i \<le> j" by (rule mx[OF lenle[OF in']]) (use b ss[OF in'] in simp)
    qed
    then show "tr_last_at \<tau> t j"
      using jn sj ss[OF jn] unfolding tr_last_at_def by (simp add: n)
  next
    fix j assume L: "tr_last_at \<tau> t j"
    then have jn: "j \<le> n" and sj: "tr_start \<tau> j \<le> ereal t" unfolding tr_last_at_def by (simp_all add: n)
    have mx: "\<And>i. enat i \<le> tr_len \<tau> \<Longrightarrow> tr_start \<tau> i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
    proof -
      fix i assume a: "enat i \<le> tr_len (seq_trace \<tau> R)" and b: "tr_start (seq_trace \<tau> R) i \<le> ereal t"
      have in': "i \<le> n" by (rule big[OF b])
      show "i \<le> j" by (rule mx) (use in' n b ss[OF in'] in simp_all)
    qed
    then show "tr_last_at (seq_trace \<tau> R) t j"
      using jn sj ss[OF jn] lenle[OF jn] unfolding tr_last_at_def by simp
  qed
qed

text \<open> From the end of the first run on, the last segments of the composite are those of the
  second run, shifted. \<close>

lemma seq_last_at_ge:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and T: "tr_total \<tau> = ereal r" and rt: "r \<le> t"
  shows "tr_last_at (seq_trace \<tau> R) t j \<longleftrightarrow> (\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i)"
proof -
  have wf': "wf_trace k (seq_trace \<tau> R)" by (rule wf_seq_trace[OF wf wR])
  have dR: "\<forall>j. 0 \<le> tr_dur (R k') j" using wR[of k'] unfolding wf_trace_def by blast
  have pos: "enat (Suc n + i) \<le> tr_len (seq_trace \<tau> R) \<longleftrightarrow> enat i \<le> tr_len (R k')" for i
    unfolding seq_trace_fields(3)[OF wf fin n] by (cases "tr_len (R k')") auto
  have st: "tr_start (seq_trace \<tau> R) (Suc n + i) \<le> ereal t \<longleftrightarrow> tr_start (R k') i \<le> ereal (t - r)" for i
    by (subst seq_start_shift[OF wf fin n]) (simp add: T ereal_add_le_iff_real tr_start_nonneg[OF dR])
  have sn: "enat (Suc n) \<le> tr_len (seq_trace \<tau> R)" using pos[of 0] by (simp add: zero_enat_def[symmetric])
  have sns: "tr_start (seq_trace \<tau> R) (Suc n) \<le> ereal t"
  proof -
    have "tr_start (seq_trace \<tau> R) (Suc n) = tr_total \<tau>"
      using seq_start_le[OF wf fin n, of "Suc n" R] by (simp add: tr_total_fin[OF wf n] tr_start_Suc)
    then show ?thesis using T rt by simp
  qed
  show ?thesis
  proof
    assume L: "tr_last_at (seq_trace \<tau> R) t j"
    have mx: "\<And>i. enat i \<le> tr_len (seq_trace \<tau> R) \<Longrightarrow> tr_start (seq_trace \<tau> R) i \<le> ereal t \<Longrightarrow> i \<le> j"
      using L unfolding tr_last_at_def by blast
    have "Suc n \<le> j" by (rule mx[OF sn sns])
    then obtain i where i: "j = Suc n + i" by (auto dest: le_Suc_ex)
    have "tr_last_at (R k') (t - r) i"
      unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat i \<le> tr_len (R k')" using L i pos unfolding tr_last_at_def by blast
      show "tr_start (R k') i \<le> ereal (t - r)" using L i st unfolding tr_last_at_def by blast
      fix i' assume a: "enat i' \<le> tr_len (R k')" and b: "tr_start (R k') i' \<le> ereal (t - r)"
      have "Suc n + i' \<le> j" by (rule mx) (use a b pos st in simp_all)
      then show "i' \<le> i" using i by simp
    qed
    then show "\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i" using i by blast
  next
    assume "\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i"
    then obtain i where i: "j = Suc n + i" and L: "tr_last_at (R k') (t - r) i" by blast
    have mx: "\<And>i'. enat i' \<le> tr_len (R k') \<Longrightarrow> tr_start (R k') i' \<le> ereal (t - r) \<Longrightarrow> i' \<le> i"
      using L unfolding tr_last_at_def by blast
    show "tr_last_at (seq_trace \<tau> R) t j"
      unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len (seq_trace \<tau> R)" using L i pos unfolding tr_last_at_def by blast
      show "tr_start (seq_trace \<tau> R) j \<le> ereal t" using L i st unfolding tr_last_at_def by blast
      fix i' assume a: "enat i' \<le> tr_len (seq_trace \<tau> R)" and b: "tr_start (seq_trace \<tau> R) i' \<le> ereal t"
      show "i' \<le> j"
      proof (cases "i' \<le> n")
        case True
        then show ?thesis using i by simp
      next
        case False
        then obtain i'' where i'': "i' = Suc n + i''" by (metis Suc_le_eq le_Suc_ex nat_le_linear not_less_eq_eq)
        have "i'' \<le> i" by (rule mx) (use a b pos st i'' in simp_all)
        then show ?thesis using i i'' by simp
      qed
    qed
  qed
qed

lemma proj_none:
  assumes "ereal t \<noteq> tr_total \<tau>" "\<not> Ex (tr_last_at \<tau> t)"
  shows "fst (proj_trace \<tau>) t = None"
  using assms unfolding proj_trace_def fst_conv
  by (simp only: if_not_P[of "ereal t = tr_total \<tau>"] if_not_P[of "Ex (tr_last_at \<tau> t)"] if_False)

lemma proj_seq_lt:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and t: "0 \<le> t" "ereal t < tr_total \<tau>"
  shows "fst (proj_trace (seq_trace \<tau> R)) t = fst (proj_trace \<tau>) t"
proof -
  have la: "tr_last_at (seq_trace \<tau> R) t = tr_last_at \<tau> t" by (rule seq_last_at_lt[OF assms(1-4) t(2)])
  have tot: "tr_total \<tau> \<le> tr_total (seq_trace \<tau> R)"
    by (simp add: seq_total[OF wf fin n wR] add_increasing2 tr_total_nonneg[OF wR])
  have ne1: "ereal t \<noteq> tr_total \<tau>" using t(2) by simp
  have ne2: "ereal t \<noteq> tr_total (seq_trace \<tau> R)" using t(2) tot by (metis leD)
  show ?thesis
  proof (cases "\<exists>j. tr_last_at \<tau> t j")
    case True
    then obtain j where L: "tr_last_at \<tau> t j" by blast
    have jn: "j \<le> n" using L unfolding tr_last_at_def by (simp add: n)
    have ss: "tr_start (seq_trace \<tau> R) j = tr_start \<tau> j" by (rule seq_start_le[OF wf fin n]) (rule le_SucI[OF jn])
    have uniq: "tr_last_at \<tau> t i \<Longrightarrow> i = j" for i
      using L unfolding tr_last_at_def by (meson antisym)
    have the: "The (tr_last_at \<tau> t) = j" by (rule the_equality[of "tr_last_at \<tau> t" j, OF L uniq])
    show ?thesis
      using ne1 ne2 True L jn la ss seq_trace_fields(1)[OF wf fin n]
      by (simp add: proj_trace_def the)
  next
    case False
    then have nex: "\<not> Ex (tr_last_at \<tau> t)" by blast
    have nex': "\<not> Ex (tr_last_at (seq_trace \<tau> R) t)" using nex la by simp
    have "fst (proj_trace \<tau>) t = None" "fst (proj_trace (seq_trace \<tau> R)) t = None"
      using ne1 ne2 nex nex' unfolding proj_trace_def fst_conv
      by (simp_all only: if_not_P[of "ereal t = tr_total \<tau>"] if_not_P[of "Ex (tr_last_at \<tau> t)"]
          if_not_P[of "ereal t = tr_total (seq_trace \<tau> R)"] if_not_P[of "Ex (tr_last_at (seq_trace \<tau> R) t)"] if_False)
    then show ?thesis by simp
  qed
qed

lemma proj_seq_ge:
  assumes wf: "wf_trace k \<tau>" and fin: "tr_fin \<tau> = Some k'" and n: "tr_len \<tau> = enat n"
    and wR: "\<And>k'. wf_trace k' (R k')" and T: "tr_total \<tau> = ereal r" and rt: "r \<le> t"
  shows "fst (proj_trace (seq_trace \<tau> R)) t = fst (proj_trace (R k')) (t - r)"
proof -
  have dR: "\<forall>j. 0 \<le> tr_dur (R k') j" using wR[of k'] unfolding wf_trace_def by blast
  have tt: "tr_total (seq_trace \<tau> R) = ereal r + tr_total (R k')"
    by (simp add: seq_total[OF wf fin n wR] T)
  have eqiff: "ereal t = tr_total (seq_trace \<tau> R) \<longleftrightarrow> ereal (t - r) = tr_total (R k')"
  proof (cases "tr_total (R k')")
    case (real a)
    then show ?thesis using tt by auto
  next
    case PInf
    then show ?thesis using tt by simp
  next
    case MInf
    then show ?thesis using tr_total_nonneg[OF wR[of k']] by simp
  qed
  have la: "\<And>j. tr_last_at (seq_trace \<tau> R) t j \<longleftrightarrow> (\<exists>i. j = Suc n + i \<and> tr_last_at (R k') (t - r) i)"
    by (rule seq_last_at_ge[OF assms])
  show ?thesis
  proof (cases "ereal (t - r) = tr_total (R k')")
    case True
    then show ?thesis using eqiff seq_trace_fields(4)[OF wf fin n] by (simp add: proj_trace_def)
  next
    case False note nf = this
    then have ne: "ereal t \<noteq> tr_total (seq_trace \<tau> R)" using eqiff by simp
    show ?thesis
    proof (cases "\<exists>i. tr_last_at (R k') (t - r) i")
      case True
      then obtain i where L: "tr_last_at (R k') (t - r) i" by blast
      have Lj: "tr_last_at (seq_trace \<tau> R) t (Suc n + i)" using la L by blast
      have uniq: "tr_last_at (R k') (t - r) i' \<Longrightarrow> i' = i" for i'
        using L unfolding tr_last_at_def by (meson antisym)
      have uniq2: "tr_last_at (seq_trace \<tau> R) t j \<Longrightarrow> j = Suc n + i" for j
        using la uniq by blast
      have the1: "The (tr_last_at (seq_trace \<tau> R) t) = Suc n + i"
        by (rule the_equality[of "tr_last_at (seq_trace \<tau> R) t" "Suc n + i", OF Lj uniq2])
      have the2: "The (tr_last_at (R k') (t - r)) = i"
        by (rule the_equality[of "tr_last_at (R k') (t - r)" i, OF L uniq])
      have sti: "tr_start (R k') i \<le> ereal (t - r)" using L unfolding tr_last_at_def by blast
      obtain a where a: "tr_start (R k') i = ereal a" using sti tr_start_nonneg[OF dR, of i]
        by (cases "tr_start (R k') i") auto
      have e1: "fst (proj_trace (seq_trace \<tau> R)) t =
          tr_seg (seq_trace \<tau> R) (Suc n + i) (t - real_of_ereal (tr_start (seq_trace \<tau> R) (Suc n + i)))"
      proof -
        have exj: "Ex (tr_last_at (seq_trace \<tau> R) t)" using Lj by (rule exI)
        have "\<not> (ereal t = tr_total (seq_trace \<tau> R))" using ne by simp
        then show ?thesis unfolding proj_trace_def fst_conv
          by (simp only: if_not_P if_P[OF exj] the1 if_False)
      qed
      have e2: "fst (proj_trace (R k')) (t - r) = tr_seg (R k') i (t - r - real_of_ereal (tr_start (R k') i))"
      proof -
        have exj: "Ex (tr_last_at (R k') (t - r))" using L by (rule exI)
        have "\<not> (ereal (t - r) = tr_total (R k'))" using nf by simp
        then show ?thesis unfolding proj_trace_def fst_conv
          by (simp only: if_not_P if_P[OF exj] the2 if_False)
      qed
      have e3: "tr_start (seq_trace \<tau> R) (Suc n + i) = ereal (r + a)"
        by (subst seq_start_shift[OF wf fin n]) (simp add: T a)
      have e4: "\<And>s. tr_seg (seq_trace \<tau> R) (Suc n + i) s = tr_seg (R k') i s"
        by (simp add: seq_trace_fields(1)[OF wf fin n] del: add_Suc)
      show ?thesis unfolding e1 e2 e3 e4 by (simp add: a algebra_simps)
    next
      case False
      then have "\<not> Ex (tr_last_at (seq_trace \<tau> R) t)" using la by blast
      moreover have "\<not> Ex (tr_last_at (R k') (t - r))" using False by blast
      ultimately show ?thesis using nf ne by (simp add: proj_none)
    qed
  qed
qed

lemma ereal_PInf_add_nonneg: "0 \<le> x \<Longrightarrow> (\<infinity> :: ereal) + x = \<infinity>"
  by (cases x) auto

text \<open> The projection of a composition, in the form of the definition of the composition of
  the time-only semantics. \<close>

lemma proj_seq_trace:
  assumes wf: "wf_trace k \<tau>" and wR: "\<And>k'. wf_trace k' (R k')"
  shows "tr_total (seq_trace \<tau> R) = tr_total \<tau> +
      (case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> 0 | Some k' \<Rightarrow> tr_total (R k'))"
    "\<And>t. 0 \<le> t \<Longrightarrow> ereal t \<le> tr_total (seq_trace \<tau> R) \<Longrightarrow>
      fst (proj_trace (seq_trace \<tau> R)) t =
      (if ereal t < tr_total \<tau> then fst (proj_trace \<tau>) t
       else case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> None
            | Some k' \<Rightarrow> fst (proj_trace (R k')) (t - real_of_ereal (tr_total \<tau>)))"
proof -
  have T0: "0 \<le> tr_total \<tau>" by (rule tr_total_nonneg[OF wf])
  have x0: "0 \<le> (case fst (proj_trace \<tau>) s of None \<Rightarrow> (0 :: ereal) | Some k' \<Rightarrow> tr_total (R k'))" for s
    by (cases "fst (proj_trace \<tau>) s") (auto simp: tr_total_nonneg[OF wR])
  show "tr_total (seq_trace \<tau> R) = tr_total \<tau> +
      (case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> 0 | Some k' \<Rightarrow> tr_total (R k'))"
  proof (cases "tr_fin \<tau>")
    case None
    then have s: "seq_trace \<tau> R = \<tau>" by (simp add: seq_trace_def)
    show ?thesis
    proof (cases "tr_total \<tau>")
      case (real r)
      then show ?thesis using None s by (simp add: proj_trace_def)
    next
      case PInf
      then show ?thesis using s ereal_PInf_add_nonneg[OF x0] by simp
    next
      case MInf
      then show ?thesis using T0 by simp
    qed
  next
    case (Some k')
    from wf have "\<exists>n. tr_len \<tau> = enat n" using Some unfolding wf_trace_def by blast
    then obtain n where n: "tr_len \<tau> = enat n" by blast
    show ?thesis
    proof (cases "tr_total \<tau>")
      case (real r)
      then show ?thesis using seq_total[OF wf Some n wR] Some by (simp add: proj_trace_def)
    next
      case PInf
      then show ?thesis using seq_total[OF wf Some n wR] ereal_PInf_add_nonneg[OF x0] by simp
    next
      case MInf
      then show ?thesis using T0 by simp
    qed
  qed
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> tr_total (seq_trace \<tau> R)"
  show "fst (proj_trace (seq_trace \<tau> R)) t =
      (if ereal t < tr_total \<tau> then fst (proj_trace \<tau>) t
       else case fst (proj_trace \<tau>) (real_of_ereal (tr_total \<tau>)) of None \<Rightarrow> None
            | Some k' \<Rightarrow> fst (proj_trace (R k')) (t - real_of_ereal (tr_total \<tau>)))"
  proof (cases "tr_fin \<tau>")
    case None
    then have s: "seq_trace \<tau> R = \<tau>" by (simp add: seq_trace_def)
    show ?thesis
    proof (cases "ereal t < tr_total \<tau>")
      case True
      then show ?thesis using s by simp
    next
      case False
      then have "ereal t = tr_total \<tau>" using t s by simp
      then show ?thesis using False s None by (cases "tr_total \<tau>") (simp_all add: proj_trace_def)
    qed
  next
    case (Some k')
    from wf have "\<exists>n. tr_len \<tau> = enat n" using Some unfolding wf_trace_def by blast
    then obtain n where n: "tr_len \<tau> = enat n" by blast
    show ?thesis
    proof (cases "ereal t < tr_total \<tau>")
      case True
      then show ?thesis using proj_seq_lt[OF wf Some n wR t(1)] by simp
    next
      case False
      show ?thesis
      proof (cases "tr_total \<tau>")
        case (real r)
        have rt: "r \<le> t" using False real by simp
        have "fst (proj_trace \<tau>) r = Some k'" using Some real by (simp add: proj_trace_def)
        then show ?thesis using False real proj_seq_ge[OF wf Some n wR real rt] by simp
      next
        case PInf
        then show ?thesis using False by simp
      next
        case MInf
        then show ?thesis using T0 by simp
      qed
    qed
  qed
qed

lemma dproj_seq: "dagree (dproj (\<alpha> ;\<^sub>D \<beta>)) (dproj \<alpha> ; dproj \<beta>)"
  unfolding dagree_def
proof (intro allI conjI impI)
  fix k \<omega>
  have comp: "dtr (\<alpha> ;\<^sub>D \<beta>) k \<omega> = seq_trace (dtr \<alpha> k \<omega>) (\<lambda>k'. dtr \<beta> k' \<omega>)" by (simp add: dseq.rep_eq)
  note P = proj_seq_trace[OF wf_dtr[of k \<alpha> \<omega>] wf_dtr[of _ \<beta> \<omega>]]
  show "SHP_time (dproj (\<alpha> ;\<^sub>D \<beta>)) k \<omega> = SHP_time (dproj \<alpha> ; dproj \<beta>) k \<omega>"
    by (simp add: SHP_time_seq SHP_time_dproj SHP_process_dproj comp P(1) cong: option.case_cong)
  fix t :: real
  assume t: "0 \<le> t" "ereal t \<le> SHP_time (dproj (\<alpha> ;\<^sub>D \<beta>)) k \<omega>"
  then show "SHP_process (dproj (\<alpha> ;\<^sub>D \<beta>)) k t \<omega> = SHP_process (dproj \<alpha> ; dproj \<beta>) k t \<omega>"
    by (simp add: SHP_process_seq SHP_time_dproj SHP_process_dproj comp P(2) cong: option.case_cong)
qed

lemma dproj_cond: "dproj (dcond b \<alpha> \<beta>) = SHP_cond b (dproj \<alpha>) (dproj \<beta>)"
  by (rule dest_SHP_inject[THEN iffD1]) (auto simp: fun_eq_iff dproj_rep SHP_cond.rep_eq dcond.rep_eq)

subsection \<open> Projection of iteration \<close>

text \<open> A trace extends another if it has at least as many segments and the same ones. Below the
  total duration of the shorter trace, the two projections coincide. \<close>

definition tr_prefix :: "'s trace \<Rightarrow> 's trace \<Rightarrow> bool" where
"tr_prefix \<sigma> \<tau> \<longleftrightarrow> tr_len \<sigma> \<le> tr_len \<tau> \<and>
   (\<forall>j. enat j \<le> tr_len \<sigma> \<longrightarrow> tr_seg \<tau> j = tr_seg \<sigma> j \<and> tr_dur \<tau> j = tr_dur \<sigma> j)"

lemma tr_prefix_start:
  assumes "tr_prefix \<sigma> \<tau>" "enat j \<le> tr_len \<sigma>"
  shows "tr_start \<tau> j = tr_start \<sigma> j"
  unfolding tr_start_def
proof (rule sum.cong[OF refl])
  fix i assume i: "i \<in> {..<j}"
  then have "enat i \<le> tr_len \<sigma>" using assms(2) by (meson lessThan_iff enat_ord_simps(1) order.trans less_imp_le)
  then show "tr_dur \<tau> i = tr_dur \<sigma> i" using assms(1) unfolding tr_prefix_def by blast
qed

lemma tr_prefix_beyond:
  assumes ws: "wf_trace k \<sigma>" and wt: "wf_trace k' \<tau>" and pre: "tr_prefix \<sigma> \<tau>" and j: "\<not> enat j \<le> tr_len \<sigma>"
  shows "tr_total \<sigma> \<le> tr_start \<tau> j"
proof -
  have dt: "\<forall>j. 0 \<le> tr_dur \<tau> j" using wt unfolding wf_trace_def by blast
  obtain L where L: "tr_len \<sigma> = enat L" using j by (cases "tr_len \<sigma>") auto
  then have Lj: "Suc L \<le> j" using j by simp
  have l0: "enat L \<le> tr_len \<sigma>" using L by simp
  have "tr_total \<sigma> = tr_start \<sigma> L + tr_dur \<sigma> L" by (rule tr_total_fin[OF ws L])
  also have "\<dots> = tr_start \<tau> (Suc L)"
    using tr_prefix_start[OF pre l0] pre l0 unfolding tr_prefix_def by (simp add: tr_start_Suc)
  also have "\<dots> \<le> tr_start \<tau> j" by (rule tr_start_mono[OF dt Lj])
  finally show ?thesis .
qed

lemma tr_prefix_total:
  assumes ws: "wf_trace k \<sigma>" and wt: "wf_trace k' \<tau>" and pre: "tr_prefix \<sigma> \<tau>"
  shows "tr_total \<sigma> \<le> tr_total \<tau>"
  unfolding tr_total_def
proof (rule SUP_least)
  fix j assume "j \<in> {j. enat j \<le> tr_len \<sigma>}"
  then have j: "enat j \<le> tr_len \<sigma>" by simp
  have jt: "enat j \<le> tr_len \<tau>" using j pre unfolding tr_prefix_def by (meson order_trans)
  have "tr_start \<sigma> j + tr_dur \<sigma> j = tr_start \<tau> j + tr_dur \<tau> j"
    using tr_prefix_start[OF pre j] pre j unfolding tr_prefix_def by simp
  also have "\<dots> \<le> tr_total \<tau>" by (rule tr_total_ge[OF wt jt])
  finally show "tr_start \<sigma> j + tr_dur \<sigma> j \<le> (\<Squnion>j\<in>{j. enat j \<le> tr_len \<tau>}. tr_start \<tau> j + tr_dur \<tau> j)"
    unfolding tr_total_def[symmetric] .
qed

lemma proj_prefix:
  assumes ws: "wf_trace k \<sigma>" and wt: "wf_trace k' \<tau>" and pre: "tr_prefix \<sigma> \<tau>"
    and t: "0 \<le> t" "ereal t < tr_total \<sigma>"
  shows "fst (proj_trace \<tau>) t = fst (proj_trace \<sigma>) t"
proof -
  have lenP: "\<And>j. enat j \<le> tr_len \<sigma> \<Longrightarrow> tr_seg \<tau> j = tr_seg \<sigma> j \<and> tr_dur \<tau> j = tr_dur \<sigma> j"
    using pre unfolding tr_prefix_def by blast
  have lenle: "tr_len \<sigma> \<le> tr_len \<tau>" using pre unfolding tr_prefix_def by blast
  have st: "tr_total \<sigma> \<le> tr_total \<tau>" by (rule tr_prefix_total[OF ws wt pre])
  have ne1: "ereal t \<noteq> tr_total \<sigma>" using t(2) by simp
  have ne2: "ereal t \<noteq> tr_total \<tau>" using t(2) st by (metis order.strict_trans1 less_irrefl)
  have La: "tr_last_at \<tau> t j \<longleftrightarrow> tr_last_at \<sigma> t j" for j
  proof
    assume L: "tr_last_at \<tau> t j"
    have jl: "enat j \<le> tr_len \<sigma>"
    proof (rule ccontr)
      assume "\<not> enat j \<le> tr_len \<sigma>"
      from tr_prefix_beyond[OF ws wt pre this] L t(2) show False unfolding tr_last_at_def
        by (meson leD order_less_le_trans order_trans)
    qed
    show "tr_last_at \<sigma> t j" unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len \<sigma>" by (rule jl)
      show "tr_start \<sigma> j \<le> ereal t" using L tr_prefix_start[OF pre jl] unfolding tr_last_at_def by simp
      fix i assume i: "enat i \<le> tr_len \<sigma>" "tr_start \<sigma> i \<le> ereal t"
      have "enat i \<le> tr_len \<tau>" using i(1) lenle by (meson order_trans)
      moreover have "tr_start \<tau> i \<le> ereal t" using i(2) tr_prefix_start[OF pre i(1)] by simp
      ultimately show "i \<le> j" using L unfolding tr_last_at_def by blast
    qed
  next
    assume L: "tr_last_at \<sigma> t j"
    then have jl: "enat j \<le> tr_len \<sigma>" unfolding tr_last_at_def by blast
    show "tr_last_at \<tau> t j" unfolding tr_last_at_def
    proof (intro conjI allI impI)
      show "enat j \<le> tr_len \<tau>" using jl lenle by (meson order_trans)
      show "tr_start \<tau> j \<le> ereal t" using L tr_prefix_start[OF pre jl] unfolding tr_last_at_def by simp
      fix i assume i: "enat i \<le> tr_len \<tau>" "tr_start \<tau> i \<le> ereal t"
      have il: "enat i \<le> tr_len \<sigma>"
      proof (rule ccontr)
        assume "\<not> enat i \<le> tr_len \<sigma>"
        from tr_prefix_beyond[OF ws wt pre this] i(2) t(2) show False
          by (meson leD order_less_le_trans order_trans)
      qed
      show "i \<le> j" using L il i(2) tr_prefix_start[OF pre il] unfolding tr_last_at_def by simp
    qed
  qed
  have eqP: "tr_last_at \<tau> t = tr_last_at \<sigma> t" using La by (rule ext)
  show ?thesis
  proof (cases "\<exists>j. tr_last_at \<sigma> t j")
    case True
    then obtain j where L: "tr_last_at \<sigma> t j" by blast
    have uniq: "\<And>i. tr_last_at \<sigma> t i \<Longrightarrow> i = j" using L unfolding tr_last_at_def by (meson antisym)
    have the: "The (tr_last_at \<sigma> t) = j" by (rule the_equality[of "tr_last_at \<sigma> t" j, OF L uniq])
    have jl: "enat j \<le> tr_len \<sigma>" using L unfolding tr_last_at_def by blast
    show ?thesis using ne1 ne2 True eqP the lenP[OF jl] tr_prefix_start[OF pre jl]
      by (simp add: proj_trace_def)
  next
    case False
    then have F: "tr_last_at \<sigma> t = (\<lambda>_. False)" by (intro ext) blast
    show ?thesis using ne1 ne2 eqP F by (simp add: proj_trace_def)
  qed
qed

lemma dagree_eq: "dagree = SHP_agree"
  by (simp add: fun_eq_iff dagree_def SHP_agree_def)

lemma SHP_agree_sym: "SHP_agree \<alpha> \<beta> \<Longrightarrow> SHP_agree \<beta> \<alpha>"
  by (simp add: SHP_agree_def)

lemma dagree_pow: "dagree (dproj (dpow n \<alpha>)) (SHP_pow n (dproj \<alpha>))"
proof (induction n)
  case 0
  show ?case using dproj_test[of "\<lambda>_. True"] by simp
next
  case (Suc n)
  have a1: "SHP_agree (dproj (dpow n \<alpha> ;\<^sub>D \<alpha>)) (dproj (dpow n \<alpha>) ; dproj \<alpha>)"
    using dproj_seq[of "dpow n \<alpha>" \<alpha>] by (simp add: dagree_eq)
  have a2: "SHP_agree (dproj (dpow n \<alpha>) ; dproj \<alpha>) (SHP_pow n (dproj \<alpha>) ; dproj \<alpha>)"
    by (rule SHP_agree_seq[OF Suc.IH[unfolded dagree_eq] SHP_agree_refl])
  have a3: "SHP_agree (SHP_pow n (dproj \<alpha>) ; dproj \<alpha>) (SHP_pow (Suc n) (dproj \<alpha>))"
    by (rule SHP_agree_sym[OF SHP_pow_snoc])
  show ?case unfolding dagree_eq dpow.simps
    by (rule SHP_agree_trans[OF a1 SHP_agree_trans[OF a2 a3]])
qed

lemma pow_tr_prefix: "m \<le> n \<Longrightarrow> tr_prefix (dtr (dpow m \<alpha>) k \<omega>) (dtr (dpow n \<alpha>) k \<omega>)"
  unfolding tr_prefix_def using pow_prefix(1,2)[of m n _ \<alpha> k \<omega>] pow_prefix(3)[of m n 0 \<alpha> k \<omega>]
  by (metis zero_le enat_0)

lemma total_pow_mono: "m \<le> n \<Longrightarrow> tr_total (dtr (dpow m \<alpha>) k \<omega>) \<le> tr_total (dtr (dpow n \<alpha>) k \<omega>)"
  by (rule tr_prefix_total[OF wf_dtr wf_dtr pow_tr_prefix])

lemma enat_le_SUP: "enat j \<le> (\<Squnion>m. f m :: enat) \<Longrightarrow> \<exists>m. enat j \<le> f m"
proof (cases j)
  case 0
  then show ?thesis by (auto simp: zero_enat_def[symmetric])
next
  case (Suc i)
  assume "enat j \<le> (\<Squnion>m. f m)"
  then have "enat i < (\<Squnion>m. f m)"
    by (rule order_less_le_trans[rotated]) (use Suc in \<open>simp\<close>)
  then obtain m where "enat i < f m" by (auto simp: less_SUP_iff)
  then show ?thesis using Suc by (intro exI[of _ m]) (simp add: eSuc_enat[symmetric] ileI1)
qed

text \<open> Past the last iteration taken, the powers keep the total duration and do not end. \<close>

lemma pow_after_last:
  assumes N: "dlast \<alpha> k \<omega> N" and n: "N \<le> n"
  shows "tr_total (dtr (dpow n \<alpha>) k \<omega>) = tr_total (dtr (dpow N \<alpha>) k \<omega>)"
    "N < n \<Longrightarrow> tr_fin (dtr (dpow n \<alpha>) k \<omega>) = None"
proof -
  from N obtain k' where f: "tr_fin (dtr (dpow N \<alpha>) k \<omega>) = Some k'" and b: "dblocks \<alpha> k' \<omega>"
    unfolding dlast_def by blast
  obtain L where L: "tr_len (dtr (dpow N \<alpha>) k \<omega>) = enat L"
    using wf_dtr[of k "dpow N \<alpha>" \<omega>] f unfolding wf_trace_def by blast
  have z: "tr_total (dtr \<alpha> k' \<omega>) = 0"
    using b tr_total_fin[OF wf_dtr[of k' \<alpha> \<omega>], of 0] by (simp add: dblocks_def zero_enat_def zero_ereal_def)
  have key: "tr_total (dtr (dpow (N + i) \<alpha>) k \<omega>) = tr_total (dtr (dpow N \<alpha>) k \<omega>) \<and>
      (0 < i \<longrightarrow> tr_fin (dtr (dpow (N + i) \<alpha>) k \<omega>) = None)" for i
  proof (induction i)
    case 0
    then show ?case by simp
  next
    case (Suc i)
    show ?case
    proof (cases i)
      case 0
      have s1: "tr_total (dtr (dpow (Suc N) \<alpha>) k \<omega>) = tr_total (dtr (dpow N \<alpha>) k \<omega>) + tr_total (dtr \<alpha> k' \<omega>)"
        unfolding dtr_pow_Suc
        by (rule seq_total[where R="\<lambda>k'. dtr \<alpha> k' \<omega>", OF wf_dtr[of k "dpow N \<alpha>" \<omega>] f L wf_dtr])
      have f1: "tr_fin (dtr (dpow (Suc N) \<alpha>) k \<omega>) = None" using f b by (simp add: fin_dseq dblocks_def)
      show ?thesis using 0 s1 f1 z by simp
    next
      case (Suc j)
      have fn: "tr_fin (dtr (dpow (N + i) \<alpha>) k \<omega>) = None" using Suc.IH Suc by simp
      have "dtr (dpow (N + Suc i) \<alpha>) k \<omega> = dtr (dpow (N + i) \<alpha>) k \<omega>"
        unfolding add_Suc_right dtr_pow_Suc using fn by (simp add: seq_trace_def)
      then show ?thesis using Suc.IH fn Suc by simp
    qed
  qed
  obtain i where i: "n = N + i" using n by (auto dest: le_Suc_ex)
  show "tr_total (dtr (dpow n \<alpha>) k \<omega>) = tr_total (dtr (dpow N \<alpha>) k \<omega>)" using key[of i] i by simp
  assume "N < n"
  then show "tr_fin (dtr (dpow n \<alpha>) k \<omega>) = None" using key[of i] i by simp
qed

text \<open> If a power ends and the next power still ends at the same instant without a state, the
  body blocked there: this is where the hypothesis of the projection lemma enters. \<close>

lemma dlast_of_stuck:
  assumes hyp: "\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>"
    and f: "tr_fin (dtr (dpow n \<alpha>) k \<omega>) = Some k'" and fn: "tr_fin (dtr (dpow (Suc n) \<alpha>) k \<omega>) = None"
    and fin: "tr_total (dtr (dpow n \<alpha>) k \<omega>) \<noteq> \<infinity>"
    and tot: "tr_total (dtr (dpow (Suc n) \<alpha>) k \<omega>) \<le> tr_total (dtr (dpow n \<alpha>) k \<omega>)"
  shows "dlast \<alpha> k \<omega> n"
proof -
  obtain L where L: "tr_len (dtr (dpow n \<alpha>) k \<omega>) = enat L"
    using wf_dtr[of k "dpow n \<alpha>" \<omega>] f unfolding wf_trace_def by blast
  have s: "tr_total (dtr (dpow (Suc n) \<alpha>) k \<omega>) = tr_total (dtr (dpow n \<alpha>) k \<omega>) + tr_total (dtr \<alpha> k' \<omega>)"
    unfolding dtr_pow_Suc
    by (rule seq_total[where R="\<lambda>k'. dtr \<alpha> k' \<omega>", OF wf_dtr[of k "dpow n \<alpha>" \<omega>] f L wf_dtr])
  have x0: "0 \<le> tr_total (dtr \<alpha> k' \<omega>)" by (rule tr_total_nonneg[OF wf_dtr])
  have "tr_total (dtr \<alpha> k' \<omega>) = 0"
  proof (cases "tr_total (dtr (dpow n \<alpha>) k \<omega>)")
    case (real r)
    with s tot x0 show ?thesis
      by (cases "tr_total (dtr \<alpha> k' \<omega>)") (auto simp: zero_ereal_def)
  next
    case PInf
    then show ?thesis using fin by simp
  next
    case MInf
    then show ?thesis using tr_total_nonneg[OF wf_dtr[of k "dpow n \<alpha>" \<omega>]] by simp
  qed
  moreover have "tr_fin (dtr \<alpha> k' \<omega>) = None" using fn f by (simp add: fin_dseq)
  ultimately have "dblocks \<alpha> k' \<omega>" by (rule hyp[rotated])
  then show ?thesis using f unfolding dlast_def by blast
qed

lemma star_trace_prefix:
  assumes nl: "\<not> (\<exists>n. dlast \<alpha> k \<omega> n)"
  shows "tr_prefix (dtr (dpow m \<alpha>) k \<omega>) (star_trace \<alpha> k \<omega>)"
  unfolding tr_prefix_def
proof (intro conjI allI impI)
  have e: "star_trace \<alpha> k \<omega> = Trace
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)
          then tr_seg (dtr (dpow (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else (\<lambda>_. None))
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)
          then tr_dur (dtr (dpow (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else 0)
     (\<Squnion>m. tr_len (dtr (dpow m \<alpha>) k \<omega>)) None"
    using nl by (simp add: star_trace_def)
  show "tr_len (dtr (dpow m \<alpha>) k \<omega>) \<le> tr_len (star_trace \<alpha> k \<omega>)"
    unfolding e by simp (rule SUP_upper, simp)
  fix j assume j: "enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)"
  have ex: "\<exists>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" using j by blast
  define m0 where "m0 = (LEAST m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>))"
  have m0j: "enat j \<le> tr_len (dtr (dpow m0 \<alpha>) k \<omega>)" unfolding m0_def by (rule LeastI_ex[OF ex])
  have m0m: "m0 \<le> m" unfolding m0_def by (rule Least_le[of "\<lambda>m. enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)", OF j])
  show "tr_seg (star_trace \<alpha> k \<omega>) j = tr_seg (dtr (dpow m \<alpha>) k \<omega>) j"
    unfolding e using ex pow_prefix(1)[OF m0m m0j] by (simp add: m0_def[symmetric])
  show "tr_dur (star_trace \<alpha> k \<omega>) j = tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
    unfolding e using ex pow_prefix(2)[OF m0m m0j] by (simp add: m0_def[symmetric])
qed

lemma star_trace_total:
  assumes nl: "\<not> (\<exists>n. dlast \<alpha> k \<omega> n)"
  shows "tr_total (star_trace \<alpha> k \<omega>) = (\<Squnion>m. tr_total (dtr (dpow m \<alpha>) k \<omega>))"
proof (rule antisym)
  show "(\<Squnion>m. tr_total (dtr (dpow m \<alpha>) k \<omega>)) \<le> tr_total (star_trace \<alpha> k \<omega>)"
    by (rule SUP_least) (rule tr_prefix_total[OF wf_dtr wf_star_trace star_trace_prefix[OF nl]])
  show "tr_total (star_trace \<alpha> k \<omega>) \<le> (\<Squnion>m. tr_total (dtr (dpow m \<alpha>) k \<omega>))"
    unfolding tr_total_def[of "star_trace \<alpha> k \<omega>"]
  proof (rule SUP_least)
    fix j assume "j \<in> {j. enat j \<le> tr_len (star_trace \<alpha> k \<omega>)}"
    then have "enat j \<le> tr_len (star_trace \<alpha> k \<omega>)" by simp
    then have "enat j \<le> (\<Squnion>m. tr_len (dtr (dpow m \<alpha>) k \<omega>))" using nl by (simp add: star_trace_def)
    then obtain m where m: "enat j \<le> tr_len (dtr (dpow m \<alpha>) k \<omega>)" by (blast dest: enat_le_SUP)
    note pre = star_trace_prefix[OF nl, of m]
    have "tr_start (star_trace \<alpha> k \<omega>) j + tr_dur (star_trace \<alpha> k \<omega>) j =
        tr_start (dtr (dpow m \<alpha>) k \<omega>) j + tr_dur (dtr (dpow m \<alpha>) k \<omega>) j"
      using tr_prefix_start[OF pre m] pre m unfolding tr_prefix_def by simp
    also have "\<dots> \<le> tr_total (dtr (dpow m \<alpha>) k \<omega>)" by (rule tr_total_ge[OF wf_dtr m])
    also have "\<dots> \<le> (\<Squnion>m. tr_total (dtr (dpow m \<alpha>) k \<omega>))" by (rule SUP_upper) simp
    finally show "tr_start (star_trace \<alpha> k \<omega>) j + tr_dur (star_trace \<alpha> k \<omega>) j \<le> (\<Squnion>m. tr_total (dtr (dpow m \<alpha>) k \<omega>))" .
  qed
qed

lemma dproj_star:
  "(\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>) \<Longrightarrow>
   dagree (dproj (dstar \<alpha>)) (SHP_star (dproj \<alpha>))"
proof -
  assume hyp: "\<And>k \<omega>. tr_fin (dtr \<alpha> k \<omega>) = None \<Longrightarrow> tr_total (dtr \<alpha> k \<omega>) = 0 \<Longrightarrow> dblocks \<alpha> k \<omega>"
  show ?thesis unfolding dagree_def
  proof (intro allI)
    fix k \<omega>
    define \<tau> where "\<tau> n = dtr (dpow n \<alpha>) k \<omega>" for n
    define T where "T n = tr_total (\<tau> n)" for n
    define P where "P n t = fst (proj_trace (\<tau> n)) t" for n t
    define \<Lambda> where "\<Lambda> = star_trace \<alpha> k \<omega>"
    have wf\<tau>: "\<And>n. wf_trace k (\<tau> n)" by (simp add: \<tau>_def wf_dtr)
    have wf\<Lambda>: "wf_trace k \<Lambda>" by (simp add: \<Lambda>_def wf_star_trace)
    have monoT: "\<And>m n. m \<le> n \<Longrightarrow> T m \<le> T n" unfolding T_def \<tau>_def by (rule total_pow_mono)
    have eqT: "SHP_time (SHP_pow n (dproj \<alpha>)) k \<omega> = T n" for n
      using dagree_pow[of n \<alpha>] unfolding dagree_def by (simp add: SHP_time_dproj T_def \<tau>_def)
    have eqP: "0 \<le> t \<Longrightarrow> ereal t \<le> T n \<Longrightarrow> SHP_process (SHP_pow n (dproj \<alpha>)) k t \<omega> = P n t" for n t
      using dagree_pow[of n \<alpha>] unfolding dagree_def by (simp add: SHP_time_dproj SHP_process_dproj T_def P_def \<tau>_def)
    have LLeq: "\<And>t n. 0 \<le> t \<Longrightarrow> loop_last (dproj \<alpha>) k \<omega> t n \<longleftrightarrow>
        (ereal t \<le> T n \<and> P n t \<noteq> None \<and> ereal t \<le> T (Suc n) \<and> P (Suc n) t = None)"
      unfolding loop_last_def eqT by (auto simp: eqP simp del: SHP_pow.simps)
    have tfin: "\<And>n t. 0 \<le> t \<Longrightarrow> ereal t = T n \<Longrightarrow> P n t = tr_fin (\<tau> n)"
      by (simp add: P_def T_def proj_trace_def)
    have LLd: "\<And>t n. 0 \<le> t \<Longrightarrow> loop_last (dproj \<alpha>) k \<omega> t n \<Longrightarrow> \<not> ereal t < T (Suc n) \<Longrightarrow> dlast \<alpha> k \<omega> n"
    proof -
      fix t n assume t0: "0 \<le> t" and ll: "loop_last (dproj \<alpha>) k \<omega> t n" and nl: "\<not> ereal t < T (Suc n)"
      from ll[unfolded LLeq[OF t0]] have a: "ereal t \<le> T n" "P n t \<noteq> None" "ereal t \<le> T (Suc n)" "P (Suc n) t = None"
        by blast+
      have e1: "ereal t = T (Suc n)" using a(3) nl by simp
      have e0: "ereal t = T n" using a(1) monoT[of n "Suc n", simplified] e1 by (metis order_antisym)
      have f0: "tr_fin (\<tau> n) \<noteq> None" using a(2) tfin[OF t0 e0] by simp
      have f1: "tr_fin (\<tau> (Suc n)) = None" using a(4) tfin[OF t0 e1] by simp
      obtain k' where k': "tr_fin (\<tau> n) = Some k'" using f0 by blast
      have fin: "T n \<noteq> \<infinity>" by (simp add: e0[symmetric])
      show "dlast \<alpha> k \<omega> n"
        by (rule dlast_of_stuck[OF hyp, of n k \<omega> k'])
           (use k' f1 e0 e1 fin in \<open>simp_all add: \<tau>_def T_def\<close>)
    qed
    have star_eq: "SHP_process (SHP_star (dproj \<alpha>)) k t \<omega> =
        (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
         else if \<exists>n. loop_last (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last (dproj \<alpha>) k \<omega> t n) t
         else None)" if t0: "0 \<le> t" for t
    proof (cases "\<exists>n. ereal t < T n")
      case True
      define m where "m = (LEAST n. ereal t < T n)"
      have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
      have m2: "ereal t \<le> T m" by (rule less_imp_le[OF m1])
      show ?thesis using True by (simp add: SHP_process_star eqT m_def[symmetric] eqP[OF t0 m2])
    next
      case False
      show ?thesis
      proof (cases "\<exists>n. loop_last (dproj \<alpha>) k \<omega> t n")
        case True
        define m where "m = (LEAST n. loop_last (dproj \<alpha>) k \<omega> t n)"
        have m1: "loop_last (dproj \<alpha>) k \<omega> t m" unfolding m_def by (rule LeastI_ex[OF True])
        have m2: "ereal t \<le> T m" using m1 LLeq[OF t0] by blast
        show ?thesis using True False by (simp add: SHP_process_star eqT m_def[symmetric] eqP[OF t0 m2])
      next
        case F2: False
        have F3: "loop_last (dproj \<alpha>) k \<omega> t = (\<lambda>_. False)" using F2 by (intro ext) blast
        show ?thesis using False F3 by (simp add: SHP_process_star eqT)
      qed
    qed
    have main: "tr_total \<Lambda> = (\<Squnion>n. T n) \<and> (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> (\<Squnion>n. T n) \<longrightarrow>
        fst (proj_trace \<Lambda>) t =
        (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
         else if \<exists>n. loop_last (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last (dproj \<alpha>) k \<omega> t n) t
         else None))"
    proof (cases "\<exists>N. dlast \<alpha> k \<omega> N")
      case True
      define N where "N = (LEAST N. dlast \<alpha> k \<omega> N)"
      have N: "dlast \<alpha> k \<omega> N" unfolding N_def by (rule LeastI_ex[OF True])
      have Nle: "\<And>n. dlast \<alpha> k \<omega> n \<Longrightarrow> N \<le> n"
        unfolding N_def by (rule Least_le[of "\<lambda>n. dlast \<alpha> k \<omega> n"])
      have \<Lambda>N: "\<Lambda> = \<tau> N" using True by (simp add: \<Lambda>_def star_trace_def \<tau>_def N_def)
      have TNeq: "\<And>n. N \<le> n \<Longrightarrow> T n = T N"
        unfolding T_def \<tau>_def by (rule pow_after_last(1)[OF N])
      have TN: "\<And>n. T n \<le> T N"
        by (metis TNeq monoT linorder_le_cases order_refl)
      have SUP: "(\<Squnion>n. T n) = T N" by (rule antisym) (auto intro: SUP_least TN SUP_upper)
      obtain k' where k': "tr_fin (\<tau> N) = Some k'" using N unfolding dlast_def \<tau>_def by blast
      have fnone: "\<And>n. N < n \<Longrightarrow> tr_fin (\<tau> n) = None" using pow_after_last(2)[OF N] by (simp add: \<tau>_def less_imp_le)
      show ?thesis unfolding SUP
      proof (intro conjI allI impI)
        show "tr_total \<Lambda> = T N" by (simp add: \<Lambda>N T_def)
        fix t :: real assume t0: "0 \<le> t" and tle: "ereal t \<le> T N"
        show "fst (proj_trace \<Lambda>) t = (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
            else if \<exists>n. loop_last (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last (dproj \<alpha>) k \<omega> t n) t else None)"
        proof (cases "\<exists>n. ereal t < T n")
          case True
          define m where "m = (LEAST n. ereal t < T n)"
          have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
          have mN: "m \<le> N"
          proof -
            have "ereal t < T N" using m1 TN[of m] by simp
            then show ?thesis unfolding m_def by (rule Least_le[of "\<lambda>n. ereal t < T n"])
          qed
          have "fst (proj_trace (\<tau> N)) t = fst (proj_trace (\<tau> m)) t"
            by (rule proj_prefix[OF wf\<tau> wf\<tau> _ t0 m1[unfolded T_def]]) (simp add: \<tau>_def pow_tr_prefix[OF mN])
          then show ?thesis using True by (simp add: \<Lambda>N P_def m_def[symmetric])
        next
          case False
          then have eN: "ereal t = T N" using tle by (metis linorder_not_less order_antisym)
          have a1: "ereal t \<le> T N" using eN by simp
          have TS: "T (Suc N) = T N" by (rule TNeq) simp
          have llN: "loop_last (dproj \<alpha>) k \<omega> t N"
            unfolding LLeq[OF t0]
            using a1 TS eN tfin[OF t0 eN] tfin[OF t0 TS[symmetric, folded eN]] k' fnone[of "Suc N"] by simp
          have lleast: "(LEAST n. loop_last (dproj \<alpha>) k \<omega> t n) = N"
          proof (rule Least_equality[of "loop_last (dproj \<alpha>) k \<omega> t" N, OF llN])
            fix y assume ly: "loop_last (dproj \<alpha>) k \<omega> t y"
            have "\<not> ereal t < T (Suc y)" using False by blast
            then show "N \<le> y" by (rule Nle[OF LLd[OF t0 ly]])
          qed
          have ex: "\<exists>n. loop_last (dproj \<alpha>) k \<omega> t n" using llN by blast
          show ?thesis
            by (subst if_not_P[OF False], subst if_P[OF ex], subst lleast) (simp add: \<Lambda>N P_def)
        qed
      qed
    next
      case False
      have nl: "\<not> (\<exists>n. dlast \<alpha> k \<omega> n)" using False by blast
      have tot: "tr_total \<Lambda> = (\<Squnion>n. T n)" using star_trace_total[OF nl] by (simp add: \<Lambda>_def T_def \<tau>_def)
      have pre: "\<And>m. tr_prefix (\<tau> m) \<Lambda>" using star_trace_prefix[OF nl] by (simp add: \<Lambda>_def \<tau>_def)
      have fL: "tr_fin \<Lambda> = None" using nl by (simp add: \<Lambda>_def star_trace_def)
      show ?thesis
      proof (intro conjI allI impI)
        show "tr_total \<Lambda> = (\<Squnion>n. T n)" by (rule tot)
        fix t :: real assume t0: "0 \<le> t" and tle: "ereal t \<le> (\<Squnion>n. T n)"
        show "fst (proj_trace \<Lambda>) t = (if \<exists>n. ereal t < T n then P (LEAST n. ereal t < T n) t
            else if \<exists>n. loop_last (dproj \<alpha>) k \<omega> t n then P (LEAST n. loop_last (dproj \<alpha>) k \<omega> t n) t else None)"
        proof (cases "\<exists>n. ereal t < T n")
          case True
          define m where "m = (LEAST n. ereal t < T n)"
          have m1: "ereal t < T m" unfolding m_def by (rule LeastI_ex[OF True])
          have "fst (proj_trace \<Lambda>) t = fst (proj_trace (\<tau> m)) t"
            by (rule proj_prefix[OF wf\<tau> wf\<Lambda> pre t0 m1[unfolded T_def]])
          then show ?thesis using True by (simp add: P_def m_def[symmetric])
        next
          case F1: False
          then have "ereal t = (\<Squnion>n. T n)" using tle by (simp add: not_less SUP_least le_SUP_iff antisym)
          then have p: "fst (proj_trace \<Lambda>) t = None" using tot fL by (simp add: proj_trace_def)
          have nll: "\<not> (\<exists>n. loop_last (dproj \<alpha>) k \<omega> t n)"
            using LLd[OF t0] F1 nl by blast
          show ?thesis by (subst if_not_P[OF F1], subst if_not_P[OF nll]) (rule p)
        qed
      qed
    qed
    have "SHP_time (dproj (dstar \<alpha>)) k \<omega> = tr_total \<Lambda>" by (simp add: SHP_time_dproj dstar_rep \<Lambda>_def)
    moreover have "SHP_time (SHP_star (dproj \<alpha>)) k \<omega> = (\<Squnion>n. T n)" by (simp add: SHP_time_star eqT)
    ultimately show "SHP_time (dproj (dstar \<alpha>)) k \<omega> = SHP_time (SHP_star (dproj \<alpha>)) k \<omega> \<and>
      (\<forall>t. 0 \<le> t \<longrightarrow> ereal t \<le> SHP_time (dproj (dstar \<alpha>)) k \<omega> \<longrightarrow>
         SHP_process (dproj (dstar \<alpha>)) k t \<omega> = SHP_process (SHP_star (dproj \<alpha>)) k t \<omega>)"
      using main star_eq by (auto simp: SHP_process_dproj dstar_rep \<Lambda>_def[symmetric])
  qed
qed

text \<open> A state of the projection is a state of the trace. \<close>

lemma proj_states:
  assumes wf: "wf_trace k \<tau>" and t: "0 \<le> t" "ereal t \<le> tr_total \<tau>"
    and v: "fst (proj_trace \<tau>) t = Some v"
  shows "v \<in> tr_states \<tau>"
proof (cases "ereal t = tr_total \<tau>")
  case True
  then show ?thesis using v wf_trace_fin[OF wf] by (simp add: proj_trace_def)
next
  case False
  have d: "\<forall>j. 0 \<le> tr_dur \<tau> j" using wf unfolding wf_trace_def by blast
  have ex: "\<exists>j. tr_last_at \<tau> t j" using v False by (auto simp: proj_trace_def)
  then obtain j where L: "tr_last_at \<tau> t j" by blast
  have uniq: "tr_last_at \<tau> t i \<Longrightarrow> i = j" for i
    using L unfolding tr_last_at_def by (meson antisym)
  have the: "The (tr_last_at \<tau> t) = j" by (rule the_equality[of "tr_last_at \<tau> t" j, OF L uniq])
  have sg: "tr_seg \<tau> j (t - real_of_ereal (tr_start \<tau> j)) = Some v"
    using v False the ex by (simp add: proj_trace_def)
  have jl: "enat j \<le> tr_len \<tau>" and sj: "tr_start \<tau> j \<le> ereal t" using L unfolding tr_last_at_def by blast+
  obtain a where a: "tr_start \<tau> j = ereal a"
    using sj tr_start_nonneg[OF d, of j] by (cases "tr_start \<tau> j") auto
  have a_le: "a \<le> t" using sj a by simp
  have bound: "ereal t \<le> tr_start \<tau> j + tr_dur \<tau> j"
  proof (cases "enat (Suc j) \<le> tr_len \<tau>")
    case True
    have "\<not> tr_start \<tau> (Suc j) \<le> ereal t"
      using L True unfolding tr_last_at_def by (meson Suc_n_not_le_n)
    then show ?thesis by (simp add: tr_start_Suc)
  next
    case False
    obtain m where m: "tr_len \<tau> = enat m" using jl False by (cases "tr_len \<tau>") auto
    then have "j = m" using jl False by (simp add: Suc_ile_eq)
    then have "tr_total \<tau> = tr_start \<tau> j + tr_dur \<tau> j" using tr_total_fin[OF wf m] by simp
    then show ?thesis using t(2) by simp
  qed
  have "ereal (t - a) \<le> tr_dur \<tau> j"
  proof (cases "tr_dur \<tau> j")
    case (real r)
    then have "t \<le> a + r" using bound a by simp
    then show ?thesis using real by simp
  next
    case PInf
    then show ?thesis by simp
  next
    case MInf
    then show ?thesis using d[rule_format, of j] by simp
  qed
  then have "tr_pos \<tau> j (t - a)" using jl a_le unfolding tr_pos_def by simp
  moreover have "tr_seg \<tau> j (t - a) = Some v" using sg a by simp
  ultimately show ?thesis unfolding tr_states_def by blast
qed

lemma dproj_le: "0 \<le> f \<Longrightarrow> SdL_fdia (dproj \<alpha>) f \<le> dfdia \<alpha> f"
proof (rule SdL_leqI)
  fix k \<omega>
  assume f0: "0 \<le> f"
  define A where "A = {(case fst (dest_SHP (dproj \<alpha>) k \<omega>) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)
                 | t. 0 \<le> t \<and> ereal t \<le> snd (dest_SHP (dproj \<alpha>) k \<omega>)}"
  have old: "app_sdl (SdL_fdia (dproj \<alpha>) f) k \<omega> = \<Squnion>A" unfolding A_def by (rule fdia_app)
  have kin: "k \<in> tr_states (dtr \<alpha> k \<omega>)" by (rule wf_trace_start[OF wf_dtr])
  have fk: "0 \<le> app_sdl f k \<omega>" using sdl_le_app[OF f0] by (simp add: zero_sdl.rep_eq)
  show "app_sdl (SdL_fdia (dproj \<alpha>) f) k \<omega> \<le> app_sdl (dfdia \<alpha> f) k \<omega>"
    unfolding old dfdia_app
  proof (rule Sup_least)
    fix x assume "x \<in> A"
    then obtain t where t: "0 \<le> t" "ereal t \<le> tr_total (dtr \<alpha> k \<omega>)"
      and x: "x = (case fst (proj_trace (dtr \<alpha> k \<omega>)) t of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)"
      by (auto simp: A_def dproj_rep proj_trace_def)
    show "x \<le> (\<Squnion>v \<in> tr_states (dtr \<alpha> k \<omega>). app_sdl f v \<omega>)"
    proof (cases "fst (proj_trace (dtr \<alpha> k \<omega>)) t")
      case None
      then show ?thesis using x fk by (auto intro: SUP_upper2[OF kin])
    next
      case (Some v)
      then show ?thesis using x proj_states[OF wf_dtr t Some] by (auto intro: SUP_upper)
    qed
  qed
qed

end

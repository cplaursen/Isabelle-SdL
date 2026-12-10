theory SHP
  imports "SdL_Time.SHP_Time" "HOL-Library.Extended_Nat"
begin

section \<open> Superdense time: programs as traces of segments \<close>

text \<open> A superdense program is a function from the initial state to a trace. The time-only
  semantics of @{text SHP_Time} is what the SDE layer and the Platzer fragment use; the
  projection @{text SdL_Projection} relates the two, and the diamond of the trace programs is
  @{text SdL_fdia} of @{text SdL}.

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

typedef ('a, 's) shp = "{\<alpha> :: 's \<Rightarrow> 'a \<Rightarrow> 's trace. \<forall>k \<omega>. wf_trace k (\<alpha> k \<omega>)}"
  morphisms SHP_trace mk_SHP
  by (rule exI[of _ "\<lambda>k \<omega>. Trace (\<lambda>_ _. Some k) (\<lambda>_. 0) 0 (Some k)"])
     (auto simp: wf_trace_def zero_enat_def zero_ereal_def)

setup_lifting type_definition_shp

lemma wf_dtr: "wf_trace k (SHP_trace \<alpha> k \<omega>)"
  using SHP_trace[of \<alpha>] by auto

subsection \<open> Discrete steps and tests \<close>

text \<open> A test does not move: its trace is the initial point, and it ends there if the
  guard holds (dTL: the trace of a test is the initial point, followed by the error state
  if the guard fails). \<close>

lift_definition SHP_test :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp" is
  "\<lambda>H k \<omega>. Trace (\<lambda>j s. if j = 0 then Some k else None) (\<lambda>_. 0) 0 (if H k then Some k else None)"
  by (auto simp: wf_trace_def zero_enat_def zero_ereal_def)

abbreviation SHP_skip :: "('a, 's) shp" where
"SHP_skip \<equiv> SHP_test (\<lambda>_. True)"

text \<open> A discrete step adds a point segment with the new state; if it is undefined, the
  run blocks at its initial point. \<close>

lift_definition discrete_SHP :: "('s \<Rightarrow> 'a \<Rightarrow> 's option) \<Rightarrow> ('a, 's) shp" is
  "\<lambda>P k \<omega>. Trace (\<lambda>j s. if j = 0 then Some k else if j = 1 then P k \<omega> else None) (\<lambda>_. 0)
     (if P k \<omega> = None then 0 else 1) (P k \<omega>)"
  by (auto simp: wf_trace_def zero_ereal_def one_enat_def)

definition SHP_assign :: "'s subst \<Rightarrow> ('a, 's) shp" where
"SHP_assign \<sigma> = discrete_SHP (\<lambda>k \<omega>. Some (\<sigma> k))"

definition SHP_rand_assign :: "('b \<Longrightarrow> 's) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> ('a, 's) shp" where
"SHP_rand_assign l X = discrete_SHP (\<lambda>k \<omega>. Some (put\<^bsub>l\<^esub> k (X \<omega>)))"

lemma states_dtest: "tr_states (SHP_trace (SHP_test H) k \<omega>) = {k}"
proof -
  have "tr_pos (SHP_trace (SHP_test H) k \<omega>) j s \<longleftrightarrow> j = 0 \<and> s = 0" for j s
    by (auto simp: tr_pos_def SHP_test.rep_eq zero_enat_def zero_ereal_def)
  then show ?thesis by (auto simp: tr_states_def SHP_test.rep_eq)
qed

lemma fin_dtest: "tr_fin (SHP_trace (SHP_test H) k \<omega>) = (if H k then Some k else None)"
  by (simp add: SHP_test.rep_eq)

lemma states_ddiscrete:
  "tr_states (SHP_trace (discrete_SHP P) k \<omega>) = insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
proof -
  have pos: "tr_pos (SHP_trace (discrete_SHP P) k \<omega>) j s \<longleftrightarrow> s = 0 \<and> (j = 0 \<or> (j = 1 \<and> P k \<omega> \<noteq> None))"
    for j s
    by (cases "P k \<omega>")
       (auto simp: tr_pos_def discrete_SHP.rep_eq zero_enat_def one_enat_def zero_ereal_def)
  have seg: "tr_seg (SHP_trace (discrete_SHP P) k \<omega>) j s =
      (if j = 0 then Some k else if j = 1 then P k \<omega> else None)" for j s
    by (simp add: discrete_SHP.rep_eq)
  show ?thesis
  proof (intro set_eqI iffI)
    fix v assume "v \<in> tr_states (SHP_trace (discrete_SHP P) k \<omega>)"
    then obtain j s where "tr_pos (SHP_trace (discrete_SHP P) k \<omega>) j s" "tr_seg (SHP_trace (discrete_SHP P) k \<omega>) j s = Some v"
      unfolding tr_states_def by blast
    then show "v \<in> insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
      unfolding pos seg by (auto split: option.split if_splits)
  next
    fix v assume v: "v \<in> insert k (case P k \<omega> of None \<Rightarrow> {} | Some k' \<Rightarrow> {k'})"
    show "v \<in> tr_states (SHP_trace (discrete_SHP P) k \<omega>)"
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

lemma fin_ddiscrete: "tr_fin (SHP_trace (discrete_SHP P) k \<omega>) = P k \<omega>"
  by (simp add: discrete_SHP.rep_eq)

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

lift_definition SHP_seq :: "('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" (infixl ";" 65) is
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
  "tr_states (SHP_trace (\<alpha> ; \<beta>) k \<omega>) = tr_states (SHP_trace \<alpha> k \<omega>) \<union>
     (case tr_fin (SHP_trace \<alpha> k \<omega>) of None \<Rightarrow> {} | Some k' \<Rightarrow> tr_states (SHP_trace \<beta> k' \<omega>))"
  by (simp add: SHP_seq.rep_eq states_seq_trace[OF wf_dtr])

lemma fin_dseq:
  "tr_fin (SHP_trace (\<alpha> ; \<beta>) k \<omega>) =
     (case tr_fin (SHP_trace \<alpha> k \<omega>) of None \<Rightarrow> None | Some k' \<Rightarrow> tr_fin (SHP_trace \<beta> k' \<omega>))"
  by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
     (auto simp: SHP_seq.rep_eq seq_trace_def Let_def)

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

lemma SHP_seq_assoc: "(\<alpha> ; \<beta>) ; \<gamma> = \<alpha> ; (\<beta> ; \<gamma>)"
proof (rule SHP_trace_inject[THEN iffD1], intro ext)
  fix k \<omega>
  show "SHP_trace ((\<alpha> ; \<beta>) ; \<gamma>) k \<omega> = SHP_trace (\<alpha> ; (\<beta> ; \<gamma>)) k \<omega>"
    by (simp add: SHP_seq.rep_eq seq_trace_assoc[OF wf_dtr wf_dtr])
qed

subsection \<open> Conditionals \<close>

lift_definition SHP_cond :: "('s \<Rightarrow> bool) \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" is
  "\<lambda>b \<alpha> \<beta> k. if b k then \<alpha> k else \<beta> k"
  by auto

subsection \<open> Iteration \<close>

text \<open> Powers are built from the left, so each power extends the previous one. \<close>

primrec SHP_pow :: "nat \<Rightarrow> ('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_pow 0 \<alpha> = SHP_skip" |
"SHP_pow (Suc n) \<alpha> = SHP_pow n \<alpha> ; \<alpha>"

text \<open> The body blocks at once: its trace is its initial point, and it does not end. \<close>

definition SHP_blocks :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"SHP_blocks \<alpha> k \<omega> \<longleftrightarrow> tr_len (SHP_trace \<alpha> k \<omega>) = 0 \<and> tr_dur (SHP_trace \<alpha> k \<omega>) 0 = 0 \<and> tr_fin (SHP_trace \<alpha> k \<omega>) = None"

text \<open> The n-th power is the last iteration taken: it ends, and the body blocks at once from
  its end state. \<close>

definition dlast :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" where
"dlast \<alpha> k \<omega> n \<longleftrightarrow> (\<exists>k'. tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = Some k' \<and> SHP_blocks \<alpha> k' \<omega>)"

text \<open> The body idles from k: it ends in k and every segment of its run has duration 0. By
  determinism for a fixed outcome, every later iteration repeats this run. In the fresh skew
  product the state is the pair of state and remaining outcome, so an idle iteration also
  leaves the outcome unchanged: it consumes no randomness. \<close>

definition SHP_idles :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> bool" where
"SHP_idles \<alpha> k \<omega> \<longleftrightarrow> tr_fin (SHP_trace \<alpha> k \<omega>) = Some k \<and>
   (\<forall>j. enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) \<longrightarrow> tr_dur (SHP_trace \<alpha> k \<omega>) j = 0)"

text \<open> The n-th power ends in a state from which the body idles. \<close>

definition didle :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" where
"didle \<alpha> k \<omega> n \<longleftrightarrow> (\<exists>k'. tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = Some k' \<and> SHP_idles \<alpha> k' \<omega>)"

text \<open> The loop may stop at power n: the body blocks at once after it (@{const dlast}), or power
  n took an idle iteration. The loop stops at the least such n. \<close>

definition dstop :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> bool" where
"dstop \<alpha> k \<omega> n \<longleftrightarrow> dlast \<alpha> k \<omega> n \<or> (\<exists>m. n = Suc m \<and> didle \<alpha> k \<omega> m)"

text \<open> The loop ends after the last iteration taken (Decision 10), at its last micro-step, or
  after the first idle iteration (@{const dstop}; Decision 22): an idle iteration repeats
  itself, so the loop ends in the state it keeps. Otherwise it is the limit of its powers:
  segment j is that of any power reaching it (the least one, by the prefix property), and the
  loop does not end. This covers a body that blocks after making progress, divergence within
  an iteration, and infinitely many iterations that take time or change the state
  (SOUNDNESS.md, entries 22 and 44). \<close>

definition star_trace :: "('a, 's) shp \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's trace" where
"star_trace \<alpha> k \<omega> =
  (if \<exists>n. dstop \<alpha> k \<omega> n then SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>
   else Trace
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_seg (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else (\<lambda>_. None))
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_dur (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else 0)
     (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) None)"

lemma wf_star_trace: "wf_trace k (star_trace \<alpha> k \<omega>)"
proof (cases "\<exists>n. dstop \<alpha> k \<omega> n")
  case True
  then show ?thesis by (simp add: star_trace_def wf_dtr)
next
  case False
  have ex0: "\<exists>m. enat 0 \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    by (simp add: zero_enat_def[symmetric])
  have "tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) 0 0 = Some k" "0 \<le> tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j" for m j
    using wf_dtr[of k "SHP_pow m \<alpha>" \<omega>] unfolding wf_trace_def by blast+
  then show ?thesis
    using ex0 unfolding star_trace_def if_not_P[OF False] wf_trace_def by simp
qed

definition SHP_star :: "('a, 's) shp \<Rightarrow> ('a, 's) shp" where
"SHP_star \<alpha> = mk_SHP (star_trace \<alpha>)"

lemma dstar_rep: "SHP_trace (SHP_star \<alpha>) = star_trace \<alpha>"
  unfolding SHP_star_def by (rule mk_SHP_inverse) (simp add: wf_star_trace)

lemma states_dstar: "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>) \<Longrightarrow> \<exists>n. v \<in> tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
proof (cases "\<exists>n. dstop \<alpha> k \<omega> n")
  case True
  assume "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
  then show ?thesis using True by (auto simp: dstar_rep star_trace_def)
next
  case False
  assume "v \<in> tr_states (SHP_trace (SHP_star \<alpha>) k \<omega>)"
  then obtain j s where p: "tr_pos (star_trace \<alpha> k \<omega>) j s" "tr_seg (star_trace \<alpha> k \<omega>) j s = Some v"
    unfolding tr_states_def dstar_rep by blast
  have ex: "\<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    using p(2) False by (auto simp: star_trace_def split: if_splits)
  define m where "m = (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
  have jm: "enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    unfolding m_def by (rule LeastI_ex[OF ex])
  have "tr_pos (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j s" "tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j s = Some v"
    using p False ex jm by (auto simp: star_trace_def tr_pos_def m_def[symmetric])
  then show ?thesis unfolding tr_states_def by blast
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

lemma dtr_pow_Suc: "SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega> = seq_trace (SHP_trace (SHP_pow n \<alpha>) k \<omega>) (\<lambda>k'. SHP_trace \<alpha> k' \<omega>)"
  by (simp add: SHP_seq.rep_eq)

text \<open> The powers extend each other: a segment of the m-th power, with m at most n, is the
  same segment of the n-th power. \<close>

lemma pow_prefix:
  assumes "m \<le> n" "enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
  shows "tr_seg (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    "tr_dur (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    "tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<le> tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
proof -
  have "tr_seg (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j \<and>
      tr_dur (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j \<and>
      tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<le> tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
    using assms(1)
  proof (induction n rule: dec_induct)
    case base
    then show ?case by simp
  next
    case (step n)
    have l: "enat j \<le> tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>)" using step.IH assms(2) by (meson order_trans)
    note P = seq_trace_prefix[OF wf_dtr l, of "\<lambda>k'. SHP_trace \<alpha> k' \<omega>"]
    show ?case unfolding dtr_pow_Suc using step.IH P by (metis order_trans)
  qed
  then show "tr_seg (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    "tr_dur (SHP_trace (SHP_pow n \<alpha>) k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    "tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<le> tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>)" by simp_all
qed

lemma states_pow_Suc: "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega>)"
  unfolding dtr_pow_Suc states_seq_trace[OF wf_dtr[of k "SHP_pow n \<alpha>" \<omega>]] by blast

lemma states_pow_mono: "m \<le> n \<Longrightarrow> tr_states (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
proof (induction n rule: dec_induct)
  case base
  show ?case by simp
next
  case (step n)
  then show ?case using states_pow_Suc[of n \<alpha> k \<omega>] by blast
qed

lemma states_dblocks:
  "SHP_blocks \<alpha> k \<omega> \<Longrightarrow> tr_states (SHP_trace \<alpha> k \<omega>) = {k}"
proof (rule set_eqI)
  fix v
  assume b: "SHP_blocks \<alpha> k \<omega>"
  have s0: "tr_seg (SHP_trace \<alpha> k \<omega>) 0 0 = Some k" using wf_dtr[of k \<alpha> \<omega>] unfolding wf_trace_def by blast
  have p: "tr_pos (SHP_trace \<alpha> k \<omega>) j s \<Longrightarrow> j = 0 \<and> s = 0" for j s
    using b by (auto simp: SHP_blocks_def tr_pos_def zero_enat_def zero_ereal_def)
  show "v \<in> tr_states (SHP_trace \<alpha> k \<omega>) \<longleftrightarrow> v \<in> {k}"
  proof
    assume "v \<in> tr_states (SHP_trace \<alpha> k \<omega>)"
    then obtain j s where tp: "tr_pos (SHP_trace \<alpha> k \<omega>) j s" and sg: "tr_seg (SHP_trace \<alpha> k \<omega>) j s = Some v"
      unfolding tr_states_def by blast
    from p[OF tp] have "j = 0" "s = 0" by simp_all
    then show "v \<in> {k}" using sg s0 by simp
  next
    assume "v \<in> {k}"
    then show "v \<in> tr_states (SHP_trace \<alpha> k \<omega>)" using wf_trace_start[OF wf_dtr] by simp
  qed
qed

text \<open> Past the last iteration taken the powers add nothing. \<close>

lemma states_pow_last:
  assumes "dlast \<alpha> k \<omega> N" "N \<le> n"
  shows "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow N \<alpha>) k \<omega>)"
proof -
  from assms(1) obtain k' where f: "tr_fin (SHP_trace (SHP_pow N \<alpha>) k \<omega>) = Some k'" and b: "SHP_blocks \<alpha> k' \<omega>"
    unfolding dlast_def by blast
  have f1: "tr_fin (SHP_trace (SHP_pow (Suc N) \<alpha>) k \<omega>) = None"
    using f b by (simp add: fin_dseq SHP_blocks_def)
  have s1: "tr_states (SHP_trace (SHP_pow (Suc N) \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow N \<alpha>) k \<omega>)"
    using f states_dblocks[OF b] wf_trace_fin[OF wf_dtr f]
    by (simp add: states_dseq)
  have key: "tr_fin (SHP_trace (SHP_pow (Suc N + i) \<alpha>) k \<omega>) = None \<and>
        tr_states (SHP_trace (SHP_pow (Suc N + i) \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow N \<alpha>) k \<omega>)" for i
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

subsection \<open> Continuous evolution \<close>

text \<open> A program of the time-only semantics of @{text SHP} that starts in its initial state
  (an SDE) becomes one segment. Otherwise the run blocks at once. This embeds the whole SDE
  theory of @{text SdL_SDE_sem} unchanged. \<close>

definition flow_trace :: "('a, 's) shp_time \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> 's trace" where
"flow_trace \<alpha> k \<omega> = (if SHP_process \<alpha> k 0 \<omega> = Some k
   then Trace (\<lambda>j s. if j = 0 then SHP_process \<alpha> k s \<omega> else None)
              (\<lambda>j. if j = 0 then SHP_time \<alpha> k \<omega> else 0) 0
              (if SHP_time \<alpha> k \<omega> = \<infinity> then None
               else SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>)
   else Trace (\<lambda>j s. if j = 0 then Some k else None) (\<lambda>_. 0) 0 None)"

lift_definition dflow :: "('a, 's) shp_time \<Rightarrow> ('a, 's) shp" is flow_trace
proof -
  fix \<alpha> :: "('a, 's) shp_time" and k \<omega>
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
  assumes "SHP_starts_time \<alpha>"
  shows "tr_states (SHP_trace (dflow \<alpha>) k \<omega>) =
    {v. \<exists>s. 0 \<le> s \<and> ereal s \<le> SHP_time \<alpha> k \<omega> \<and> SHP_process \<alpha> k s \<omega> = Some v}"
  using assms
  by (auto simp: SHP_starts_time_def dflow.rep_eq flow_trace_def tr_states_def tr_pos_def
           zero_enat_def[symmetric] split: if_splits)

subsection \<open> Fresh randomness \<close>

text \<open> The skew product of Decision 9 at the new type: programs over the state and the
  remaining outcome, with trivial outer outcome. A draw is a discrete step, so it occupies
  its own position. \<close>

type_synonym ('a, 's) fshp = "(unit, 's \<times> 'a) shp"

definition ddraw :: "('a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) fshp" where
"ddraw \<delta> = discrete_SHP (\<lambda>k\<omega> _. Some (fst k\<omega>, \<delta> (snd k\<omega>)))"

definition dfoplus :: "('a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> real \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp \<Rightarrow> ('a, 's) fshp" where
"dfoplus V \<delta> p \<alpha> \<beta> = SHP_cond (\<lambda>k\<omega>. V (snd k\<omega>) \<le> p) (ddraw \<delta> ; \<alpha>) (ddraw \<delta> ; \<beta>)"

definition dfrand_assign :: "('a \<Rightarrow> real) \<Rightarrow> ('a \<Rightarrow> 'a) \<Rightarrow> ('b \<Longrightarrow> 's) \<Rightarrow> (real \<Rightarrow> 'b) \<Rightarrow> ('a, 's) fshp" where
"dfrand_assign V \<delta> l X = discrete_SHP (\<lambda>k\<omega> _. Some (put\<^bsub>l\<^esub> (fst k\<omega>) (X (V (snd k\<omega>))), \<delta> (snd k\<omega>)))"

text \<open> A clocked program has one segment, whose outcome at relative time s is the
  initial one shifted by s. This embeds @{text "clocked \<theta> \<alpha>"} of @{text SHP_Fresh_Time},
  inlined here to keep the trace core independent of the SDE layer. In @{text SHP_Fresh}
  the fresh SDE is @{text "dclocked \<theta> (SDE_time x b \<sigma> H)"}. \<close>

definition dclocked :: "(real \<Rightarrow> 'a \<Rightarrow> 'a) \<Rightarrow> ('a, 's) shp_time \<Rightarrow> ('a, 's) fshp" where
"dclocked \<theta> \<alpha> = dflow (mk_SHP_time (\<lambda>k\<omega> _.
   ((\<lambda>t. map_option (\<lambda>k'. (k', \<theta> t (snd k\<omega>))) (SHP_process \<alpha> (fst k\<omega>) t (snd k\<omega>))),
    SHP_time \<alpha> (fst k\<omega>) (snd k\<omega>))))"

subsection \<open> Durations of a trace \<close>

text \<open> Start time of segment j, and the total duration. \<close>

definition tr_start :: "'s trace \<Rightarrow> nat \<Rightarrow> ereal" where
"tr_start \<tau> j = (\<Sum>i<j. tr_dur \<tau> i)"

definition tr_total :: "'s trace \<Rightarrow> ereal" where
"tr_total \<tau> = (\<Squnion>j \<in> {j. enat j \<le> tr_len \<tau>}. tr_start \<tau> j + tr_dur \<tau> j)"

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

subsection \<open> Sequential composition and prefixes of traces \<close>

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

lemma pow_tr_prefix: "m \<le> n \<Longrightarrow> tr_prefix (SHP_trace (SHP_pow m \<alpha>) k \<omega>) (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
  unfolding tr_prefix_def using pow_prefix(1,2)[of m n _ \<alpha> k \<omega>] pow_prefix(3)[of m n 0 \<alpha> k \<omega>]
  by (metis zero_le enat_0)

lemma total_pow_mono: "m \<le> n \<Longrightarrow> tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<le> tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>)"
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
  shows "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow N \<alpha>) k \<omega>)"
    "N < n \<Longrightarrow> tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = None"
proof -
  from N obtain k' where f: "tr_fin (SHP_trace (SHP_pow N \<alpha>) k \<omega>) = Some k'" and b: "SHP_blocks \<alpha> k' \<omega>"
    unfolding dlast_def by blast
  obtain L where L: "tr_len (SHP_trace (SHP_pow N \<alpha>) k \<omega>) = enat L"
    using wf_dtr[of k "SHP_pow N \<alpha>" \<omega>] f unfolding wf_trace_def by blast
  have z: "tr_total (SHP_trace \<alpha> k' \<omega>) = 0"
    using b tr_total_fin[OF wf_dtr[of k' \<alpha> \<omega>], of 0] by (simp add: SHP_blocks_def zero_enat_def zero_ereal_def)
  have key: "tr_total (SHP_trace (SHP_pow (N + i) \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow N \<alpha>) k \<omega>) \<and>
      (0 < i \<longrightarrow> tr_fin (SHP_trace (SHP_pow (N + i) \<alpha>) k \<omega>) = None)" for i
  proof (induction i)
    case 0
    then show ?case by simp
  next
    case (Suc i)
    show ?case
    proof (cases i)
      case 0
      have s1: "tr_total (SHP_trace (SHP_pow (Suc N) \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow N \<alpha>) k \<omega>) + tr_total (SHP_trace \<alpha> k' \<omega>)"
        unfolding dtr_pow_Suc
        by (rule seq_total[where R="\<lambda>k'. SHP_trace \<alpha> k' \<omega>", OF wf_dtr[of k "SHP_pow N \<alpha>" \<omega>] f L wf_dtr])
      have f1: "tr_fin (SHP_trace (SHP_pow (Suc N) \<alpha>) k \<omega>) = None" using f b by (simp add: fin_dseq SHP_blocks_def)
      show ?thesis using 0 s1 f1 z by simp
    next
      case (Suc j)
      have fn: "tr_fin (SHP_trace (SHP_pow (N + i) \<alpha>) k \<omega>) = None" using Suc.IH Suc by simp
      have "SHP_trace (SHP_pow (N + Suc i) \<alpha>) k \<omega> = SHP_trace (SHP_pow (N + i) \<alpha>) k \<omega>"
        unfolding add_Suc_right dtr_pow_Suc using fn by (simp add: seq_trace_def)
      then show ?thesis using Suc.IH fn Suc by simp
    qed
  qed
  obtain i where i: "n = N + i" using n by (auto dest: le_Suc_ex)
  show "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow N \<alpha>) k \<omega>)" using key[of i] i by simp
  assume "N < n"
  then show "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = None" using key[of i] i by simp
qed

lemma didle_Suc:
  assumes "didle \<alpha> k \<omega> m"
  shows "tr_fin (SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>) = tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    "didle \<alpha> k \<omega> (Suc m)"
proof -
  from assms obtain k' where f: "tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>) = Some k'" and i: "SHP_idles \<alpha> k' \<omega>"
    unfolding didle_def by blast
  have "tr_fin (SHP_trace \<alpha> k' \<omega>) = Some k'" using i by (simp add: SHP_idles_def)
  then show f1: "tr_fin (SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>) = tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    using f by (simp add: fin_dseq)
  show "didle \<alpha> k \<omega> (Suc m)" using f1 f i unfolding didle_def by simp
qed

lemma didle_after:
  assumes "didle \<alpha> k \<omega> m" "m \<le> n"
  shows "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<and> didle \<alpha> k \<omega> n"
  using assms(2)
proof (induction n rule: dec_induct)
  case base
  then show ?case using assms(1) by simp
next
  case (step n)
  then show ?case using didle_Suc[of \<alpha> k \<omega> n] by simp
qed

lemma dlast_not_didle:
  assumes N: "dlast \<alpha> k \<omega> N"
  shows "\<not> didle \<alpha> k \<omega> m"
proof
  assume d: "didle \<alpha> k \<omega> m"
  from N obtain k' where f: "tr_fin (SHP_trace (SHP_pow N \<alpha>) k \<omega>) = Some k'" and b: "SHP_blocks \<alpha> k' \<omega>"
    unfolding dlast_def by blast
  show False
  proof (cases "m \<le> N")
    case True
    have "didle \<alpha> k \<omega> N" using didle_after[OF d True] by blast
    then obtain k'' where "tr_fin (SHP_trace (SHP_pow N \<alpha>) k \<omega>) = Some k''" "SHP_idles \<alpha> k'' \<omega>"
      unfolding didle_def by blast
    then show False using f b by (simp add: SHP_idles_def SHP_blocks_def)
  next
    case False
    then have "tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>) = None" using pow_after_last(2)[OF N] by simp
    then show False using d by (simp add: didle_def)
  qed
qed

lemma dstop_dlast: "\<exists>n. dlast \<alpha> k \<omega> n \<Longrightarrow> dstop \<alpha> k \<omega> = dlast \<alpha> k \<omega>"
  using dlast_not_didle by (fastforce simp: dstop_def fun_eq_iff)

lemma dstop_no_idle: "(\<And>k'. \<not> SHP_idles \<alpha> k' \<omega>) \<Longrightarrow> dstop \<alpha> k \<omega> = dlast \<alpha> k \<omega>"
  by (auto simp: dstop_def didle_def fun_eq_iff)

text \<open> Without an idle iteration the stopping rule is the old one. \<close>

lemma star_trace_no_didle: "\<not> (\<exists>m. didle \<alpha> k \<omega> m) \<Longrightarrow> dstop \<alpha> k \<omega> = dlast \<alpha> k \<omega>"
  by (auto simp: dstop_def fun_eq_iff)

text \<open> At an idle exit the loop is the power that took the first idle iteration. \<close>

lemma dstar_idle:
  assumes "didle \<alpha> k \<omega> m" "\<And>m'. m' < m \<Longrightarrow> \<not> didle \<alpha> k \<omega> m'"
  shows "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>"
proof -
  have nl: "\<not> dlast \<alpha> k \<omega> n" for n using dlast_not_didle[of \<alpha> k \<omega> n m] assms(1) by blast
  have st: "dstop \<alpha> k \<omega> (Suc m)" using assms(1) by (simp add: dstop_def)
  have "(LEAST n. dstop \<alpha> k \<omega> n) = Suc m"
  proof (rule Least_equality[of "dstop \<alpha> k \<omega>", OF st])
    fix y assume "dstop \<alpha> k \<omega> y"
    then obtain m' where "y = Suc m'" "didle \<alpha> k \<omega> m'" using nl by (auto simp: dstop_def)
    then show "Suc m \<le> y" using assms(2) by (metis Suc_le_mono not_le)
  qed
  then show ?thesis using st by (auto simp: dstar_rep star_trace_def)
qed

lemma idles_total: "SHP_idles \<alpha> k \<omega> \<Longrightarrow> tr_total (SHP_trace \<alpha> k \<omega>) = 0"
proof -
  assume i: "SHP_idles \<alpha> k \<omega>"
  then obtain L where L: "tr_len (SHP_trace \<alpha> k \<omega>) = enat L"
    using wf_dtr[of k \<alpha> \<omega>] unfolding SHP_idles_def wf_trace_def by blast
  have d: "\<And>j. j \<le> L \<Longrightarrow> tr_dur (SHP_trace \<alpha> k \<omega>) j = 0" using i L by (simp add: SHP_idles_def)
  have "tr_start (SHP_trace \<alpha> k \<omega>) L = 0" unfolding tr_start_def by (rule sum.neutral) (simp add: d)
  then show ?thesis using tr_total_fin[OF wf_dtr L] d[of L] by simp
qed

lemma pow_after_idle:
  assumes "didle \<alpha> k \<omega> m" "m \<le> n"
  shows "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
proof -
  show "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    using didle_after[OF assms] by blast
  show "tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
    using assms(2)
  proof (induction n rule: dec_induct)
    case base
    then show ?case by simp
  next
    case (step n)
    have dn: "didle \<alpha> k \<omega> n" using didle_after[OF assms(1) step(1)] by blast
    then obtain k' where f: "tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = Some k'" and i: "SHP_idles \<alpha> k' \<omega>"
      unfolding didle_def by blast
    obtain L where L: "tr_len (SHP_trace (SHP_pow n \<alpha>) k \<omega>) = enat L"
      using wf_dtr[of k "SHP_pow n \<alpha>" \<omega>] f unfolding wf_trace_def by blast
    have "tr_total (SHP_trace (SHP_pow (Suc n) \<alpha>) k \<omega>) = tr_total (SHP_trace (SHP_pow n \<alpha>) k \<omega>) + tr_total (SHP_trace \<alpha> k' \<omega>)"
      unfolding dtr_pow_Suc
      by (rule seq_total[where R="\<lambda>k'. SHP_trace \<alpha> k' \<omega>", OF wf_dtr[of k "SHP_pow n \<alpha>" \<omega>] f L wf_dtr])
    then show ?case using step(3) idles_total[OF i] by simp
  qed
qed

lemma states_pow_idle:
  assumes d: "didle \<alpha> k \<omega> m" and n: "m < n"
  shows "tr_states (SHP_trace (SHP_pow n \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>)"
proof -
  from d obtain k' where f: "tr_fin (SHP_trace (SHP_pow m \<alpha>) k \<omega>) = Some k'" and i: "SHP_idles \<alpha> k' \<omega>"
    unfolding didle_def by blast
  have sub: "tr_states (SHP_trace \<alpha> k' \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>)"
    using f by (simp add: states_dseq)
  have "tr_states (SHP_trace (SHP_pow (Suc m + i) \<alpha>) k \<omega>) \<subseteq> tr_states (SHP_trace (SHP_pow (Suc m) \<alpha>) k \<omega>)" for i
  proof (induction i)
    case 0
    then show ?case by simp
  next
    case (Suc i)
    have "tr_fin (SHP_trace (SHP_pow (Suc m + i) \<alpha>) k \<omega>) = Some k'"
      using didle_after[OF d, of "Suc m + i"] f by simp
    then show ?case using Suc sub by (simp add: states_dseq)
  qed
  moreover obtain i where "n = Suc m + i" using n by (auto dest: less_imp_Suc_add)
  ultimately show ?thesis by blast
qed

lemma idles_skip: "SHP_idles SHP_skip k \<omega>"
  by (simp add: SHP_idles_def SHP_test.rep_eq zero_enat_def)

lemma idles_assign_id: "SHP_idles (SHP_assign (\<lambda>k. k)) k \<omega>"
  by (simp add: SHP_idles_def SHP_assign_def discrete_SHP.rep_eq one_enat_def)

lemma star_idles_at_once:
  assumes "SHP_idles \<alpha> k \<omega>"
  shows "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow 1 \<alpha>) k \<omega>"
    "tr_fin (SHP_trace (SHP_star \<alpha>) k \<omega>) = Some k"
proof -
  have d0: "didle \<alpha> k \<omega> 0" using assms by (simp add: didle_def SHP_test.rep_eq)
  show e: "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow 1 \<alpha>) k \<omega>"
    using dstar_idle[OF d0] by simp
  show "tr_fin (SHP_trace (SHP_star \<alpha>) k \<omega>) = Some k"
    using e assms by (simp add: fin_dseq SHP_test.rep_eq SHP_idles_def)
qed

lemma star_trace_prefix:
  assumes nl: "\<not> (\<exists>n. dstop \<alpha> k \<omega> n)"
  shows "tr_prefix (SHP_trace (SHP_pow m \<alpha>) k \<omega>) (star_trace \<alpha> k \<omega>)"
  unfolding tr_prefix_def
proof (intro conjI allI impI)
  have e: "star_trace \<alpha> k \<omega> = Trace
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_seg (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else (\<lambda>_. None))
     (\<lambda>j. if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_dur (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else 0)
     (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) None"
    using nl by (simp add: star_trace_def)
  show "tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>) \<le> tr_len (star_trace \<alpha> k \<omega>)"
    unfolding e by simp (rule SUP_upper, simp)
  fix j assume j: "enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
  have ex: "\<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" using j by blast
  define m0 where "m0 = (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
  have m0j: "enat j \<le> tr_len (SHP_trace (SHP_pow m0 \<alpha>) k \<omega>)" unfolding m0_def by (rule LeastI_ex[OF ex])
  have m0m: "m0 \<le> m" unfolding m0_def by (rule Least_le[of "\<lambda>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)", OF j])
  show "tr_seg (star_trace \<alpha> k \<omega>) j = tr_seg (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    unfolding e using ex pow_prefix(1)[OF m0m m0j] by (simp add: m0_def[symmetric])
  show "tr_dur (star_trace \<alpha> k \<omega>) j = tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
    unfolding e using ex pow_prefix(2)[OF m0m m0j] by (simp add: m0_def[symmetric])
qed

lemma star_trace_total:
  assumes nl: "\<not> (\<exists>n. dstop \<alpha> k \<omega> n)"
  shows "tr_total (star_trace \<alpha> k \<omega>) = (\<Squnion>m. tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
proof (rule antisym)
  show "(\<Squnion>m. tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<le> tr_total (star_trace \<alpha> k \<omega>)"
    by (rule SUP_least) (rule tr_prefix_total[OF wf_dtr wf_star_trace star_trace_prefix[OF nl]])
  show "tr_total (star_trace \<alpha> k \<omega>) \<le> (\<Squnion>m. tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
    unfolding tr_total_def[of "star_trace \<alpha> k \<omega>"]
  proof (rule SUP_least)
    fix j assume "j \<in> {j. enat j \<le> tr_len (star_trace \<alpha> k \<omega>)}"
    then have "enat j \<le> tr_len (star_trace \<alpha> k \<omega>)" by simp
    then have "enat j \<le> (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))" using nl by (simp add: star_trace_def)
    then obtain m where m: "enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" by (blast dest: enat_le_SUP)
    note pre = star_trace_prefix[OF nl, of m]
    have "tr_start (star_trace \<alpha> k \<omega>) j + tr_dur (star_trace \<alpha> k \<omega>) j =
        tr_start (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j + tr_dur (SHP_trace (SHP_pow m \<alpha>) k \<omega>) j"
      using tr_prefix_start[OF pre m] pre m unfolding tr_prefix_def by simp
    also have "\<dots> \<le> tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>)" by (rule tr_total_ge[OF wf_dtr m])
    also have "\<dots> \<le> (\<Squnion>m. tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>))" by (rule SUP_upper) simp
    finally show "tr_start (star_trace \<alpha> k \<omega>) j + tr_dur (star_trace \<alpha> k \<omega>) j \<le> (\<Squnion>m. tr_total (SHP_trace (SHP_pow m \<alpha>) k \<omega>))" .
  qed
qed

end

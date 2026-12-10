theory SdL_measurable
  imports SdL "SdL_Time.SdL_Time_measurable"
begin

section \<open> Measurability for superdense programs \<close>

text \<open> Measurability of the trace semantics of @{text SHP} is per segment; the diamond reduces, per segment, to the supremum over a
  closed time interval of the old semantics (@{thm [source] fdia_measurable}), and the
  closure proofs split on countably many indices instead of evaluating at random times.

  Results. The diamond of a measurable, right-continuous program applied to a measurable
  formula is jointly measurable in the initial state and the outcome
  (@{text dfdia_sdl_measurable}), so diamonds nest; the per-state form is
  @{text dfdia_borel_measurable}. Measurability and right-continuity are closed under tests,
  discrete steps (including assignments and random assignments), conditionals, sequencing,
  powers, iteration, and embedding of time-only programs under the premises below.

  The loop needs no premise on
  @{const SHP_blocks} or @{const dlast}: both are measurable for a measurable body
  (@{text dblocks_pred}, @{text dlast_pred}). It does need one on idling: the event that the
  body idles from a state and outcome, @{const SHP_idles}, must be measurable
  (@{text didle_pred}, @{text dstop_pred}; SOUNDNESS.md, entry 44). It holds when the body
  never idles (@{text idles_pred_never}) or when the state space has a measurable diagonal
  (@{text idles_pred_diag}). Premises of the new closure lemmas:
  the conditional needs a measurable guard (the global-noise choice @{text doplus} is
  deleted, SOUNDNESS.md 14; the fresh choice is a conditional); the embedding of an
  old program needs, for measurability, a measurable event of starting in the initial
  state (@{text dshp_measurable_dflow_gen}; true for every starting program), and, for
  right-continuity, a trajectory defined before the stop time (@{text dshp_rcont_dflow}).
  The last premise is necessary: the old value convention counts an undefined time as 0,
  the new one ignores it. Witness: a program that is undefined on the open interval from 1
  to 2 and has the state v elsewhere up to time 3, with the formula constantly 0:
  the old value is constantly 0 (right-continuous), while the new value
  jumps from 0 to bottom at time 1. \<close>

subsection \<open> Definitions \<close>

text \<open> The value of a formula at a position of segment j; bottom where the trajectory is
  undefined. \<close>

definition dval :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> nat \<Rightarrow> real \<Rightarrow> ereal" where
"dval \<alpha> f k \<omega> j s = (case tr_seg (SHP_trace \<alpha> k \<omega>) j s of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> \<bottom>)"

context sdl_space
begin

text \<open> Measurability is per segment: the number of segments, each duration, each segment's
  trajectory (jointly in relative time, state and outcome) and the end state. Since
  sequential composition shifts only indices, its closure needs no measurability at random
  times. \<close>

definition shp_measurable :: "('a, 's) shp \<Rightarrow> bool" where
"shp_measurable \<alpha> \<longleftrightarrow>
   (\<lambda>(k, \<omega>). tr_len (SHP_trace \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV \<and>
   (\<forall>j. (\<lambda>(k, \<omega>). tr_dur (SHP_trace \<alpha> k \<omega>) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)) \<and>
   (\<forall>j. (\<lambda>(s, (k, \<omega>)). tr_seg (SHP_trace \<alpha> k \<omega>) j s) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S) \<and>
   (\<lambda>(k, \<omega>). tr_fin (SHP_trace \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"

end

text \<open> Right-continuity of the formula's value along each segment before its end (bottom
  where the trajectory is undefined). It does not depend on the measure spaces. \<close>

definition shp_rcont :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> bool" where
"shp_rcont \<alpha> f \<longleftrightarrow> (\<forall>k \<omega> j s. enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) \<longrightarrow> 0 \<le> s \<longrightarrow>
   ereal s < tr_dur (SHP_trace \<alpha> k \<omega>) j \<longrightarrow> continuous (at_right s) (dval \<alpha> f k \<omega> j))"

subsection \<open> Suprema over a closed interval \<close>

text \<open> The supremum of a right-continuous family over the interval from 0 to a random
  time is measurable. This is @{thm [source] fdia_measurable}, instantiated with the program
  over the state space @{typ ereal} whose trajectory is the family itself. \<close>

lemma sup_interval_measurable:
  fixes v :: "real \<Rightarrow> 'b \<Rightarrow> ereal" and \<tau> :: "'b \<Rightarrow> ereal"
  assumes \<tau>: "\<tau> \<in> borel_measurable N" and \<tau>0: "\<And>x. 0 \<le> \<tau> x"
    and v: "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>x. v t x) \<in> borel_measurable N"
    and v\<tau>: "(\<lambda>x. v (real_of_ereal (\<tau> x)) x) \<in> borel_measurable N"
    and rc: "\<And>x t. 0 \<le> t \<Longrightarrow> ereal t < \<tau> x \<Longrightarrow> continuous (at_right t) (\<lambda>s. v s x)"
  shows "(\<lambda>x. \<Squnion>{v t x | t. 0 \<le> t \<and> ereal t \<le> \<tau> x}) \<in> borel_measurable N"
proof -
  define \<alpha> :: "('b, ereal) shp_time" where "\<alpha> = mk_SHP_time (\<lambda>_ x. (\<lambda>t. Some (v t x), \<tau> x))"
  have rep: "dest_SHP_time \<alpha> = (\<lambda>_ x. (\<lambda>t. Some (v t x), \<tau> x))"
    unfolding \<alpha>_def using \<tau>0 by (intro mk_SHP_time_inverse) (auto simp: wb_SHP_def)
  define f :: "('b, ereal) sdl" where "f = mk_sdl (\<lambda>e _. e)"
  have fapp: "app_sdl f e x = e" for e x
    unfolding f_def by (simp add: mk_sdl_inverse)
  have T: "SHP_time \<alpha> k = \<tau>" for k
    by (simp add: SHP_time.rep_eq rep fun_eq_iff)
  have val: "fdia_val \<alpha> f k t x = v t x" for k t x
    by (simp add: fdia_val_def SHP_process.rep_eq rep fapp)
  have "(\<lambda>x. SdL_fdia_time \<alpha> f 0 x) \<in> borel_measurable N"
    by (rule fdia_measurable) (use \<tau> v v\<tau> rc in \<open>simp_all add: T val\<close>)
  moreover have "SdL_fdia_time \<alpha> f 0 x = \<Squnion>{v t x | t. 0 \<le> t \<and> ereal t \<le> \<tau> x}" for x
    by (simp add: fdia_eq_Sup_val val T)
  ultimately show ?thesis by simp
qed

subsection \<open> Measurability of the diamond \<close>

context sdl_space
begin

lemma dm_len:
  assumes "shp_measurable \<alpha>" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_len (SHP_trace \<alpha> (K x) (W x))) \<in> N \<rightarrow>\<^sub>M count_space UNIV"
proof -
  have "(\<lambda>(k, \<omega>). tr_len (SHP_trace \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    using assms(1) unfolding shp_measurable_def by blast
  from measurable_compose[OF measurable_Pair[OF assms(2,3)] this] show ?thesis by simp
qed

lemma dm_dur:
  assumes "shp_measurable \<alpha>" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_dur (SHP_trace \<alpha> (K x) (W x)) j) \<in> borel_measurable N"
proof -
  have "(\<lambda>(k, \<omega>). tr_dur (SHP_trace \<alpha> k \<omega>) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using assms(1) unfolding shp_measurable_def by blast
  from measurable_compose[OF measurable_Pair[OF assms(2,3)] this] show ?thesis by simp
qed

lemma dm_seg:
  assumes "shp_measurable \<alpha>" "T \<in> borel_measurable N" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_seg (SHP_trace \<alpha> (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S"
proof -
  have "(\<lambda>(s, (k, \<omega>)). tr_seg (SHP_trace \<alpha> k \<omega>) j s) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using assms(1) unfolding shp_measurable_def by blast
  from measurable_compose[OF measurable_Pair[OF assms(2) measurable_Pair[OF assms(3,4)]] this]
  show ?thesis by simp
qed

lemma dm_fin:
  assumes "shp_measurable \<alpha>" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_fin (SHP_trace \<alpha> (K x) (W x))) \<in> N \<rightarrow>\<^sub>M option_measure S"
proof -
  have "(\<lambda>(k, \<omega>). tr_fin (SHP_trace \<alpha> k \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    using assms(1) unfolding shp_measurable_def by blast
  from measurable_compose[OF measurable_Pair[OF assms(2,3)] this] show ?thesis by simp
qed

lemma sdl_measurable_comp:
  assumes "sdl_measurable f" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. app_sdl f (K x) (W x)) \<in> borel_measurable N"
proof -
  have "(\<lambda>(k, \<omega>). app_sdl f k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using assms(1) unfolding sdl_measurable_def .
  from measurable_compose[OF measurable_Pair[OF assms(2,3)] this] show ?thesis by simp
qed

lemma dval_measurable:
  assumes "shp_measurable \<alpha>" "sdl_measurable f"
    "T \<in> borel_measurable N" "K \<in> N \<rightarrow>\<^sub>M S" "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. dval \<alpha> f (K x) (W x) j (T x)) \<in> borel_measurable N"
  unfolding dval_def
proof (rule measurable_case_option_measure[OF dm_seg[OF assms(1,3,4,5)]])
  show "(\<lambda>x. \<bottom>) \<in> borel_measurable N" by simp
  have "(\<lambda>x. app_sdl f (fst x) (W (snd x))) \<in> borel_measurable (S \<Otimes>\<^sub>M N)"
    by (rule sdl_measurable_comp[OF assms(2)]) (use assms(5) in measurable)
  then show "(\<lambda>(v, x). app_sdl f v (W x)) \<in> borel_measurable (S \<Otimes>\<^sub>M N)"
    by (simp add: split_beta')
qed

text \<open> The diamond is the supremum over the segments j up to the last one of the supremum
  over the closed interval of segment j. \<close>

lemma dfdia_seg_Sup:
  "app_sdl (SdL_fdia \<alpha> f) k \<omega> = (\<Squnion>j. \<Squnion>{(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>)
     | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j})"
proof (rule antisym)
  show "app_sdl (SdL_fdia \<alpha> f) k \<omega> \<le> (\<Squnion>j. \<Squnion>{(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>)
     | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j})"
    unfolding dfdia_app
  proof (rule SUP_least)
    fix v assume "v \<in> tr_states (SHP_trace \<alpha> k \<omega>)"
    then obtain j s where p: "tr_pos (SHP_trace \<alpha> k \<omega>) j s" "tr_seg (SHP_trace \<alpha> k \<omega>) j s = Some v"
      unfolding tr_states_def by blast
    then have "app_sdl f v \<omega> \<le> \<Squnion>{(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>)
     | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j}"
      using p by (intro Sup_upper CollectI exI[of _ s]) (auto simp: tr_pos_def dval_def)
    then show "app_sdl f v \<omega> \<le> (\<Squnion>j. \<Squnion>{(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>)
     | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j})"
      by (rule order_trans) (rule SUP_upper, simp)
  qed
  show "(\<Squnion>j. \<Squnion>{(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>)
     | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j}) \<le> app_sdl (SdL_fdia \<alpha> f) k \<omega>"
  proof (intro SUP_least Sup_least, clarify)
    fix j s assume s: "0 \<le> s" "ereal s \<le> tr_dur (SHP_trace \<alpha> k \<omega>) j"
    show "(if enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) then dval \<alpha> f k \<omega> j s else \<bottom>) \<le> app_sdl (SdL_fdia \<alpha> f) k \<omega>"
    proof (cases "enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>)")
      case True
      show ?thesis
      proof (cases "tr_seg (SHP_trace \<alpha> k \<omega>) j s")
        case (Some v)
        then have "v \<in> tr_states (SHP_trace \<alpha> k \<omega>)"
          using True s unfolding tr_states_def tr_pos_def by blast
        then show ?thesis using True Some unfolding dfdia_app dval_def by (auto intro: SUP_upper)
      qed (simp add: dval_def)
    qed simp
  qed
qed

text \<open> The diamond is jointly measurable in the initial state and the outcome, so diamonds
  nest. \<close>

lemma dfdia_sdl_measurable:
  assumes A: "shp_measurable \<alpha>" and F: "sdl_measurable f" and R: "shp_rcont \<alpha> f"
  shows "sdl_measurable (SdL_fdia \<alpha> f)"
proof -
  define w where "w j s x = (if enat j \<le> tr_len (SHP_trace \<alpha> (fst x) (snd x)) then dval \<alpha> f (fst x) (snd x) j s else \<bottom>)"
    for j s and x :: "'s \<times> 'a"
  have seg: "(\<lambda>x. \<Squnion>{w j s x | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j})
      \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for j
  proof (rule sup_interval_measurable)
    show "(\<lambda>x. tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (rule dm_dur[OF A]) simp_all
    show "0 \<le> tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j" for x
      using wf_dtr[of "fst x" \<alpha> "snd x"] unfolding wf_trace_def by blast
    have L: "{x \<in> space (S \<Otimes>\<^sub>M M). enat j \<le> tr_len (SHP_trace \<alpha> (fst x) (snd x))} \<in> sets (S \<Otimes>\<^sub>M M)"
      using dm_len[OF A measurable_fst measurable_snd] by measurable
    have W: "(\<lambda>x. w j (T x) x) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" if "T \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for T
      unfolding w_def
      by (rule measurable_If[OF dval_measurable[OF A F that measurable_fst measurable_snd] _ L]) simp
    show "(\<lambda>x. w j t x) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for t
      using W[of "\<lambda>_. t"] by simp
    show "(\<lambda>x. w j (real_of_ereal (tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j)) x) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (rule W) (use dm_dur[OF A measurable_fst measurable_snd] in measurable)
    show "continuous (at_right t) (\<lambda>s. w j s x)"
      if "0 \<le> t" "ereal t < tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j" for x t
    proof (cases "enat j \<le> tr_len (SHP_trace \<alpha> (fst x) (snd x))")
      case True
      then show ?thesis using R that unfolding shp_rcont_def w_def by simp
    qed (simp add: w_def)
  qed
  have eq: "app_sdl (SdL_fdia \<alpha> f) (fst x) (snd x) =
      (\<Squnion>j. \<Squnion>{w j s x | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j})" for x
    unfolding w_def by (rule dfdia_seg_Sup)
  have "(\<lambda>x. \<Squnion>j. \<Squnion>{w j s x | s. 0 \<le> s \<and> ereal s \<le> tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j})
      \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using seg by (intro borel_measurable_SUP) auto
  then show ?thesis
    unfolding sdl_measurable_def by (simp add: split_beta' eq)
qed

lemma dfdia_borel_measurable:
  assumes "shp_measurable \<alpha>" "sdl_measurable f" "shp_rcont \<alpha> f" "k \<in> space S"
  shows "(\<lambda>\<omega>. app_sdl (SdL_fdia \<alpha> f) k \<omega>) \<in> borel_measurable M"
  using sdl_measurable_comp[OF dfdia_sdl_measurable[OF assms(1-3)], of "\<lambda>_. k" M "\<lambda>\<omega>. \<omega>"] assms(4)
  by simp

end

subsection \<open> Fields of a composite run \<close>

lemma dseq_seg:
  "tr_seg (SHP_trace (\<alpha> ; \<beta>) k \<omega>) j s = (case tr_fin (SHP_trace \<alpha> k \<omega>) of
     None \<Rightarrow> tr_seg (SHP_trace \<alpha> k \<omega>) j s
   | Some k' \<Rightarrow> if j \<le> the_enat (tr_len (SHP_trace \<alpha> k \<omega>)) then tr_seg (SHP_trace \<alpha> k \<omega>) j s
               else tr_seg (SHP_trace \<beta> k' \<omega>) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> k \<omega>)))) s)"
  by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)") (auto simp: SHP_seq.rep_eq seq_trace_def Let_def)

lemma dseq_dur:
  "tr_dur (SHP_trace (\<alpha> ; \<beta>) k \<omega>) j = (case tr_fin (SHP_trace \<alpha> k \<omega>) of
     None \<Rightarrow> tr_dur (SHP_trace \<alpha> k \<omega>) j
   | Some k' \<Rightarrow> if j \<le> the_enat (tr_len (SHP_trace \<alpha> k \<omega>)) then tr_dur (SHP_trace \<alpha> k \<omega>) j
               else tr_dur (SHP_trace \<beta> k' \<omega>) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> k \<omega>)))))"
  by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)") (auto simp: SHP_seq.rep_eq seq_trace_def Let_def)

lemma dseq_len:
  "tr_len (SHP_trace (\<alpha> ; \<beta>) k \<omega>) = (case tr_fin (SHP_trace \<alpha> k \<omega>) of
     None \<Rightarrow> tr_len (SHP_trace \<alpha> k \<omega>)
   | Some k' \<Rightarrow> enat (Suc (the_enat (tr_len (SHP_trace \<alpha> k \<omega>)))) + tr_len (SHP_trace \<beta> k' \<omega>))"
  by (cases "tr_fin (SHP_trace \<alpha> k \<omega>)") (auto simp: SHP_seq.rep_eq seq_trace_def Let_def)

subsection \<open> Closure of right-continuity \<close>

lemma dshp_rcont_test: "shp_rcont (SHP_test H) f"
  by (simp add: shp_rcont_def SHP_test.rep_eq)

lemma dshp_rcont_discrete: "shp_rcont (discrete_SHP P) f"
  by (simp add: shp_rcont_def discrete_SHP.rep_eq)

lemma dshp_rcont_assign: "shp_rcont (SHP_assign \<sigma>) f"
  unfolding SHP_assign_def by (rule dshp_rcont_discrete)

lemma dshp_rcont_rand_assign: "shp_rcont (SHP_rand_assign l X) f"
  unfolding SHP_rand_assign_def by (rule dshp_rcont_discrete)

lemma dval_cond: "dval (SHP_cond b \<alpha> \<beta>) f k \<omega> = (if b k then dval \<alpha> f k \<omega> else dval \<beta> f k \<omega>)"
  by (simp add: dval_def SHP_cond.rep_eq fun_eq_iff)

lemma dshp_rcont_cond: "shp_rcont \<alpha> f \<Longrightarrow> shp_rcont \<beta> f \<Longrightarrow> shp_rcont (SHP_cond b \<alpha> \<beta>) f"
  by (simp add: shp_rcont_def dval_cond SHP_cond.rep_eq)

lemma dshp_rcont_seq:
  assumes A: "shp_rcont \<alpha> f" and B: "shp_rcont \<beta> f"
  shows "shp_rcont (\<alpha> ; \<beta>) f"
  unfolding shp_rcont_def
proof (intro allI impI)
  fix k \<omega> j s
  assume j: "enat j \<le> tr_len (SHP_trace (\<alpha> ; \<beta>) k \<omega>)" and s: "0 \<le> s" "ereal s < tr_dur (SHP_trace (\<alpha> ; \<beta>) k \<omega>) j"
  show "continuous (at_right s) (dval (\<alpha> ; \<beta>) f k \<omega> j)"
  proof (cases "tr_fin (SHP_trace \<alpha> k \<omega>)")
    case None
    then have e: "SHP_trace (\<alpha> ; \<beta>) k \<omega> = SHP_trace \<alpha> k \<omega>" by (simp add: SHP_seq.rep_eq seq_trace_def)
    have "dval (\<alpha> ; \<beta>) f k \<omega> j = dval \<alpha> f k \<omega> j" by (simp add: dval_def e fun_eq_iff)
    then show ?thesis using A j s unfolding shp_rcont_def e by simp
  next
    case (Some k')
    obtain n where n: "tr_len (SHP_trace \<alpha> k \<omega>) = enat n"
      using wf_dtr[of k \<alpha> \<omega>] Some unfolding wf_trace_def by blast
    note F = seq_trace_fields[OF wf_dtr Some n, of "\<lambda>k'. SHP_trace \<beta> k' \<omega>"]
    have e: "SHP_trace (\<alpha> ; \<beta>) k \<omega> = seq_trace (SHP_trace \<alpha> k \<omega>) (\<lambda>k'. SHP_trace \<beta> k' \<omega>)"
      by (simp add: SHP_seq.rep_eq)
    show ?thesis
    proof (cases "j \<le> n")
      case True
      have "dval (\<alpha> ; \<beta>) f k \<omega> j = dval \<alpha> f k \<omega> j" using True by (simp add: dval_def e F fun_eq_iff)
      moreover have "ereal s < tr_dur (SHP_trace \<alpha> k \<omega>) j" using s True by (simp add: e F)
      ultimately show ?thesis using A s True n unfolding shp_rcont_def by simp
    next
      case False
      have "dval (\<alpha> ; \<beta>) f k \<omega> j = dval \<beta> f k' \<omega> (j - Suc n)"
        using False by (simp add: dval_def e F fun_eq_iff)
      moreover have "ereal s < tr_dur (SHP_trace \<beta> k' \<omega>) (j - Suc n)" using s False by (simp add: e F)
      moreover have "enat (j - Suc n) \<le> tr_len (SHP_trace \<beta> k' \<omega>)"
        using j False by (cases "tr_len (SHP_trace \<beta> k' \<omega>)") (simp_all add: e F)
      ultimately show ?thesis using B s unfolding shp_rcont_def by simp
    qed
  qed
qed

lemma dshp_rcont_pow: "shp_rcont \<alpha> f \<Longrightarrow> shp_rcont (SHP_pow n \<alpha>) f"
  by (induction n) (simp_all add: dshp_rcont_test dshp_rcont_seq)

text \<open> In the limit case, the loop's segment j is that of the least power reaching j. \<close>

lemma dstar_limit:
  assumes nl: "\<not> (\<exists>n. dstop \<alpha> k \<omega> n)"
  shows "tr_len (SHP_trace (SHP_star \<alpha>) k \<omega>) = (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
    "tr_fin (SHP_trace (SHP_star \<alpha>) k \<omega>) = None"
    "tr_seg (SHP_trace (SHP_star \<alpha>) k \<omega>) j = (if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_seg (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else (\<lambda>_. None))"
    "tr_dur (SHP_trace (SHP_star \<alpha>) k \<omega>) j = (if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
          then tr_dur (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j
          else 0)"
  using nl by (simp_all add: dstar_rep star_trace_def)

lemma dstar_stop:
  assumes "\<exists>n. dstop \<alpha> k \<omega> n"
  shows "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>"
  using assms by (simp add: dstar_rep star_trace_def)

text \<open> With a blocking end the loop is the power of the last iteration taken. \<close>

lemma dstar_last:
  assumes "\<exists>n. dlast \<alpha> k \<omega> n"
  shows "SHP_trace (SHP_star \<alpha>) k \<omega> = SHP_trace (SHP_pow (LEAST n. dlast \<alpha> k \<omega> n) \<alpha>) k \<omega>"
  using assms by (simp add: dstar_rep star_trace_def dstop_dlast)

lemma dshp_rcont_star:
  assumes A: "shp_rcont \<alpha> f"
  shows "shp_rcont (SHP_star \<alpha>) f"
  unfolding shp_rcont_def
proof (intro allI impI)
  fix k \<omega> j s
  assume j: "enat j \<le> tr_len (SHP_trace (SHP_star \<alpha>) k \<omega>)" and s: "0 \<le> s" "ereal s < tr_dur (SHP_trace (SHP_star \<alpha>) k \<omega>) j"
  have P: "shp_rcont (SHP_pow n \<alpha>) f" for n using A by (rule dshp_rcont_pow)
  show "continuous (at_right s) (dval (SHP_star \<alpha>) f k \<omega> j)"
  proof (cases "\<exists>n. dstop \<alpha> k \<omega> n")
    case True
    note e = dstar_stop[OF True]
    have "dval (SHP_star \<alpha>) f k \<omega> j = dval (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) f k \<omega> j"
      by (simp add: dval_def e fun_eq_iff)
    then show ?thesis using P j s unfolding shp_rcont_def e by simp
  next
    case False
    define M where "M = (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>))"
    have ex: "\<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)"
      using j enat_le_SUP unfolding dstar_limit(1)[OF False] by blast
    have jM: "enat j \<le> tr_len (SHP_trace (SHP_pow M \<alpha>) k \<omega>)" unfolding M_def by (rule LeastI_ex[OF ex])
    have seg: "tr_seg (SHP_trace (SHP_star \<alpha>) k \<omega>) j = tr_seg (SHP_trace (SHP_pow M \<alpha>) k \<omega>) j"
      and dur: "tr_dur (SHP_trace (SHP_star \<alpha>) k \<omega>) j = tr_dur (SHP_trace (SHP_pow M \<alpha>) k \<omega>) j"
      using ex by (simp_all add: dstar_limit[OF False] M_def)
    have "dval (SHP_star \<alpha>) f k \<omega> j = dval (SHP_pow M \<alpha>) f k \<omega> j" by (simp add: dval_def seg fun_eq_iff)
    then show ?thesis using P[of M] jM s unfolding shp_rcont_def dur by simp
  qed
qed

text \<open> The embedding of an old program inherits right-continuity if its trajectory is
  defined before the stop time. The premise is needed: the old diamond counts an undefined
  time with value 0, the new one ignores it (value bottom), so right-continuity of one does
  not give that of the other where the trajectory is undefined. \<close>

lemma dshp_rcont_dflow:
  assumes R: "shp_time_rcont \<alpha> f"
    and D: "\<And>k \<omega> s. 0 \<le> s \<Longrightarrow> ereal s < SHP_time \<alpha> k \<omega> \<Longrightarrow> SHP_process \<alpha> k s \<omega> \<noteq> None"
  shows "shp_rcont (dflow \<alpha>) f"
  unfolding shp_rcont_def
proof (intro allI impI)
  fix k \<omega> j s
  assume j: "enat j \<le> tr_len (SHP_trace (dflow \<alpha>) k \<omega>)" and s: "0 \<le> s" "ereal s < tr_dur (SHP_trace (dflow \<alpha>) k \<omega>) j"
  show "continuous (at_right s) (dval (dflow \<alpha>) f k \<omega> j)"
  proof (cases "SHP_process \<alpha> k 0 \<omega> = Some k")
    case st: True
    have j0: "j = 0" using j st by (simp add: dflow.rep_eq flow_trace_def zero_enat_def)
    have sT: "ereal s < SHP_time \<alpha> k \<omega>" using s st j0 by (simp add: dflow.rep_eq flow_trace_def)
    have g: "dval (dflow \<alpha>) f k \<omega> j y = (case SHP_process \<alpha> k y \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> \<bottom>)" for y
      using st j0 by (simp add: dval_def dflow.rep_eq flow_trace_def)
    have eqv: "dval (dflow \<alpha>) f k \<omega> j y = fdia_val \<alpha> f k y \<omega>" if "0 \<le> y" "ereal y < SHP_time \<alpha> k \<omega>" for y
      using D[OF that] unfolding g fdia_val_def by (auto split: option.split)
    obtain u where u: "s < u" "ereal u < SHP_time \<alpha> k \<omega>"
      using ereal_dense2[OF sT] by (metis ereal_less(2) ereal_less_eq(3) less_ereal.simps(1) not_le order_less_le_trans) 
    have ev: "eventually (\<lambda>y. fdia_val \<alpha> f k y \<omega> = dval (dflow \<alpha>) f k \<omega> j y) (at_right s)"
      unfolding eventually_at_right_field
    proof (intro exI[of _ u] conjI allI impI)
      fix y assume y: "s < y" "y < u"
      have "ereal y < ereal u" using y by simp
      then have "ereal y < SHP_time \<alpha> k \<omega>" using u(2) by (rule less_trans)
      then show "fdia_val \<alpha> f k y \<omega> = dval (dflow \<alpha>) f k \<omega> j y"
        using y s(1) by (intro eqv[symmetric]) auto
    qed (rule u(1))
    have "((\<lambda>y. fdia_val \<alpha> f k y \<omega>) \<longlongrightarrow> fdia_val \<alpha> f k s \<omega>) (at_right s)"
      using R s(1) sT unfolding shp_time_rcont_def continuous_within by blast
    then have "(dval (dflow \<alpha>) f k \<omega> j \<longlongrightarrow> dval (dflow \<alpha>) f k \<omega> j s) (at_right s)"
      using eqv[OF s(1) sT] by (simp add: tendsto_cong[OF ev])
    then show ?thesis unfolding continuous_within .
  next
    case False
    then show ?thesis using s by (simp add: dflow.rep_eq flow_trace_def)
  qed
qed

subsection \<open> Suprema of extended naturals \<close>

lemma SUP_enat_eq_iff:
  fixes L :: "nat \<Rightarrow> enat"
  shows "(\<Squnion>m. L m) = a \<longleftrightarrow> (case a of enat n \<Rightarrow> (\<forall>m. L m \<le> enat n) \<and> (\<exists>m. L m = enat n)
     | \<infinity> \<Rightarrow> (\<forall>n. \<exists>m. enat n \<le> L m))"
proof (cases a)
  case (enat n)
  have up: "L m \<le> (\<Squnion>m. L m)" for m by (rule SUP_upper) simp
  have "(\<exists>m. L m = enat n)" if s: "(\<Squnion>m. L m) = enat n"
  proof (rule ccontr)
    assume "\<not> (\<exists>m. L m = enat n)"
    moreover have "L m \<le> enat n" for m using s by (metis SUP_upper UNIV_I)
    ultimately have lt: "L m < enat n" for m by (metis order_le_less)
    show False
    proof (cases n)
      case 0 then show False using lt[of 0] by (simp add: zero_enat_def[symmetric])
    next
      case (Suc p)
      then have "L m \<le> enat p" for m using lt[of m] by (cases "L m") auto
      then have "(\<Squnion>m. L m) \<le> enat p" by (rule SUP_least)
      then show False using s Suc by simp
    qed
  qed
  moreover have "(\<Squnion>m. L m) = enat n" if "\<forall>m. L m \<le> enat n" "\<exists>m. L m = enat n"
    using that by (metis SUP_upper UNIV_I SUP_least antisym)
  ultimately show ?thesis using enat up by (auto intro: order_trans)
next
  case infinity
  have "(\<Squnion>m. L m) = \<infinity>" if H: "\<forall>n. \<exists>m. enat n \<le> L m"
  proof (rule ccontr)
    assume "(\<Squnion>m. L m) \<noteq> \<infinity>"
    then obtain p where p: "(\<Squnion>m. L m) = enat p" by auto
    obtain m where "enat (Suc p) \<le> L m" using H by blast
    then have "enat (Suc p) \<le> (\<Squnion>m. L m)" by (rule order_trans) (rule SUP_upper, simp)
    then show False using p by simp
  qed
  moreover have "\<exists>m. enat n \<le> L m" if "(\<Squnion>m. L m) = \<infinity>" for n
    using enat_le_SUP[of n L] that by simp
  ultimately show ?thesis using infinity by auto
qed

lemma measurable_SUP_enat:
  fixes L :: "nat \<Rightarrow> 'b \<Rightarrow> enat"
  assumes L: "\<And>m. L m \<in> N \<rightarrow>\<^sub>M count_space UNIV"
  shows "(\<lambda>x. \<Squnion>m. L m x) \<in> N \<rightarrow>\<^sub>M count_space UNIV"
proof -
  have P: "Measurable.pred N (\<lambda>x. P (L m x))" for P m
    by (rule measurable_compose[OF L[of m] measurable_count_space])
  have "{x \<in> space N. (\<Squnion>m. L m x) = a} \<in> sets N" for a
  proof (cases a)
    case (enat n)
    have "Measurable.pred N (\<lambda>x. (\<forall>m. L m x \<le> enat n) \<and> (\<exists>m. L m x = enat n))"
      using P by measurable
    then show ?thesis using enat by (simp add: SUP_enat_eq_iff pred_def)
  next
    case infinity
    have "Measurable.pred N (\<lambda>x. \<forall>n. \<exists>m. enat n \<le> L m x)"
      using P by measurable
    then show ?thesis using infinity by (simp add: SUP_enat_eq_iff pred_def)
  qed
  then show ?thesis
    by (simp add: measurable_count_space_eq2_countable vimage_def Int_def conj_commute)
qed

subsection \<open> Closure of measurability \<close>

context sdl_space
begin

lemma dshp_measurableI:
  assumes "(\<lambda>x. tr_len (SHP_trace \<alpha> (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    and "\<And>j. (\<lambda>x. tr_dur (SHP_trace \<alpha> (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    and "\<And>j. (\<lambda>x. tr_seg (SHP_trace \<alpha> (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    and "(\<lambda>x. tr_fin (SHP_trace \<alpha> (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  shows "shp_measurable \<alpha>"
  unfolding shp_measurable_def using assms by (simp add: split_beta')

lemma dshp_measurable_test:
  assumes H: "{k \<in> space S. H k} \<in> sets S"
  shows "shp_measurable (SHP_test H)"
proof (rule dshp_measurableI)
  have [measurable]: "Measurable.pred S H" using H by (simp add: pred_def)
  show "(\<lambda>x. tr_len (SHP_trace (SHP_test H) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    by (simp add: SHP_test.rep_eq)
  show "(\<lambda>x. tr_dur (SHP_trace (SHP_test H) (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for j
    by (simp add: SHP_test.rep_eq)
  show "(\<lambda>x. tr_seg (SHP_trace (SHP_test H) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    by (simp add: SHP_test.rep_eq)
  show "(\<lambda>x. tr_fin (SHP_trace (SHP_test H) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    by (simp add: SHP_test.rep_eq)
qed

lemma dshp_measurable_discrete:
  assumes P: "(\<lambda>(k, \<omega>). P k \<omega>) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  shows "shp_measurable (discrete_SHP P)"
proof (rule dshp_measurableI)
  have P': "(\<lambda>x. P (fst x) (snd x)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    using P by (simp add: split_beta')
  have [measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>x. P (fst x) (snd x) = None)"
    using pred_None_option_measure[OF P'] by (simp add: pred_def)
  show "(\<lambda>x. tr_len (SHP_trace (discrete_SHP P) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    by (simp add: discrete_SHP.rep_eq)
  show "(\<lambda>x. tr_dur (SHP_trace (discrete_SHP P) (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for j
    by (simp add: discrete_SHP.rep_eq)
  have "(\<lambda>x. P (fst (snd x)) (snd (snd x))) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_compose[OF measurable_snd P'])
  then show "(\<lambda>x. tr_seg (SHP_trace (discrete_SHP P) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    by (simp add: discrete_SHP.rep_eq)
  show "(\<lambda>x. tr_fin (SHP_trace (discrete_SHP P) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    using P' by (simp add: discrete_SHP.rep_eq)
qed

lemma dshp_measurable_assign: "\<sigma> \<in> S \<rightarrow>\<^sub>M S \<Longrightarrow> shp_measurable (SHP_assign \<sigma>)"
  unfolding SHP_assign_def
  by (rule dshp_measurable_discrete) (simp add: split_beta' measurable_compose[OF _ measurable_Some_option_measure] measurable_compose[OF measurable_fst])

lemma dshp_measurable_rand_assign:
  "(\<lambda>(k, \<omega>). put\<^bsub>l\<^esub> k (X \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S \<Longrightarrow> shp_measurable (SHP_rand_assign l X)"
  unfolding SHP_rand_assign_def
  by (rule dshp_measurable_discrete) (simp add: split_beta' measurable_compose[OF _ measurable_Some_option_measure])

lemma dcond_fields:
  "tr_len (SHP_trace (SHP_cond b \<alpha> \<beta>) k \<omega>) = (if b k then tr_len (SHP_trace \<alpha> k \<omega>) else tr_len (SHP_trace \<beta> k \<omega>))"
  "tr_dur (SHP_trace (SHP_cond b \<alpha> \<beta>) k \<omega>) j = (if b k then tr_dur (SHP_trace \<alpha> k \<omega>) j else tr_dur (SHP_trace \<beta> k \<omega>) j)"
  "tr_seg (SHP_trace (SHP_cond b \<alpha> \<beta>) k \<omega>) j s = (if b k then tr_seg (SHP_trace \<alpha> k \<omega>) j s else tr_seg (SHP_trace \<beta> k \<omega>) j s)"
  "tr_fin (SHP_trace (SHP_cond b \<alpha> \<beta>) k \<omega>) = (if b k then tr_fin (SHP_trace \<alpha> k \<omega>) else tr_fin (SHP_trace \<beta> k \<omega>))"
  by (simp_all add: SHP_cond.rep_eq)

lemma dshp_measurable_cond:
  assumes G: "{k \<in> space S. b k} \<in> sets S" and A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
  shows "shp_measurable (SHP_cond b \<alpha> \<beta>)"
proof (rule dshp_measurableI)
  have [measurable]: "Measurable.pred S b" using G by (simp add: pred_def)
  show "(\<lambda>x. tr_len (SHP_trace (SHP_cond b \<alpha> \<beta>) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    unfolding dcond_fields
    by (rule measurable_If[OF dm_len[OF A] dm_len[OF B]]) measurable
  show "(\<lambda>x. tr_dur (SHP_trace (SHP_cond b \<alpha> \<beta>) (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for j
    unfolding dcond_fields
    by (rule measurable_If[OF dm_dur[OF A] dm_dur[OF B]]) measurable
  show "(\<lambda>x. tr_seg (SHP_trace (SHP_cond b \<alpha> \<beta>) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    unfolding dcond_fields
    by (rule measurable_If[OF dm_seg[OF A] dm_seg[OF B]]) measurable
  show "(\<lambda>x. tr_fin (SHP_trace (SHP_cond b \<alpha> \<beta>) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    unfolding dcond_fields
    by (rule measurable_If[OF dm_fin[OF A] dm_fin[OF B]]) measurable
qed

text \<open> Sequential composition: split on the end state of the first run and on the countably
  many values of its last index. \<close>

lemma dseq_seg_measurable:
  assumes A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
    and T: "T \<in> borel_measurable N" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_seg (SHP_trace (\<alpha> ; \<beta>) (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S"
  unfolding dseq_seg
proof (rule measurable_case_option_measure[OF dm_fin[OF A K W] dm_seg[OF A T K W]])
  have T2: "(\<lambda>y. T (snd y)) \<in> borel_measurable (S \<Otimes>\<^sub>M N)" by (rule measurable_compose[OF measurable_snd T])
  have K2: "(\<lambda>y. K (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M S" by (rule measurable_compose[OF measurable_snd K])
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  have "(\<lambda>y. if j \<le> the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y)))) then tr_seg (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j (T (snd y))
      else tr_seg (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y)))))) (T (snd y)))
      \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M option_measure S"
  proof (rule measurable_compose_countable[where f="\<lambda>n y. if j \<le> n then tr_seg (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j (T (snd y))
      else tr_seg (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc n) (T (snd y))" and g="\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))"])
    fix n
    show "(\<lambda>y. if j \<le> n then tr_seg (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j (T (snd y))
      else tr_seg (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc n) (T (snd y))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M option_measure S"
      by (cases "j \<le> n") (simp_all add: dm_seg[OF A T2 K2 W2] dm_seg[OF B T2 measurable_fst W2])
    show "(\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_compose[OF dm_len[OF A K2 W2] measurable_count_space])
  qed
  then show "(\<lambda>(v, x). if j \<le> the_enat (tr_len (SHP_trace \<alpha> (K x) (W x))) then tr_seg (SHP_trace \<alpha> (K x) (W x)) j (T x)
      else tr_seg (SHP_trace \<beta> v (W x)) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> (K x) (W x))))) (T x)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M option_measure S"
    by (simp add: split_beta')
qed

lemma dseq_dur_measurable:
  assumes A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
    and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_dur (SHP_trace (\<alpha> ; \<beta>) (K x) (W x)) j) \<in> borel_measurable N"
  unfolding dseq_dur
proof (rule measurable_case_option_measure[OF dm_fin[OF A K W] dm_dur[OF A K W]])
  have K2: "(\<lambda>y. K (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M S" by (rule measurable_compose[OF measurable_snd K])
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  have "(\<lambda>y. if j \<le> the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y)))) then tr_dur (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j
      else tr_dur (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y)))))))
      \<in> borel_measurable (S \<Otimes>\<^sub>M N)"
  proof (rule measurable_compose_countable[where f="\<lambda>n y. if j \<le> n then tr_dur (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j
      else tr_dur (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc n)" and g="\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))"])
    fix n
    show "(\<lambda>y. if j \<le> n then tr_dur (SHP_trace \<alpha> (K (snd y)) (W (snd y))) j
      else tr_dur (SHP_trace \<beta> (fst y) (W (snd y))) (j - Suc n)) \<in> borel_measurable (S \<Otimes>\<^sub>M N)"
      by (cases "j \<le> n") (simp_all add: dm_dur[OF A K2 W2] dm_dur[OF B measurable_fst W2])
    show "(\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_compose[OF dm_len[OF A K2 W2] measurable_count_space])
  qed
  then show "(\<lambda>(v, x). if j \<le> the_enat (tr_len (SHP_trace \<alpha> (K x) (W x))) then tr_dur (SHP_trace \<alpha> (K x) (W x)) j
      else tr_dur (SHP_trace \<beta> v (W x)) (j - Suc (the_enat (tr_len (SHP_trace \<alpha> (K x) (W x)))))) \<in> borel_measurable (S \<Otimes>\<^sub>M N)"
    by (simp add: split_beta')
qed

lemma dseq_len_measurable:
  assumes A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
    and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_len (SHP_trace (\<alpha> ; \<beta>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M count_space UNIV"
  unfolding dseq_len
proof (rule measurable_case_option_measure[OF dm_fin[OF A K W] dm_len[OF A K W]])
  have K2: "(\<lambda>y. K (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M S" by (rule measurable_compose[OF measurable_snd K])
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  have "(\<lambda>y. enat (Suc (the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y)))))) + tr_len (SHP_trace \<beta> (fst y) (W (snd y))))
      \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
  proof (rule measurable_compose_countable[where f="\<lambda>n y. enat (Suc n) + tr_len (SHP_trace \<beta> (fst y) (W (snd y)))"
        and g="\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))"])
    fix n
    show "(\<lambda>y. enat (Suc n) + tr_len (SHP_trace \<beta> (fst y) (W (snd y)))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_compose[OF dm_len[OF B measurable_fst W2] measurable_count_space])
    show "(\<lambda>y. the_enat (tr_len (SHP_trace \<alpha> (K (snd y)) (W (snd y))))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      by (rule measurable_compose[OF dm_len[OF A K2 W2] measurable_count_space])
  qed
  then show "(\<lambda>(v, x). enat (Suc (the_enat (tr_len (SHP_trace \<alpha> (K x) (W x))))) + tr_len (SHP_trace \<beta> v (W x)))
      \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
    by (simp add: split_beta')
qed

lemma dseq_fin_measurable:
  assumes A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
    and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_fin (SHP_trace (\<alpha> ; \<beta>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M option_measure S"
  unfolding fin_dseq
proof (rule measurable_case_option_measure[OF dm_fin[OF A K W]])
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  show "(\<lambda>x. None) \<in> N \<rightarrow>\<^sub>M option_measure S" by simp
  show "(\<lambda>(v, x). tr_fin (SHP_trace \<beta> v (W x))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M option_measure S"
    using dm_fin[OF B measurable_fst W2] by (simp add: split_beta')
qed

lemma dshp_measurable_seq:
  assumes A: "shp_measurable \<alpha>" and B: "shp_measurable \<beta>"
  shows "shp_measurable (\<alpha> ; \<beta>)"
proof (rule dshp_measurableI)
  have K: "(\<lambda>x. fst (snd x)) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S"
    and W: "(\<lambda>x. snd (snd x)) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M M" by measurable
  show "(\<lambda>x. tr_seg (SHP_trace (\<alpha> ; \<beta>) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    by (rule dseq_seg_measurable[OF A B measurable_fst K W])
qed (rule dseq_len_measurable[OF A B measurable_fst measurable_snd]
         dseq_dur_measurable[OF A B measurable_fst measurable_snd]
         dseq_fin_measurable[OF A B measurable_fst measurable_snd])+

lemma dshp_measurable_pow: "shp_measurable \<alpha> \<Longrightarrow> shp_measurable (SHP_pow n \<alpha>)"
  by (induction n) (simp_all add: dshp_measurable_test dshp_measurable_seq)

text \<open> Iteration: whether and when the loop ends, and the least power reaching a segment,
  are countable splits. \<close>

lemma dblocks_pred:
  assumes A: "shp_measurable \<alpha>" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "Measurable.pred N (\<lambda>x. SHP_blocks \<alpha> (K x) (W x))"
proof -
  have [measurable]: "Measurable.pred N (\<lambda>x. tr_len (SHP_trace \<alpha> (K x) (W x)) = 0)"
    by (rule measurable_compose[OF dm_len[OF A K W] measurable_count_space])
  have [measurable]: "Measurable.pred N (\<lambda>x. tr_dur (SHP_trace \<alpha> (K x) (W x)) 0 = 0)"
    using dm_dur[OF A K W] by measurable
  have [measurable]: "Measurable.pred N (\<lambda>x. tr_fin (SHP_trace \<alpha> (K x) (W x)) = None)"
    using pred_None_option_measure[OF dm_fin[OF A K W]] by (simp add: pred_def)
  show ?thesis unfolding SHP_blocks_def by measurable
qed

lemma dlast_pred:
  assumes A: "shp_measurable \<alpha>" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "Measurable.pred N (\<lambda>x. dlast \<alpha> (K x) (W x) n)"
proof -
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  have eq: "dlast \<alpha> k \<omega> n = (case tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) of None \<Rightarrow> False | Some k' \<Rightarrow> SHP_blocks \<alpha> k' \<omega>)" for k \<omega>
    unfolding dlast_def by (auto split: option.split)
  have "(\<lambda>x. case tr_fin (SHP_trace (SHP_pow n \<alpha>) (K x) (W x)) of None \<Rightarrow> False | Some k' \<Rightarrow> SHP_blocks \<alpha> k' (W x))
      \<in> N \<rightarrow>\<^sub>M count_space UNIV"
  proof (rule measurable_case_option_measure[OF dm_fin[OF dshp_measurable_pow[OF A] K W]])
    show "(\<lambda>x. False) \<in> N \<rightarrow>\<^sub>M count_space UNIV" by simp
    show "(\<lambda>(v, x). SHP_blocks \<alpha> v (W x)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      using dblocks_pred[OF A measurable_fst W2] by (simp add: split_beta')
  qed
  then show ?thesis by (simp add: eq)
qed

lemma didle_pred:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
    and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "Measurable.pred N (\<lambda>x. didle \<alpha> (K x) (W x) n)"
proof -
  have W2: "(\<lambda>y. W (snd y)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M M" by (rule measurable_compose[OF measurable_snd W])
  have eq: "didle \<alpha> k \<omega> n = (case tr_fin (SHP_trace (SHP_pow n \<alpha>) k \<omega>) of None \<Rightarrow> False | Some k' \<Rightarrow> SHP_idles \<alpha> k' \<omega>)" for k \<omega>
    unfolding didle_def by (auto split: option.split)
  have "(\<lambda>x. case tr_fin (SHP_trace (SHP_pow n \<alpha>) (K x) (W x)) of None \<Rightarrow> False | Some k' \<Rightarrow> SHP_idles \<alpha> k' (W x))
      \<in> N \<rightarrow>\<^sub>M count_space UNIV"
  proof (rule measurable_case_option_measure[OF dm_fin[OF dshp_measurable_pow[OF A] K W]])
    show "(\<lambda>x. False) \<in> N \<rightarrow>\<^sub>M count_space UNIV" by simp
    have "(\<lambda>y. (fst y, W (snd y))) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
      by (rule measurable_Pair[OF measurable_fst W2])
    from measurable_compose[OF this I]
    show "(\<lambda>(v, x). SHP_idles \<alpha> v (W x)) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M count_space UNIV"
      by (simp add: split_beta')
  qed
  then show ?thesis by (simp add: eq pred_def)
qed

lemma dstop_pred:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
    and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "Measurable.pred N (\<lambda>x. dstop \<alpha> (K x) (W x) n)"
proof -
  have [measurable]: "Measurable.pred N (\<lambda>x. dlast \<alpha> (K x) (W x) n')" for n' by (rule dlast_pred[OF A K W])
  have [measurable]: "Measurable.pred N (\<lambda>x. didle \<alpha> (K x) (W x) m)" for m by (rule didle_pred[OF A I K W])
  have eq: "dstop \<alpha> k \<omega> n = (dlast \<alpha> k \<omega> n \<or> (case n of 0 \<Rightarrow> False | Suc m \<Rightarrow> didle \<alpha> k \<omega> m))" for k \<omega>
    by (cases n) (auto simp: dstop_def)
  show ?thesis unfolding eq by (cases n) (simp_all, measurable)
qed

lemma dstar_fields:
  "tr_len (SHP_trace (SHP_star \<alpha>) k \<omega>) = (if \<exists>n. dstop \<alpha> k \<omega> n then tr_len (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>)
     else (\<Squnion>m. tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)))"
  "tr_dur (SHP_trace (SHP_star \<alpha>) k \<omega>) j = (if \<exists>n. dstop \<alpha> k \<omega> n then tr_dur (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>) j
     else if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
     then tr_dur (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j else 0)"
  "tr_seg (SHP_trace (SHP_star \<alpha>) k \<omega>) j s = (if \<exists>n. dstop \<alpha> k \<omega> n then tr_seg (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>) j s
     else if \<exists>m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)
     then tr_seg (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) k \<omega>)) \<alpha>) k \<omega>) j s else None)"
  "tr_fin (SHP_trace (SHP_star \<alpha>) k \<omega>) = (if \<exists>n. dstop \<alpha> k \<omega> n then tr_fin (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> k \<omega> n) \<alpha>) k \<omega>)
     else None)"
  by (simp_all add: dstar_rep star_trace_def)

lemma dstar_seg_measurable:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
    and T: "T \<in> borel_measurable N" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_seg (SHP_trace (SHP_star \<alpha>) (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S"
proof -
  note P = dshp_measurable_pow[OF A]
  have [measurable]: "Measurable.pred N (\<lambda>x. dstop \<alpha> (K x) (W x) n)" for n
    by (rule dstop_pred[OF A I K W])
  have [measurable]: "Measurable.pred N (\<lambda>x. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)))" for m
    by (rule measurable_compose[OF dm_len[OF P K W] measurable_count_space])
  have [measurable]: "(\<lambda>x. tr_seg (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S" for m
    by (rule dm_seg[OF P T K W])
  have L1: "(\<lambda>x. tr_seg (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> (K x) (W x) n) \<alpha>) (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_seg (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j (T x)"
          and g="\<lambda>x. LEAST n. dstop \<alpha> (K x) (W x) n"]) measurable
  have L2: "(\<lambda>x. tr_seg (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))) \<alpha>) (K x) (W x)) j (T x)) \<in> N \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_seg (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j (T x)"
          and g="\<lambda>x. LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))"]) measurable
  show ?thesis
    unfolding dstar_fields
    by (intro measurable_If L1 L2) measurable
qed

lemma dstar_dur_measurable:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_dur (SHP_trace (SHP_star \<alpha>) (K x) (W x)) j) \<in> borel_measurable N"
proof -
  note P = dshp_measurable_pow[OF A]
  have [measurable]: "Measurable.pred N (\<lambda>x. dstop \<alpha> (K x) (W x) n)" for n
    by (rule dstop_pred[OF A I K W])
  have [measurable]: "Measurable.pred N (\<lambda>x. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)))" for m
    by (rule measurable_compose[OF dm_len[OF P K W] measurable_count_space])
  have [measurable]: "(\<lambda>x. tr_dur (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j) \<in> borel_measurable N" for m
    by (rule dm_dur[OF P K W])
  have L1: "(\<lambda>x. tr_dur (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> (K x) (W x) n) \<alpha>) (K x) (W x)) j) \<in> borel_measurable N"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_dur (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j"
          and g="\<lambda>x. LEAST n. dstop \<alpha> (K x) (W x) n"]) measurable
  have L2: "(\<lambda>x. tr_dur (SHP_trace (SHP_pow (LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))) \<alpha>) (K x) (W x)) j) \<in> borel_measurable N"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_dur (SHP_trace (SHP_pow m \<alpha>) (K x) (W x)) j"
          and g="\<lambda>x. LEAST m. enat j \<le> tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))"]) measurable
  show ?thesis
    unfolding dstar_fields
    by (intro measurable_If L1 L2) measurable
qed

lemma dstar_len_measurable:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_len (SHP_trace (SHP_star \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M count_space UNIV"
proof -
  note P = dshp_measurable_pow[OF A]
  have [measurable]: "Measurable.pred N (\<lambda>x. dstop \<alpha> (K x) (W x) n)" for n
    by (rule dstop_pred[OF A I K W])
  have L0: "(\<lambda>x. tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M count_space UNIV" for m
    by (rule dm_len[OF P K W])
  have L1: "(\<lambda>x. tr_len (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> (K x) (W x) n) \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M count_space UNIV"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_len (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))"
          and g="\<lambda>x. LEAST n. dstop \<alpha> (K x) (W x) n"]) (use L0 in measurable)
  show ?thesis
    unfolding dstar_fields
    by (intro measurable_If L1 measurable_SUP_enat L0) measurable
qed

lemma dstar_fin_measurable:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)" and K: "K \<in> N \<rightarrow>\<^sub>M S" and W: "W \<in> N \<rightarrow>\<^sub>M M"
  shows "(\<lambda>x. tr_fin (SHP_trace (SHP_star \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M option_measure S"
proof -
  note P = dshp_measurable_pow[OF A]
  have [measurable]: "Measurable.pred N (\<lambda>x. dstop \<alpha> (K x) (W x) n)" for n
    by (rule dstop_pred[OF A I K W])
  have L0: "(\<lambda>x. tr_fin (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M option_measure S" for m
    by (rule dm_fin[OF P K W])
  have L1: "(\<lambda>x. tr_fin (SHP_trace (SHP_pow (LEAST n. dstop \<alpha> (K x) (W x) n) \<alpha>) (K x) (W x))) \<in> N \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_compose_countable[where f="\<lambda>m x. tr_fin (SHP_trace (SHP_pow m \<alpha>) (K x) (W x))"
          and g="\<lambda>x. LEAST n. dstop \<alpha> (K x) (W x) n"]) (use L0 in measurable)
  show ?thesis
    unfolding dstar_fields
    by (intro measurable_If L1) measurable
qed

lemma dshp_measurable_star:
  assumes A: "shp_measurable \<alpha>" and I: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
  shows "shp_measurable (SHP_star \<alpha>)"
proof (rule dshp_measurableI)
  have K: "(\<lambda>x. fst (snd x)) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S"
    and W: "(\<lambda>x. snd (snd x)) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M M" by measurable
  show "(\<lambda>x. tr_seg (SHP_trace (SHP_star \<alpha>) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    by (rule dstar_seg_measurable[OF A I measurable_fst K W])
qed (rule dstar_len_measurable[OF A I measurable_fst measurable_snd]
         dstar_dur_measurable[OF A I measurable_fst measurable_snd]
         dstar_fin_measurable[OF A I measurable_fst measurable_snd])+

text \<open> Sufficient conditions for the idle premise. \<close>

lemma idles_pred_never: "(\<And>k \<omega>. \<not> SHP_idles \<alpha> k \<omega>) \<Longrightarrow> Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
  by simp

lemma idles_pred_diag:
  assumes A: "shp_measurable \<alpha>"
    and D: "Measurable.pred (S \<Otimes>\<^sub>M S) (\<lambda>(x, y). x = y)"
  shows "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>(k, \<omega>). SHP_idles \<alpha> k \<omega>)"
proof -
  have K: "fst \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S" and W: "snd \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M" by simp_all
  have [measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>z. enat j \<le> tr_len (SHP_trace \<alpha> (fst z) (snd z)))" for j
    by (rule measurable_compose[OF dm_len[OF A K W] measurable_count_space])
  have [measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>z. tr_dur (SHP_trace \<alpha> (fst z) (snd z)) j = 0)" for j
    using dm_dur[OF A K W, of j] by measurable
  have F: "(\<lambda>z. case tr_fin (SHP_trace \<alpha> (fst z) (snd z)) of None \<Rightarrow> False | Some v \<Rightarrow> v = fst z)
      \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
  proof (rule measurable_case_option_measure[OF dm_fin[OF A K W]])
    show "(\<lambda>x. False) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV" by simp
    have "(\<lambda>y. (fst y, fst (snd y))) \<in> S \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M S" by measurable
    from measurable_compose[OF this D]
    show "(\<lambda>(v, z). v = fst z) \<in> S \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M count_space UNIV"
      by (simp add: split_beta')
  qed
  have [measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>z. case tr_fin (SHP_trace \<alpha> (fst z) (snd z)) of None \<Rightarrow> False | Some v \<Rightarrow> v = fst z)"
    using F by (simp add: pred_def)
  have eq: "SHP_idles \<alpha> k \<omega> \<longleftrightarrow> (case tr_fin (SHP_trace \<alpha> k \<omega>) of None \<Rightarrow> False | Some v \<Rightarrow> v = k) \<and>
      (\<forall>j. enat j \<le> tr_len (SHP_trace \<alpha> k \<omega>) \<longrightarrow> tr_dur (SHP_trace \<alpha> k \<omega>) j = 0)" for k \<omega>
    unfolding SHP_idles_def by (auto split: option.split)
  show ?thesis unfolding split_beta' eq by measurable
qed

subsection \<open> Continuous evolution \<close>

lemma dflow_fields:
  "tr_len (SHP_trace (dflow \<alpha>) k \<omega>) = 0"
  "tr_dur (SHP_trace (dflow \<alpha>) k \<omega>) j =
     (if SHP_process \<alpha> k 0 \<omega> = Some k \<and> j = 0 then SHP_time \<alpha> k \<omega> else 0)"
  "tr_seg (SHP_trace (dflow \<alpha>) k \<omega>) j s = (if j = 0 then
     (if SHP_process \<alpha> k 0 \<omega> = Some k then SHP_process \<alpha> k s \<omega> else Some k) else None)"
  "tr_fin (SHP_trace (dflow \<alpha>) k \<omega>) = (if SHP_process \<alpha> k 0 \<omega> = Some k \<and> SHP_time \<alpha> k \<omega> \<noteq> \<infinity>
     then SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega> else None)"
  by (simp_all add: dflow.rep_eq flow_trace_def)

text \<open> The embedding of an old program is measurable if the old program is and the event that
  it starts in its initial state is measurable (it is everything for an SDE,
  @{const SHP_starts_time}). \<close>

lemma dshp_measurable_dflow_gen:
  assumes A: "shp_time_measurable \<alpha>"
    and st: "{x \<in> space (S \<Otimes>\<^sub>M M). SHP_process \<alpha> (fst x) 0 (snd x) = Some (fst x)} \<in> sets (S \<Otimes>\<^sub>M M)"
  shows "shp_measurable (dflow \<alpha>)"
proof (rule dshp_measurableI)
  have T [measurable]: "(\<lambda>x. SHP_time \<alpha> (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using A unfolding shp_time_measurable_def by (simp add: split_beta')
  have P: "(\<lambda>x. SHP_process \<alpha> (fst (snd x)) (fst x) (snd (snd x))) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using A unfolding shp_time_measurable_def by (simp add: split_beta')
  have C [measurable]: "Measurable.pred (S \<Otimes>\<^sub>M M) (\<lambda>x. SHP_process \<alpha> (fst x) 0 (snd x) = Some (fst x))"
    using st by (simp add: pred_def)
  have C2: "Measurable.pred ((borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)) (\<lambda>x. SHP_process \<alpha> (fst (snd x)) 0 (snd (snd x)) = Some (fst (snd x)))"
    by (rule measurable_compose[OF measurable_snd C])
  show "(\<lambda>x. tr_len (SHP_trace (dflow \<alpha>) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M count_space UNIV"
    by (simp add: dflow_fields)
  show "(\<lambda>x. tr_dur (SHP_trace (dflow \<alpha>) (fst x) (snd x)) j) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for j
    unfolding dflow_fields by measurable
  show "(\<lambda>x. tr_seg (SHP_trace (dflow \<alpha>) (fst (snd x)) (snd (snd x))) j (fst x))
           \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S" for j
    unfolding dflow_fields
    by (intro measurable_If P C2 measurable_const) (measurable, auto simp: space_option_measure)
  have PT: "(\<lambda>x. SHP_process \<alpha> (fst x) (real_of_ereal (SHP_time \<alpha> (fst x) (snd x))) (snd x)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    using measurable_compose[OF measurable_Pair[OF _ measurable_ident_sets[OF refl]] P, of "\<lambda>x. real_of_ereal (SHP_time \<alpha> (fst x) (snd x))"]
    by simp
  show "(\<lambda>x. tr_fin (SHP_trace (dflow \<alpha>) (fst x) (snd x))) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
    unfolding dflow_fields by (intro measurable_If PT) measurable
qed

lemma dshp_measurable_dflow: "SHP_starts_time \<alpha> \<Longrightarrow> shp_time_measurable \<alpha> \<Longrightarrow> shp_measurable (dflow \<alpha>)"
  by (rule dshp_measurable_dflow_gen) (simp_all add: SHP_starts_time_def)

end

end

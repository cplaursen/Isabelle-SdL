theory SdL_Time_measurable
  imports SdL_prob
begin

section \<open> Measurable semantics \<close>

text \<open> Programs and formulas stay pointwise functions of the initial state @{term k}
  and the outcome @{term \<omega>}. Measurability is a property of a program or formula,
  stated relative to a probability space @{term M} on outcomes and a measurable space
  @{term S} on states. \<close>

subsection \<open> A measurable space on @{typ "'s option"} \<close>

text \<open> A set of options is measurable when its @{const Some}-preimage is; @{const None}
  is an isolated point. \<close>

definition option_measure :: "'s measure \<Rightarrow> 's option measure" where
"option_measure S = measure_of (insert None (Some ` space S))
   {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S} (\<lambda>_. 0)"

lemma sigma_algebra_option_measure:
  "sigma_algebra (insert None (Some ` space S))
     {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
  unfolding sigma_algebra_iff2
proof (intro conjI ballI allI impI)
  fix A assume "A \<in> {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
  then have "Some -` (insert None (Some ` space S) - A) = space S - Some -` A"
    by auto
  with \<open>A \<in> _\<close> show "insert None (Some ` space S) - A \<in> {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
    by auto
next
  fix A :: "nat \<Rightarrow> _" assume "range A \<subseteq> {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
  then show "(\<Union>i. A i) \<in> {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
    by (auto simp: vimage_UN)
qed auto

lemma space_option_measure: "space (option_measure S) = insert None (Some ` space S)"
  unfolding option_measure_def
  by (rule space_measure_of) auto

lemma sets_option_measure:
  "sets (option_measure S) = {A. A \<subseteq> insert None (Some ` space S) \<and> Some -` A \<in> sets S}"
  unfolding option_measure_def
  using sigma_algebra_option_measure by (rule sigma_algebra.sets_measure_of_eq)

lemma None_in_sets_option_measure [measurable]: "{None} \<in> sets (option_measure S)"
  by (simp add: sets_option_measure vimage_def)

lemma measurable_Some_option_measure [measurable]: "Some \<in> S \<rightarrow>\<^sub>M option_measure S"
  unfolding measurable_def
  by (auto simp: space_option_measure sets_option_measure vimage_def
           intro: sets.sets_into_space)

lemma measurable_None_option_measure [measurable]: "(\<lambda>_. None) \<in> N \<rightarrow>\<^sub>M option_measure S"
  by (rule measurable_const) (simp add: space_option_measure)

lemma pred_None_option_measure:
  assumes "h \<in> N \<rightarrow>\<^sub>M option_measure S"
  shows "{x \<in> space N. h x = None} \<in> sets N"
proof -
  have "h -` {None} \<inter> space N \<in> sets N"
    using measurable_sets[OF assms None_in_sets_option_measure] .
  then show ?thesis by (simp add: vimage_def Int_def conj_commute)
qed

text \<open> Case analysis on a measurable optional value, where the @{const Some} branch is
  jointly measurable in the value and the argument. \<close>

lemma measurable_case_option_measure:
  assumes h: "h \<in> N \<rightarrow>\<^sub>M option_measure S"
    and c: "c \<in> N \<rightarrow>\<^sub>M K"
    and g: "(\<lambda>(v, x). g v x) \<in> S \<Otimes>\<^sub>M N \<rightarrow>\<^sub>M K"
  shows "(\<lambda>x. case h x of None \<Rightarrow> c x | Some v \<Rightarrow> g v x) \<in> N \<rightarrow>\<^sub>M K"
proof (cases "space S = {}")
  case True
  then have "\<forall>x\<in>space N. h x = None"
    using measurable_space[OF h] by (auto simp: space_option_measure)
  then show ?thesis using c by (subst measurable_cong[where g=c]) auto
next
  case False
  then obtain s0 where s0: "s0 \<in> space S" by auto
  define th where "th = (\<lambda>p. case p of None \<Rightarrow> s0 | Some v \<Rightarrow> v)"
  have th: "th \<in> option_measure S \<rightarrow>\<^sub>M S"
  proof (rule measurableI)
    fix x assume "x \<in> space (option_measure S)"
    then show "th x \<in> space S" using s0 by (auto simp: space_option_measure th_def)
  next
    fix A assume A: "A \<in> sets S"
    have "Some -` (th -` A \<inter> space (option_measure S)) = A"
      using sets.sets_into_space[OF A] by (auto simp: th_def space_option_measure)
    then show "th -` A \<inter> space (option_measure S) \<in> sets (option_measure S)"
      using A by (auto simp: sets_option_measure space_option_measure)
  qed
  have eq: "(case h x of None \<Rightarrow> c x | Some v \<Rightarrow> g v x) = (if h x = None then c x else g (th (h x)) x)" for x
    by (cases "h x") (auto simp: th_def)
  have "(\<lambda>x. g (th (h x)) x) \<in> N \<rightarrow>\<^sub>M K"
    using measurable_compose[OF measurable_Pair[OF measurable_compose[OF h th] measurable_ident_sets[OF refl]] g]
    by simp
  then have "(\<lambda>x. if h x = None then c x else g (th (h x)) x) \<in> N \<rightarrow>\<^sub>M K"
    using c pred_None_option_measure[OF h] by (intro measurable_If) auto
  then show ?thesis by (simp add: eq)
qed

subsection \<open> The probabilistic setting \<close>

locale sdl_space = prob_space M for M :: "'a measure" +
  fixes S :: "'s measure"
begin

definition sdl_measurable :: "('a, 's) sdl \<Rightarrow> bool" where
"sdl_measurable f \<longleftrightarrow> (\<lambda>(k, \<omega>). app_sdl f k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"

text \<open> A program is measurable when its stop time is measurable in the initial state and
  outcome, and its trajectory is jointly measurable in time, initial state and outcome.
  Joint measurability in time makes the state at a random time (such as the stop time)
  measurable. \<close>

definition shp_time_measurable :: "('a, 's) shp_time \<Rightarrow> bool" where
"shp_time_measurable \<alpha> \<longleftrightarrow>
   (\<lambda>(k, \<omega>). SHP_time \<alpha> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M) \<and>
   (\<lambda>(t, (k, \<omega>)). SHP_process \<alpha> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"

end

text \<open> Right-continuity of the formula's value along every trajectory, before the stop
  time. It does not depend on the measure spaces. \<close>

definition shp_time_rcont :: "('a, 's) shp_time \<Rightarrow> ('a, 's) sdl \<Rightarrow> bool" where
"shp_time_rcont \<alpha> f \<longleftrightarrow> (\<forall>k \<omega> t. 0 \<le> t \<longrightarrow> ereal t < SHP_time \<alpha> k \<omega>
   \<longrightarrow> continuous (at_right t) (\<lambda>s. fdia_val \<alpha> f k s \<omega>))"

context sdl_space
begin

lemma shp_measurable_time:
  assumes "shp_time_measurable \<alpha>" "k \<in> space S"
  shows "SHP_time \<alpha> k \<in> borel_measurable M"
proof -
  have "(\<lambda>(k, \<omega>). SHP_time \<alpha> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using assms(1) unfolding shp_time_measurable_def by simp
  from measurable_compose[OF measurable_Pair1'[OF assms(2)] this] show ?thesis
    by simp
qed

lemma fdia_val_measurable:
  assumes "shp_time_measurable \<alpha>" "sdl_measurable f" "k \<in> space S" "T \<in> borel_measurable M"
  shows "(\<lambda>\<omega>. fdia_val \<alpha> f k (T \<omega>) \<omega>) \<in> borel_measurable M"
proof -
  have P: "(\<lambda>(t, (k, \<omega>)). SHP_process \<alpha> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using assms(1) unfolding shp_time_measurable_def by simp
  have pair: "(\<lambda>\<omega>. (T \<omega>, (k, \<omega>))) \<in> M \<rightarrow>\<^sub>M borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
    using assms(3,4) by (intro measurable_Pair measurable_Pair1')
  have h: "(\<lambda>\<omega>. SHP_process \<alpha> k (T \<omega>) \<omega>) \<in> M \<rightarrow>\<^sub>M option_measure S"
    using measurable_compose[OF pair P] by simp
  have g: "(\<lambda>(v, \<omega>). app_sdl f v \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using assms(2) unfolding sdl_measurable_def .
  show ?thesis
    unfolding fdia_val_def by (rule measurable_case_option_measure[OF h _ g]) simp
qed

text \<open> Bridge to @{thm fdia_measurable}. \<close>

lemma fdia_borel_measurable:
  assumes "shp_time_measurable \<alpha>" "sdl_measurable f" "shp_time_rcont \<alpha> f" "k \<in> space S"
  shows "(\<lambda>\<omega>. SdL_fdia_time \<alpha> f k \<omega>) \<in> borel_measurable M"
proof (rule fdia_measurable)
  show "SHP_time \<alpha> k \<in> borel_measurable M"
    using assms(1,4) by (rule shp_measurable_time)
  show "(\<lambda>\<omega>. fdia_val \<alpha> f k t \<omega>) \<in> borel_measurable M" for t
    using fdia_val_measurable[OF assms(1,2,4), of "\<lambda>_. t"] by simp
  have "(\<lambda>\<omega>. real_of_ereal (SHP_time \<alpha> k \<omega>)) \<in> borel_measurable M"
    using shp_measurable_time[OF assms(1,4)] by measurable
  then show "(\<lambda>\<omega>. fdia_val \<alpha> f k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>) \<in> borel_measurable M"
    by (rule fdia_val_measurable[OF assms(1,2,4)])
  show "continuous (at_right t) (\<lambda>s. fdia_val \<alpha> f k s \<omega>)"
    if "0 \<le> t" "ereal t < SHP_time \<alpha> k \<omega>" for \<omega> t
    using assms(3) that unfolding shp_time_rcont_def by blast
qed

end

subsection \<open> Closure of measurability and right-continuity \<close>

lemma shp_rcont_discrete: "shp_time_rcont (discrete_SHP_time P) f"
  unfolding shp_time_rcont_def by simp

lemma shp_rcont_assign: "shp_time_rcont (SHP_assign_time \<sigma>) f"
  unfolding shp_time_rcont_def by simp

lemma shp_rcont_rand_assign: "shp_time_rcont (SHP_rand_assign_time l X) f"
  unfolding shp_time_rcont_def by simp

lemma shp_rcont_test: "shp_time_rcont (SHP_test_time H) f"
  unfolding shp_time_rcont_def SHP_test_time_def by simp

lemma shp_rcont_cond: "shp_time_rcont \<alpha> f \<Longrightarrow> shp_time_rcont \<beta> f \<Longrightarrow> shp_time_rcont (SHP_cond_time b \<alpha> \<beta>) f"
  unfolding shp_time_rcont_def by (simp add: SHP_cond_time.rep_eq SHP_process_def SHP_time_def fdia_val_def)

context sdl_space
begin

lemma shp_measurable_discrete:
  "(\<lambda>(k, \<omega>). P k \<omega>) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S \<Longrightarrow> shp_time_measurable (discrete_SHP_time P)"
  unfolding shp_time_measurable_def
proof (intro conjI)
  assume P: "(\<lambda>(k, \<omega>). P k \<omega>) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  show "(\<lambda>(k, \<omega>). SHP_time (discrete_SHP_time P) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    by simp
  have "(\<lambda>(k, \<omega>). P k \<omega>) \<circ> snd \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_comp[OF measurable_snd P])
  then show "(\<lambda>(t, (k, \<omega>)). SHP_process (discrete_SHP_time P) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (simp add: comp_def split_def)
qed

lemma shp_measurable_assign: "\<sigma> \<in> S \<rightarrow>\<^sub>M S \<Longrightarrow> shp_time_measurable (SHP_assign_time \<sigma>)"
  unfolding SHP_assign_time_def
  by (rule shp_measurable_discrete) (simp add: split_def measurable_compose[OF _ measurable_Some_option_measure] measurable_compose[OF measurable_fst])

lemma shp_measurable_rand_assign:
  "(\<lambda>(k, \<omega>). put\<^bsub>l\<^esub> k (X \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S \<Longrightarrow> shp_time_measurable (SHP_rand_assign_time l X)"
  unfolding SHP_rand_assign_time_def
  by (rule shp_measurable_discrete) (simp add: split_def measurable_compose[OF _ measurable_Some_option_measure])

lemma shp_measurable_test: "{k \<in> space S. H k} \<in> sets S \<Longrightarrow> shp_time_measurable (SHP_test_time H)"
  unfolding SHP_test_time_def
  by (rule shp_measurable_discrete) (simp add: split_def)

lemma shp_measurable_cond:
  "{k \<in> space S. b k} \<in> sets S \<Longrightarrow> shp_time_measurable \<alpha> \<Longrightarrow> shp_time_measurable \<beta> \<Longrightarrow> shp_time_measurable (SHP_cond_time b \<alpha> \<beta>)"
  unfolding shp_time_measurable_def
proof (intro conjI)
  assume G: "{k \<in> space S. b k} \<in> sets S"
    and A: "(\<lambda>(k, \<omega>). SHP_time \<alpha> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M) \<and>
            (\<lambda>(t, (k, \<omega>)). SHP_process \<alpha> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    and B: "(\<lambda>(k, \<omega>). SHP_time \<beta> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M) \<and>
            (\<lambda>(t, (k, \<omega>)). SHP_process \<beta> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
  have g1: "{x \<in> space (S \<Otimes>\<^sub>M M). b (fst x)} \<in> sets (S \<Otimes>\<^sub>M M)"
  proof -
    have "(fst :: 's \<times> 'a \<Rightarrow> 's) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S" by simp
    from measurable_sets[OF this G] show ?thesis
      by (rule back_subst) (auto simp: space_pair_measure)
  qed
  have g2: "{x \<in> space ((borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)). b (fst (snd x))} \<in> sets ((borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M))"
  proof -
    have "(fst \<circ> snd :: real \<times> ('s \<times> 'a) \<Rightarrow> 's) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S"
      by (rule measurable_comp[OF measurable_snd measurable_fst])
    from measurable_sets[OF this G]
    have h1: "((fst \<circ> snd) :: real \<times> ('s \<times> 'a) \<Rightarrow> 's) -` {k \<in> space S. b k} \<inter> space (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)) \<in> sets (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M))" .
    have h2: "((fst \<circ> snd) :: real \<times> ('s \<times> 'a) \<Rightarrow> 's) -` {k \<in> space S. b k} \<inter> space (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M))
      = {x \<in> space (borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)). b (fst (snd x))}"
      by (auto simp: space_pair_measure comp_def)
    show ?thesis using h1 unfolding h2 .
  qed
  show "(\<lambda>(k, \<omega>). SHP_time (SHP_cond_time b \<alpha> \<beta>) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  proof -
    have h: "(\<lambda>x. if b (fst x) then (case x of (k, \<omega>) \<Rightarrow> SHP_time \<alpha> k \<omega>) else (case x of (k, \<omega>) \<Rightarrow> SHP_time \<beta> k \<omega>))
      \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (rule measurable_If[OF conjunct1[OF A] conjunct1[OF B] g1])
    have eq: "(\<lambda>x. case x of (k, \<omega>) \<Rightarrow> SHP_time (SHP_cond_time b \<alpha> \<beta>) k \<omega>) =
      (\<lambda>x. if b (fst x) then (case x of (k, \<omega>) \<Rightarrow> SHP_time \<alpha> k \<omega>) else (case x of (k, \<omega>) \<Rightarrow> SHP_time \<beta> k \<omega>))"
      by (rule ext) (auto simp: SHP_time_def SHP_cond_time.rep_eq split: prod.splits)
    show ?thesis by (subst eq) (rule h)
  qed
  show "(\<lambda>(t, (k, \<omega>)). SHP_process (SHP_cond_time b \<alpha> \<beta>) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
  proof -
    have h: "(\<lambda>x. if b (fst (snd x)) then (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<alpha> k t \<omega>) else (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<beta> k t \<omega>))
      \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      by (rule measurable_If[OF conjunct2[OF A] conjunct2[OF B] g2])
    have eq: "(\<lambda>x. case x of (t, k, \<omega>) \<Rightarrow> SHP_process (SHP_cond_time b \<alpha> \<beta>) k t \<omega>) =
      (\<lambda>x. if b (fst (snd x)) then (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<alpha> k t \<omega>) else (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<beta> k t \<omega>))"
      by (rule ext) (auto simp: SHP_process_def SHP_cond_time.rep_eq split: prod.splits)
    show ?thesis by (subst eq) (rule h)
  qed
qed

end

lemma SHP_process_seq:
  "SHP_process (\<alpha> ;\<^sub>T \<beta>) k t \<omega> =
    (if ereal t < SHP_time \<alpha> k \<omega> then SHP_process \<alpha> k t \<omega>
     else (case SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega> of None \<Rightarrow> None
           | Some k' \<Rightarrow> SHP_process \<beta> k' (t - real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>))"
  by (auto simp: SHP_process.rep_eq SHP_time.rep_eq SHP_seq_time.rep_eq split: prod.splits option.splits)

lemma SHP_time_seq:
  "SHP_time (\<alpha> ;\<^sub>T \<beta>) k \<omega> =
    SHP_time \<alpha> k \<omega> + (case SHP_process \<alpha> k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega> of None \<Rightarrow> 0
           | Some k' \<Rightarrow> SHP_time \<beta> k' \<omega>)"
  by (auto simp: SHP_process.rep_eq SHP_time.rep_eq SHP_seq_time.rep_eq split: prod.splits option.splits)

lemma shp_rcont_seq: "shp_time_rcont \<alpha> f \<Longrightarrow> shp_time_rcont \<beta> f \<Longrightarrow> shp_time_rcont (\<alpha> ;\<^sub>T \<beta>) f"
  unfolding shp_time_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume A: "\<forall>k \<omega> t. 0 \<le> t \<longrightarrow> ereal t < SHP_time \<alpha> k \<omega> \<longrightarrow>
      continuous (at_right t) (\<lambda>s. fdia_val \<alpha> f k s \<omega>)"
    and B: "\<forall>k \<omega> t. 0 \<le> t \<longrightarrow> ereal t < SHP_time \<beta> k \<omega> \<longrightarrow>
      continuous (at_right t) (\<lambda>s. fdia_val \<beta> f k s \<omega>)"
    and t: "0 \<le> t" "ereal t < SHP_time (\<alpha> ;\<^sub>T \<beta>) k \<omega>"
  define s where "s = SHP_time \<alpha> k \<omega>"
  have s0: "0 \<le> s" unfolding s_def by simp
  show "continuous (at_right t) (\<lambda>x. fdia_val (\<alpha> ;\<^sub>T \<beta>) f k x \<omega>)"
  proof (cases "ereal t < s")
    case True
    have ev: "eventually (\<lambda>x. ereal x < s) (at_right t)"
    proof (cases s)
      case (real a)
      with True have "t < a" by simp
      then show ?thesis using real
        by (auto simp: eventually_at_right intro!: exI[of _ a])
    next
      case PInf then show ?thesis by simp
    next
      case MInf with True show ?thesis by simp
    qed
    have c: "continuous (at_right t) (\<lambda>x. fdia_val \<alpha> f k x \<omega>)"
      using A t(1) True unfolding s_def by blast
    have eq: "fdia_val (\<alpha> ;\<^sub>T \<beta>) f k x \<omega> = fdia_val \<alpha> f k x \<omega>" if "ereal x < s" for x
      using that unfolding fdia_val_def s_def by (simp add: SHP_process_seq)
    have eqt: "fdia_val (\<alpha> ;\<^sub>T \<beta>) f k t \<omega> = fdia_val \<alpha> f k t \<omega>"
      using eq True by blast
    show ?thesis
      using c unfolding continuous_within eqt
      by (rule Lim_transform_eventually) (use ev eq in \<open>auto elim: eventually_mono\<close>)
  next
    case False
    then have st: "s \<le> ereal t" by simp
    obtain a where a: "s = ereal a"
      using st s0 by (cases s) auto
    have at: "a \<le> t" using st a by simp
    show ?thesis
    proof (cases "SHP_process \<alpha> k a \<omega>")
      case None
      then have "SHP_time (\<alpha> ;\<^sub>T \<beta>) k \<omega> = s"
        using SHP_time_seq[of \<alpha> \<beta> k \<omega>] a unfolding s_def by simp
      with t st show ?thesis by simp
    next
      case (Some k')
      have eq: "fdia_val (\<alpha> ;\<^sub>T \<beta>) f k x \<omega> = fdia_val \<beta> f k' (x - a) \<omega>" if "a \<le> x" for x
      proof -
        have "\<not> ereal x < s" using that a by simp
        then show ?thesis
          using Some a that unfolding fdia_val_def s_def
          by (simp add: SHP_process_seq)
      qed
      have tt: "ereal (t - a) < SHP_time \<beta> k' \<omega>"
      proof -
        have h: "ereal t < ereal a + SHP_time \<beta> k' \<omega>"
          using t(2) Some a unfolding s_def by (simp add: SHP_time_seq)
        show ?thesis
        proof (cases "SHP_time \<beta> k' \<omega>")
          case (real b) with h show ?thesis by simp
        next
          case PInf then show ?thesis by simp
        next
          case MInf with h show ?thesis by simp
        qed
      qed
      have c: "continuous (at_right (t - a)) (\<lambda>x. fdia_val \<beta> f k' x \<omega>)"
        using B tt at by (simp add: field_simps)
      have fl: "filterlim (\<lambda>x. x - a) (at_right (t - a)) (at_right t)"
        by (simp add: filterlim_def filtermap_at_right_shift)
      have "((\<lambda>x. fdia_val \<beta> f k' (x - a) \<omega>) \<longlongrightarrow> fdia_val \<beta> f k' (t - a) \<omega>) (at_right t)"
        using c unfolding continuous_within
        by (rule filterlim_compose[OF _ fl])
      moreover have "eventually (\<lambda>x. fdia_val (\<alpha> ;\<^sub>T \<beta>) f k x \<omega> = fdia_val \<beta> f k' (x - a) \<omega>) (at_right t)"
        by (rule eventually_mono[OF eventually_at_right_less[of t]]) (use at eq in force)
      ultimately show ?thesis
        unfolding continuous_within eq[OF at, symmetric]
        by (rule Lim_transform_eventually[OF _ eventually_mono[OF _ ]]) auto
    qed
  qed
qed

context sdl_space
begin

lemma shp_measurable_seq:
  assumes a: "shp_time_measurable \<alpha>" and b: "shp_time_measurable \<beta>"
  shows "shp_time_measurable (\<alpha> ;\<^sub>T \<beta>)"
proof -
  note PM = measurable_snd measurable_fst
  have Ta: "(\<lambda>x. SHP_time \<alpha> (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using a unfolding shp_time_measurable_def by (simp add: split_def)
  have Pa: "(\<lambda>x. SHP_process \<alpha> (fst (snd x)) (fst x) (snd (snd x))) \<in>
      (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using a unfolding shp_time_measurable_def by (simp add: split_def)
  have Tb: "(\<lambda>x. SHP_time \<beta> (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using b unfolding shp_time_measurable_def by (simp add: split_def)
  have Pb: "(\<lambda>x. SHP_process \<beta> (fst (snd x)) (fst x) (snd (snd x))) \<in>
      (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using b unfolding shp_time_measurable_def by (simp add: split_def)
  have fk: "(fst :: 's \<times> 'a \<Rightarrow> 's) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S" by simp
  have sw: "(snd :: 's \<times> 'a \<Rightarrow> 'a) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M M" by simp
  (* real-valued stop time of alpha *)
  have Rt: "(\<lambda>x. real_of_ereal (SHP_time \<alpha> (fst x) (snd x))) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using Ta by measurable
  (* alpha's process at its stop time *)
  have H: "(\<lambda>x. SHP_process \<alpha> (fst x) (real_of_ereal (SHP_time \<alpha> (fst x) (snd x))) (snd x))
      \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  proof -
    have "(\<lambda>x. (real_of_ereal (SHP_time \<alpha> (fst x) (snd x)), x)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
      by (rule measurable_Pair[OF Rt measurable_ident_sets[OF refl]])
    from measurable_compose[OF this Pa] show ?thesis by simp
  qed
  show ?thesis
    unfolding shp_time_measurable_def
  proof (intro conjI)
    have g: "(\<lambda>(v, x). SHP_time \<beta> v (snd x)) \<in> S \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M (borel :: ereal measure)"
    proof -
      have "(\<lambda>y. (fst y, snd (snd y))) \<in> S \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
        by (intro measurable_Pair measurable_fst measurable_compose[OF measurable_snd measurable_snd])
      from measurable_compose[OF this Tb] show ?thesis by (simp add: split_def)
    qed
    have "(\<lambda>x. SHP_time \<alpha> (fst x) (snd x) + (case SHP_process \<alpha> (fst x) (real_of_ereal (SHP_time \<alpha> (fst x) (snd x))) (snd x) of
        None \<Rightarrow> 0 | Some v \<Rightarrow> SHP_time \<beta> v (snd x))) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    proof (rule borel_measurable_ereal_add[OF Ta])
      show "(\<lambda>x. case SHP_process \<alpha> (fst x) (real_of_ereal (SHP_time \<alpha> (fst x) (snd x))) (snd x) of
          None \<Rightarrow> 0 | Some v \<Rightarrow> SHP_time \<beta> v (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
        by (rule measurable_case_option_measure[OF H _ g]) simp
    qed
    then show "(\<lambda>(k, \<omega>). SHP_time (\<alpha> ;\<^sub>T \<beta>) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (simp add: SHP_time_seq split_def)
  next
    show "(\<lambda>(t, (k, \<omega>)). SHP_process (\<alpha> ;\<^sub>T \<beta>) k t \<omega>) \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
  proof -
    define PM where "PM = (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
    have Ta': "(\<lambda>x. SHP_time \<alpha> (fst (snd x)) (snd (snd x))) \<in> borel_measurable PM"
      unfolding PM_def using measurable_compose[OF measurable_snd[of "borel :: real measure" "S \<Otimes>\<^sub>M M"] Ta] by simp
    have tm: "(\<lambda>x. ereal (fst x)) \<in> borel_measurable PM"
      unfolding PM_def by measurable
    have G: "{x \<in> space PM. ereal (fst x) < SHP_time \<alpha> (fst (snd x)) (snd (snd x))} \<in> sets PM"
      using tm Ta' by measurable
    have H': "(\<lambda>x. SHP_process \<alpha> (fst (snd x)) (real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x)))
        \<in> PM \<rightarrow>\<^sub>M option_measure S"
      unfolding PM_def using measurable_compose[OF measurable_snd[of "borel :: real measure" "S \<Otimes>\<^sub>M M"] H] by simp
    have g: "(\<lambda>(v, x). SHP_process \<beta> v (fst x - real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x)))
        \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M option_measure S"
    proof -
      have r: "(\<lambda>x. real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) \<in> borel_measurable PM"
        using Ta' by measurable
      have "(\<lambda>y. (fst (snd y) - real_of_ereal (SHP_time \<alpha> (fst (snd (snd y))) (snd (snd (snd y)))),
              (fst y, snd (snd (snd y))))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
      proof (rule measurable_Pair)
        have a1: "(\<lambda>y. fst (snd y)) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M (borel :: real measure)"
          unfolding PM_def by measurable
        have a2: "(\<lambda>y. real_of_ereal (SHP_time \<alpha> (fst (snd (snd y))) (snd (snd (snd y))))) \<in> borel_measurable (S \<Otimes>\<^sub>M PM)"
          by (rule measurable_compose[OF measurable_snd r])
        from a1 a2 show "(\<lambda>y. fst (snd y) - real_of_ereal (SHP_time \<alpha> (fst (snd (snd y))) (snd (snd (snd y)))))
            \<in> borel_measurable (S \<Otimes>\<^sub>M PM)" by measurable
        show "(\<lambda>y. (fst y, snd (snd (snd y)))) \<in> S \<Otimes>\<^sub>M PM \<rightarrow>\<^sub>M S \<Otimes>\<^sub>M M"
          unfolding PM_def by measurable
      qed
      from measurable_compose[OF this Pb] show ?thesis by (simp add: split_def)
    qed
    have E: "(\<lambda>x. case SHP_process \<alpha> (fst (snd x)) (real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x)) of
          None \<Rightarrow> None | Some v \<Rightarrow> SHP_process \<beta> v (fst x - real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x)))
        \<in> PM \<rightarrow>\<^sub>M option_measure S"
      by (rule measurable_case_option_measure[OF H' measurable_const[of None] g]) (simp add: space_option_measure)
    have "(\<lambda>x. if ereal (fst x) < SHP_time \<alpha> (fst (snd x)) (snd (snd x))
            then SHP_process \<alpha> (fst (snd x)) (fst x) (snd (snd x))
            else (case SHP_process \<alpha> (fst (snd x)) (real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x)) of
              None \<Rightarrow> None | Some v \<Rightarrow> SHP_process \<beta> v (fst x - real_of_ereal (SHP_time \<alpha> (fst (snd x)) (snd (snd x)))) (snd (snd x))))
        \<in> PM \<rightarrow>\<^sub>M option_measure S"
      using Pa[folded PM_def] E G by (intro measurable_If) auto
    then show ?thesis
      unfolding PM_def by (simp add: SHP_process_seq split_def)
  qed
  qed
qed

end

subsection \<open> Iteration \<close>

lemma shp_rcont_pow: "shp_time_rcont \<alpha> f \<Longrightarrow> shp_time_rcont (SHP_pow_time n \<alpha>) f"
  by (induction n) (simp_all add: shp_rcont_test shp_rcont_seq)

text \<open> Right after @{term t}, the loop stays in the least power whose stop time lies
  strictly beyond @{term t}, so it inherits that power's right-continuity. \<close>

lemma shp_rcont_star:
  assumes A: "shp_time_rcont \<alpha> f"
  shows "shp_time_rcont (SHP_star_time \<alpha>) f"
  unfolding shp_time_rcont_def
proof (intro allI impI)
  fix k \<omega> and t :: real
  assume t0: "0 \<le> t" and tl: "ereal t < SHP_time (SHP_star_time \<alpha>) k \<omega>"
  define \<tau> where "\<tau> n = SHP_time (SHP_pow_time n \<alpha>) k \<omega>" for n
  have ex: "\<exists>n. ereal t < \<tau> n"
    using tl by (simp add: SHP_time_star less_SUP_iff \<tau>_def)
  define n0 where "n0 = (LEAST n. ereal t < \<tau> n)"
  have n0: "ereal t < \<tau> n0"
    unfolding n0_def using ex by (rule LeastI_ex)
  have below: "\<tau> m \<le> ereal t" if "m < n0" for m
    using not_less_Least[OF that[unfolded n0_def]] by (simp add: n0_def not_less)
  have eq: "SHP_process (SHP_star_time \<alpha>) k s \<omega> = SHP_process (SHP_pow_time n0 \<alpha>) k s \<omega>"
    if "t \<le> s" "ereal s < \<tau> n0" for s
  proof -
    have exs: "\<exists>n. ereal s < \<tau> n" using that by blast
    have "(LEAST n. ereal s < \<tau> n) = n0"
    proof (rule Least_equality)
      show "ereal s < \<tau> n0" by fact
      show "n0 \<le> m" if "ereal s < \<tau> m" for m
      proof (rule ccontr)
        assume "\<not> n0 \<le> m"
        then have "\<tau> m \<le> ereal t" by (intro below) simp
        moreover have "ereal t \<le> ereal s" using \<open>t \<le> s\<close> by simp
        ultimately show False using that by (meson leD order_trans)
      qed
    qed
    with exs show ?thesis by (simp add: SHP_process_star \<tau>_def)
  qed
  have ev: "eventually (\<lambda>s. t \<le> s \<and> ereal s < \<tau> n0) (at_right t)"
  proof (cases "\<tau> n0")
    case (real a)
    with n0 have "t < a" by simp
    then show ?thesis using real
      by (auto simp: eventually_at_right intro!: exI[of _ a])
  next
    case PInf
    show ?thesis
      by (rule eventually_mono[OF eventually_at_right_less[of t]]) (simp add: PInf)
  next
    case MInf with n0 show ?thesis by simp
  qed
  have c: "continuous (at_right t) (\<lambda>s. fdia_val (SHP_pow_time n0 \<alpha>) f k s \<omega>)"
    using shp_rcont_pow[OF A, of n0] t0 n0 unfolding shp_time_rcont_def \<tau>_def by blast
  have eqv: "fdia_val (SHP_star_time \<alpha>) f k s \<omega> = fdia_val (SHP_pow_time n0 \<alpha>) f k s \<omega>"
    if "t \<le> s" "ereal s < \<tau> n0" for s
    using eq[OF that] unfolding fdia_val_def by simp
  have eqt: "fdia_val (SHP_star_time \<alpha>) f k t \<omega> = fdia_val (SHP_pow_time n0 \<alpha>) f k t \<omega>"
    using eqv n0 by simp
  show "continuous (at_right t) (\<lambda>s. fdia_val (SHP_star_time \<alpha>) f k s \<omega>)"
    using c unfolding continuous_within eqt
    by (rule Lim_transform_eventually) (use ev eqv in \<open>auto elim: eventually_mono\<close>)
qed

context sdl_space
begin

lemma shp_measurable_pow: "shp_time_measurable \<alpha> \<Longrightarrow> shp_time_measurable (SHP_pow_time n \<alpha>)"
proof (induction n)
  case 0
  have "shp_time_measurable (SHP_test_time (\<lambda>_. True) :: ('a, 's) shp_time)"
    by (rule shp_measurable_test) simp
  then show ?case by simp
next
  case (Suc n)
  then show ?case by (simp add: shp_measurable_seq)
qed

lemma shp_measurable_star:
  assumes a: "shp_time_measurable \<alpha>"
  shows "shp_time_measurable (SHP_star_time \<alpha>)"
proof -
  define PM where "PM = (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M)"
  have T: "(\<lambda>x. SHP_time (SHP_pow_time n \<alpha>) (fst x) (snd x)) \<in> borel_measurable (S \<Otimes>\<^sub>M M)" for n
    using shp_measurable_pow[OF a, of n] unfolding shp_time_measurable_def by (simp add: split_def)
  have P: "(\<lambda>x. SHP_process (SHP_pow_time n \<alpha>) (fst (snd x)) (fst x) (snd (snd x))) \<in> PM \<rightarrow>\<^sub>M option_measure S" for n
    using shp_measurable_pow[OF a, of n] unfolding shp_time_measurable_def PM_def by (simp add: split_def)
  have T': "(\<lambda>x. SHP_time (SHP_pow_time n \<alpha>) (fst (snd x)) (snd (snd x))) \<in> borel_measurable PM" for n
    unfolding PM_def using measurable_compose[OF measurable_snd[of "borel :: real measure" "S \<Otimes>\<^sub>M M"] T[of n]] by simp
  have tm: "(\<lambda>x. ereal (fst x)) \<in> borel_measurable PM"
    unfolding PM_def by measurable
  have Lt: "Measurable.pred PM (\<lambda>x. ereal (fst x) < SHP_time (SHP_pow_time n \<alpha>) (fst (snd x)) (snd (snd x)))" for n
    using tm T' by measurable
  have Le: "Measurable.pred PM (\<lambda>x. ereal (fst x) \<le> SHP_time (SHP_pow_time n \<alpha>) (fst (snd x)) (snd (snd x)))" for n
    using tm T' by measurable
  have NN: "Measurable.pred PM (\<lambda>x. SHP_process (SHP_pow_time n \<alpha>) (fst (snd x)) (fst x) (snd (snd x)) = None)" for n
    unfolding pred_def by (rule pred_None_option_measure[OF P])
  have LL: "Measurable.pred PM (\<lambda>x. loop_last_time \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n)" for n
    unfolding loop_last_time_def using Le[of n] Le[of "Suc n"] NN[of n] NN[of "Suc n"] by measurable
  have sel: "(\<lambda>x. SHP_process (SHP_pow_time (N x) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))) \<in> PM \<rightarrow>\<^sub>M option_measure S"
    if N: "N \<in> PM \<rightarrow>\<^sub>M count_space UNIV" for N
    by (rule measurable_compose_countable'[OF P N]) simp
  show ?thesis
    unfolding shp_time_measurable_def
  proof (intro conjI)
    show "(\<lambda>(k, \<omega>). SHP_time (SHP_star_time \<alpha>) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      using T by (simp add: SHP_time_star split_def)
    have "(\<lambda>x. if \<exists>n. ereal (fst x) < SHP_time (SHP_pow_time n \<alpha>) (fst (snd x)) (snd (snd x))
          then SHP_process (SHP_pow_time (LEAST n. ereal (fst x) < SHP_time (SHP_pow_time n \<alpha>) (fst (snd x)) (snd (snd x))) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))
          else if \<exists>n. loop_last_time \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n
          then SHP_process (SHP_pow_time (LEAST n. loop_last_time \<alpha> (fst (snd x)) (snd (snd x)) (fst x) n) \<alpha>) (fst (snd x)) (fst x) (snd (snd x))
          else None) \<in> PM \<rightarrow>\<^sub>M option_measure S"
      using Lt LL by (intro measurable_If sel measurable_Least measurable_const) (auto simp: space_option_measure)
    then show "(\<lambda>(t, (k, \<omega>)). SHP_process (SHP_star_time \<alpha>) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      unfolding PM_def by (simp add: SHP_process_star split_def)
  qed
qed

end

end

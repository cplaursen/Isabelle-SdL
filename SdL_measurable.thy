theory SdL_measurable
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

definition shp_measurable :: "('a, 's) shp \<Rightarrow> bool" where
"shp_measurable \<alpha> \<longleftrightarrow>
   (\<lambda>(k, \<omega>). SHP_time \<alpha> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M) \<and>
   (\<lambda>(t, (k, \<omega>)). SHP_process \<alpha> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"

end

text \<open> Right-continuity of the formula's value along every trajectory, before the stop
  time. It does not depend on the measure spaces. \<close>

definition shp_rcont :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> bool" where
"shp_rcont \<alpha> f \<longleftrightarrow> (\<forall>k \<omega> t. 0 \<le> t \<longrightarrow> ereal t < SHP_time \<alpha> k \<omega>
   \<longrightarrow> continuous (at_right t) (\<lambda>s. fdia_val \<alpha> f k s \<omega>))"

context sdl_space
begin

lemma shp_measurable_time:
  assumes "shp_measurable \<alpha>" "k \<in> space S"
  shows "SHP_time \<alpha> k \<in> borel_measurable M"
proof -
  have "(\<lambda>(k, \<omega>). SHP_time \<alpha> k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    using assms(1) unfolding shp_measurable_def by simp
  from measurable_compose[OF measurable_Pair1'[OF assms(2)] this] show ?thesis
    by simp
qed

lemma fdia_val_measurable:
  assumes "shp_measurable \<alpha>" "sdl_measurable f" "k \<in> space S" "T \<in> borel_measurable M"
  shows "(\<lambda>\<omega>. fdia_val \<alpha> f k (T \<omega>) \<omega>) \<in> borel_measurable M"
proof -
  have P: "(\<lambda>(t, (k, \<omega>)). SHP_process \<alpha> k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    using assms(1) unfolding shp_measurable_def by simp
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
  assumes "shp_measurable \<alpha>" "sdl_measurable f" "shp_rcont \<alpha> f" "k \<in> space S"
  shows "(\<lambda>\<omega>. SdL_fdia \<alpha> f k \<omega>) \<in> borel_measurable M"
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
    using assms(3) that unfolding shp_rcont_def by blast
qed

end

subsection \<open> Closure of measurability and right-continuity \<close>

lemma shp_rcont_discrete: "shp_rcont (discrete_SHP P) f"
  unfolding shp_rcont_def by simp

lemma shp_rcont_assign: "shp_rcont (SHP_assign \<sigma>) f"
  unfolding shp_rcont_def by simp

lemma shp_rcont_rand_assign: "shp_rcont (SHP_rand_assign l X) f"
  unfolding shp_rcont_def by simp

lemma shp_rcont_test: "shp_rcont (SHP_test H) f"
  unfolding shp_rcont_def SHP_test_def by simp

lemma shp_rcont_cond: "shp_rcont \<alpha> f \<Longrightarrow> shp_rcont \<beta> f \<Longrightarrow> shp_rcont (SHP_cond b \<alpha> \<beta>) f"
  unfolding shp_rcont_def by (simp add: SHP_cond.rep_eq SHP_process_def SHP_time_def fdia_val_def)

context sdl_space
begin

lemma shp_measurable_discrete:
  "(\<lambda>(k, \<omega>). P k \<omega>) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S \<Longrightarrow> shp_measurable (discrete_SHP P)"
  unfolding shp_measurable_def
proof (intro conjI)
  assume P: "(\<lambda>(k, \<omega>). P k \<omega>) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M option_measure S"
  show "(\<lambda>(k, \<omega>). SHP_time (discrete_SHP P) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
    by simp
  have "(\<lambda>(k, \<omega>). P k \<omega>) \<circ> snd \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (rule measurable_comp[OF measurable_snd P])
  then show "(\<lambda>(t, (k, \<omega>)). SHP_process (discrete_SHP P) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
    by (simp add: comp_def split_def)
qed

lemma shp_measurable_assign: "\<sigma> \<in> S \<rightarrow>\<^sub>M S \<Longrightarrow> shp_measurable (SHP_assign \<sigma>)"
  unfolding SHP_assign_def
  by (rule shp_measurable_discrete) (simp add: split_def measurable_compose[OF _ measurable_Some_option_measure] measurable_compose[OF measurable_fst])

lemma shp_measurable_rand_assign:
  "(\<lambda>(k, \<omega>). put\<^bsub>l\<^esub> k (X \<omega>)) \<in> S \<Otimes>\<^sub>M M \<rightarrow>\<^sub>M S \<Longrightarrow> shp_measurable (SHP_rand_assign l X)"
  unfolding SHP_rand_assign_def
  by (rule shp_measurable_discrete) (simp add: split_def measurable_compose[OF _ measurable_Some_option_measure])

lemma shp_measurable_test: "{k \<in> space S. H k} \<in> sets S \<Longrightarrow> shp_measurable (SHP_test H)"
  unfolding SHP_test_def
  by (rule shp_measurable_discrete) (simp add: split_def)

lemma shp_measurable_cond:
  "{k \<in> space S. b k} \<in> sets S \<Longrightarrow> shp_measurable \<alpha> \<Longrightarrow> shp_measurable \<beta> \<Longrightarrow> shp_measurable (SHP_cond b \<alpha> \<beta>)"
  unfolding shp_measurable_def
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
  show "(\<lambda>(k, \<omega>). SHP_time (SHP_cond b \<alpha> \<beta>) k \<omega>) \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
  proof -
    have h: "(\<lambda>x. if b (fst x) then (case x of (k, \<omega>) \<Rightarrow> SHP_time \<alpha> k \<omega>) else (case x of (k, \<omega>) \<Rightarrow> SHP_time \<beta> k \<omega>))
      \<in> borel_measurable (S \<Otimes>\<^sub>M M)"
      by (rule measurable_If[OF conjunct1[OF A] conjunct1[OF B] g1])
    have eq: "(\<lambda>x. case x of (k, \<omega>) \<Rightarrow> SHP_time (SHP_cond b \<alpha> \<beta>) k \<omega>) =
      (\<lambda>x. if b (fst x) then (case x of (k, \<omega>) \<Rightarrow> SHP_time \<alpha> k \<omega>) else (case x of (k, \<omega>) \<Rightarrow> SHP_time \<beta> k \<omega>))"
      by (rule ext) (auto simp: SHP_time_def SHP_cond.rep_eq split: prod.splits)
    show ?thesis by (subst eq) (rule h)
  qed
  show "(\<lambda>(t, (k, \<omega>)). SHP_process (SHP_cond b \<alpha> \<beta>) k t \<omega>) \<in> borel \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
  proof -
    have h: "(\<lambda>x. if b (fst (snd x)) then (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<alpha> k t \<omega>) else (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<beta> k t \<omega>))
      \<in> (borel :: real measure) \<Otimes>\<^sub>M (S \<Otimes>\<^sub>M M) \<rightarrow>\<^sub>M option_measure S"
      by (rule measurable_If[OF conjunct2[OF A] conjunct2[OF B] g2])
    have eq: "(\<lambda>x. case x of (t, k, \<omega>) \<Rightarrow> SHP_process (SHP_cond b \<alpha> \<beta>) k t \<omega>) =
      (\<lambda>x. if b (fst (snd x)) then (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<alpha> k t \<omega>) else (case x of (t, k, \<omega>) \<Rightarrow> SHP_process \<beta> k t \<omega>))"
      by (rule ext) (auto simp: SHP_process_def SHP_cond.rep_eq split: prod.splits)
    show ?thesis by (subst eq) (rule h)
  qed
qed

end

end

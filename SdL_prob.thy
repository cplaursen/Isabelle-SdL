theory SdL_prob
  imports SdL "HOL-Probability.Probability"
begin

(*
  Platzer theorem 4, Oksendal theorem 7.3.3

 Consider X : [0, \<infinity>) \<times> \<Omega> \<Rightarrow> \<real>\<^sup>d which solves the SDE
  dX\<^sub>t = b(X\<^sub>t)dt + \<sigma>(X\<^sub>t) dW\<^sub>t

 Let f \<in> C\<^sup>2(\<real>\<^sup>d, \<real>) be compactly supported. Then A f is defined and

  A (f x) = L (f x) = (\<Sum>i. b\<^sub>i(x) (\<partial>f/\<partial>x\<^sub>i)(x))
                 + 1/2(\<Sum>i,j. (\<sigma>(x)\<sigma>(x)\<^sup>* )\<^bsub>i,j\<^esub> (\<partial>\<^sup>2f/ \<partial>x\<^sub>i \<partial>x\<^sub>j)(x)) *)

(* definition L :: "('a \<Longrightarrow> 's) \<Rightarrow> (real \<Rightarrow> 's subst) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl" where
"L x b \<sigma> f \<equiv> \<D>\<^bsub>x\<^esub>\<langle> b \<rangle> f" *)

consts L :: "(real \<Rightarrow> 's subst) \<Rightarrow> (real \<Rightarrow> 'a \<Rightarrow> 's \<Rightarrow> 's \<Rightarrow> 's) \<Rightarrow> ('a, 's) sdl \<Rightarrow> ('a, 's) sdl"

(* Question: what's the best way of supplying/constructing this probability measure? *)
(* consts M :: "'a measure" *)

lemma distr: "\<P>(\<omega> in M. SdL_fdia (SHP_rand_assign l X) f Z \<omega> \<in> S \<omega>) =
      \<integral>\<omega>. indicator (S \<omega>) (SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega>) \<partial>M"
proof -
  have pw: "SdL_fdia (SHP_rand_assign l X) f Z \<omega> =
    SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega>" for \<omega>
    by (simp add: SHP_rand_assign_def fdia_discrete_app assign)
  define A where "A = {\<omega> \<in> space M. SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega> \<in> S \<omega>}"
  have lhs: "\<P>(\<omega> in M. SdL_fdia (SHP_rand_assign l X) f Z \<omega> \<in> S \<omega>) = measure M A"
    unfolding A_def pw measure_def by simp
  have rhs: "(\<integral>\<omega>. indicator (S \<omega>) (SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega>) \<partial>M) = \<integral>\<omega>. indicator A \<omega> \<partial>M"
    by (rule Bochner_Integration.integral_cong[OF refl]) (simp add: A_def indicator_def)
  have Asub: "A \<subseteq> space M" by (auto simp: A_def)
  show ?thesis unfolding lhs rhs
  proof (cases "A \<in> sets M")
    case True
    show "measure M A = \<integral>\<omega>. indicator A \<omega> \<partial>M"
    proof (cases "emeasure M A < \<infinity>")
      case True
      with \<open>A \<in> sets M\<close> show ?thesis by (simp add: integral_indicator measure_def)
    next
      case False
      hence inf: "emeasure M A = \<infinity>" by (simp add: not_less top_unique)
      have ni: "\<not> integrable M (indicator A :: _ \<Rightarrow> real)"
        using \<open>A \<in> sets M\<close> inf by (simp add: integrable_indicator_iff)
      show ?thesis by (simp add: not_integrable_integral_eq[OF ni] measure_def inf Int_absorb2[OF Asub])
    qed
  next
    case False
    have ni: "\<not> integrable M (indicator A :: _ \<Rightarrow> real)"
    proof
      assume "integrable M (indicator A :: _ \<Rightarrow> real)"
      hence "A \<inter> space M \<in> sets M" by (simp add: integrable_indicator_iff)
      thus False using False Int_absorb2[OF Asub] by simp
    qed
    show "measure M A = \<integral>\<omega>. indicator A \<omega> \<partial>M"
      by (simp add: not_integrable_integral_eq[OF ni] measure_def Int_absorb2[OF Asub] emeasure_notin_sets[OF False])
  qed
qed

subsection \<open> Measurability of the diamond \<close>

text \<open> The value of a formula along a trajectory at time @{term t}; 0 where the
  trajectory is undefined. \<close>

definition fdia_val :: "('a, 's) shp \<Rightarrow> ('a, 's) sdl \<Rightarrow> 's \<Rightarrow> real \<Rightarrow> 'a \<Rightarrow> ereal" where
"fdia_val \<alpha> f k t \<omega> = (case SHP_process \<alpha> k t \<omega> of Some v \<Rightarrow> app_sdl f v \<omega> | None \<Rightarrow> 0)"

lemma fdia_eq_Sup_val:
  "SdL_fdia \<alpha> f k \<omega> = \<Squnion>{fdia_val \<alpha> f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time \<alpha> k \<omega>}"
  unfolding fdia_val_def SdL_fdia.rep_eq SHP_process.rep_eq SHP_time.rep_eq by simp

text \<open> The supremum over @{term "[0, \<tau>]"} reduces to the endpoint value and a countable
  supremum over rational times below @{term \<tau>}, given right-continuous values. \<close>

lemma fdia_measurable:
  assumes "SHP_time \<alpha> k \<in> borel_measurable M"
    and "\<And>t. 0 \<le> t \<Longrightarrow> (\<lambda>\<omega>. fdia_val \<alpha> f k t \<omega>) \<in> borel_measurable M"
    and "(\<lambda>\<omega>. fdia_val \<alpha> f k (real_of_ereal (SHP_time \<alpha> k \<omega>)) \<omega>) \<in> borel_measurable M"
    and "\<And>\<omega> t. 0 \<le> t \<Longrightarrow> ereal t < SHP_time \<alpha> k \<omega>
           \<Longrightarrow> continuous (at_right t) (\<lambda>s. fdia_val \<alpha> f k s \<omega>)"
  shows "(\<lambda>\<omega>. SdL_fdia \<alpha> f k \<omega>) \<in> borel_measurable M"
proof -
  define \<tau> where "\<tau> = SHP_time \<alpha> k"
  define v where "v = fdia_val \<alpha> f k"
  define T where "T \<omega> = (\<Squnion>r::rat. if 0 \<le> real_of_rat r \<and> ereal (real_of_rat r) < \<tau> \<omega>
                          then v (real_of_rat r) \<omega> else -\<infinity>)" for \<omega>
  have key: "SdL_fdia \<alpha> f k \<omega> = max (v (real_of_ereal (\<tau> \<omega>)) \<omega>) (T \<omega>)" for \<omega>
  proof (rule antisym)
    have tn: "0 \<le> \<tau> \<omega>" by (simp add: \<tau>_def)
    have endp: "0 \<le> real_of_ereal (\<tau> \<omega>) \<and> ereal (real_of_ereal (\<tau> \<omega>)) \<le> \<tau> \<omega>"
      using tn by (cases "\<tau> \<omega>") auto
    show "SdL_fdia \<alpha> f k \<omega> \<le> max (v (real_of_ereal (\<tau> \<omega>)) \<omega>) (T \<omega>)"
      unfolding fdia_eq_Sup_val
    proof (rule Sup_least, safe)
      fix t :: real assume t: "0 \<le> t" "ereal t \<le> SHP_time \<alpha> k \<omega>"
      hence t': "ereal t \<le> \<tau> \<omega>" by (simp add: \<tau>_def)
      show "fdia_val \<alpha> f k t \<omega> \<le> max (v (real_of_ereal (\<tau> \<omega>)) \<omega>) (T \<omega>)"
      proof (cases "ereal t = \<tau> \<omega>")
        case True
        hence "t = real_of_ereal (\<tau> \<omega>)" by (simp add: True[symmetric])
        thus ?thesis by (simp add: v_def)
      next
        case False
        with t' have lt: "ereal t < \<tau> \<omega>" by simp
        have "v t \<omega> \<le> T \<omega>"
        proof (rule ccontr)
          assume "\<not> v t \<omega> \<le> T \<omega>"
          hence R: "T \<omega> < v t \<omega>" by simp
          have tend: "((\<lambda>s. v s \<omega>) \<longlongrightarrow> v t \<omega>) (at_right t)"
            using assms(4)[OF t(1) lt[unfolded \<tau>_def]] unfolding v_def continuous_within by simp
          from order_tendstoD(1)[OF tend R]
          have "\<exists>b>t. \<forall>y\<in>{t<..<b}. T \<omega> < v y \<omega>"
            by (auto simp: eventually_at_right_field)
          then obtain b where b: "b > t" "\<And>y. t < y \<Longrightarrow> y < b \<Longrightarrow> T \<omega> < v y \<omega>"
            by auto
          from ereal_dense2[OF lt] obtain u where u: "ereal t < ereal u" "ereal u < \<tau> \<omega>"
            by (auto simp: ereal_less)
          have "t < min b u" using b(1) u(1) by simp
          from Rats_dense_in_real[OF this] obtain q where "q \<in> \<rat>" "t < q" "q < min b u" by auto
          then obtain r where r: "q = of_rat r" using Rats_def by auto
          have rq: "real_of_rat r = q" using r by (simp add: of_rat_def)
          have "ereal q < \<tau> \<omega>" proof -
            have "q < u" using \<open>q < min b u\<close> by simp
            hence "ereal q < ereal u" by simp
            thus ?thesis using u(2) by (rule less_trans)
          qed
          hence "(if 0 \<le> real_of_rat r \<and> ereal (real_of_rat r) < \<tau> \<omega> then v (real_of_rat r) \<omega> else -\<infinity>) = v q \<omega>"
            using rq t(1) \<open>t < q\<close> by simp
          moreover have "(if 0 \<le> real_of_rat r \<and> ereal (real_of_rat r) < \<tau> \<omega> then v (real_of_rat r) \<omega> else -\<infinity>) \<le> T \<omega>"
            unfolding T_def by (rule SUP_upper) simp
          ultimately show False using b(2)[OF \<open>t < q\<close>] \<open>q < min b u\<close> by auto
        qed
        thus ?thesis by (simp add: v_def le_max_iff_disj)
      qed
    qed
    show "max (v (real_of_ereal (\<tau> \<omega>)) \<omega>) (T \<omega>) \<le> SdL_fdia \<alpha> f k \<omega>"
      unfolding fdia_eq_Sup_val
    proof (intro max.boundedI)
      show "v (real_of_ereal (\<tau> \<omega>)) \<omega> \<le> \<Squnion>{fdia_val \<alpha> f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time \<alpha> k \<omega>}"
        unfolding v_def by (rule Sup_upper) (use endp in \<open>auto simp: \<tau>_def\<close>)
      show "T \<omega> \<le> \<Squnion>{fdia_val \<alpha> f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time \<alpha> k \<omega>}"
        unfolding T_def
      proof (rule SUP_least)
        fix r :: rat
        show "(if 0 \<le> real_of_rat r \<and> ereal (real_of_rat r) < \<tau> \<omega> then v (real_of_rat r) \<omega> else -\<infinity>) \<le> \<Squnion>{fdia_val \<alpha> f k t \<omega> | t. 0 \<le> t \<and> ereal t \<le> SHP_time \<alpha> k \<omega>}"
          by (auto simp: v_def \<tau>_def intro!: Sup_upper)
      qed
    qed
  qed
  have meas_T: "T \<in> borel_measurable M"
    unfolding T_def
  proof (intro borel_measurable_SUP)
    fix r :: rat
    show "(\<lambda>\<omega>. if 0 \<le> real_of_rat r \<and> ereal (real_of_rat r) < \<tau> \<omega> then v (real_of_rat r) \<omega> else -\<infinity>) \<in> borel_measurable M"
    proof (cases "0 \<le> real_of_rat r")
      case True
      have "{\<omega> \<in> space M. ereal (real_of_rat r) < \<tau> \<omega>} \<in> sets M"
        unfolding \<tau>_def by (rule predE) (use assms(1) in measurable)
      thus ?thesis using True assms(2)[OF True] unfolding v_def
        by (intro measurable_If) auto
    next
      case False
      thus ?thesis by simp
    qed
  qed (rule countableI_type)
  have "(\<lambda>\<omega>. max (v (real_of_ereal (\<tau> \<omega>)) \<omega>) (T \<omega>)) \<in> borel_measurable M"
    using assms(3) meas_T unfolding v_def \<tau>_def by (intro borel_measurable_max) auto
  thus ?thesis using key by simp
qed

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
axiomatization where
  diff: "\<lbrakk>prob_space M; 0 < k; \<And>\<omega>. SdL_fdia \<alpha> f Z \<omega> \<le> ereal (k * p); 0 \<le> f;
          SdL_imp H (L b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
    \<P>(\<omega> in M. ereal k \<le> SdL_fdia (\<alpha> ; SDE b \<sigma> H) f Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>

end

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
  have ind: "indicator (S \<omega>) (SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega>) = (indicator A \<omega> :: real)"
    if "\<omega> \<in> space M" for \<omega> using that by (simp add: A_def indicator_def)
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

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
axiomatization where
  diff: "\<lbrakk>prob_space M; 0 < k; \<And>\<omega>. SdL_fdia \<alpha> f Z \<omega> \<le> ereal (k * p); 0 \<le> f;
          SdL_imp H (L b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
    \<P>(\<omega> in M. ereal k \<le> SdL_fdia (\<alpha> ; SDE b \<sigma> H) f Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>

end

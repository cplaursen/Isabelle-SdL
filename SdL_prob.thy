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

text_raw \<open>\DefineSnippet{SdL_axioms_prob}{\<close>
axiomatization where
  distr: "\<P>(\<omega> in M. SdL_fdia (SHP_rand_assign l X) f Z \<omega> \<in> S \<omega>) =
      \<integral>\<omega>. indicator (S \<omega>) (SdL_fdia (SHP_assign (\<lambda>x. put\<^bsub>l\<^esub> x (X \<omega>))) f Z \<omega>) \<partial>M" and
  diff: "\<lbrakk>\<forall>\<omega>. SdL_fdia \<alpha> (SdL_imp H f) Z \<omega> \<le> k*p; SdL_imp H f \<ge> 0; SdL_imp H (L b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
  \<P>(\<omega> in M. (SdL_fdia \<alpha> (SdL_fdia (SDE b \<sigma> H) f) Z \<omega>) \<ge> k) \<le> p"
text_raw \<open>}%EndSnippet\<close>

text_raw \<open>\DefineSnippet{diff_prime}{\<close>
lemma (in prob_space) diff':
  assumes "\<And>\<omega>. SdL_fdia \<alpha> (SdL_imp H f) Z \<omega> \<le> k*p" "SdL_imp H f \<ge> 0" "SdL_imp H (L b \<sigma> f) \<le> 0"
    shows "\<P>(\<omega> in M. (SdL_fdia (\<alpha> ; SDE b \<sigma> H) f) Z \<omega> \<ge> k) \<le> p"
text_raw \<open>}%EndSnippet\<close>
proof -
  have "SdL_fdia (\<alpha> ; SDE b \<sigma> H) f \<le> SdL_fdia \<alpha> (SdL_fdia (SDE b \<sigma> H) f)"
    using seq_cont by blast
  then have "\<P>(\<omega> in M. (SdL_fdia (\<alpha> ; SDE b \<sigma> H) f Z \<omega>) \<ge> k) \<le>
            \<P>(\<omega> in M. (SdL_fdia \<alpha> (SdL_fdia (SDE b \<sigma> H) f) Z \<omega>) \<ge> k)"
    apply (intro finite_measure_mono) 
    sorry (* need measurability *)
  then show ?thesis
    by (auto intro: assms diff order_trans)
qed

end

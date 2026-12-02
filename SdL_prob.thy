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
  diff: "\<lbrakk>prob_space M; 0 < k; \<And>\<omega>. SdL_fdia \<alpha> f Z \<omega> \<le> ereal (k * p); 0 \<le> f;
          SdL_imp H (L b \<sigma> f) \<le> 0\<rbrakk> \<Longrightarrow>
    \<P>(\<omega> in M. ereal k \<le> SdL_fdia (\<alpha> ; SDE b \<sigma> H) f Z \<omega>) \<le> p"
text_raw \<open>}%EndSnippet\<close>

end

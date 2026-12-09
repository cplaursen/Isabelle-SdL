theory SHP_Fresh_Multi_Model
  imports "SdL_Fresh.SHP_Fresh_Time" "Ito_Integral.Multi_Wiener_Shift_Markov"
begin

section \<open>The canonical model of fresh randomness for several drivers\<close>

text \<open>The assumptions of @{locale sdl_multi_fresh} are satisfiable (non-vacuity). The outcome
  space is the product of the Wiener measure on paths of the whole family of drivers
  (@{const multi_wiener}) and an i.i.d. stream of uniform draws on the unit interval
  (@{const multi_fresh_model}). The drivers are the coordinate processes of the path, the
  filtration is their joint natural filtration, the time shift restarts all the paths and keeps
  the stream, the draw shift drops the first draw, and the current draw is the first draw. The
  index type is any finite type @{typ 'i} and the state measure is arbitrary. This is the
  several-driver analogue of @{text fresh_model_sdl_fresh}, and it makes the examples built on
  @{locale sdl_multi_fresh} (@{text SdL_example_2noise}) non-vacuous.\<close>

theorem multi_fresh_model_sdl_multi_fresh:
  "sdl_multi_fresh (multi_fresh_model :: 'i::finite multi_fresh measure) multi_fresh_F
     multi_fresh_W multi_fresh_shift multi_fresh_drop multi_fresh_draw"
proof (intro sdl_multi_fresh.intro sdl_multi_brownian.intro sdl_fresh_base.intro sdl_filtered.intro
    fresh_outcome.intro sdl_fresh_base_axioms.intro sdl_multi_fresh_axioms.intro)
  show "relative_multi_brownian (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_F multi_fresh_W"
    by (rule multi_fresh_relative_multi_brownian)
  interpret R: relative_multi_brownian "multi_fresh_model :: 'i multi_fresh measure" multi_fresh_F multi_fresh_W
    by (rule multi_fresh_relative_multi_brownian)
  show "filtered_probability_space (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_F"
    by (rule R.filtered_probability_space_axioms)
  show "sdl_space (multi_fresh_model :: 'i multi_fresh measure)"
    unfolding sdl_space_def by (rule prob_space_multi_fresh_model)
  show "multi_fresh_shift 0 \<omega> = \<omega>" for \<omega> :: "'i multi_fresh" by simp
  show "multi_fresh_shift t (multi_fresh_shift s \<omega>) = multi_fresh_shift (s + t) \<omega>"
    if "0 \<le> s" "0 \<le> t" for s t and \<omega> :: "'i multi_fresh"
    using that by (rule multi_fresh_shift_add)
  show "multi_fresh_shift t (multi_fresh_drop \<omega>) = multi_fresh_drop (multi_fresh_shift t \<omega>)"
    for t and \<omega> :: "'i multi_fresh"
    by (rule multi_fresh_shift_drop)
  show "(\<lambda>p. multi_fresh_shift (fst p) (snd p)) \<in> (borel :: real measure) \<Otimes>\<^sub>M (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow>\<^sub>M multi_fresh_model"
    by (rule multi_fresh_shift_joint_measurable)
  show "distr (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_model (multi_fresh_shift t) = multi_fresh_model"
    if "0 \<le> t" for t
    using that by (rule multi_fresh_shift_preserving)
  show "prob_space.indep_set (multi_fresh_model :: 'i multi_fresh measure) (sets (multi_fresh_F s))
      (sets (vimage_algebra (space multi_fresh_model) (multi_fresh_shift s) multi_fresh_model))"
    if "0 \<le> s" for s
    using that by (rule multi_fresh_shift_indep_past)
  show "multi_fresh_drop \<in> (multi_fresh_model :: 'i multi_fresh measure) \<rightarrow>\<^sub>M multi_fresh_model"
    by (rule multi_fresh_drop_measurable)
  show "distr (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_model multi_fresh_drop = multi_fresh_model"
    by (rule multi_fresh_drop_preserving)
  show "multi_fresh_draw \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)"
    by (rule multi_fresh_draw_measurable)
  show "distr (multi_fresh_model :: 'i multi_fresh measure) borel multi_fresh_draw = uniform_measure lborel {0..1}"
    using multi_fresh_draw_uniform by simp
  show "multi_fresh_draw (multi_fresh_shift t \<omega>) = multi_fresh_draw \<omega>" for t and \<omega> :: "'i multi_fresh"
    by (rule multi_fresh_draw_shift)
  show "prob_space.indep_set (multi_fresh_model :: 'i multi_fresh measure)
      (sets (vimage_algebra (space multi_fresh_model) multi_fresh_draw borel))
      (sets (vimage_algebra (space multi_fresh_model) multi_fresh_drop multi_fresh_model))"
    by (rule multi_fresh_draw_indep_drop)
  show "\<exists>\<F> :: ('i multi_fresh \<Rightarrow> real) set. (\<forall>f\<in>\<F>. f \<in> borel_measurable (multi_fresh_model :: 'i multi_fresh measure)) \<and>
     sets (multi_fresh_model :: 'i multi_fresh measure) \<subseteq> sigma_sets (space multi_fresh_model)
       {f -` V \<inter> space multi_fresh_model | f V. f \<in> \<F> \<and> V \<in> sets borel} \<and>
     (\<forall>f\<in>\<F>. \<forall>\<omega>\<in>space multi_fresh_model. \<forall>t\<ge>0. continuous (at_right t) (\<lambda>s. f (multi_fresh_shift s \<omega>)))"
    by (rule multi_fresh_model_generated)
  show "process (multi_fresh_W i) t (multi_fresh_shift s \<omega>) = process (multi_fresh_W i) (s + t) \<omega> - process (multi_fresh_W i) s \<omega>"
    if "0 \<le> s" "0 \<le> t" "\<omega> \<in> space (multi_fresh_model :: 'i multi_fresh measure)" for i s t \<omega>
    using that by (rule multi_fresh_W_shift)
  show "process (multi_fresh_W i) t (multi_fresh_drop \<omega>) = process (multi_fresh_W i) t \<omega>"
    for i t and \<omega> :: "'i multi_fresh"
    by (rule multi_fresh_W_drop)
  show "filtered_probability_space (multi_fresh_model :: 'i multi_fresh measure) multi_fresh_F"
    by (rule R.filtered_probability_space_axioms)
  show "sdl_space (multi_fresh_model :: 'i multi_fresh measure)"
    unfolding sdl_space_def by (rule prob_space_multi_fresh_model)
qed

text \<open>The global interpretation keeps the index type polymorphic.\<close>

interpretation multi_fresh_model: sdl_multi_fresh "multi_fresh_model :: 'i::finite multi_fresh measure"
    multi_fresh_F multi_fresh_W S multi_fresh_shift multi_fresh_drop multi_fresh_draw
  for S :: "'s measure"
  by (rule multi_fresh_model_sdl_multi_fresh)

end

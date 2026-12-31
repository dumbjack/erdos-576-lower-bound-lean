/-
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Complex MeasureTheory Filter Topology intervalIntegral
open scoped Real

namespace Erdos576.PNT

/-- Truncated Laplace transform $g_T(z) = \int_0^T f(t) e^{-zt}\,dt$. -/
noncomputable def truncLaplace (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, f t * Complex.exp (-z * (t : ℂ))

/-- Newman's kernel $K_{R, T}(z) = e^{Tz} (1 + z^2 / R^2)$. -/
noncomputable def newmanKernel (R T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)

lemma differentiable_newmanKernel (R T : ℝ) : Differentiable ℂ (newmanKernel R T) := by
  intro z
  unfold newmanKernel
  fun_prop

lemma newmanKernel_zero (R T : ℝ) : newmanKernel R T 0 = 1 := by
  simp [newmanKernel]

/-- On the circle $|z| = R$, $|1 + z^2 / R^2| = 2 |\cos\theta|$. -/
lemma norm_one_add_sq_div_sq_on_circle {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖(1 : ℂ) + ((R : ℂ) * Complex.exp (θ * I)) ^ 2 / (R : ℂ) ^ 2‖ =
      2 * |Real.cos θ| := by
  have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have h1 : (1 : ℂ) + ((R : ℂ) * Complex.exp (θ * I)) ^ 2 / (R : ℂ) ^ 2 =
      Complex.exp (θ * I) * (Complex.exp (-(θ * I)) + Complex.exp (θ * I)) := by
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR0), mul_add, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, ← Complex.exp_add, ← two_mul, sq, ← Complex.exp_add]
    ring_nf
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcos : Complex.exp (-(θ * I)) + Complex.exp (θ * I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show -(θ * I) = ((-θ : ℝ) : ℂ) * I by simp]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_cos]
    ring
  rw [hcos, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Bound on Newman's kernel on the circle $z = R e^{i\theta}$:
$\|K_{R, T}(R e^{i\theta})\| = 2 |\cos\theta| e^{T R \cos\theta}$. -/
lemma norm_newmanKernel_on_circle {R : ℝ} (hR : 0 < R) (T θ : ℝ) :
    ‖newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))‖ =
      2 * |Real.cos θ| * Real.exp (T * R * Real.cos θ) := by
  rw [newmanKernel, norm_mul, norm_one_add_sq_div_sq_on_circle hR θ, Complex.norm_exp]
  have hre : ((T : ℂ) * ((R : ℂ) * Complex.exp (θ * I))).re = T * R * Real.cos θ := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  rw [hre, mul_comm]

/-- `truncLaplace f T` is entire for bounded measurable `f` and `0 ≤ T`. -/
lemma differentiable_truncLaplace {f : ℝ → ℂ} {B : ℝ} (hf_meas : Measurable f)
    (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (truncLaplace f T) := by
  intro z₀
  have h_eq : truncLaplace f T =
      fun z => ∫ t in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ)) := by
    ext z
    rw [truncLaplace, intervalIntegral.integral_of_le hT]
  rw [h_eq]
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * f t * Complex.exp (-z * (t : ℂ))
  let C : ℝ := T * B * Real.exp ((|z₀.re| + 1) * T)
  have h_diff : HasDerivAt (fun z => ∫ t in Set.Ioc (0 : ℝ) T, F z t)
      (∫ t in Set.Ioc (0 : ℝ) T, F' z₀ t) z₀ := by
    refine (_root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioc 0 T))
      (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ zero_lt_one)
      (F := F) (F' := F') (bound := fun _ => C) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards with z
      exact (hf_meas.mul (by fun_prop)).aestronglyMeasurable
    · refine Integrable.mono' (integrableOn_const (C := B * Real.exp (|z₀.re| * T)) (hs := measure_Ioc_lt_top.ne))
        (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp [mul_re, neg_re]
      rw [hre]
      have h1 : -z₀.re * t ≤ |z₀.re| * T := by
        calc -z₀.re * t ≤ |z₀.re| * t :=
              mul_le_mul_of_nonneg_right (neg_le_abs z₀.re) ht.1.le
          _ ≤ |z₀.re| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
      exact mul_le_mul (hf_bound t ht.1.le) (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _) hB
    · exact (((Complex.measurable_ofReal.neg).mul hf_meas).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1.le, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re, neg_re]
      rw [hre]
      have hzre : |z.re| ≤ |z₀.re| + 1 := by
        have hd : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa using Complex.abs_re_le_norm (z - z₀)
        have h2 : |z.re| - |z₀.re| ≤ |z.re - z₀.re| := abs_sub_abs_le_abs_sub z.re z₀.re
        linarith
      have hexp : -z.re * t ≤ (|z₀.re| + 1) * T := by
        calc -z.re * t ≤ |z.re| * t := mul_le_mul_of_nonneg_right (neg_le_abs z.re) ht.1.le
          _ ≤ (|z₀.re| + 1) * t := mul_le_mul_of_nonneg_right hzre ht.1.le
          _ ≤ (|z₀.re| + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      exact mul_le_mul (mul_le_mul ht.2 (hf_bound t ht.1.le) (norm_nonneg _) hT)
        (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (mul_nonneg hT hB)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ht z _hz
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (t : ℂ)))
          (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z := h1.cexp
      have h3 := h2.const_mul (f t)
      convert h3 using 1
      ring
  exact h_diff.differentiableAt

/-- Tail bound for $\operatorname{Re}(z) > 0$:
$\|g(z) - g_T(z)\| \le B e^{-T \operatorname{Re}(z)} / \operatorname{Re}(z)$. -/
lemma norm_sub_truncLaplace_le {f : ℝ → ℂ} {B : ℝ} (hf_meas : Measurable f)
    (_hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) - truncLaplace f T z‖ ≤
      B * Real.exp (-z.re * T) / z.re := by
  have hint_all : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul B)
      (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re, neg_re]
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht.le) (Real.exp_nonneg _)
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ))) =
      (∫ t in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))) +
      (∫ t in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))) := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hT).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_all.mono_set (Set.Ioc_subset_Ioi_self))
      (hint_all.mono_set (Set.Ioi_subset_Ioi hT))]
  rw [hsplit, truncLaplace, intervalIntegral.integral_of_le hT, add_sub_cancel_left]
  calc ‖∫ t in Set.Ioi T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Set.Ioi T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi hT)).norm
          ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul B) measurableSet_Ioi ?_
        intro t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re, neg_re]
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bound t (hT.trans ht.le)) (Real.exp_nonneg _)
    _ = B * Real.exp (-z.re * T) / z.re := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hz) T]
        ring

/-- Left half-plane bound for $\operatorname{Re}(z) < 0$:
$\|g_T(z)\| \le B e^{-T \operatorname{Re}(z)} / (-\operatorname{Re}(z))$. -/
lemma norm_truncLaplace_le_of_re_neg {f : ℝ → ℂ} {B : ℝ} (hf_meas : Measurable f)
    (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖truncLaplace f T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
  rw [truncLaplace, intervalIntegral.integral_of_le hT]
  have hint : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * (t : ℂ))) (Set.Ioc 0 T) := by
    refine Integrable.mono'
      (integrableOn_const (C := B * Real.exp (-z.re * T)) (hs := measure_Ioc_lt_top.ne))
      (hf_meas.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re, neg_re]
    rw [hre]
    exact mul_le_mul (hf_bound t ht.1.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
      (Real.exp_nonneg _) hB
  have hre_pos : 0 < -z.re := by linarith
  calc ‖∫ t in Set.Ioc (0 : ℝ) T, f t * Complex.exp (-z * (t : ℂ))‖
      ≤ ∫ t in Set.Ioc (0 : ℝ) T, ‖f t * Complex.exp (-z * (t : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) T, B * Real.exp (-z.re * t) := by
        refine setIntegral_mono_on hint.norm
          (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc ?_
        intro t ht
        rw [norm_mul, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re, neg_re]
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bound t ht.1.le) (Real.exp_nonneg _)
    _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
        rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun x : ℝ => Real.exp (-z.re * x) / (-z.re)) (Real.exp (-z.re * t)) t := by
          intro t _
          have h1 := ((hasDerivAt_id' t).const_mul (-z.re)).exp.div_const (-z.re)
          convert h1 using 1
          field_simp [hre_pos.ne', hz.ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp [sub_div]
    _ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact div_le_div_of_nonneg_right (by linarith) hre_pos.le

/-- Cauchy integral formula on the circle $|z| = R$ for an entire function `F`, split at $\pm \pi/2$:
$F(0) = \frac{1}{2\pi} \int_{-\pi/2}^{\pi/2} F(R e^{i\theta})\,d\theta + \frac{1}{2\pi} \int_{\pi/2}^{3\pi/2} F(R e^{i\theta})\,d\theta$. -/
lemma entire_val_zero_eq_circle_split {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {R : ℝ} (hR : 0 < R) :
    F 0 = (1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        F ((R : ℂ) * Complex.exp (θ * I))) +
      (1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        F ((R : ℂ) * Complex.exp (θ * I))) := by
  have hcauchy : (2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(0, R), (z - 0)⁻¹ • F z) = F 0 :=
    hF.differentiableOn.diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hR)
  have hci : (∮ z in C(0, R), (z - 0)⁻¹ • F z) =
      I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R : ℂ) * Complex.exp (θ * I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [circleMap, zero_add, sub_zero, smul_eq_mul, deriv_circleMap]
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hexp0 : Complex.exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hR0, hexp0]
  have hper : Function.Periodic (fun θ : ℝ => F ((R : ℂ) * Complex.exp (θ * I))) (2 * Real.pi) := by
    intro θ
    show F ((R : ℂ) * Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I)) =
      F ((R : ℂ) * Complex.exp ((θ : ℂ) * I))
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((R : ℂ) * Complex.exp (θ * I)) =
      ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I)) := by
    have h := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    have h1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h1, h2] at h
    exact h.symm
  have hcont : Continuous (fun θ : ℝ => F ((R : ℂ) * Complex.exp (θ * I))) :=
    hF.continuous.comp (by fun_prop)
  have hsplit : ∫ θ in (-(Real.pi / 2))..(3 * Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I)) =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I))) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [← hcauchy, hci, hshift, hsplit, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hpi, hI]

/-- Right semicircle deformation: for `H` holomorphic on an open set `U` containing
`{z | 0 ≤ z.re}`, $i \int_{-\pi/2}^{\pi/2} H(R e^{i\theta}) R e^{i\theta}\,d\theta = i \int_{-R}^R H(iy)\,dy$. -/
lemma semicircle_integral_eq_vertical {H : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hH : DifferentiableOn ℂ H U) {R : ℝ} (hR : 0 < R) :
    I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))) =
      I * (∫ y in (-R)..R, H ((y : ℂ) * I)) := by
  have hcont_im : Continuous (fun y : ℝ => H ((y : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]
    intro y
    have hmem : (y : ℂ) * I ∈ U := hU_sub (by simp)
    exact ContinuousAt.comp (f := fun y : ℝ => (y : ℂ) * I)
      (hH.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)
  have hrect : ∀ r : ℝ, 0 < r → r < R →
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))) -
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((r : ℂ) * Complex.exp (θ * I)) * ((r : ℂ) * Complex.exp (θ * I))) =
      I * (∫ y in (-R)..(-r), H ((y : ℂ) * I)) +
      I * (∫ y in r..R, H ((y : ℂ) * I)) := by
    intro r hr hrR
    let z₁ : ℂ := (Real.log r : ℂ) + (-(Real.pi / 2) : ℝ) * I
    let z₂ : ℂ := (Real.log R : ℂ) + (Real.pi / 2 : ℝ) * I
    let G : ℂ → ℂ := fun w => H (Complex.exp w) * Complex.exp w
    have hG_diff : DifferentiableOn ℂ G (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
      intro w hw
      have hwim : w.im ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
        simpa [z₁, z₂, Set.uIcc_of_le hle] using hw.2
      have hre : 0 ≤ (Complex.exp w).re := by
        rw [Complex.exp_re]
        exact mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc hwim)
      have hHw : DifferentiableAt ℂ H (Complex.exp w) :=
        hH.differentiableAt (hU_open.mem_nhds (hU_sub hre))
      exact ((hHw.comp w (Complex.differentiableAt_exp)).mul Complex.differentiableAt_exp).differentiableWithinAt
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₁ z₂ hG_diff
    have hz1re : z₁.re = Real.log r := by simp [z₁]
    have hz2re : z₂.re = Real.log R := by simp [z₂]
    have hz1im : z₁.im = -(Real.pi / 2) := by simp [z₁]
    have hz2im : z₂.im = Real.pi / 2 := by simp [z₂]
    rw [hz1re, hz2re, hz1im, hz2im] at hc
    -- Edge 1 (bottom, im = -π/2): ∫_{log r}^{log R} G(u - i π/2) du = - I * ∫_{-R}^{-r} H(iy) dy
    have hedge1 : ∫ u in Real.log r..Real.log R, G ((u : ℂ) + (-(Real.pi / 2) : ℝ) * I) =
        -(I * ∫ y in (-R)..(-r), H ((y : ℂ) * I)) := by
      have hsub1 : ∀ u : ℝ, G ((u : ℂ) + (-(Real.pi / 2) : ℝ) * I) =
          (-Real.exp u) • (I * H (((-Real.exp u : ℝ) : ℂ) * I)) := by
        intro u
        have hexp : Complex.exp ((u : ℂ) + (-(Real.pi / 2) : ℝ) * I) = ((-Real.exp u : ℝ) : ℂ) * I := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
          simp [Complex.ofReal_neg]
        dsimp only [G]
        rw [hexp]
        simp only [Complex.real_smul, Complex.ofReal_neg]
        ring
      simp_rw [hsub1]
      have hch := intervalIntegral.integral_deriv_smul_comp' (a := Real.log r) (b := Real.log R)
        (f := fun u => -Real.exp u) (f' := fun u => -Real.exp u)
        (g := fun y => I * H ((y : ℂ) * I))
        (fun u _ => (Real.hasDerivAt_exp u).neg)
        (Continuous.continuousOn (by fun_prop))
        ((continuous_const.mul hcont_im).continuousOn)
      dsimp only [Function.comp_def] at hch
      rw [hch, Real.exp_log hr, Real.exp_log hR, intervalIntegral.integral_symm,
        intervalIntegral.integral_const_mul]
    -- Edge 2 (top, im = π/2): ∫_{log r}^{log R} G(u + i π/2) du = I * ∫_r^R H(iy) dy
    have hedge2 : ∫ u in Real.log r..Real.log R, G ((u : ℂ) + (Real.pi / 2 : ℝ) * I) =
        I * ∫ y in r..R, H ((y : ℂ) * I) := by
      have hsub2 : ∀ u : ℝ, G ((u : ℂ) + (Real.pi / 2 : ℝ) * I) =
          (Real.exp u) • (I * H (((Real.exp u : ℝ) : ℂ) * I)) := by
        intro u
        have hexp : Complex.exp ((u : ℂ) + (Real.pi / 2 : ℝ) * I) = ((Real.exp u : ℝ) : ℂ) * I := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
          simp
        dsimp only [G]
        rw [hexp]
        simp only [Complex.real_smul]
        ring
      simp_rw [hsub2]
      have hch := intervalIntegral.integral_deriv_smul_comp' (a := Real.log r) (b := Real.log R)
        (f := Real.exp) (f' := Real.exp)
        (g := fun y => I * H ((y : ℂ) * I))
        (fun u _ => Real.hasDerivAt_exp u)
        (Continuous.continuousOn (by fun_prop))
        ((continuous_const.mul hcont_im).continuousOn)
      dsimp only [Function.comp_def] at hch
      rw [hch, Real.exp_log hr, Real.exp_log hR, intervalIntegral.integral_const_mul]
    -- Edge 3 (right, re = log R) & Edge 4 (left, re = log r)
    have hedge3 : ∀ θ : ℝ, G ((Real.log R : ℂ) + (θ : ℂ) * I) =
        H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I)) := by
      intro θ
      have hexp : Complex.exp ((Real.log R : ℂ) + (θ : ℂ) * I) = (R : ℂ) * Complex.exp (θ * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
      simp [G, hexp]
    have hedge4 : ∀ θ : ℝ, G ((Real.log r : ℂ) + (θ : ℂ) * I) =
        H ((r : ℂ) * Complex.exp (θ * I)) * ((r : ℂ) * Complex.exp (θ * I)) := by
      intro θ
      have hexp : Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * I) = (r : ℂ) * Complex.exp (θ * I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
      simp [G, hexp]
    simp_rw [hedge3, hedge4, smul_eq_mul] at hc
    rw [hedge1, hedge2] at hc
    linear_combination hc
  -- Now take r → 0⁺!
  -- Using r_n = R / (n + 2) → 0⁺
  let rn : ℕ → ℝ := fun n => R / (n + 2 : ℝ)
  have hrn_pos : ∀ n : ℕ, 0 < rn n := fun n => div_pos hR (by positivity)
  have hrn_lt : ∀ n : ℕ, rn n < R := fun n => by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
    nlinarith
  have hrn_zero : Tendsto rn atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- LHS_n → I * ∫_{-π/2}^{π/2} H(R e^{iθ}) R e^{iθ} dθ
  have hsmall : Tendsto (fun n : ℕ =>
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- H is continuous at 0, so bounded by some M on a ball around 0
    have hH0 : ContinuousAt H 0 := (hH.differentiableAt (hU_open.mem_nhds (hU_sub (by simp)))).continuousAt
    rw [Metric.continuousAt_iff] at hH0
    obtain ⟨ρ, hρ, hball⟩ := hH0 1 zero_lt_one
    have hbound : ∀ᶠ n in atTop,
        ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I))‖ ≤
        Real.pi * ((‖H 0‖ + 1) * rn n) := by
      filter_upwards [hrn_zero.eventually (gt_mem_nhds hρ)] with n hn
      have hle : -(Real.pi / 2) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
      have hnorm_le : ∀ θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2),
          ‖H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I))‖ ≤
            (‖H 0‖ + 1) * rn n := by
        intro θ _
        have hz_norm : ‖(rn n : ℂ) * Complex.exp (θ * I)‖ = rn n := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hrn_pos n),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hH_le : ‖H ((rn n : ℂ) * Complex.exp (θ * I))‖ ≤ ‖H 0‖ + 1 := by
          have hd : dist (H ((rn n : ℂ) * Complex.exp (θ * I))) (H 0) < 1 :=
            hball (by simpa [dist_zero_right, hz_norm, abs_of_pos (hrn_pos n)] using hn)
          rw [dist_eq_norm] at hd
          have := norm_sub_norm_le (H ((rn n : ℂ) * Complex.exp (θ * I))) (H 0)
          linarith
        rw [norm_mul, hz_norm]
        exact mul_le_mul_of_nonneg_right hH_le (hrn_pos n).le
      calc ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
              H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I))‖
          ≤ ((‖H 0‖ + 1) * rn n) * |Real.pi / 2 - (-(Real.pi / 2))| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
        _ = Real.pi * ((‖H 0‖ + 1) * rn n) := by
            rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring,
              abs_of_pos Real.pi_pos]; ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun n : ℕ => Real.pi * ((‖H 0‖ + 1) * rn n)) atTop (𝓝 (Real.pi * ((‖H 0‖ + 1) * 0))) :=
      (hrn_zero.const_mul _).const_mul _
    simpa using h0
  have hLHS : Tendsto (fun n : ℕ =>
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))) -
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I))))
      atTop
      (𝓝 (I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))))) := by
    simpa using tendsto_const_nhds.sub (hsmall.const_mul I)
  -- RHS_n → I * ∫_{-R}^R H(iy) dy
  have hRHS : Tendsto (fun n : ℕ =>
      I * (∫ y in (-R)..(-rn n), H ((y : ℂ) * I)) +
      I * (∫ y in (rn n)..R, H ((y : ℂ) * I)))
      atTop (𝓝 (I * (∫ y in (-R)..R, H ((y : ℂ) * I)))) := by
    have hcont_int1 : Continuous (fun b : ℝ => ∫ y in (-R)..b, H ((y : ℂ) * I)) :=
      intervalIntegral.continuous_primitive (fun a b => hcont_im.intervalIntegrable a b) (-R)
    have hcont_int2 : Continuous (fun a : ℝ => ∫ y in a..R, H ((y : ℂ) * I)) := by
      have h1 : (fun a : ℝ => ∫ y in a..R, H ((y : ℂ) * I)) =
          fun a => -(∫ y in R..a, H ((y : ℂ) * I)) := by
        ext a; rw [intervalIntegral.integral_symm]
      rw [h1]
      exact (intervalIntegral.continuous_primitive (fun a b => hcont_im.intervalIntegrable a b) R).neg
    have ht1 : Tendsto (fun n : ℕ => ∫ y in (-R)..(-rn n), H ((y : ℂ) * I)) atTop
        (𝓝 (∫ y in (-R)..(0 : ℝ), H ((y : ℂ) * I))) := by
      simpa [Function.comp_def] using (hcont_int1.continuousAt.tendsto).comp hrn_zero.neg
    have ht2 : Tendsto (fun n : ℕ => ∫ y in (rn n)..R, H ((y : ℂ) * I)) atTop
        (𝓝 (∫ y in (0 : ℝ)..R, H ((y : ℂ) * I))) := by
      simpa [Function.comp_def] using (hcont_int2.continuousAt.tendsto).comp hrn_zero
    have hsum := (ht1.const_mul I).add (ht2.const_mul I)
    rw [← mul_add, intervalIntegral.integral_add_adjacent_intervals
      (hcont_im.intervalIntegrable (-R) 0) (hcont_im.intervalIntegrable 0 R)] at hsum
    exact hsum
  have heq : (fun n : ℕ =>
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))) -
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((rn n : ℂ) * Complex.exp (θ * I)) * ((rn n : ℂ) * Complex.exp (θ * I)))) =
      fun n : ℕ =>
      I * (∫ y in (-R)..(-rn n), H ((y : ℂ) * I)) +
      I * (∫ y in (rn n)..R, H ((y : ℂ) * I)) := by
    ext n; exact hrect (rn n) (hrn_pos n) (hrn_lt n)
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Elementary contour integral of $1/z$ around the right semicircle $|z| = R$ ($\operatorname{Re} z \ge 0$)
plus the three outer sides of the rectangle $[-\delta, 0] \times [-R, R]$ equals $2\pi i$. -/
lemma inv_z_contour_integral {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    (I * (Real.pi : ℂ)) +
    (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) - (R : ℂ) * I)⁻¹) -
    (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) + (R : ℂ) * I)⁻¹) -
    I * (∫ y in (-R)..R, ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹) = 2 * Real.pi * I := by
  -- Part 1: ∫_{-δ}^0 (1/(x - iR) - 1/(x + iR)) dx = 2 i arctan(δ / R)
  have hcont1 : Continuous (fun x : ℝ => ((x : ℂ) - (R : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    have him : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
    simp at him; linarith
  have hcont2 : Continuous (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (by fun_prop) fun x h => ?_
    have him : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
    simp at him; linarith
  have hhoriz : (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) - (R : ℂ) * I)⁻¹) -
      (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      2 * I * (Real.arctan (δ / R) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hpt : ∀ x : ℝ, ((x : ℂ) - (R : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 * I) * (((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ)) := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      have h3 : (x ^ 2 + R ^ 2 : ℝ) ≠ 0 := by positivity
      have h3c : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h3
      push_cast
      field_simp [h1, h2, h3c]
      ring_nf
      simp
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 1
    have hderiv : ∀ x ∈ Set.uIcc (-δ) (0 : ℝ),
        HasDerivAt (fun x : ℝ => Real.arctan (x / R)) (R / (x ^ 2 + R ^ 2)) x := by
      intro x _
      change HasDerivAt (Real.arctan ∘ fun x => x / R) _ x
      have hd := (Real.hasDerivAt_arctan (x / R)).comp x ((hasDerivAt_id' x).div_const R)
      convert hd using 1
      have hR0 : R ≠ 0 := hR.ne'
      have hden : x ^ 2 + R ^ 2 ≠ 0 := by positivity
      field_simp [hR0, hden]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (Continuous.div continuous_const (by fun_prop) (fun x => by positivity)) _ _)]
    simp [neg_div, Real.arctan_neg]
  -- Part 2: -I * ∫_{-R}^R 1/(-δ + i y) dy = 2 i arctan(R / δ)
  have hvert : -(I * (∫ y in (-R)..R, ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹)) =
      2 * I * (Real.arctan (R / δ) : ℂ) := by
    have hpt : ∀ y : ℝ, -I * ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹ =
        I * (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) - (((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : (-(δ : ℂ)) + (y : ℂ) * I ≠ 0 := by
        intro h; have : ((-(δ : ℂ)) + (y : ℂ) * I).re = 0 := by rw [h]; simp
        simp at this; linarith
      have h2r : (δ ^ 2 + y ^ 2 : ℝ) ≠ 0 := by positivity
      have h2 : (δ : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h2r
      rw [mul_inv_eq_iff_eq_mul₀ h1]
      push_cast
      field_simp [h2]
      linear_combination -(δ : ℂ) * (y : ℂ) * Complex.I_sq
    rw [← neg_mul, ← intervalIntegral.integral_const_mul]
    simp_rw [hpt]
    have hcontA : Continuous (fun y : ℝ => I * (((δ / (δ ^ 2 + y ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.div (by fun_prop) (fun y => by positivity)))
    have hcontB : Continuous (fun y : ℝ => (((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) (fun y => by positivity))
    rw [intervalIntegral.integral_sub (hcontA.intervalIntegrable _ _) (hcontB.intervalIntegrable _ _)]
    -- Odd part vanishes
    have hodd : ∫ y in (-R)..R, (((y / (δ ^ 2 + y ^ 2) : ℝ) : ℂ)) = 0 := by
      rw [intervalIntegral.integral_ofReal]
      have hderiv_log : ∀ y ∈ Set.uIcc (-R) R,
          HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (δ ^ 2 + y ^ 2)) (y / (δ ^ 2 + y ^ 2)) y := by
        intro y _
        have hpos : δ ^ 2 + y ^ 2 ≠ 0 := by positivity
        have hd := ((hasDerivAt_const y (δ ^ 2)).add ((hasDerivAt_id' y).pow 2)).log hpos
        convert hd.const_mul (1 / 2 : ℝ) using 1
        simp only [Pi.add_apply, Pi.pow_apply]
        field_simp [hpos]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_log
        (Continuous.intervalIntegrable (continuous_id.div (by fun_prop) (fun y => by positivity)) _ _)]
      simp
    rw [hodd, sub_zero, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hderiv_atan : ∀ y ∈ Set.uIcc (-R) R,
        HasDerivAt (fun y : ℝ => Real.arctan (y / δ)) (δ / (δ ^ 2 + y ^ 2)) y := by
      intro y _
      change HasDerivAt (Real.arctan ∘ fun y => y / δ) _ y
      have hd := (Real.hasDerivAt_arctan (y / δ)).comp y ((hasDerivAt_id' y).div_const δ)
      convert hd using 1
      have hδ0 : δ ≠ 0 := hδ.ne'
      have hden : δ ^ 2 + y ^ 2 ≠ 0 := by positivity
      field_simp [hδ0, hden]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_atan
      (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) (fun y => by positivity)) _ _)]
    simp [neg_div, Real.arctan_neg]
    ring
  -- Combine with arctan(δ/R) + arctan(R/δ) = π/2
  have hatan : Real.arctan (δ / R) + Real.arctan (R / δ) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos hδ hR)
    rw [inv_div] at h
    linarith
  have hatan_c : (Real.arctan (δ / R) : ℂ) + (Real.arctan (R / δ) : ℂ) = (Real.pi : ℂ) / 2 := by
    exact_mod_cast hatan
  have hcomb : (I * (Real.pi : ℂ)) +
      ((∫ x in (-δ)..(0 : ℝ), ((x : ℂ) - (R : ℂ) * I)⁻¹) -
       (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) + (R : ℂ) * I)⁻¹)) +
      (-(I * (∫ y in (-R)..R, ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹))) = 2 * Real.pi * I := by
    rw [hhoriz, hvert]
    linear_combination 2 * I * hatan_c
  linear_combination hcomb

/-- Cauchy integral formula on the Newman contour (right semicircle $|z| = R$ + left boundary of
$[-\delta, 0] \times [-R, R]$) for a function `F` holomorphic on an open set `U` containing
`{z | 0 ≤ z.re}` and `[-δ, 0] × [-R, R]`. -/
lemma newman_contour_val_zero {F : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hF : DifferentiableOn ℂ F U) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hrect_sub : Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R ⊆ U) :
    F 0 = (1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        F ((R : ℂ) * Complex.exp (θ * I))) +
      (1 / (2 * Real.pi * I) : ℂ) * (
        (∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I)) -
        (∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, F ((-(δ : ℂ)) + (y : ℂ) * I) / ((-(δ : ℂ)) + (y : ℂ) * I))) := by
  -- Define H(z) = (F(z) - F(0)) / z for z ≠ 0, H(0) = deriv F 0
  let H : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else (F z - F 0) / z
  have hH_diff : DifferentiableOn ℂ H U := by
    intro z hz
    have hF_at : DifferentiableAt ℂ F z := hF.differentiableAt (hU_open.mem_nhds hz)
    by_cases hz0 : z = 0
    · subst hz0
      have hdiff_punc : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ H w := by
        filter_upwards [nhdsWithin_le_nhds (hU_open.mem_nhds hz), self_mem_nhdsWithin] with w hwU hw0
        have hfun : H =ᶠ[𝓝 w] fun u => (F u - F 0) / u := by
          filter_upwards [isOpen_ne.mem_nhds hw0] with u hu; simp [H, hu]
        exact (((hF.differentiableAt (hU_open.mem_nhds hwU)).sub_const (F 0)).div
          differentiableAt_id hw0).congr_of_eventuallyEq hfun
      have hcont0 : ContinuousAt H 0 := by
        have hslope := hF_at.hasDerivAt.tendsto_slope_zero
        have hslope' : Tendsto (fun w : ℂ => (F w - F 0) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv F 0)) := by
          simpa [slope, div_eq_inv_mul, smul_eq_mul] using hslope
        rw [ContinuousAt, show H 0 = deriv F 0 by simp [H], Metric.tendsto_nhds]
        intro ε hε
        rw [Metric.tendsto_nhdsWithin_nhds] at hslope'
        obtain ⟨d, hd, hball⟩ := hslope' ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hd] with w hw
        by_cases hw0 : w = 0
        · subst hw0; simp [H, hε]
        · simp only [H, hw0, ↓reduceIte]
          exact hball hw0 (by simpa using hw)
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        hdiff_punc hcont0).differentiableAt.differentiableWithinAt
    · have hfun : H =ᶠ[𝓝 z] fun u => (F u - F 0) / u := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with u hu; simp [H, hu]
      exact (((hF_at.sub_const (F 0)).div differentiableAt_id hz0).congr_of_eventuallyEq
        hfun).differentiableWithinAt
  -- Semicircle deformation on H
  have hsemi := semicircle_integral_eq_vertical hU_open hU_sub hH_diff hR
  -- Rectangle theorem on H over [-δ, 0] × [-R, R]
  let w₁ : ℂ := (-(δ : ℂ)) - (R : ℂ) * I
  let w₂ : ℂ := (R : ℂ) * I
  have hrect_H : DifferentiableOn ℂ H (Set.uIcc w₁.re w₂.re ×ℂ Set.uIcc w₁.im w₂.im) := by
    refine hH_diff.mono ?_
    have hre_eq : Set.uIcc w₁.re w₂.re = Set.Icc (-δ) 0 := by
      simp [w₁, w₂, Set.uIcc_of_le (by linarith : -δ ≤ 0)]
    have him_eq : Set.uIcc w₁.im w₂.im = Set.Icc (-R) R := by
      simp [w₁, w₂, Set.uIcc_of_le (by linarith : -R ≤ R)]
    rw [hre_eq, him_eq]
    exact hrect_sub
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H w₁ w₂ hrect_H
  have hw1re : w₁.re = -δ := by simp [w₁]
  have hw2re : w₂.re = 0 := by simp [w₂]
  have hw1im : w₁.im = -R := by simp [w₁]
  have hw2im : w₂.im = R := by simp [w₂]
  rw [hw1re, hw2re, hw1im, hw2im] at hc
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg, neg_mul, smul_eq_mul] at hc
  -- Combine hsemi and hc: eliminate I * ∫_{-R}^R H(iy) dy
  have hH_contour :
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I))) +
      (∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) - (R : ℂ) * I)) -
      (∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)) -
      I * (∫ y in (-R)..R, H ((-(δ : ℂ)) + (y : ℂ) * I)) = 0 := by
    have hc' : (∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) - (R : ℂ) * I)) -
        (∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I)) +
        I * (∫ y in (-R)..R, H ((y : ℂ) * I)) -
        I * (∫ y in (-R)..R, H ((-(δ : ℂ)) + (y : ℂ) * I)) = 0 := by
      simpa [sub_eq_add_neg] using hc
    linear_combination hc' + hsemi
  -- Now expand H(z) = F(z)/z - F(0)/z on each of the 4 edges (all z ≠ 0!)
  have h1_edge : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I)) =
      (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I))) -
      F 0 * (Real.pi : ℂ) := by
    have hpt : ∀ θ : ℝ, H ((R : ℂ) * Complex.exp (θ * I)) * ((R : ℂ) * Complex.exp (θ * I)) =
        F ((R : ℂ) * Complex.exp (θ * I)) - F 0 := by
      intro θ
      have hz0 : (R : ℂ) * Complex.exp (θ * I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
      simp only [H, hz0, ↓reduceIte]
      exact div_mul_cancel₀ _ hz0
    simp_rw [hpt]
    have hcont : ContinuousOn (fun θ : ℝ => F ((R : ℂ) * Complex.exp (θ * I)))
        (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
      intro θ hθ
      have hθ' : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        simpa [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)] using hθ
      have hre : 0 ≤ ((R : ℂ) * Complex.exp (θ * I)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re]
        exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc hθ')
      exact (ContinuousAt.comp (f := fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I))
        (hF.differentiableAt (hU_open.mem_nhds (hU_sub hre))).continuousAt (by fun_prop)).continuousWithinAt
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul]
    congr 1
    push_cast
    ring
  have h2_edge : ∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) - (R : ℂ) * I) =
      (∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I)) -
      F 0 * (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) - (R : ℂ) * I)⁻¹) := by
    have hpt : ∀ x : ℝ, H ((x : ℂ) - (R : ℂ) * I) =
        F ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I) - F 0 * ((x : ℂ) - (R : ℂ) * I)⁻¹ := by
      intro x
      have hz0 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      simp only [H, hz0, ↓reduceIte, sub_div]
      rw [div_eq_mul_inv (F 0)]
    simp_rw [hpt]
    have hcontA : ContinuousOn (fun x : ℝ => F ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I))
        (Set.uIcc (-δ) 0) := by
      intro x hx
      have hx' : x ∈ Set.Icc (-δ) 0 := by
        simpa [Set.uIcc_of_le (by linarith : -δ ≤ 0)] using hx
      have hmem : (x : ℂ) - (R : ℂ) * I ∈ U :=
        hrect_sub ⟨by simpa using hx', ⟨by simp, by simp; linarith⟩⟩
      have hz0 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      exact ((ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) - (R : ℂ) * I)
        (hF.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).div
        (by fun_prop) hz0).continuousWithinAt
    have hcontB : ContinuousOn (fun x : ℝ => F 0 * ((x : ℂ) - (R : ℂ) * I)⁻¹) (Set.uIcc (-δ) 0) := by
      refine Continuous.continuousOn (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x h => ?_))
      have : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
      simp at this; linarith
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have h3_edge : ∫ x in (-δ)..(0 : ℝ), H ((x : ℂ) + (R : ℂ) * I) =
      (∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I)) -
      F 0 * (∫ x in (-δ)..(0 : ℝ), ((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    have hpt : ∀ x : ℝ, H ((x : ℂ) + (R : ℂ) * I) =
        F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) - F 0 * ((x : ℂ) + (R : ℂ) * I)⁻¹ := by
      intro x
      have hz0 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      simp only [H, hz0, ↓reduceIte, sub_div]
      rw [div_eq_mul_inv (F 0)]
    simp_rw [hpt]
    have hcontA : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I))
        (Set.uIcc (-δ) 0) := by
      intro x hx
      have hx' : x ∈ Set.Icc (-δ) 0 := by
        simpa [Set.uIcc_of_le (by linarith : -δ ≤ 0)] using hx
      have hmem : (x : ℂ) + (R : ℂ) * I ∈ U :=
        hrect_sub ⟨by simpa using hx', ⟨by simp; linarith, by simp⟩⟩
      have hz0 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      exact ((ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (R : ℂ) * I)
        (hF.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).div
        (by fun_prop) hz0).continuousWithinAt
    have hcontB : ContinuousOn (fun x : ℝ => F 0 * ((x : ℂ) + (R : ℂ) * I)⁻¹) (Set.uIcc (-δ) 0) := by
      refine Continuous.continuousOn (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x h => ?_))
      have : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
      simp at this; linarith
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have h4_edge : ∫ y in (-R)..R, H ((-(δ : ℂ)) + (y : ℂ) * I) =
      (∫ y in (-R)..R, F ((-(δ : ℂ)) + (y : ℂ) * I) / ((-(δ : ℂ)) + (y : ℂ) * I)) -
      F 0 * (∫ y in (-R)..R, ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹) := by
    have hpt : ∀ y : ℝ, H ((-(δ : ℂ)) + (y : ℂ) * I) =
        F ((-(δ : ℂ)) + (y : ℂ) * I) / ((-(δ : ℂ)) + (y : ℂ) * I) -
        F 0 * ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹ := by
      intro y
      have hz0 : (-(δ : ℂ)) + (y : ℂ) * I ≠ 0 := by
        intro h; have : ((-(δ : ℂ)) + (y : ℂ) * I).re = 0 := by rw [h]; simp
        simp at this; linarith
      simp only [H, hz0, ↓reduceIte, sub_div]
      rw [div_eq_mul_inv (F 0)]
    simp_rw [hpt]
    have hcontA : ContinuousOn
        (fun y : ℝ => F ((-(δ : ℂ)) + (y : ℂ) * I) / ((-(δ : ℂ)) + (y : ℂ) * I))
        (Set.uIcc (-R) R) := by
      intro y hy
      have hy' : y ∈ Set.Icc (-R) R := by
        simpa [Set.uIcc_of_le (by linarith : -R ≤ R)] using hy
      have hmem : (-(δ : ℂ)) + (y : ℂ) * I ∈ U :=
        hrect_sub ⟨⟨by simp, by simp; linarith⟩, by simpa using hy'⟩
      have hz0 : (-(δ : ℂ)) + (y : ℂ) * I ≠ 0 := by
        intro h; have : ((-(δ : ℂ)) + (y : ℂ) * I).re = 0 := by rw [h]; simp
        simp at this; linarith
      exact ((ContinuousAt.comp (f := fun y : ℝ => (-(δ : ℂ)) + (y : ℂ) * I)
        (hF.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).div
        (by fun_prop) hz0).continuousWithinAt
    have hcontB : ContinuousOn (fun y : ℝ => F 0 * ((-(δ : ℂ)) + (y : ℂ) * I)⁻¹) (Set.uIcc (-R) R) := by
      refine Continuous.continuousOn (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun y h => ?_))
      have : ((-(δ : ℂ)) + (y : ℂ) * I).re = 0 := by rw [h]; simp
      simp at this; linarith
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [h1_edge, h2_edge, h3_edge, h4_edge] at hH_contour
  have hinv := inv_z_contour_integral hR hδ
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsol : (2 * Real.pi * I : ℂ) * F 0 =
      I * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), F ((R : ℂ) * Complex.exp (θ * I))) +
      ((∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I)) -
       (∫ x in (-δ)..(0 : ℝ), F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I)) -
       I * (∫ y in (-R)..R, F ((-(δ : ℂ)) + (y : ℂ) * I) / ((-(δ : ℂ)) + (y : ℂ) * I))) := by
    linear_combination -hH_contour - F 0 * hinv
  have hdiv := congrArg (fun w => w / (2 * Real.pi * I : ℂ)) hsol
  rw [mul_div_cancel_left₀ _ h2piI] at hdiv
  rw [hdiv]
  field_simp [h2piI, h2pi, Complex.I_ne_zero]

/-- **Newman's Analytic Tauberian Theorem** (Newman 1980 / Zagier 1997):
If $f : \mathbb{R} \to \mathbb{C}$ is measurable and bounded on $[0, \infty)$, and its Laplace
transform $g(z) = \int_0^\infty f(t) e^{-zt}\,dt$ ($\operatorname{Re} z > 0$) extends
holomorphically to an open set $U \supseteq \{\operatorname{Re} z \ge 0\}$, then
$\int_0^T f(t)\,dt \to g(0)$ as $T \to \infty$. -/
theorem newman_tauberian {f : ℝ → ℂ} {B : ℝ} (hf_meas : Measurable f)
    (hB : 0 ≤ B) (hf_bound : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B)
    {g : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_diff : DifferentiableOn ℂ g U)
    (hg_eq : ∀ z : ℂ, 0 < z.re → ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * (t : ℂ)) = g z) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose R > 0 such that 2 B / R < ε / 2
  let R : ℝ := max 1 (4 * (B + 1) / ε)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h2BR : 2 * B / R < ε / 2 := by
    have hRge : 4 * (B + 1) / ε ≤ R := le_max_right _ _
    have h1 : 2 * B / R ≤ 2 * B / (4 * (B + 1) / ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hRge
    have h2 : 2 * B / (4 * (B + 1) / ε) < ε / 2 := by
      rw [div_div_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith
  -- Compactness: find δ > 0 such that [-δ, 0] × [-R, R] ⊆ U
  have hK_comp : IsCompact (Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 0 ×ℂ Set.Icc (-R) R ⊆ U := fun z hz => hU_sub (by simpa using hz.1.1)
  obtain ⟨δ, hδ_pos, hthick⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ' : ℝ := δ / 2
  have hδ' : 0 < δ' := half_pos hδ_pos
  have hrect_sub : Set.Icc (-δ') 0 ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨(0 : ℝ) + (z.im : ℂ) * I, ⟨by simp, by simpa using hz.2⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : z - ((0 : ℝ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hz.1.2]
    have : -z.re ≤ δ' := by linarith [hz.1.1]
    have hδ'_lt : δ' < δ := half_lt_self hδ_pos
    linarith
  -- Define the three left-rectangle boundary pieces as functions of T
  let Ibot : ℝ → ℂ := fun T =>
    ∫ x in (-δ')..(0 : ℝ),
      g ((x : ℂ) - (R : ℂ) * I) * newmanKernel R T ((x : ℂ) - (R : ℂ) * I) / ((x : ℂ) - (R : ℂ) * I)
  let Itop : ℝ → ℂ := fun T =>
    ∫ x in (-δ')..(0 : ℝ),
      g ((x : ℂ) + (R : ℂ) * I) * newmanKernel R T ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I)
  let Ileft : ℝ → ℂ := fun T =>
    ∫ y in (-R)..R,
      g ((-(δ' : ℂ)) + (y : ℂ) * I) * newmanKernel R T ((-(δ' : ℂ)) + (y : ℂ) * I) /
        ((-(δ' : ℂ)) + (y : ℂ) * I)
  -- Show Ibot T → 0, Itop T → 0, Ileft T → 0 as T → ∞ by DCT!
  have hIbot_zero : Tendsto Ibot atTop (𝓝 0) := by
    -- Rewrite on Set.Ioc (-δ') 0 and apply tendsto_integral_filter_of_dominated_convergence
    have heq : Ibot = fun T : ℝ => ∫ x in Set.Ioc (-δ') 0,
        g ((x : ℂ) - (R : ℂ) * I) * newmanKernel R T ((x : ℂ) - (R : ℂ) * I) /
          ((x : ℂ) - (R : ℂ) * I) := funext fun T =>
      intervalIntegral.integral_of_le (by linarith)
    rw [heq]
    -- Continuous base factor on [-δ', 0]
    let base : ℝ → ℂ := fun x =>
      g ((x : ℂ) - (R : ℂ) * I) * (1 + ((x : ℂ) - (R : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) /
        ((x : ℂ) - (R : ℂ) * I)
    have hbase_cont : ContinuousOn base (Set.Icc (-δ') 0) := by
      intro x hx
      have hmem : (x : ℂ) - (R : ℂ) * I ∈ U :=
        hrect_sub ⟨by simpa using hx, ⟨by simp, by simp; linarith⟩⟩
      have hz0 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) - (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      exact (((ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) - (R : ℂ) * I)
        (hg_diff.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).mul
        (by fun_prop)).div (by fun_prop) hz0).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbase_cont
    have hfac : ∀ T x : ℝ,
        g ((x : ℂ) - (R : ℂ) * I) * newmanKernel R T ((x : ℂ) - (R : ℂ) * I) /
          ((x : ℂ) - (R : ℂ) * I) =
        base x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * I)) := by
      intro T x; simp only [base, newmanKernel]; ring
    simp_rw [hfac]
    have h_tend : Tendsto (fun T : ℝ => ∫ x in Set.Ioc (-δ') 0,
        base x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * I)))
        atTop (𝓝 (∫ _ in Set.Ioc (-δ') (0 : ℝ), (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ ?_ ?_
      · filter_upwards with T
        exact ((hbase_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * ((x : ℂ) - (R : ℂ) * I)).re = T * x := by simp [mul_re]
        rw [hre]
        have hexp_le : Real.exp (T * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT hx.2)
        calc ‖base x‖ * Real.exp (T * x) ≤ ‖base x‖ * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
          _ ≤ max M 0 := by rw [mul_one]; exact (hM x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hx hx0
        have hx_neg : x < 0 := lt_of_le_of_ne hx.2 (by simpa using hx0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ T : ℝ, ‖base x * Complex.exp ((T : ℂ) * ((x : ℂ) - (R : ℂ) * I))‖ =
            ‖base x‖ * Real.exp (x * T) := by
          intro T; rw [norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) - (R : ℂ) * I)).re = x * T := by simp [mul_re]; ring
          rw [hre]
        simp_rw [hnorm]
        have h0 : Tendsto (fun T : ℝ => Real.exp (x * T)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hx_neg tendsto_id)
        simpa using h0.const_mul ‖base x‖
    simpa using h_tend
  have hItop_zero : Tendsto Itop atTop (𝓝 0) := by
    have heq : Itop = fun T : ℝ => ∫ x in Set.Ioc (-δ') 0,
        g ((x : ℂ) + (R : ℂ) * I) * newmanKernel R T ((x : ℂ) + (R : ℂ) * I) /
          ((x : ℂ) + (R : ℂ) * I) := funext fun T =>
      intervalIntegral.integral_of_le (by linarith)
    rw [heq]
    let base : ℝ → ℂ := fun x =>
      g ((x : ℂ) + (R : ℂ) * I) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) /
        ((x : ℂ) + (R : ℂ) * I)
    have hbase_cont : ContinuousOn base (Set.Icc (-δ') 0) := by
      intro x hx
      have hmem : (x : ℂ) + (R : ℂ) * I ∈ U :=
        hrect_sub ⟨by simpa using hx, ⟨by simp; linarith, by simp⟩⟩
      have hz0 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have : ((x : ℂ) + (R : ℂ) * I).im = 0 := by rw [h]; simp
        simp at this; linarith
      exact (((ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + (R : ℂ) * I)
        (hg_diff.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).mul
        (by fun_prop)).div (by fun_prop) hz0).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbase_cont
    have hfac : ∀ T x : ℝ,
        g ((x : ℂ) + (R : ℂ) * I) * newmanKernel R T ((x : ℂ) + (R : ℂ) * I) /
          ((x : ℂ) + (R : ℂ) * I) =
        base x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) := by
      intro T x; simp only [base, newmanKernel]; ring
    simp_rw [hfac]
    have h_tend : Tendsto (fun T : ℝ => ∫ x in Set.Ioc (-δ') 0,
        base x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)))
        atTop (𝓝 (∫ _ in Set.Ioc (-δ') (0 : ℝ), (0 : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0) ?_ ?_ ?_ ?_
      · filter_upwards with T
        exact ((hbase_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)).re = T * x := by simp [mul_re]
        rw [hre]
        have hexp_le : Real.exp (T * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hT hx.2)
        calc ‖base x‖ * Real.exp (T * x) ≤ ‖base x‖ * 1 :=
              mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
          _ ≤ max M 0 := by rw [mul_one]; exact (hM x (Set.Ioc_subset_Icc_self hx)).trans (le_max_left _ _)
      · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
      · have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with x hx hx0
        have hx_neg : x < 0 := lt_of_le_of_ne hx.2 (by simpa using hx0)
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : ∀ T : ℝ, ‖base x * Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I))‖ =
            ‖base x‖ * Real.exp (x * T) := by
          intro T; rw [norm_mul, Complex.norm_exp]
          have hre : ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)).re = x * T := by simp [mul_re]; ring
          rw [hre]
        simp_rw [hnorm]
        have h0 : Tendsto (fun T : ℝ => Real.exp (x * T)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hx_neg tendsto_id)
        simpa using h0.const_mul ‖base x‖
    simpa using h_tend
  have hIleft_zero : Tendsto Ileft atTop (𝓝 0) := by
    let base : ℝ → ℂ := fun y =>
      g ((-(δ' : ℂ)) + (y : ℂ) * I) * (1 + ((-(δ' : ℂ)) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) /
        ((-(δ' : ℂ)) + (y : ℂ) * I)
    have hbase_cont : ContinuousOn base (Set.Icc (-R) R) := by
      intro y hy
      have hmem : (-(δ' : ℂ)) + (y : ℂ) * I ∈ U :=
        hrect_sub ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩
      have hz0 : (-(δ' : ℂ)) + (y : ℂ) * I ≠ 0 := by
        intro h; have : ((-(δ' : ℂ)) + (y : ℂ) * I).re = 0 := by rw [h]; simp
        simp at this; linarith
      exact (((ContinuousAt.comp (f := fun y : ℝ => (-(δ' : ℂ)) + (y : ℂ) * I)
        (hg_diff.differentiableAt (hU_open.mem_nhds hmem)).continuousAt (by fun_prop)).mul
        (by fun_prop)).div (by fun_prop) hz0).continuousWithinAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hbase_cont
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ T : ℝ, ‖Ileft T‖ ≤ (max M 0 * (2 * R)) * Real.exp (-δ' * T) := by
      intro T
      have hpt : ∀ y ∈ Set.uIoc (-R) R,
          ‖g ((-(δ' : ℂ)) + (y : ℂ) * I) * newmanKernel R T ((-(δ' : ℂ)) + (y : ℂ) * I) /
            ((-(δ' : ℂ)) + (y : ℂ) * I)‖ ≤ max M 0 * Real.exp (-δ' * T) := by
        intro y hy
        have hy' : y ∈ Set.Icc (-R) R := by
          have hle : -R ≤ R := by linarith
          rw [Set.uIoc_of_le hle] at hy
          exact Set.Ioc_subset_Icc_self hy
        have hfac : g ((-(δ' : ℂ)) + (y : ℂ) * I) * newmanKernel R T ((-(δ' : ℂ)) + (y : ℂ) * I) /
            ((-(δ' : ℂ)) + (y : ℂ) * I) =
            base y * Complex.exp ((T : ℂ) * ((-(δ' : ℂ)) + (y : ℂ) * I)) := by
          simp only [base, newmanKernel]; ring
        rw [hfac, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * ((-(δ' : ℂ)) + (y : ℂ) * I)).re = -δ' * T := by
          simp [mul_re]; ring
        rw [hre]
        exact mul_le_mul_of_nonneg_right ((hM y hy').trans (le_max_left _ _)) (Real.exp_nonneg _)
      calc ‖Ileft T‖ ≤ (max M 0 * Real.exp (-δ' * T)) * |R - (-R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = (max M 0 * (2 * R)) * Real.exp (-δ' * T) := by
            rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity)]; ring
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun T : ℝ => Real.exp (-δ' * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ') tendsto_id)
    simpa using h0.const_mul (max M 0 * (2 * R))
  -- Therefore the combined left-rectangle term I3(T) → 0
  let I3 : ℝ → ℂ := fun T =>
    (1 / (2 * Real.pi * I) : ℂ) * (Ibot T - Itop T - I * Ileft T)
  have hI3_zero : Tendsto I3 atTop (𝓝 0) := by
    have h := ((hIbot_zero.sub hItop_zero).sub (hIleft_zero.const_mul I)).const_mul
      (1 / (2 * Real.pi * I) : ℂ)
    simpa [I3] using h
  have hI3_small : ∀ᶠ T in atTop, ‖I3 T‖ < ε / 2 := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hI3_zero
    exact hI3_zero.eventually (gt_mem_nhds (half_pos hε))
  -- Main estimate for all sufficiently large T ≥ 0
  filter_upwards [eventually_ge_atTop (0 : ℝ), hI3_small] with T hT hI3_lt
  rw [dist_eq_norm, norm_sub_rev]
  have h_gT0 : truncLaplace f T 0 = ∫ t in (0 : ℝ)..T, f t := by
    simp [truncLaplace]
  rw [← h_gT0]
  -- Apply Cauchy formulas for g and gT
  have hF_g : DifferentiableOn ℂ (fun z => g z * newmanKernel R T z) U :=
    hg_diff.mul (differentiable_newmanKernel R T).differentiableOn
  have hg_form := newman_contour_val_zero hU_open hU_sub hF_g hR hδ' hrect_sub
  rw [newmanKernel_zero, mul_one] at hg_form
  have hF_gT : Differentiable ℂ (fun z => truncLaplace f T z * newmanKernel R T z) :=
    (differentiable_truncLaplace hf_meas hB hf_bound hT).mul (differentiable_newmanKernel R T)
  have hgT_form := entire_val_zero_eq_circle_split hF_gT hR
  rw [newmanKernel_zero, mul_one] at hgT_form
  -- Subtract hgT_form from hg_form
  have hcont_g : ContinuousOn (fun θ : ℝ =>
      g ((R : ℂ) * Complex.exp (θ * I)) * newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))
      (Set.uIcc (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro θ hθ
    have hθ' : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      simpa [Set.uIcc_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)] using hθ
    have hre : 0 ≤ ((R : ℂ) * Complex.exp (θ * I)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc hθ')
    exact (ContinuousAt.comp (f := fun θ : ℝ => (R : ℂ) * Complex.exp (θ * I))
      (hF_g.differentiableAt (hU_open.mem_nhds (hU_sub hre))).continuousAt (by fun_prop)).continuousWithinAt
  have hcont_gT : Continuous (fun θ : ℝ =>
      truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
        newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) :=
    hF_gT.continuous.comp (by fun_prop)
  have hdiff_eq : g 0 - truncLaplace f T 0 =
      (1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
          newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) -
      (1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
        truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
          newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) +
      I3 T := by
    have hsub_int : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        g ((R : ℂ) * Complex.exp (θ * I)) * newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) -
        (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
          newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)) := by
      rw [← intervalIntegral.integral_sub hcont_g.intervalIntegrable (hcont_gT.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun θ _ => by ring
    change g 0 - truncLaplace f T 0 = _
    rw [hg_form, hgT_form]
    simp only [I3, Ibot, Itop, Ileft]
    linear_combination (1 / (2 * Real.pi) : ℂ) * hsub_int
  -- Bound I1 ≤ B / R
  have hI1_le : ‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
        newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))‖ ≤ B / R := by
    rw [norm_mul, one_div, norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hpt : ∀ θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2),
        ‖(g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
          newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))‖ ≤ 2 * B / R := by
      intro θ hθ
      have hθ' : θ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) := by
        simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 2)] using hθ
      rcases eq_or_lt_of_le hθ'.2 with rfl | hlt
      · -- At θ = π/2, cos(π/2) = 0, so newmanKernel = 0
        rw [norm_mul, norm_newmanKernel_on_circle hR T (Real.pi / 2), Real.cos_pi_div_two]
        simp; positivity
      · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ'.1, hlt⟩
        have hz_re : ((R : ℂ) * Complex.exp (θ * I)).re = R * Real.cos θ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]
        have hz_pos : 0 < ((R : ℂ) * Complex.exp (θ * I)).re := by rw [hz_re]; positivity
        rw [norm_mul, ← hg_eq _ hz_pos, norm_newmanKernel_on_circle hR T θ, abs_of_pos hcos]
        have htail := norm_sub_truncLaplace_le hf_meas hB hf_bound hT hz_pos
        rw [hz_re] at htail
        calc ‖(∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-((R : ℂ) * Complex.exp (θ * I)) * (t : ℂ))) -
                truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))‖ *
              (2 * Real.cos θ * Real.exp (T * R * Real.cos θ))
            ≤ (B * Real.exp (-(R * Real.cos θ) * T) / (R * Real.cos θ)) *
              (2 * Real.cos θ * Real.exp (T * R * Real.cos θ)) :=
              mul_le_mul_of_nonneg_right htail (by positivity)
          _ = (2 * B / R) * (Real.exp (-(R * Real.cos θ) * T) * Real.exp (T * R * Real.cos θ)) := by
              field_simp [hR.ne', hcos.ne']
          _ = 2 * B / R := by
              rw [← Real.exp_add, show -(R * Real.cos θ) * T + T * R * Real.cos θ = 0 by ring,
                Real.exp_zero, mul_one]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring, abs_of_pos Real.pi_pos] at hint_le
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
              newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * B / R * Real.pi) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = B / R := by field_simp [Real.pi_ne_zero]
  -- Bound I2 ≤ B / R
  have hI2_le : ‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
      truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
        newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))‖ ≤ B / R := by
    rw [norm_mul, one_div, norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hpt : ∀ θ ∈ Set.uIoc (Real.pi / 2) (3 * Real.pi / 2),
        ‖truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
          newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))‖ ≤ 2 * B / R := by
      intro θ hθ
      have hθ' : θ ∈ Set.Ioc (Real.pi / 2) (3 * Real.pi / 2) := by
        simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ 3 * Real.pi / 2)] using hθ
      rcases eq_or_lt_of_le hθ'.2 with rfl | hlt
      · rw [norm_mul, norm_newmanKernel_on_circle hR T (3 * Real.pi / 2)]
        have hcos0 : Real.cos (3 * Real.pi / 2) = 0 := by
          rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
            Real.cos_pi_div_two, neg_zero]
        rw [hcos0]; simp; positivity
      · have hcos_neg : Real.cos θ < 0 := by
          have hshift : θ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
            constructor <;> linarith [hθ'.1, hlt]
          have hpos := Real.cos_pos_of_mem_Ioo hshift
          rw [show θ = (θ - Real.pi) + Real.pi by ring, Real.cos_add_pi]
          linarith
        have hz_re : ((R : ℂ) * Complex.exp (θ * I)).re = R * Real.cos θ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re]
        have hz_neg : ((R : ℂ) * Complex.exp (θ * I)).re < 0 := by
          rw [hz_re]; exact mul_neg_of_pos_of_neg hR hcos_neg
        rw [norm_mul, norm_newmanKernel_on_circle hR T θ, abs_of_neg hcos_neg]
        have hleft := norm_truncLaplace_le_of_re_neg hf_meas hB hf_bound hT hz_neg
        rw [hz_re] at hleft
        have hncos : 0 < -Real.cos θ := neg_pos.mpr hcos_neg
        calc ‖truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))‖ *
              (2 * (-Real.cos θ) * Real.exp (T * R * Real.cos θ))
            ≤ (B * Real.exp (-(R * Real.cos θ) * T) / (-(R * Real.cos θ))) *
              (2 * (-Real.cos θ) * Real.exp (T * R * Real.cos θ)) :=
              mul_le_mul_of_nonneg_right hleft (by positivity)
          _ = (2 * B / R) * (Real.exp (-(R * Real.cos θ) * T) * Real.exp (T * R * Real.cos θ)) := by
              have hne : -(R * Real.cos θ) ≠ 0 := by nlinarith
              field_simp [hR.ne', hcos_neg.ne, hne]
          _ = 2 * B / R := by
              rw [← Real.exp_add, show -(R * Real.cos θ) * T + T * R * Real.cos θ = 0 by ring,
                Real.exp_zero, mul_one]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [show 3 * Real.pi / 2 - Real.pi / 2 = Real.pi by ring, abs_of_pos Real.pi_pos] at hint_le
    calc (2 * Real.pi)⁻¹ * ‖∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
              newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * B / R * Real.pi) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = B / R := by field_simp [Real.pi_ne_zero]
  -- Combine |g 0 - gT 0| ≤ |I1| + |I2| + |I3| < ε/2 + ε/2 = ε
  rw [hdiff_eq]
  calc ‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) -
        (1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) +
        I3 T‖
      ≤ ‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I))) -
        (1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))‖ + ‖I3 T‖ := norm_add_le _ _
    _ ≤ (‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          (g ((R : ℂ) * Complex.exp (θ * I)) - truncLaplace f T ((R : ℂ) * Complex.exp (θ * I))) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))‖ +
        ‖(1 / (2 * Real.pi) : ℂ) * (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
          truncLaplace f T ((R : ℂ) * Complex.exp (θ * I)) *
            newmanKernel R T ((R : ℂ) * Complex.exp (θ * I)))‖) + ‖I3 T‖ :=
        by gcongr; exact norm_sub_le _ _
    _ ≤ (B / R + B / R) + ‖I3 T‖ := by linarith [hI1_le, hI2_le]
    _ < ε / 2 + ε / 2 := by
        have : B / R + B / R = 2 * B / R := by ring
        linarith
    _ = ε := add_halves ε

end Erdos576.PNT

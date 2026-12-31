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

open Complex MeasureTheory Filter Topology ArithmeticFunction
open scoped Real LSeries.notation

namespace Erdos576.PNT

/-- The centered Chebyshev function $f(t) = e^{-t} \psi(e^t) - 1$ as a complex-valued function. -/
noncomputable def psiResidual (t : ℝ) : ℂ :=
  ((Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1 : ℝ) : ℂ)

lemma measurable_psiResidual : Measurable psiResidual := by
  have h1 : Measurable (fun t : ℝ => Chebyshev.psi (Real.exp t)) :=
    Chebyshev.psi_mono.measurable.comp Real.measurable_exp
  have h2 : Measurable (fun t : ℝ => Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1) :=
    ((Real.measurable_exp.comp measurable_neg).mul h1).sub measurable_const
  exact Complex.measurable_ofReal.comp h2

lemma norm_psiResidual_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ‖psiResidual t‖ ≤ B := by
  refine ⟨Real.log 4 + 5, by positivity, fun t _ht => ?_⟩
  rw [psiResidual, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ Chebyshev.psi (Real.exp t) := Chebyshev.psi_nonneg _
  have hle : Chebyshev.psi (Real.exp t) ≤ (Real.log 4 + 4) * Real.exp t :=
    Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t)
  have hmul : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ Real.log 4 + 4 := by
    calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
        ≤ Real.exp (-t) * ((Real.log 4 + 4) * Real.exp t) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
      _ = (Real.log 4 + 4) * (Real.exp (-t) * Real.exp t) := by ring
      _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hmul0 : 0 ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
    mul_nonneg (Real.exp_nonneg _) h0
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- Entire function $h(z) = z \zeta(z + 1)$ (with removable singularity filled by $h(0) = 1$). -/
noncomputable def zetaShift (z : ℂ) : ℂ :=
  if z = 0 then 1 else z * riemannZeta (z + 1)

lemma differentiableAt_zetaShift_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ zetaShift z := by
  have hfun : zetaShift =ᶠ[𝓝 z] fun w => w * riemannZeta (w + 1) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [zetaShift, hw]
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hfun
  have h1 : z + 1 ≠ 1 := by intro h; apply hz; linear_combination h
  exact differentiableAt_id.mul ((differentiableAt_riemannZeta h1).comp z (differentiableAt_id.add_const 1))

lemma continuousAt_zetaShift_zero : ContinuousAt zetaShift 0 := by
  rw [ContinuousAt, show zetaShift 0 = 1 by simp [zetaShift]]
  have hres : Tendsto (fun w : ℂ => w * riemannZeta (w + 1)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hmap : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun w : ℂ => w + 1) 0 := (continuous_id.add continuous_const).continuousAt
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
      · filter_upwards [self_mem_nhdsWithin] with w hw
        intro h
        simp only [Set.mem_singleton_iff] at h
        have hw0 : w = 0 := by linear_combination h
        exact hw hw0
    have hcomp := riemannZeta_residue_one.comp hmap
    simpa [Function.comp_def, add_sub_cancel_right] using hcomp
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhdsWithin_nhds] at hres
  obtain ⟨d, hd, hball⟩ := hres ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hd] with w hw
  by_cases hw0 : w = 0
  · subst hw0; simp [zetaShift, hε]
  · simp only [zetaShift, hw0, ↓reduceIte]
    exact hball hw0 (by simpa using hw)

lemma differentiable_zetaShift : Differentiable ℂ zetaShift := by
  intro z
  by_cases hz : z = 0
  · subst hz
    have hdiff : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ zetaShift w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact differentiableAt_zetaShift_of_ne_zero hw
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff continuousAt_zetaShift_zero).differentiableAt
  · exact differentiableAt_zetaShift_of_ne_zero hz

lemma zetaShift_ne_zero {z : ℂ} (hz : 0 ≤ z.re) : zetaShift z ≠ 0 := by
  by_cases h0 : z = 0
  · simp [zetaShift, h0]
  · simp only [zetaShift, h0, ↓reduceIte]
    refine mul_ne_zero h0 ?_
    apply riemannZeta_ne_zero_of_one_le_re
    simp only [add_re, one_re]
    linarith

lemma deriv_zetaShift_eq {z : ℂ} (hz : z ≠ 0) :
    deriv zetaShift z = riemannZeta (z + 1) + z * deriv riemannZeta (z + 1) := by
  have hfun : zetaShift =ᶠ[𝓝 z] fun w => w * riemannZeta (w + 1) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [zetaShift, hw]
  rw [hfun.deriv_eq]
  have h1 : z + 1 ≠ 1 := by intro h; apply hz; linear_combination h
  have hd : HasDerivAt (fun w : ℂ => riemannZeta (w + 1)) (deriv riemannZeta (z + 1)) z := by
    have hcomp := HasDerivAt.comp z (differentiableAt_riemannZeta h1).hasDerivAt
      ((hasDerivAt_id z).add_const 1)
    simpa [Function.comp_def] using hcomp
  have hprod : HasDerivAt (fun w : ℂ => w * riemannZeta (w + 1))
      (1 * riemannZeta (z + 1) + z * deriv riemannZeta (z + 1)) z :=
    (hasDerivAt_id z).mul hd
  simpa [one_mul] using hprod.deriv

/-- Analytic continuation of $\int_0^\infty (e^{-t} \psi(e^t) - 1) e^{-zt}\,dt$ to $\operatorname{Re}(z) \ge 0$. -/
noncomputable def zetaLaplaceExt (z : ℂ) : ℂ :=
  (-deriv zetaShift z / zetaShift z - 1) / (z + 1)

lemma differentiableAt_zetaLaplaceExt {z : ℂ} (hz : 0 ≤ z.re) :
    DifferentiableAt ℂ zetaLaplaceExt z := by
  have h_deriv : DifferentiableAt ℂ (deriv zetaShift) z :=
    (differentiable_zetaShift.differentiableOn.deriv isOpen_univ).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ z))
  have hz1 : z + 1 ≠ 0 := by
    intro h
    have : (z + 1).re = 0 := by rw [h]; simp
    simp only [add_re, one_re] at this
    linarith
  exact (((h_deriv.neg.div (differentiable_zetaShift z) (zetaShift_ne_zero hz)).sub_const 1).div
    (differentiableAt_id.add_const 1) hz1)

lemma zetaLaplaceExt_eq_logDeriv {z : ℂ} (hz : 0 < z.re) :
    zetaLaplaceExt z = (-deriv riemannZeta (z + 1) / riemannZeta (z + 1)) / (z + 1) - 1 / z := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : z + 1 ≠ 0 := by
    intro h; have : (z + 1).re = 0 := by rw [h]; simp
    simp only [add_re, one_re] at this; linarith
  have hzeta : riemannZeta (z + 1) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_le_re
    simp only [add_re, one_re]; linarith
  simp only [zetaLaplaceExt, zetaShift, hz0, ↓reduceIte, deriv_zetaShift_eq hz0]
  field_simp [hz0, hz1, hzeta]
  ring

/-- Helper: $\int_a^\infty e^{-w t}\,dt = e^{-w a} / w$ for $\operatorname{Re}(w) > 0$. -/
lemma integral_Ioi_cexp_neg_mul {w : ℂ} (hw : 0 < w.re) (a : ℝ) :
    ∫ t in Set.Ioi a, Complex.exp (-w * (t : ℂ)) = Complex.exp (-w * (a : ℂ)) / w := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  have hderiv : ∀ t ∈ Set.Ici a,
      HasDerivAt (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w) (Complex.exp (-w * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -w * (x : ℂ)) (-w) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-w)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-w * (x : ℂ)))
        (Complex.exp (-w * (t : ℂ)) * (-w)) t := h1.cexp
    have h3 : HasDerivAt (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w)
        (-(Complex.exp (-w * (t : ℂ)) * (-w)) / w) t := h2.neg.div_const w
    convert h3 using 1
    field_simp [hw0]
  have htend : Tendsto (fun x : ℝ => -Complex.exp (-w * (x : ℂ)) / w) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ x : ℝ, ‖-Complex.exp (-w * (x : ℂ)) / w‖ = Real.exp (-w.re * x) / ‖w‖ := by
      intro x
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp [mul_re, neg_re]
    simp_rw [hnorm]
    have h0 : Tendsto (fun x : ℝ => Real.exp (-w.re * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hw) tendsto_id)
    simpa using h0.div_const ‖w‖
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-w * (t : ℂ))) (Set.Ioi a) := by
    have hnorm_int : IntegrableOn (fun t : ℝ => Real.exp (-w.re * t)) (Set.Ioi a) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) a
    refine Integrable.mono' hnorm_int
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [mul_re, neg_re]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [neg_div, neg_neg] using h

/-- For $\operatorname{Re}(z) > 0$, $\int_0^\infty (e^{-t} \psi(e^t) - 1) e^{-zt}\,dt = \text{zetaLaplaceExt}(z)$. -/
lemma integral_psiResidual_eq_zetaLaplaceExt {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), psiResidual t * Complex.exp (-z * (t : ℂ)) = zetaLaplaceExt z := by
  have hz1_re : 1 < (z + 1).re := by simp only [add_re, one_re]; linarith
  have hz1_pos : 0 < (z + 1).re := by linarith
  -- Step 1: Rewrite integrand as ψ(e^t) e^{-(z+1)t} - e^{-zt}
  have hsplit : ∀ t : ℝ, psiResidual t * Complex.exp (-z * (t : ℂ)) =
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) -
      Complex.exp (-z * (t : ℂ)) := by
    intro t
    simp only [psiResidual, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_neg]
    rw [sub_mul, one_mul, mul_assoc, mul_left_comm, ← Complex.exp_add]
    congr 2
    ring_nf
  simp_rw [hsplit]
  -- Step 2: Integrability of both parts
  have hint_exp : IntegrableOn (fun t : ℝ => Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) := by
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0)
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with t
    rw [Complex.norm_exp]; simp [mul_re, neg_re]
  have hint_psi : IntegrableOn
      (fun t : ℝ => (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)))
      (Set.Ioi 0) := by
    refine Integrable.mono'
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul (Real.log 4 + 4))
      (((Complex.measurable_ofReal.comp (Chebyshev.psi_mono.measurable.comp Real.measurable_exp)).mul
        (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg _),
      Complex.norm_exp]
    have hre : (-(z + 1) * (t : ℂ)).re = -(z.re + 1) * t := by
      simp [mul_re, add_re, neg_re]
    rw [hre]
    calc Chebyshev.psi (Real.exp t) * Real.exp (-(z.re + 1) * t)
        ≤ ((Real.log 4 + 4) * Real.exp t) * Real.exp (-(z.re + 1) * t) :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg t))
            (Real.exp_nonneg _)
      _ = (Real.log 4 + 4) * (Real.exp t * Real.exp (-(z.re + 1) * t)) := by ring
      _ = (Real.log 4 + 4) * Real.exp (-z.re * t) := by
          rw [← Real.exp_add]; congr 2; ring
  rw [integral_sub hint_psi hint_exp]
  -- Step 3: Evaluate ∫_0^∞ e^{-zt} dt = 1/z
  have hI2 : ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) = 1 / z := by
    simpa using integral_Ioi_cexp_neg_mul hz 0
  rw [hI2, zetaLaplaceExt_eq_logDeriv hz]
  congr 1
  -- Step 4: Evaluate ∫_0^∞ ψ(e^t) e^{-(z+1)t} dt = L(Λ, z+1) / (z+1) via integral_tsum
  let g : ℕ → ℝ → ℂ := fun n t =>
    Set.indicator (Set.Ici (Real.log n))
      (fun t => (Λ n : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))) t
  have hsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) = ∑' n : ℕ, g n t := by
    intro t ht
    have htsum : (Chebyshev.psi (Real.exp t) : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) =
        ∑ n ∈ Finset.Icc 0 ⌊Real.exp t⌋₊, g n t := by
      rw [Chebyshev.psi_eq_sum_Icc, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      by_cases hn0 : n = 0
      · subst hn0; simp [g]
      · have hlog : t ∈ Set.Ici (Real.log n) := by
          rw [Set.mem_Ici, Real.log_le_iff_le_exp (by exact_mod_cast Nat.pos_of_ne_zero hn0)]
          exact (Nat.le_floor_iff (Real.exp_nonneg t)).mp hn.2
        simp [g, Set.indicator_of_mem hlog]
    rw [htsum, tsum_eq_sum (s := Finset.Icc 0 ⌊Real.exp t⌋₊)]
    intro n hn
    simp only [Finset.mem_Icc, zero_le, true_and, not_le] at hn
    have hnot : t ∉ Set.Ici (Real.log n) := by
      simp only [Set.mem_Ici, not_le]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
      by_contra hle
      push Not at hle
      have hle' : (n : ℝ) ≤ Real.exp t := (Real.log_le_iff_le_exp hnpos).mp hle
      have : n ≤ ⌊Real.exp t⌋₊ := (Nat.le_floor_iff (Real.exp_nonneg t)).mpr hle'
      omega
    simp [g, Set.indicator_of_notMem hnot]
  rw [setIntegral_congr_fun measurableSet_Ioi hsum_eq]
  -- Apply integral_tsum on volume.restrict (Set.Ioi 0)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Set.Ioi 0)) := fun n =>
    (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ici
  have hg_norm : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖g n t‖ₑ ≤
        ENNReal.ofReal ((Λ n) * Real.exp (-(z + 1).re * Real.log n) / (z + 1).re) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g]
    · have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have hset_sub : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) ⊆ Set.Ici (Real.log n) :=
        Set.inter_subset_right
      have hrestrict_eq : volume.restrict (Set.Ici (Real.log n)) = volume.restrict (Set.Ioi (Real.log n)) :=
        Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      calc ∫⁻ t in Set.Ioi (0 : ℝ), ‖g n t‖ₑ
          = ∫⁻ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ici (Real.log n))
              (fun t => ‖(Λ n : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))‖ₑ) t := by
            refine lintegral_congr fun t => ?_
            by_cases ht : t ∈ Set.Ici (Real.log n)
            · simp [g, Set.indicator_of_mem ht]
            · simp [g, Set.indicator_of_notMem ht]
        _ = ∫⁻ t in Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n),
              ‖(Λ n : ℂ) * Complex.exp (-(z + 1) * (t : ℂ))‖ₑ := by
            rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
              Set.inter_comm]
        _ ≤ ∫⁻ t in Set.Ioi (Real.log n),
              ENNReal.ofReal (Λ n * Real.exp (-(z + 1).re * t)) := by
            have hle_m : volume.restrict (Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n)) ≤
                volume.restrict (Set.Ioi (Real.log n)) := by
              rw [← hrestrict_eq]
              exact Measure.restrict_mono hset_sub le_rfl
            refine (lintegral_mono' hle_m le_rfl).trans ?_
            refine lintegral_mono fun t => ?_
            rw [← ofReal_norm, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg, Complex.norm_exp]
            have hre : (-(z + 1) * (t : ℂ)).re = -(z + 1).re * t := by
              simp [mul_re, neg_re]
            rw [hre]
        _ = ENNReal.ofReal (∫ t in Set.Ioi (Real.log n), Λ n * Real.exp (-(z + 1).re * t)) := by
            symm
            exact ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz1_pos) (Real.log n)).const_mul (Λ n))
              (ae_of_all _ fun t => mul_nonneg vonMangoldt_nonneg (Real.exp_nonneg _))
        _ = ENNReal.ofReal ((Λ n) * Real.exp (-(z + 1).re * Real.log n) / (z + 1).re) := by
            congr 1
            rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hz1_pos) (Real.log n)]
            ring
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ t in Set.Ioi (0 : ℝ), ‖g n t‖ₑ) ≠ ⊤ := by
    have hsumm : Summable (fun n : ℕ => (Λ n) * Real.exp (-(z + 1).re * Real.log n) / (z + 1).re) := by
      have hL := LSeriesSummable_vonMangoldt (s := ((z + 1).re : ℂ)) (by simpa using hz1_re)
      have hLnorm : Summable (fun n : ℕ => ‖LSeries.term ↗Λ ((z + 1).re : ℂ) n‖) := hL.norm
      refine (hLnorm.div_const (z + 1).re).congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
          Complex.ofReal_re]
        rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
          div_eq_mul_inv (Λ n), ← Real.exp_neg]
        congr 1; congr 1; congr 1; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hg_norm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hg_meas htsum_ne_top]
  -- Evaluate each term ∫_{t > 0} g n t dt = Λ(n) * n^{-(z+1)} / (z+1)
  have hterm : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), g n t =
      LSeries.term ↗Λ (z + 1) n / (z + 1) := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [g, LSeries.term]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnpos)
      have hset : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) =ᵐ[volume] Set.Ioi (Real.log n) := by
        rcases hlog0.eq_or_lt with hlog_eq | hlog_pos
        · rw [← hlog_eq, Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
        · have heq : Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n) = Set.Ici (Real.log n) :=
            Set.inter_eq_right.mpr (fun x hx => lt_of_lt_of_le hlog_pos hx)
          rw [heq]
          exact Ioi_ae_eq_Ici.symm
      calc ∫ t in Set.Ioi (0 : ℝ), g n t
          = ∫ t in Set.Ioi (0 : ℝ) ∩ Set.Ici (Real.log n),
              (Λ n : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) := by
            rw [setIntegral_indicator measurableSet_Ici]
        _ = ∫ t in Set.Ioi (Real.log n),
              (Λ n : ℂ) * Complex.exp (-(z + 1) * (t : ℂ)) := setIntegral_congr_set hset
        _ = (Λ n : ℂ) * (Complex.exp (-(z + 1) * (Real.log n : ℂ)) / (z + 1)) := by
            rw [integral_const_mul, integral_Ioi_cexp_neg_mul hz1_pos (Real.log n)]
        _ = LSeries.term ↗Λ (z + 1) n / (z + 1) := by
            simp only [LSeries.term, hn, ↓reduceIte]
            rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
              ← Complex.ofReal_natCast n, ← Complex.ofReal_log (Nat.cast_nonneg n),
              div_div, show -(z + 1) * (Real.log n : ℂ) = -((Real.log n : ℂ) * (z + 1)) by ring,
              Complex.exp_neg]
            field_simp
  simp_rw [hterm, tsum_div_const]
  rw [← LSeries, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1_re]

end Erdos576.PNT

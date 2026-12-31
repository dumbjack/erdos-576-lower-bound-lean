module

public import Solution.ZetaLaplace
public import Solution.NewmanTauberian

/-!
# Prime Number Theorem (Chebyshev $\psi$ and $\vartheta$ forms)

Combines `Solution.ZetaLaplace` and `Solution.NewmanTauberian` with Zagier's monotonicity
argument to prove the Prime Number Theorem in the Chebyshev $\psi$ and $\vartheta$ forms:
$$\lim_{x \to \infty} \frac{\psi(x)}{x} = 1 \qquad\text{and}\qquad \lim_{x \to \infty} \frac{\vartheta(x)}{x} = 1.$$
-/

@[expose] public section

namespace Erdos576.PNT

open scoped Topology
open MeasureTheory Filter Complex

/-- The open domain $U = \{z \in \mathbb{C} \mid \zeta_{\text{shift}}(z) \neq 0 \land z + 1 \neq 0\}$
containing the closed right half-plane $\{z \mid \operatorname{Re} z \ge 0\}$. -/
def zetaDomain : Set ℂ := {z : ℂ | zetaShift z ≠ 0 ∧ z + 1 ≠ 0}

lemma isOpen_zetaDomain : IsOpen zetaDomain :=
  (isOpen_ne.preimage differentiable_zetaShift.continuous).inter
    (isOpen_ne.preimage (continuous_id.add continuous_const))

lemma rightHalfPlane_subset_zetaDomain : {z : ℂ | 0 ≤ z.re} ⊆ zetaDomain := by
  intro z hz
  refine ⟨zetaShift_ne_zero hz, ?_⟩
  intro h
  have : (z + 1).re = 0 := by rw [h]; simp
  simp only [add_re, one_re] at this
  have hz_re : 0 ≤ z.re := hz
  linarith

lemma differentiableOn_zetaLaplaceExt : DifferentiableOn ℂ zetaLaplaceExt zetaDomain := by
  intro z hz
  have h_deriv : DifferentiableAt ℂ (deriv zetaShift) z :=
    (differentiable_zetaShift.differentiableOn.deriv isOpen_univ).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ z))
  exact (((h_deriv.neg.div (differentiable_zetaShift z) hz.1).sub_const 1).div
    (differentiableAt_id.add_const 1) hz.2).differentiableWithinAt

/-- Real-valued residual integrand $g(t) = e^{-t} \psi(e^t) - 1$. -/
noncomputable def psiResidualReal (t : ℝ) : ℝ :=
  Real.exp (-t) * Chebyshev.psi (Real.exp t) - 1

lemma psiResidual_eq_ofReal (t : ℝ) : psiResidual t = (psiResidualReal t : ℂ) := rfl

lemma integrableOn_psiResidualReal {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable psiResidualReal volume a b := by
  obtain ⟨B, hB, hbound⟩ := norm_psiResidual_le
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Integrable.mono' (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)) ?_ ?_
  · have hm : Measurable psiResidualReal := by
      have : psiResidualReal = fun t => (psiResidual t).re := by
        ext t; simp [psiResidual_eq_ofReal]
      rw [this]
      exact Complex.continuous_re.measurable.comp measurable_psiResidual
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h1 := hbound t (ha.trans ht.1.le)
    simpa [psiResidual_eq_ofReal, Complex.norm_real] using h1

/-- Convergence of the improper integral $\int_0^\infty (e^{-t} \psi(e^t) - 1)\,dt$. -/
theorem tendsto_integral_psiResidualReal :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, psiResidualReal t) atTop (𝓝 (zetaLaplaceExt 0).re) := by
  obtain ⟨B, hB, hbound⟩ := norm_psiResidual_le
  have hcomplex := newman_tauberian measurable_psiResidual hB hbound
    isOpen_zetaDomain rightHalfPlane_subset_zetaDomain
    differentiableOn_zetaLaplaceExt (fun z hz => integral_psiResidual_eq_zetaLaplaceExt hz)
  have hre := (Complex.continuous_re.continuousAt.tendsto).comp hcomplex
  refine hre.congr fun T => ?_
  simp only [Function.comp_def, psiResidual_eq_ofReal, intervalIntegral.integral_ofReal,
    Complex.ofReal_re]

/-- **Prime Number Theorem (Chebyshev $\psi$ form)**: $\lim_{x \to \infty} \psi(x) / x = 1$. -/
theorem tendsto_psi_div_self :
    Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_lt : ε' < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  -- Choose δ = log(1 + ε'/3) > 0
  let δ : ℝ := Real.log (1 + ε' / 3)
  have hδ_pos : 0 < δ := Real.log_pos (by linarith)
  have hexp_δ : Real.exp δ = 1 + ε' / 3 := Real.exp_log (by linarith)
  -- Cauchy property of I(T) = ∫_0^T psiResidualReal
  let L : ℝ := (zetaLaplaceExt 0).re
  have hI : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, psiResidualReal t) atTop (𝓝 L) :=
    tendsto_integral_psiResidualReal
  rw [Metric.tendsto_nhds] at hI
  have hη : 0 < δ * ε' / 6 := by positivity
  obtain ⟨T₀, hT₀⟩ := (eventually_atTop.mp (hI (δ * ε' / 6) hη))
  -- For x ≥ exp (max T₀ 0 + δ), both upper and lower bounds hold
  let X₀ : ℝ := Real.exp (max T₀ 0 + δ)
  filter_upwards [eventually_ge_atTop X₀] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : max T₀ 0 + δ ≤ Real.log x := by
    rw [← Real.log_exp (max T₀ 0 + δ)]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlogx_nonneg : 0 ≤ Real.log x := by linarith [le_max_right T₀ 0]
  have hlogx_sub_nonneg : 0 ≤ Real.log x - δ := by linarith [le_max_right T₀ 0]
  -- Upper bound: ψ(x) / x ≤ 1 + ε'
  have h_upper : Chebyshev.psi x / x ≤ 1 + ε' := by
    by_contra hgt
    push Not at hgt
    have hpsi_gt : (1 + ε') * x < Chebyshev.psi x := (lt_div_iff₀ hx_pos).mp hgt
    have hpt : ∀ t ∈ Set.Icc (Real.log x) (Real.log x + δ), ε' / 3 ≤ psiResidualReal t := by
      intro t ht
      have hxt : x ≤ Real.exp t := by
        rw [← Real.exp_log hx_pos]
        exact Real.exp_le_exp.mpr ht.1
      have hpsi_mono : Chebyshev.psi x ≤ Chebyshev.psi (Real.exp t) := Chebyshev.psi_mono hxt
      have hexp_ge : Real.exp (-(Real.log x + δ)) ≤ Real.exp (-t) :=
        Real.exp_le_exp.mpr (by linarith [ht.2])
      have hexp_eq : Real.exp (-(Real.log x + δ)) = (x * (1 + ε' / 3))⁻¹ := by
        rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hx_pos, hexp_δ,
          mul_inv]
      have hprod : (1 + ε') / (1 + ε' / 3) ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) := by
        calc (1 + ε') / (1 + ε' / 3)
            = (x * (1 + ε' / 3))⁻¹ * ((1 + ε') * x) := by
                have h1 : 1 + ε' / 3 ≠ 0 := by linarith
                field_simp [hx_pos.ne', h1]
          _ = Real.exp (-(Real.log x + δ)) * ((1 + ε') * x) := by rw [hexp_eq]
          _ ≤ Real.exp (-t) * Chebyshev.psi (Real.exp t) :=
                mul_le_mul hexp_ge (hpsi_gt.le.trans hpsi_mono) (by positivity) (Real.exp_nonneg _)
      have hgap : ε' / 3 ≤ (1 + ε') / (1 + ε' / 3) - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε' / 3)]
        nlinarith
      simp only [psiResidualReal]
      linarith
    have hint_ge : δ * ε' / 3 ≤
        ∫ t in (Real.log x)..(Real.log x + δ), psiResidualReal t := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : Real.log x ≤ Real.log x + δ)
        intervalIntegrable_const
        (integrableOn_psiResidualReal hlogx_nonneg (by linarith)) hpt
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h1
    have hdiff : (∫ t in (0 : ℝ)..(Real.log x + δ), psiResidualReal t) -
        (∫ t in (0 : ℝ)..(Real.log x), psiResidualReal t) =
        ∫ t in (Real.log x)..(Real.log x + δ), psiResidualReal t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (integrableOn_psiResidualReal (a := 0) (b := Real.log x) le_rfl hlogx_nonneg)
        (integrableOn_psiResidualReal (a := Real.log x) (b := Real.log x + δ) hlogx_nonneg (by linarith))
      linarith
    have hd1 : |(∫ t in (0 : ℝ)..(Real.log x), psiResidualReal t) - L| < δ * ε' / 6 := by
      simpa [Real.dist_eq] using hT₀ (Real.log x) (by linarith [le_max_left T₀ 0])
    have hd2 : |(∫ t in (0 : ℝ)..(Real.log x + δ), psiResidualReal t) - L| < δ * ε' / 6 := by
      simpa [Real.dist_eq] using hT₀ (Real.log x + δ) (by linarith [le_max_left T₀ 0])
    rw [abs_lt] at hd1 hd2
    linarith
  -- Lower bound: 1 - ε' ≤ ψ(x) / x
  have h_lower : 1 - ε' ≤ Chebyshev.psi x / x := by
    by_contra hlt
    push Not at hlt
    have hpsi_lt : Chebyshev.psi x < (1 - ε') * x := (div_lt_iff₀ hx_pos).mp hlt
    have hpt : ∀ t ∈ Set.Icc (Real.log x - δ) (Real.log x), psiResidualReal t ≤ -(ε' / 3) := by
      intro t ht
      have htx : Real.exp t ≤ x := by
        rw [← Real.exp_log hx_pos]
        exact Real.exp_le_exp.mpr ht.2
      have hpsi_mono : Chebyshev.psi (Real.exp t) ≤ Chebyshev.psi x := Chebyshev.psi_mono htx
      have hpsi_nonneg : 0 ≤ Chebyshev.psi (Real.exp t) := Chebyshev.psi_nonneg _
      have hexp_le : Real.exp (-t) ≤ Real.exp (-(Real.log x - δ)) :=
        Real.exp_le_exp.mpr (by linarith [ht.1])
      have hexp_eq : Real.exp (-(Real.log x - δ)) = (1 + ε' / 3) / x := by
        rw [show -(Real.log x - δ) = δ + (-Real.log x) by ring, Real.exp_add, Real.exp_neg,
          Real.exp_log hx_pos, hexp_δ, ← div_eq_mul_inv]
      have hprod : Real.exp (-t) * Chebyshev.psi (Real.exp t) ≤ (1 - ε') * (1 + ε' / 3) := by
        calc Real.exp (-t) * Chebyshev.psi (Real.exp t)
            ≤ Real.exp (-(Real.log x - δ)) * ((1 - ε') * x) :=
              mul_le_mul hexp_le (hpsi_mono.trans hpsi_lt.le) hpsi_nonneg (Real.exp_nonneg _)
          _ = ((1 + ε' / 3) / x) * ((1 - ε') * x) := by rw [hexp_eq]
          _ = (1 - ε') * (1 + ε' / 3) := by field_simp [hx_pos.ne']
      have hgap : (1 - ε') * (1 + ε' / 3) - 1 ≤ -(ε' / 3) := by nlinarith
      simp only [psiResidualReal]
      linarith
    have hint_le : ∫ t in (Real.log x - δ)..(Real.log x), psiResidualReal t ≤
        -(δ * ε' / 3) := by
      have h1 := intervalIntegral.integral_mono_on (by linarith : Real.log x - δ ≤ Real.log x)
        (integrableOn_psiResidualReal hlogx_sub_nonneg (by linarith))
        intervalIntegrable_const hpt
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h1
    have hdiff : (∫ t in (0 : ℝ)..(Real.log x), psiResidualReal t) -
        (∫ t in (0 : ℝ)..(Real.log x - δ), psiResidualReal t) =
        ∫ t in (Real.log x - δ)..(Real.log x), psiResidualReal t := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (integrableOn_psiResidualReal (a := 0) (b := Real.log x - δ) le_rfl hlogx_sub_nonneg)
        (integrableOn_psiResidualReal (a := Real.log x - δ) (b := Real.log x) hlogx_sub_nonneg (by linarith))
      linarith
    have hd1 : |(∫ t in (0 : ℝ)..(Real.log x - δ), psiResidualReal t) - L| < δ * ε' / 6 := by
      simpa [Real.dist_eq] using hT₀ (Real.log x - δ) (by linarith [le_max_left T₀ 0])
    have hd2 : |(∫ t in (0 : ℝ)..(Real.log x), psiResidualReal t) - L| < δ * ε' / 6 := by
      simpa [Real.dist_eq] using hT₀ (Real.log x) (by linarith [le_max_left T₀ 0])
    rw [abs_lt] at hd1 hd2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Prime Number Theorem (Chebyshev $\vartheta$ form)**: $\lim_{x \to \infty} \vartheta(x) / x = 1$. -/
theorem tendsto_theta_div_self :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) :=
    Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero
  have hsub := tendsto_psi_div_self.sub hdiff
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [sub_div]
  ring

end Erdos576.PNT

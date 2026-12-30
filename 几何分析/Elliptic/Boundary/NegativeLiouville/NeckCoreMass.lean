module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.NeckCoreCut
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakFatou
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

set_option doc.verso true

/-!
# 去点圆盘上的转置方程与核部净质量
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {q : ℂ} {v f g : Scalar} {B : ℝ}

/-- **凸对数截断的积分极限**　设 $`q\in Y`，有限 Borel 测度 $`\mu` 几乎处处位于
$`X\setminus\{q\}`，$`f\in L^1(\mu)`。则当 $`t\downarrow0` 时
$`\int f\varphi_t\,d\mu\to F(2)\int f\,d\mu`。 -/
theorem coreCut_integral {μ : Measure ℂ} [IsFiniteMeasure μ] (hq : q ∈ Y)
    (hm : ∀ᵐ x ∂μ, x ∈ X) (hn : ∀ᵐ x ∂μ, x ≠ q) (hf : Integrable f μ) :
    Tendsto (fun t ↦ ∫ x, f x * coreCut q t x ∂μ) (𝓝[>] 0)
      (𝓝 ((∫ x, f x ∂μ) * posPrimitive 2)) := by
  rw [← integral_mul_const]
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ * 2)
    ?_ ?_ (hf.norm.mul_const _) ?_
  · filter_upwards [hp] with t ht
    refine hf.aestronglyMeasurable.mul ?_
    have hc : ContinuousOn (coreCut q t) X :=
      fun _ hx ↦ (coreCut_jet hq ht hx).1.continuousAt.continuousWithinAt
    have hi := hc.integrableOn_compact (μ := μ) (isCompact_closedBall _ _)
    rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hm] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [hp] with t ht
    filter_upwards [hm] with x hx
    obtain ⟨h₀,h₂⟩ := (coreCut_jet hq ht hx).2.2.1
    rw [norm_mul,Real.norm_of_nonneg h₀]
    exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)
  filter_upwards [hn] with x hx
  have hc : Continuous (fun t ↦ posPrimitive (coreLog q t x)) :=
    posPrimitive_spec.1.continuous.comp (by unfold coreLog; fun_prop)
  simpa [coreCut, hx, coreLog] using
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_mul (f x)

/-- **凸对数截断的转置误差**　设 $`q\in Y,t>0`，$`v:X\to\mathbb R` 在
$`X\setminus\{q\}` 上有 $`|v|\le B`。则
$`|\int_Y v\partial_\nu\varphi_t-\int_D v\Delta\varphi_t|\le2|B|t\,|Y|`。 -/
theorem coreCut_error (hq : q ∈ Y) {t : ℝ} (ht : 0 < t)
    (hb : ∀ x ∈ X, x ≠ q → |v x| ≤ B) :
    ‖(∫ x, v x * inner ℝ (∇ (coreCut q t) x) x ∂ds) -
      (∫ x, v x * Δ (coreCut q t) x ∂area)‖ ≤ 2 * |B| * t * ds.real univ := by
  let φ := coreCut q t
  have hc (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 2 φ x := (coreCut_jet hq ht hx).1
  have hn (x : ℂ) (hx : x ∈ Y) :
      0 ≤ inner ℝ (∇ φ x) x ∧ inner ℝ (∇ φ x) x ≤ t :=
    (coreCut_jet hq ht (sphere_subset_closedBall hx)).2.2.2 hx
  have he : (∫ x, inner ℝ (∇ φ x) x ∂ds) = ∫ x, Δ φ x ∂area := by
    have h := disk_transpose (u := Function.const ℂ 1) (fun _ _ ↦ contDiffAt_const) hc
    simpa only [gradient_const,inner_zero_left,integral_zero,Function.const_apply,one_mul,
      sub_eq_zero] using h.symm
  have hD : (∫ x, Δ φ x ∂area) ≤ t * ds.real univ := by
    rw [← he]
    refine (le_norm_self _).trans (norm_integral_le_of_norm_le_const ?_)
    filter_upwards [ds_mem] with x hx
    rw [Real.norm_of_nonneg (hn x hx).1]
    exact (hn x hx).2
  have hA : ‖∫ x, v x * Δ φ x ∂area‖ ≤ |B| * (t * ds.real univ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (abs_nonneg _))
    rw [← integral_const_mul]
    have hΔ : ContinuousOn (Δ φ) X :=
      fun x hx ↦ (hc x hx).continuousAt_laplacian.continuousWithinAt
    apply norm_integral_le_of_norm_le ((int_area hΔ).const_mul _)
    filter_upwards [area_mem, ae_restrict_of_ae (volume.ae_ne q)] with x hx hq'
    have h₀ : 0 ≤ Δ φ x := (coreCut_jet hq ht hx).2.1
    rw [norm_mul,Real.norm_of_nonneg h₀,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hb x hx hq').trans (le_abs_self _)) h₀
  have hY : ‖∫ x, v x * inner ℝ (∇ φ x) x ∂ds‖ ≤ |B| * t * ds.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ds_mem, ds_ae_ne q] with x hx hx'
    rw [norm_mul,Real.norm_of_nonneg (hn x hx).1,Real.norm_eq_abs]
    exact mul_le_mul ((hb x (sphere_subset_closedBall hx) hx').trans (le_abs_self _))
      (hn x hx).2 (hn x hx).1 (abs_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add hY hA).trans_eq (by ring))

/-- **去点转置方程对常数测试的延拓**　设 $`q\in Y`，$`|v|\le B` 于
$`X\setminus\{q\}`，$`f\in L^1(D),g\in L^1(Y)`。若对每个在闭盘各点附近
$`C^2` 且闭支集避开 $`q` 的 $`\phi` 有
$`\int_Y v\partial_\nu\phi-\int_D v\Delta\phi=-2\int_D f\phi+2\int_Y g\phi`，
则 $`\int_Y g=\int_D f`。 -/
theorem punctured_balance (hq : q ∈ Y) (hb : ∀ x ∈ X, x ≠ q → |v x| ≤ B)
    (hf : Integrable f area) (hg : Integrable g ds)
    (hw : ∀ φ : Scalar, (∀ x ∈ X, ContDiffAt ℝ 2 φ x) → q ∉ tsupport φ →
      (∫ x, v x * inner ℝ (∇ φ x) x ∂ds) - (∫ x, v x * Δ φ x ∂area) =
        -2 * (∫ x, f x * φ x ∂area) + 2 * (∫ x, g x * φ x ∂ds)) :
    (∫ x, g x ∂ds) = ∫ x, f x ∂area := by
  have hA := coreCut_integral hq area_mem (ae_restrict_of_ae (volume.ae_ne _)) hf
  have hY := coreCut_integral hq (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx)
    (ds_ae_ne _) hg
  have ht := (hA.const_mul (-2)).add (hY.const_mul 2)
  have he : -2 * ((∫ x, f x ∂area) * posPrimitive 2) +
      2 * ((∫ x, g x ∂ds) * posPrimitive 2) = 0 := by
    refine tendsto_nhds_unique ht (squeeze_zero_norm'
      (a := fun t : ℝ ↦ 2 * |B| * t * ds.real univ) ?_ ?_)
    · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht'
      rw [← hw (coreCut q t) (fun _ hx ↦ (coreCut_jet hq ht' hx).1) (coreCut_away q ht')]
      exact coreCut_error hq ht' hb
    · simpa using (((tendsto_id'.mpr nhdsWithin_le_nhds :
        Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0)).const_mul (2*|B|)).mul_const (ds.real univ))
  exact mul_right_cancel₀ posPrimitive_convex.2.1.ne' (by linarith)

/-- **有界去点极限的核部净质量**　设 $`q\in Y`，$`k,b,B\in\mathbb R`，
$`v\in C(X\setminus\{q\})` 且其上 $`|v|\le B`。若对每个在闭盘各点附近
$`C^2` 且闭支集避开 $`q` 的 $`\phi` 有
$`\int_Y v\partial_\nu\phi-\int_D v\Delta\phi=-2\int_D ke^v\phi+2\int_Y(be^{v/2}-1)\phi`，
则 $`\int_Y be^{v/2}-\int_D ke^v=2\pi`。 -/
theorem bounded_core_mass (hq : q ∈ Y) {k b : ℝ} (hv : ContinuousOn v (X \ {q}))
    (hb : ∀ x ∈ X, x ≠ q → |v x| ≤ B)
    (hw : ∀ φ : Scalar, (∀ x ∈ X, ContDiffAt ℝ 2 φ x) → q ∉ tsupport φ →
      (∫ x, v x * inner ℝ (∇ φ x) x ∂ds) - (∫ x, v x * Δ φ x ∂area) =
        -2 * (∫ x, k * exp (v x) * φ x ∂area) +
          2 * (∫ x, (b * exp (v x / 2) - 1) * φ x ∂ds)) :
    (∫ x, b * exp (v x / 2) ∂ds) - (∫ x, k * exp (v x) ∂area) = 2 * π := by
  have hm : MeasurableSet (X \ {q}) := measurableSet_closedBall.diff (measurableSet_singleton _)
  have hA : ∀ᵐ x ∂area, x ∈ X \ {q} :=
    area_mem.and (ae_restrict_of_ae (volume.ae_ne q))
  have hY : ∀ᵐ x ∂ds, x ∈ X \ {q} :=
    (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx).and (ds_ae_ne q)
  have hi : Integrable (fun x ↦ exp (v x)) area := by
    have hc := hv.rexp.aestronglyMeasurable (μ := area) hm
    rw [Measure.restrict_eq_self_of_ae_mem hA] at hc
    refine (integrable_const (exp B)).mono' hc ?_
    filter_upwards [hA] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hb x hx.1 hx.2))
  have hj : Integrable (fun x ↦ exp (v x / 2)) ds := by
    have hc := (hv.div_const 2).rexp.aestronglyMeasurable (μ := ds) hm
    rw [Measure.restrict_eq_self_of_ae_mem hY] at hc
    refine (integrable_const (exp (B/2))).mono' hc ?_
    filter_upwards [hY] with x hx
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right ((le_abs_self _).trans (hb x hx.1 hx.2))
      zero_le_two)
  have h := punctured_balance hq hb (hi.const_mul k)
    ((hj.const_mul b).sub (integrable_const 1)) hw
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hj.const_mul b) (integrable_const 1), integral_const,
    ds_length,smul_eq_mul,mul_one] at h
  linarith

end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWFlow
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Pullback
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import «几何分析».DiskAnalysis.DiskGeometry

set_option doc.verso true

/-!
# 共形第一变分与弱解的驻点条件
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **面积变换的一阶恒等式**　若 $`f` 在闭盘每点附近为 $`C^1`，
则对任意 $`a\in\mathbb C` 有 $`\int_D (2\sigma_a f+Df[V_a])\,dA=0`。 -/
theorem kw_area {f : Scalar} (hf : Test f) (a : ℂ) :
    (∫ z, 2 * kwRate a z * f z + fderiv ℝ f z (kwField a z) ∂area) = 0 := by
  have hd := kw_integral_deriv area_mem (p := fun _ ↦ 1)
    (fun _ _ ↦ contDiffAt_const) hf a 2
  simp only [one_mul,Nat.cast_ofNat] at hd
  refine hd.unique ((hasDerivAt_const (0:ℝ) (∫ z, f z ∂area)).congr_of_eventuallyEq ?_)
  filter_upwards [kw_small a] with t ht
  exact mob_area ht hf.cont

/-- **弧长变换的一阶恒等式**　若 $`f` 在闭盘每点附近为 $`C^1`，
则对任意 $`a\in\mathbb C` 有 $`\int_Y (\sigma_a f+Df[V_a])\,ds=0`。 -/
theorem kw_arc {f : Scalar} (hf : Test f) (a : ℂ) :
    (∫ z, kwRate a z * f z + fderiv ℝ f z (kwField a z) ∂ds) = 0 := by
  have hd := kw_integral_deriv (μ := ds) (ds_mem.mono fun _ hz ↦ sphere_subset_closedBall hz)
    (p := fun _ ↦ 1) (fun _ _ ↦ contDiffAt_const) hf a 1
  simp only [one_mul,Nat.cast_one,pow_one] at hd
  refine hd.unique ((hasDerivAt_const (0:ℝ) (∫ z, f z ∂ds)).congr_of_eventuallyEq ?_)
  filter_upwards [kw_small a] with t ht
  exact mob_arc ht hf

/-- **线性函数的边界通量**　若 $`f` 在闭盘每点附近为 $`C^1`，
则对任意 $`a\in\mathbb C` 有 $`\int_D \nabla f\cdot\nabla\sigma_a\,dA
=\int_Y f\sigma_a\,ds`。 -/
theorem kw_linear_flux {f : Scalar} (hf : Test f) (a : ℂ) :
    (∫ z, inner ℝ (∇ f z) (∇ (kwRate a) z) ∂area) = ∫ z, kwRate a z * f z ∂ds := by
  let v := (2:ℝ) • a
  have hv : ∀ z, ∇ (kwRate a) z = v := by
    intro z
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left]
    exact congrArg (fun l : ℂ →L[ℝ] ℝ ↦ l y) (innerSL ℝ v).hasFDerivAt.fderiv
  have h := flux_general (fun z ↦ f z • v) (fun z hz ↦ (hf z hz).smul contDiffAt_const)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [area_mem] with z hz
    change inner ℝ (∇ f z) (∇ (kwRate a) z) =
      GeometricAnalysis.DiskGeometry.PID.areaDiv (fun z ↦ f z • v) z
    rw [hv,inner_gradient_left,GeometricAnalysis.DiskGeometry.PID.areaDiv_smul
      ((hf z hz).differentiableAt one_ne_zero) (differentiableAt_const v)]
    simp [GeometricAnalysis.DiskGeometry.PID.areaDiv]
  · exact integral_congr_ae (.of_forall fun z ↦
      (real_inner_smul_left _ _ _).trans (mul_comm _ _))

/-- **共形自同构给出的能量配对上界**　若 $`f` 在闭盘每点附近为 $`C^1` 且
$`|b|<1`，则 $`\int_D\nabla f\cdot\nabla(f\circ m_b)\le\int_D|\nabla f|^2`。 -/
theorem kw_pairing_le {f : Scalar} (hf : Test f) {b : ℂ} (hb : ‖b‖ < 1) :
    (∫ z, inner ℝ (∇ f z) (∇ (f ∘ mob b) z) ∂area) ≤
      ∫ z, inner ℝ (∇ f z) (∇ f z) ∂area := by
  have hg := (hf.mob_comp hb).grad
  have h := integral_mono (μ := area)
    ((int_area (hf.grad.inner hg)).const_mul (2:ℝ))
    ((int_area (hf.grad.inner hf.grad)).add (int_area (hg.inner hg))) (by
      intro z
      simp only [Pi.add_apply,real_inner_self_eq_norm_sq]
      have hp := sq_nonneg ‖∇ f z - ∇ (f ∘ mob b) z‖
      rw [norm_sub_sq_real] at hp
      linarith only [hp])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (int_area (hf.grad.inner hf.grad))
    (int_area (hg.inner hg)),mob_dirichlet hb hf hf] at h
  linarith

/-- **弱解源项沿共形场的驻点条件**　设 $`u` 为圆盘 $`C^1` 弱解。
若 $`p,q` 在闭盘每点附近为 $`C^1`，$`p=|K|e^u` 于闭盘、
$`q=he^{u/2}-1` 于边界，则对每个 $`a\in\mathbb C`，
$`\int_D p\,Du[V_a]\,dA=\int_Y q\,Du[V_a]\,ds`。 -/
theorem Solution.kw_stationary (s : Solution) {p q : Scalar} (hp : Test p) (hq : Test q)
    (hA : EqOn (density s.K s.u) p X)
    (hB : EqOn (fun z ↦ lineDensity s.h s.u z - 1) q Y) (a : ℂ) :
    (∫ z, p z * fderiv ℝ s.u z (kwField a z) ∂area) =
      ∫ z, q z * fderiv ℝ s.u z (kwField a z) ∂ds := by
  let R := fun t : ℝ ↦ -(∫ z, p z * s.u (mob (t • a) z) ∂area) +
    ∫ z, q z * s.u (mob (t • a) z) ∂ds
  have hw (t : ℝ) (ht : ‖t • a‖ < 1) :
      (∫ z, inner ℝ (∇ s.u z) (∇ (s.u ∘ mob (t • a)) z) ∂area) = 2 * R t := by
    rw [s.weak _ (s.reg.mob_comp ht)]
    have h₁ := integral_congr_ae (f := fun z ↦ density s.K s.u z * (s.u ∘ mob (t • a)) z)
      (g := fun z ↦ p z * s.u (mob (t • a) z))
      (area_mem.mono fun z hz ↦ congrArg (· * s.u (mob (t • a) z)) (hA hz))
    have h₂ := integral_congr_ae (f := fun z ↦
        (lineDensity s.h s.u z - 1) * (s.u ∘ mob (t • a)) z)
      (g := fun z ↦ q z * s.u (mob (t • a) z))
      (ds_mem.mono fun z hz ↦ congrArg (· * s.u (mob (t • a) z)) (hB hz))
    rw [h₁,h₂]
    unfold R
    ring
  have hm : IsLocalMax R 0 := by
    filter_upwards [kw_small a] with t ht
    have h := kw_pairing_le s.reg ht
    have h₀ := hw 0 (by simp)
    rw [hw t ht] at h
    have he : s.u ∘ mob ((0:ℝ) • a) = s.u := by ext; simp [mob]
    rw [he] at h₀
    linarith
  have hd := (kw_integral_deriv area_mem hp s.reg a 0).neg.add
    (kw_integral_deriv (ds_mem.mono fun _ hz ↦ sphere_subset_closedBall hz) hq s.reg a 0)
  simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add] at hd
  exact (neg_add_eq_zero.mp (hm.hasDerivAt_eq_zero hd))

end GeometricAnalysis.NegativeLiouville
end

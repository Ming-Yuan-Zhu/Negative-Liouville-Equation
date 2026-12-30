module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Equation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PulledEquation
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FieldSimp

set_option doc.verso true

/-!
# 负常曲率与零曲率端点的基准解
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {t c : ℝ} {a : ℂ}

/-- **基准解的倒共形因子**　记 $`d=\sqrt{c^2-t}`，
$`q_{t,c}(z)=((d-c)|z|^2+d+c)/2`。 -/
@[expose] def baseFactor (t c : ℝ) (z : ℂ) : ℝ :=
  (√(c^2-t)-c) / 2 * ‖z‖^2 + (√(c^2-t)+c) / 2

/-- **径向因子的微分公式**　任取 $`t,c\in\mathbb R,z\in\mathbb C`，
$`q=q_{t,c}` 光滑，$`\nabla q=(\sqrt{c^2-t}-c)z`，
$`\Delta q=2(\sqrt{c^2-t}-c)`。 -/
theorem baseFactor_jet (t c : ℝ) (z : ℂ) :
    ContDiffAt ℝ ∞ (baseFactor t c) z ∧
    ∇ (baseFactor t c) z = (√(c^2-t)-c) • z ∧
    Δ (baseFactor t c) z = 2 * (√(c^2-t)-c) := by
  let d := √(c^2-t)
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ ↦ ‖x‖^2) z := (contDiff_norm_sq ℝ).contDiffAt
  refine ⟨(contDiffAt_const.mul hn).add contDiffAt_const,
    TauCeti.gradient_mul_norm_sq_add _ _ _,?_⟩
  have hn' := hn.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hb : ContDiffAt ℝ 2 (( (d-c)/2 : ℝ) • fun x : ℂ ↦ ‖x‖^2) z :=
    contDiffAt_const.smul hn'
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (d+c)/2) z := contDiffAt_const
  change Δ (((d-c)/2 : ℝ) • (fun x : ℂ ↦ ‖x‖^2) + (fun _ : ℂ ↦ (d+c)/2) : Scalar) z = 2 * (d-c)
  rw [hb.laplacian_add hc,laplacian_smul _ hn',TauCeti.laplacian_norm_sq,
    Complex.finrank_real_complex,laplacian_const]
  simp only [Pi.zero_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

/-- **基准解因子的正性**　若 $`0\le t<c^2,c>0`，则对每个 $`z\in X`，
$`0<\sqrt{c^2-t}\le q_{t,c}(z)`。 -/
theorem baseFactor_pos (ht : 0 ≤ t) (hc : 0 < c) (hd : t < c^2)
    {z : ℂ} (hz : z ∈ X) : 0 < √(c^2-t) ∧ √(c^2-t) ≤ baseFactor t c z := by
  have h : √(c^2-t) ≤ c := (sqrt_le_iff.mpr ⟨hc.le,by linarith⟩)
  refine ⟨sqrt_pos.mpr (by linarith),?_⟩
  unfold baseFactor
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
    (pow_le_one₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) (n := 2)))]

/-- **常系数问题的径向解**　若 $`0\le t<c^2,c>0`，则系数 $`K=-t,h=c` 的
原标量方程有解 $`u=-2\log q_{t,c}`，包含 $`t=0` 的调和情形。 -/
theorem constant_solution (ht : 0 ≤ t) (hc : 0 < c) (hd : t < c^2) :
    ∃ s : Solution, s.K = (fun _ ↦ -t) ∧ s.h = (fun _ ↦ c) ∧
      s.u = fun z ↦ -2 * log (baseFactor t c z) := by
  refine solution_of_factor contDiffOn_const (fun _ _ ↦ neg_nonpos.mpr ht)
    (contDiff_const (c := c)) (fun x _ ↦ (baseFactor_jet t c x).1.of_le (by simp))
    (fun _ hx ↦ (baseFactor_pos ht hc hd hx).1.trans_le (baseFactor_pos ht hc hd hx).2) ?_ ?_
  · intro z _
    rw [(baseFactor_jet t c z).2.1,(baseFactor_jet t c z).2.2,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs,baseFactor]
    nlinarith only [sq_sqrt (sub_nonneg.mpr hd.le)]
  intro z hz
  rw [(baseFactor_jet t c z).2.1,real_inner_smul_left,real_inner_self_eq_norm_sq,baseFactor,
    mem_sphere_zero_iff_norm.mp hz]
  ring

/-- **常系数问题的自同构族**　对 $`0\le t<c^2,c>0, |a|<1`，
系数 $`K=-t,h=c` 的原标量方程有解 $`u_a`，满足
$`e^{u_a(z)/2}=J_a(z)/\sqrt{c^2-t}` 于单位圆周。 -/
theorem constant_orbit (ht : 0 ≤ t) (hc : 0 < c) (hd : t < c^2) (ha : ‖a‖ < 1) :
    ∃ s : Solution, s.K = (fun _ ↦ -t) ∧ s.h = (fun _ ↦ c) ∧
      ∀ z ∈ Y, exp (s.u z / 2) = jac a z / √(c^2-t) := by
  obtain ⟨s,hK,hh,hu⟩ := constant_solution ht hc hd
  refine ⟨⟨fun _ ↦ -t,fun _ ↦ c,pulled s a,contDiffOn_const,
    contDiff_const (c := c),pulled_reg s ha,?_⟩,rfl,rfl,?_⟩
  · intro φ hφ
    have he := pulled_weak s ha hφ
    rw [hK,hh] at he
    exact he
  intro z hz
  change exp (pulled s a z / 2) = _
  have he : baseFactor t c (mob a z) = √(c^2-t) := by
    rw [baseFactor,mem_sphere_zero_iff_norm.mp (mob_Y ha hz)]
    ring
  have hj := jac_pos ha (sphere_subset_closedBall hz)
  simp only [pulled,hu,he]
  rw [show (-2 * log √(c^2-t) + 2 * log (jac a z)) / 2 =
    log (jac a z) - log √(c^2-t) by ring,exp_sub,exp_log hj,exp_log (sqrt_pos.mpr (by linarith))]

end GeometricAnalysis.NegativeLiouville
end


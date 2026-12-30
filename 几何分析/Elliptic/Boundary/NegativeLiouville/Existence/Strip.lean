module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Equation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathPhi
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option doc.verso true

/-!
# 平行直线上的显式负曲率数据与解
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a d : ℝ}

/-- **余弦型正因子**　$`q(z)=(\cos(a\Re z)+d)/a`。 -/
@[expose] def stripFactor (a d : ℝ) (z : ℂ) := (cos (a*z.re)+d)/a

/-- **余弦型高斯曲率**　$`K(z)=-1-d\cos(a\Re z)`。 -/
@[expose] def stripK (a d : ℝ) (z : ℂ) := -1-d*cos (a*z.re)

/-- **余弦型边界数据**　$`h(z)=q(z)+\Re z\sin(a\Re z)`。 -/
@[expose] def stripH (a d : ℝ) (z : ℂ) := stripFactor a d z + z.re * sin (a*z.re)

/-- **余弦型因子及系数的光滑性**　对所有 $`a,d\in\mathbb R`，
$`q,K,h` 在平面上光滑。 -/
theorem strip_smooth (a d : ℝ) :
    ContDiff ℝ ∞ (stripFactor a d) ∧ ContDiff ℝ ∞ (stripK a d) ∧
      ContDiff ℝ ∞ (stripH a d) := by
  have hr : ContDiff ℝ ∞ (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  have hs : ContDiff ℝ ∞ (fun z : ℂ ↦ a * z.re) := contDiff_const.mul hr
  have hq : ContDiff ℝ ∞ (stripFactor a d) := (hs.cos.add contDiff_const).div_const a
  exact ⟨hq,contDiff_const.sub (contDiff_const.mul hs.cos),hq.add (hr.mul hs.sin)⟩

/-- **余弦型因子的梯度和拉普拉斯**　设 $`a>0,d\in\mathbb R`，则在每点
$`z=x+iy` 有 $`\nabla q=-\sin(ax),\ \Delta q=-a\cos(ax)`。 -/
theorem strip_jet (ha : 0 < a) (d : ℝ) (z : ℂ) :
    ∇ (stripFactor a d) z = ((-sin (a*z.re) : ℝ) : ℂ) ∧
      Δ (stripFactor a d) z = -a*cos (a*z.re) := by
  have hg : ∇ (stripFactor a d) =
      fun z ↦ ((-sin (a*z.re) : ℝ) : ℂ) := by
    funext w
    have h := (((Complex.reCLM.hasFDerivAt (x := w)).const_mul a).cos.add_const d).mul_const a⁻¹
    apply ext_inner_right ℝ
    intro y
    rw [inner_gradient_left]
    unfold stripFactor
    simp only [div_eq_mul_inv]
    rw [show fderiv ℝ (fun z : ℂ ↦ (cos (a*z.re)+d)*a⁻¹) w = _ from h.fderiv]
    simp [Complex.inner,-Complex.ofReal_sin]
    field_simp
  refine ⟨congrFun hg z,?_⟩
  have hd := Complex.ofRealCLM.hasFDerivAt.comp z
    (((Complex.reCLM.hasFDerivAt (x := z)).const_mul a).sin.neg)
  rw [TauCeti.laplacian_eq_trace_fderiv_gradient,hg,
    show fderiv ℝ (fun x : ℂ ↦ ((-sin (a*x.re) : ℝ) : ℂ)) z = _ from hd.fderiv,
    LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
  simp [Fin.sum_univ_two,Complex.inner,-Complex.ofReal_cos]
  ring

/-- **余弦型数据的正性和超临界性**　设 $`0<a\le1/2,d\ge0`，
则闭盘上 $`q>0`、$`K<0` 且 $`h>\sqrt{|K|}`。 -/
theorem strip_bounds (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d)
    {z : ℂ} (hz : z ∈ X) : 0 < stripFactor a d z ∧
    stripK a d z < 0 ∧ √|stripK a d z| < stripH a d z := by
  have hx : |z.re| ≤ 1 := (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp hz)
  have hr : |a*z.re| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos ha]
    nlinarith
  have hc : 7/8 ≤ cos (a*z.re) := by
    have h := one_sub_sq_div_two_le_cos (x := a*z.re)
    nlinarith [sq_abs (a*z.re),abs_nonneg (a*z.re)]
  have hs : |z.re * sin (a*z.re)| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_mul hx (abs_sin_le_abs.trans hr) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  have hq : 3/2+d < stripFactor a d z := by
    rw [stripFactor,lt_div_iff₀ ha]
    nlinarith
  have hk : stripK a d z < 0 := by
    unfold stripK
    nlinarith
  refine ⟨by linarith,hk,lt_of_le_of_lt (b := 1+d) ?_ ?_⟩
  · rw [abs_of_neg hk,stripK]
    exact sqrt_le_iff.mpr ⟨by linarith,by
      nlinarith [mul_le_mul_of_nonneg_left (cos_le_one (a*z.re)) hd]⟩
  · unfold stripH
    linarith [(abs_le.mp hs).1]

/-- **含常负曲率在内的非恒定边界数据的存在性**　若 $`0<a\le1/2,d\ge0`，
$`K(z)=-1-d\cos(ax)` 于平面，$`h(z)=(\cos(ax)+d)/a+x\sin(ax)` 于圆周，
其中 $`x=\Re z`，则存在系数恰为 $`K,h` 的标量弱解
$`u(z)=-2\log((\cos(ax)+d)/a)`。 -/
theorem strip_solution {K h : Scalar} (ha : 0 < a) (ha' : a ≤ 1/2) (hd : 0 ≤ d)
    (hk : K = stripK a d) (hh : EqOn h (stripH a d) Y) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ s.u = fun x ↦ -2 * log (stripFactor a d x) := by
  subst K
  obtain ⟨hq,hk,hb⟩ := strip_smooth a d
  have hr : ContDiffOn ℝ 1 h Y := (hb.contDiffOn.of_le (by simp)).congr hh
  refine solution_of_factor (hk.contDiffOn.of_le (by simp))
    (fun _ hx ↦ (strip_bounds ha ha' hd hx).2.1.le)
    (hr.comp_contDiff (contDiff_circleMap _ _) (circleMap_mem_sphere _ zero_le_one))
    (fun _ _ ↦ hq.contDiffAt.of_le (by simp))
    (fun _ hx ↦ (strip_bounds ha ha' hd hx).1) ?_ ?_
  · intro x _
    rw [(strip_jet ha d x).1,(strip_jet ha d x).2,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,stripFactor,stripK]
    field_simp
    nlinarith [sin_sq_add_cos_sq (a*x.re)]
  · intro x hx
    rw [(strip_jet ha d x).1,hh hx,stripH]
    simp [Complex.inner,-Complex.ofReal_sin]


end GeometricAnalysis.NegativeLiouville
end


module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Bubble
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

set_option doc.verso true

/-!
# 负曲率半平面的反指数与无迹 Hessian
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
namespace GeometricAnalysis.NegativeLiouville

@[expose] def invFactor (v : Scalar) (z : ℂ) := exp (-(v z)/2)

/-- **半平面的反指数方程**　取 $`\kappa\in\mathbb R`，$`v` 在 $`z\in\mathbb C`
附近为 $`C^2`，$`-\Delta v(z)=-2\kappa e^{v(z)}`。则 $`f=e^{-v/2}`
满足 $`f\Delta f=|\nabla f|^2-\kappa` 于 $`z`。 -/
theorem invFactor_equation {v : Scalar} {z : ℂ} {κ : ℝ} (hv : ContDiffAt ℝ 2 v z)
    (he : -Δ v z = -2*κ*exp (v z)) :
    invFactor v z * Δ (invFactor v) z = ‖∇ (invFactor v) z‖^2 - κ := by
  have hp : 0 < invFactor v z := exp_pos _
  have hf : ContDiffAt ℝ 2 (invFactor v) z := (hv.neg.div_const 2).exp
  have h := hf.laplacian_log hp.ne'
  rw [show (fun w ↦ log (invFactor v w)) = (-(1/2):ℝ) • v by
    ext w; simp [invFactor]; ring, laplacian_smul _ hv,smul_eq_mul] at h
  have hi : exp (v z) * invFactor v z ^ 2 = 1 := by
    unfold invFactor
    rw [sq, ← exp_add, ← exp_add,show v z + (-(v z)/2 + -(v z)/2) = 0 by ring,exp_zero]
  field_simp at h
  linarith only [h,congrArg (fun t ↦ t * invFactor v z ^ 2) he,
    congrArg (fun t ↦ t*κ) hi]

/-- **反指数的法向导数**　设 $`v` 在 $`z\in\mathbb C` 可微，
$`D v(z)[-i]=2h e^{v(z)/2},h\in\mathbb R`。则
$`\operatorname{Im}\nabla e^{-v/2}(z)=h`。 -/
theorem invFactor_boundary {v : Scalar} {z : ℂ} {h : ℝ} (hv : DifferentiableAt ℝ v z)
    (he : fderiv ℝ v z (-Complex.I) = 2*h*exp (v z / 2)) :
    (∇ (invFactor v) z).im = h := by
  have hd := (hv.hasFDerivAt.neg.const_mul (1/2)).exp.fderiv
  rw [← show invFactor v = fun x ↦ exp ((1/2 : ℝ) * (-v) x) by
    ext x; simp only [invFactor, Pi.neg_apply]; ring_nf] at hd
  have hi : inner ℝ (∇ (invFactor v) z) (-Complex.I) = -(∇ (invFactor v) z).im := by
    simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  rw [inner_gradient_left,hd] at hi
  change exp ((1/2:ℝ) * -v z) * (1/2 * -fderiv ℝ v z (-Complex.I)) =
    -(∇ (invFactor v) z).im at hi
  rw [he, show (1/2:ℝ) * -v z = -(v z/2) by ring,exp_neg] at hi
  field_simp at hi
  linarith

/-- **标量 Hessian 的迹**　设 $`f:\mathbb C\to\mathbb R`，在 $`z\in\mathbb C`
有 $`D\nabla f=cI`，$`c\in\mathbb R`。则 $`\Delta f(z)=2c`。 -/
theorem scalar_hessian_trace {f : Scalar} {z : ℂ} {c : ℝ}
    (hh : HasFDerivAt (∇ f) (c • ContinuousLinearMap.id ℝ ℂ) z) : Δ f z = 2*c := by
  rw [TauCeti.laplacian_eq_trace_fderiv_gradient,hh.fderiv,
    LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
  simp [Fin.sum_univ_two,Complex.inner]
  ring

/-- **反指数二次式的参数识别**　设 $`\kappa>0,h/\sqrt\kappa>1,a,c\in\mathbb R`，
$`v:\mathbb C\to\mathbb R,f=e^{-v/2}` 满足 $`2cf(0)=a^2+h^2-\kappa`，且
$`f(x+iy)=f(0)+ax+hy+c(x^2+y^2)/2` 对 $`y\ge0` 成立。则存在负曲率
标准泡 $`w`，其系数为 $`\kappa,h`，且 $`v=w` 在闭上半平面成立。 -/
theorem quadratic_bubble {κ h a c : ℝ} {v : Scalar} (hk : 0 < κ) (hr : 1 < h / √κ)
    (he : 2*c*invFactor v 0 = a^2+h^2-κ)
    (hq : ∀ z : ℂ, 0 ≤ z.im →
      invFactor v z = invFactor v 0 + a*z.re + h*z.im + c/2 * ‖z‖^2) :
    ∃ w : HalfBubble, w.κ = κ ∧ w.h = h ∧ ∀ z : ℂ, 0 ≤ z.im → v z = w.u z := by
  have hs := sqrt_pos.mpr hk
  have hh : √κ < h := by simpa using (lt_div_iff₀ hs).mp hr
  have hp : 0 < invFactor v 0 := exp_pos _
  have hc : 0 < c := by
    have ht : 0 < 2*c*invFactor v 0 := by
      rw [he]
      nlinarith [sq_sqrt hk.le, sq_nonneg a]
    exact pos_of_mul_pos_right (pos_of_mul_pos_left ht hp.le) zero_le_two
  let w : HalfBubble := ⟨κ,h,√κ / c,-a/c,hk,by positivity,hr⟩
  refine ⟨w,rfl,rfl,?_⟩
  intro z hz
  have hb : w.b = h / c := by
    change √κ / c * (h / √κ) = _
    field_simp
  have hd : w.den z = 2/c * invFactor v z := by
    rw [w.den_eq,HalfBubble.q,hb,hq z hz,Complex.sq_norm,Complex.normSq_apply]
    change (z.im + h / c)^2 - (√κ / c)^2 + (z.re - -a / c)^2 = _
    field_simp
    nlinarith only [he,sq_sqrt hk.le]
  have hl : 2 * w.l / √w.κ = 2/c := by
    change 2 * (√κ/c) / √κ = _
    field_simp
  rw [HalfBubble.u,hl,hd,invFactor,log_mul (by positivity) (exp_pos _).ne',log_exp]
  ring


end GeometricAnalysis.NegativeLiouville
end

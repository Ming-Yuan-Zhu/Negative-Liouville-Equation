module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds

set_option doc.verso true

/-!
# 旋转场与切向估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def turn (p y : ℂ) (l : ℝ) : Scalar :=
  fun x ↦ arctan (l⁻¹ * inner ℝ (p * Complex.I) (x - y))

/-- **切向乘子的单调性**　取 $`|p|=1,y\in\mathbb C,\ell>0`，
$`T(x)=\arctan(\langle ip,x-y\rangle/\ell)`。则 $`T` 为测试函数且 $`|T|\le2`，
在 $`|x-p|\le1/2` 上 $`DT(x)[ix]\ge0`，其间若 $`|x-y|<\ell` 则
$`DT(x)[ix]\ge1/(4\ell)`。 -/
theorem turn_bounds {p : ℂ} (hp : p ∈ Y) (y : ℂ) {l : ℝ} (hl : 0 < l) :
    Test (turn p y l) ∧ ∀ x : ℂ, |turn p y l x| ≤ 2 ∧
      (dist x p ≤ 1/2 → 0 ≤ fderiv ℝ (turn p y l) x (x * Complex.I) ∧
        (dist x y < l → 1 / (4 * l) ≤ fderiv ℝ (turn p y l) x (x * Complex.I))) := by
  let L := innerSL ℝ (p * Complex.I)
  let t := fun x : ℂ ↦ l⁻¹ * L (x - y)
  have hc : ContDiff ℝ 1 t := contDiff_const.mul
    (L.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨fun x _ ↦ (contDiff_arctan.comp hc).contDiffAt, ?_⟩
  intro x
  constructor
  · have ht := arctan_mem_Ioo (t x)
    change |arctan (t x)| ≤ 2
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,pi_lt_four]
  intro hx
  have hd := (hasDerivAt_arctan (t x)).comp_hasFDerivAt x
    (((L.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y))).const_mul l⁻¹)
  change HasFDerivAt (turn p y l) _ x at hd
  have hp' := mem_sphere_zero_iff_norm.mp hp
  have hL : L (x * Complex.I) = inner ℝ p x := by
    change inner ℝ (p * Complex.I) (x * Complex.I) = _
    simp [Complex.inner]
  have hi : 1/2 ≤ inner ℝ p x := by
    have h := (le_abs_self _).trans (abs_real_inner_le_norm p (p-x))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp', one_mul, norm_sub_rev,
      ← dist_eq_norm] at h
    linarith
  have he : fderiv ℝ (turn p y l) x (x * Complex.I) =
      (1 / (1 + t x ^ 2)) * (l⁻¹ * inner ℝ p x) := by
    rw [hd.fderiv]
    simp [hL]
  rw [he]
  have hpos : 0 < inner ℝ p x := by linarith
  refine ⟨by positivity, ?_⟩
  intro hxy
  have htx : |t x| ≤ 1 := by
    have hv : |L (x - y)| ≤ l := by
      refine (abs_real_inner_le_norm (p * Complex.I) (x-y)).trans ?_
      rw [norm_mul,hp',Complex.norm_I,one_mul,one_mul,← dist_eq_norm]
      exact hxy.le
    rw [show t x = l⁻¹ * L (x - y) by rfl, abs_mul, abs_of_pos (inv_pos.mpr hl),
      ← div_eq_inv_mul, div_le_one hl]
    exact hv
  have ht : t x ^ 2 ≤ 1 := by nlinarith [sq_abs (t x), abs_nonneg (t x)]
  field_simp
  linarith

/-- **切向导数与梯度误差**　取 $`x\in X,d,v\in\mathbb C`，$`q>0`，
$`a,\theta\in\mathbb R`，$`|\theta|\le2`，$`t,L,G\ge0`，$`0\le b\le1`，
$`\|v\|\le G` 且 $`b\ne0\Rightarrow q\le L`。置 $`e=d/2-aqx`，则
$`-t\theta q^2(b^2\langle d,ix\rangle+2b\langle v,ix\rangle)
\le qb^2\|e\|^2+(4tG+4t^2 L)q^2`。 -/
theorem rotation_young {x : ℂ} (hx : x ∈ X) (d v : ℂ) {a q b θ t L G : ℝ}
    (hq : 0 < q) (ht : 0 ≤ t) (hθ : |θ| ≤ 2) (hb : 0 ≤ b ∧ b ≤ 1)
    (hL : 0 ≤ L) (hl : b ≠ 0 → q ≤ L) (hv : ‖v‖ ≤ G) :
    -(t * θ * q ^ 2 * (b ^ 2 * inner ℝ d (x * Complex.I) +
      2 * b * inner ℝ v (x * Complex.I))) ≤
      q * b ^ 2 * ‖(1 / 2 : ℝ) • d - (a * q) • x‖ ^ 2 +
      (4 * t * G + 4 * t ^ 2 * L) * q ^ 2 := by
  let e := (1 / 2 : ℝ) • d - (a * q) • x
  have hG := (norm_nonneg _).trans hv
  by_cases h : b = 0
  · simp only [h,zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul,
    add_zero, neg_zero, zero_add]
    positivity
  have hi (z : ℂ) : -(θ * inner ℝ z (x * Complex.I)) ≤ 2 * ‖z‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine mul_le_mul hθ ((abs_real_inner_le_norm z (x*Complex.I)).trans ?_) (abs_nonneg _)
      (by norm_num)
    rw [norm_mul, Complex.norm_I, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)
  have he : inner ℝ e (x * Complex.I) = 1 / 2 * inner ℝ d (x * Complex.I) := by
    have h0 : inner ℝ x (x * Complex.I) = 0 := by simp [Complex.inner]; ring
    unfold e
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h0]
    ring
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1,hb.2]
  have h1 := mul_le_mul_of_nonneg_left (hi e) (show 0 ≤ 2 * t * q^2 * b^2 by positivity)
  rw [he] at h1
  have h2 := mul_le_mul_of_nonneg_left ((hi v).trans (mul_le_mul_of_nonneg_left hv zero_le_two))
    (show 0 ≤ 2 * t * q^2 * b by have := hb.1; positivity)
  have h3 := mul_nonneg (show 0 ≤ q * b^2 by positivity) (sq_nonneg (‖e‖ - 2*t*q))
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul (hl h) hb2 (sq_nonneg _) hL)
    (show 0 ≤ 4 * t^2 * q^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ 4 * t * q^2 * G by positivity)
  change _ ≤ q * b ^ 2 * ‖e‖ ^ 2 + _
  linarith only [h1, h2, h3, h4, h5]

/-- **切向通量控制峰值邻域面积**　对圆盘弱解 $`s` 令 $`\rho=e^{u/2}`。
设 $`p\in Y,y\in\mathbb C,\ell>0,t,L\ge0,a,G\in\mathbb R`，测试函数
$`0\le\eta\le1` 于 $`X`，$`|\nabla\eta|\le G`，在 $`X\cap B_\ell(y)` 上等于一，
且在 $`X\cap\{\eta\ne0\}` 上 $`|x-p|\le1/2,\rho\le L`。则
$`\frac{t}{4\ell}\int_{D\cap B_\ell(y)}e^u\le
\int_D\rho\eta^2|\nabla u/2-a\rho x|^2+(4tG+4t^2L)\int_D e^u`。 -/
theorem rotation_bound (s : Solution) {p y : ℂ} {l t a G L : ℝ} {η : Scalar}
    (hp : p ∈ Y) (hl : 0 < l) (ht : 0 ≤ t) (hL : 0 ≤ L) (he : Test η)
    (hη : ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (dist x y < l → η x = 1) ∧ ‖∇ η x‖ ≤ G)
    (hs : ∀ x ∈ X, η x ≠ 0 → dist x p ≤ 1/2 ∧ exp (s.u x / 2) ≤ L) :
    t / (4*l) * s.volumeOn (ball y l) ≤
      (∫ x, exp (s.u x / 2) * η x ^ 2 *
        ‖(1 / 2 : ℝ) • ∇ s.u x - (a * exp (s.u x / 2)) • x‖ ^ 2 ∂area) +
        (4*t*G+4*t^2*L) * s.volumeOn X := by
  obtain ⟨hT,hb⟩ := turn_bounds hp y hl
  let T := turn p y l
  let f := fun x ↦ T x * (exp (s.u x) * η x ^ 2)
  have hf : Test f := fun x hx ↦ (hT x hx).mul ((s.reg x hx).exp.mul ((he x hx).pow 2))
  have hd (x : ℂ) (hx : x ∈ X) (v : ℂ) :
      fderiv ℝ f x v = fderiv ℝ T x v * (exp (s.u x) * η x^2) +
        T x * exp (s.u x) * (η x^2 * inner ℝ (∇ s.u x) v + 2 * η x * inner ℝ (∇ η x) v) := by
    have h := (((hT x hx).differentiableAt one_ne_zero).hasFDerivAt.mul
      (((s.reg x hx).differentiableAt one_ne_zero).hasFDerivAt.exp.mul
        (((he x hx).differentiableAt one_ne_zero).hasFDerivAt.pow 2))).fderiv
    change fderiv ℝ f x = _ at h
    rw [h, inner_gradient_left, inner_gradient_left]
    simp [T]
    ring
  have iρ : Integrable (fun x ↦ exp (s.u x)) area := int_area s.reg.cont.rexp
  have iF : Integrable (fun x ↦ fderiv ℝ f x (x * Complex.I)) area :=
    int_area ((show ContinuousOn (fderiv ℝ f) X from
      fun x hx ↦ ((hf x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt).clm_apply
        (continuousOn_id.mul (continuousOn_const (c := Complex.I))))
  have hc : ContinuousOn (fun x ↦ exp (s.u x/2)) X := (s.reg.cont.div_const 2).rexp
  have iE : Integrable (fun x ↦ exp (s.u x / 2) * η x ^ 2 *
        ‖(1 / 2 : ℝ) • ∇ s.u x - (a * exp (s.u x / 2)) • x‖ ^ 2) area :=
    int_area ((hc.mul (he.cont.pow 2)).mul
      ((((continuousOn_const (c := (1/2:ℝ))).smul s.reg.grad).sub
        (((continuousOn_const (c := a)).mul hc).smul continuousOn_id)).norm.pow 2))
  have iA : Integrable ((ball y l).indicator (fun x ↦ exp (s.u x))) area :=
    iρ.indicator measurableSet_ball
  have haux := integral_mono_ae (iA.const_mul (t / (4*l)))
    ((iE.add (iρ.const_mul (4*t*G+4*t^2*L))).add (iF.const_mul t))
  suffices hm : (fun x ↦ t / (4*l) * (ball y l).indicator (fun z ↦ exp (s.u z)) x) ≤ᵐ[area]
      fun x ↦ exp (s.u x / 2) * η x ^ 2 *
        ‖(1 / 2 : ℝ) • ∇ s.u x - (a * exp (s.u x / 2)) • x‖ ^ 2 +
        (4*t*G+4*t^2*L) * exp (s.u x) + t * fderiv ℝ f x (x * Complex.I) by
    have H := haux hm
    rw [integral_const_mul, integral_indicator measurableSet_ball,
      integral_add' (iE.add (iρ.const_mul _)) (iF.const_mul _),
      integral_add' iE (iρ.const_mul _), integral_const_mul, integral_const_mul,
      disk_rotation f hf, mul_zero, add_zero] at H
    unfold Solution.volumeOn
    rw [Measure.restrict_eq_self_of_ae_mem area_mem]
    exact H
  filter_upwards [area_mem] with x hx
  obtain ⟨h0,h1,hb1,hg⟩ := hη x hx
  have H := rotation_young hx (∇ s.u x) (∇ η x) (a := a) (exp_pos (s.u x/2)) ht
    (hb x).1 ⟨h0,h1⟩ hL (fun hn ↦ (hs x hx hn).2) hg
  rw [sq (exp _), ← exp_add, add_halves] at H
  have hturn : t / (4*l) * (ball y l).indicator (fun x ↦ exp (s.u x)) x ≤
      t * (fderiv ℝ T x (x * Complex.I) * (exp (s.u x) * η x ^ 2)) := by
    by_cases hm : x ∈ ball y l
    · have hne : η x ≠ 0 := (hb1 hm).symm ▸ one_ne_zero
      have h' := (hb x).2 (hs x hx hne).1 |>.2 hm
      rw [indicator_of_mem hm, hb1 hm, one_pow, mul_one]
      exact le_trans (le_of_eq (by ring : t / (4*l) * exp (s.u x) =
        t * (1 / (4*l) * exp (s.u x)))) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h' (exp_pos _).le) ht)
    rw [indicator_of_notMem hm,mul_zero]
    by_cases hn : η x = 0
    · simp [hn]
    have hh : 0 ≤ fderiv ℝ T x (x * Complex.I) := ((hb x).2 (hs x hx hn).1).1
    positivity
  rw [hd x hx]
  unfold T at hturn ⊢
  linarith only [hturn, H]

end GeometricAnalysis.NegativeLiouville
end

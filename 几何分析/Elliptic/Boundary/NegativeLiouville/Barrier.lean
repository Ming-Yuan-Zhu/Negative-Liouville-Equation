module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DiskError
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Truncation
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

set_option doc.verso true

/-!
# 负曲率方程的偏心圆盘比较
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskGeometry.PID

/-- **偏心径向场的通量公式**　对每个圆盘测试函数 $`g` 与 $`z\in\mathbb C`，
$`\int_Y g(x)\langle x-z,x\rangle\,ds=\int_D(\nabla g\cdot(x-z)+2g)\,dA`。 -/
theorem shifted_flux (z : ℂ) (g : Scalar) (hg : Test g) :
    (∫ x, g x * inner ℝ (x-z) x ∂ds) = ∫ x, inner ℝ (∇ g x) (x-z) + 2 * g x ∂area := by
  let V := fun x : ℂ ↦ x-z
  have hV : ContDiff ℝ 1 V := contDiff_id.sub contDiff_const
  have h := flux_general (fun x ↦ g x • V x) (fun x hx ↦ (hg x hx).smul hV.contDiffAt)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_smul_left]
  apply integral_congr_ae
  filter_upwards [area_mem] with x hx
  change areaDiv (fun y ↦ g y • V y) x = _
  rw [areaDiv_smul ((hg x hx).differentiableAt one_ne_zero) (hV.differentiable one_ne_zero x),
    inner_gradient_left]
  have hd : fderiv ℝ V x = _ := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).fderiv
  simp [areaDiv,hd,V]
  ring

@[expose] def gauge (s : Solution) (A : ℝ) (z x : ℂ) :=
  exp (-(s.u x) / 2) + A * ‖x - z‖^2

/-- **反指数加二次函数的截断**　设 $`s` 为圆盘弱解，$`A,b\in\mathbb R,z\in\mathbb C`，
$`F(x)=e^{-u(x)/2}+A|x-z|^2`，$`f(x)=\eta(b-F(x))`，$`\eta` 为三次截断。
则 $`f` 是非负测试函数，$`f(x)>0\iff F(x)<b` 于 $`X`，且
$`\nabla f=\eta'(b-F)e^{-u/2}(\nabla u/2-2Ae^{u/2}(x-z))`。 -/
theorem gauge_cut (s : Solution) (A b : ℝ) (z : ℂ) :
    let f := fun x ↦ truncStep (b - gauge s A z x)
    Test f ∧ ∀ x ∈ X, 0 ≤ f x ∧ (f x > 0 ↔ gauge s A z x < b) ∧
      ∇ f x = (truncSlope (b - gauge s A z x) * exp (-(s.u x)/2)) •
        ((1/2 : ℝ) • ∇ s.u x - (2*A*exp (s.u x/2)) • (x-z)) := by
  intro f
  obtain ⟨hc,hs⟩ := truncStep_spec
  have hr : Test (gauge s A z) := fun x hx ↦ (((s.reg x hx).neg.div_const 2).exp).add
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ))
  refine ⟨fun x hx ↦ hc.contDiffAt.comp x (contDiffAt_const.sub (hr x hx)), ?_⟩
  intro x hx
  let q := b - gauge s A z x
  refine ⟨(hs q).1, ?_, ?_⟩
  · constructor
    · intro h
      by_contra! hh
      exact h.ne' ((hs q).2.2.2.2.2.1 (sub_nonpos.mpr hh)).1
    intro h
    have hq : 0 < q := sub_pos.mpr h
    by_cases hq' : 1 ≤ q
    · exact zero_lt_one.trans_eq ((hs q).2.2.2.2.2.2 hq').symm
    have hd : 0 < truncSlope q :=
      lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr (lt_of_not_ge hq'))) (le_max_right _ _)
    by_contra! hbad
    have hm : IsMinOn truncStep univ q :=
      fun t _ ↦ (show truncStep q ≤ 0 from hbad).trans (hs t).1
    exact hd.ne' ((hs q).2.2.1.deriv.symm.trans (hm.isLocalMin (by simp)).deriv_eq_zero)
  have hu : HasFDerivAt (fun w ↦ -(s.u w)/2)
      ((-(1/2) : ℝ) • fderiv ℝ s.u x) x := by
    convert ((s.reg x hx).differentiableAt one_ne_zero).hasFDerivAt.const_smul (-(1/2:ℝ)) using 1
    ext w
    simp
    ring
  have hg :=
    (hu.exp.add ((TauCeti.hasGradientAt_norm_sq_sub z x).hasFDerivAt.const_smul A)).const_sub b
  change HasFDerivAt (fun w ↦ b - gauge s A z w) _ x at hg
  have hd := ((hs (b - gauge s A z x)).2.2.1.comp_hasFDerivAt x hg).fderiv
  change fderiv ℝ f x = _ at hd
  have he : exp (-(s.u x)/2) * exp (s.u x/2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [mul_smul,smul_sub (exp _),smul_smul (exp _) (2 * A * _), ← mul_assoc,
    mul_comm (exp _) (2*A), mul_assoc, he]
  simp [gradient,hd]
  ring

/-- **偏心径向场配方**　取 $`A>0,q>0,c,p\ge0`，$`k,b\in\mathbb R`，
$`z,d,v\in\mathbb C`，$`v=c(d/2-2Aqz)`，且 $`p>0` 时
$`q^{-1}+A|z|^2<b,\ 4Ab<k`。令 $`P=q(2pv+p^2d/2)`，
$`Q=qP+q^2p^2d/2`。则 $`d\cdot P+2kq^3p^2-4A(Q\cdot z+2q^2p^2)\ge0`，
且在 $`p>0` 时为正。 -/
theorem gauge_square {A q p c k b : ℝ} {z d v : ℂ} (ha : 0 < A) (hq : 0 < q)
    (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hv : v = c • ((1/2 : ℝ) • d - (2*A*q) • z))
    (hk : 0 < p → q⁻¹ + A * ‖z‖^2 < b ∧ 4*A*b < k) :
    let P := q • ((2*p) • v) + p^2 • (q • ((1/2:ℝ) • d))
    let Q := q • P + (q*p^2) • (q • ((1/2:ℝ) • d))
    let H := inner ℝ d P + 2 * (k*q^2*(q*p^2)) - 4*A*(inner ℝ Q z + 2*(q*(q*p^2)))
    0 ≤ H ∧ (0 < p → 0 < H) := by
  intro P Q H
  have he : H = (2*q*p^2 + 4*q*p*c) * ‖(1/2:ℝ) • d - (2*A*q) • z‖^2 +
      2*q^3*p^2 * (k - 4*A*(q⁻¹ + A*‖z‖^2)) := by
    dsimp only [H, Q, P]
    rw [hv,norm_sub_sq_real]
    simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [he]
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  have hpos := sub_pos.mpr ((mul_lt_mul_of_pos_left (hk h).1 (show 0 < 4*A by positivity)).trans
    (hk h).2)
  exact ⟨by positivity,fun _ ↦ by positivity⟩

/-- **仅在反指数下水平集上比较边界曲率**　取圆盘弱解 $`s`，$`A>0,b\in\mathbb R,z\in\mathbb C`。
若在 $`X\cap\{A|x-z|^2<b\}` 上有 $`|K(x)|>4Ab`，且在
$`Y\cap\{e^{-u(x)/2}+A|x-z|^2<b\}` 上有
$`h(x)\le2A\langle x-z,x\rangle`，则对一切 $`x\in X`，
$`e^{-u(x)/2}+A|x-z|^2\ge b`。 -/
theorem gauge_lower_on_sublevel (s : Solution) {A b : ℝ} {z : ℂ} (ha : 0 < A)
    (hk : ∀ x ∈ X, A * ‖x-z‖^2 < b → 4*A*b < |s.K x|)
    (hh : ∀ x ∈ Y, gauge s A z x < b → s.h x ≤ 2*A * inner ℝ (x-z) x) :
    ∀ x ∈ X, b ≤ gauge s A z x := by
  let ρ := fun x ↦ exp (s.u x / 2)
  let η := fun x ↦ truncStep (b - gauge s A z x)
  let φ := fun x ↦ ρ x * η x ^ 2
  let g := fun x ↦ ρ x * φ x
  obtain ⟨hη,hv⟩ := gauge_cut s A b z
  change Test η at hη
  obtain ⟨hφ,hg,hgrad⟩ := disk_error_tests s hη
  change Test φ at hφ
  change Test g at hg
  have hsub (x : ℂ) (hx : x ∈ X) (he : 0 < η x) : A * ‖x-z‖^2 < b :=
    (lt_add_of_pos_left _ (exp_pos _)).trans ((hv x hx).2.1.mp he)
  let F := fun x ↦ inner ℝ (∇ s.u x) (∇ φ x)
  let P := fun x ↦ density s.K s.u x * φ x
  let Z := fun x ↦ inner ℝ (∇ g x) (x-z) + 2 * g x
  let H := fun x ↦ F x + 2 * P x - 4*A * Z x
  have iF : Integrable F area := int_area (s.reg.grad.inner hφ.grad)
  have iP : Integrable P area := int_area (s.contA.mul hφ.cont)
  have iZ : Integrable Z area := int_area
    ((hg.grad.inner (continuousOn_id.sub (continuousOn_const (c := z)))).add
      ((continuousOn_const (c := (2:ℝ))).mul hg.cont))
  have iH : Integrable H area := (iF.add (iP.const_mul 2)).sub (iZ.const_mul (4*A))
  have hpoint (x : ℂ) (hx : x ∈ X) : 0 ≤ H x ∧ (0 < η x → 0 < H x) := by
    have hk' (he : 0 < η x) : (ρ x)⁻¹ + A * ‖x-z‖^2 < b ∧ 4*A*b < |s.K x| := by
      refine ⟨?_,hk x hx (hsub x hx he)⟩
      rw [show (ρ x)⁻¹ = exp (-(s.u x)/2) by rw [neg_div,exp_neg]]
      exact (hv x hx).2.1.mp he
    have h := gauge_square ha (exp_pos (s.u x / 2)) (hv x hx).1
      (mul_nonneg (truncStep_spec.2 _).2.2.2.1 (exp_pos _).le) (hv x hx).2.2 hk'
    have hρ : exp (s.u x) = ρ x ^ 2 := by unfold ρ; rw [sq,← exp_add,add_halves]
    dsimp only [H,F,P,Z,density]
    rw [hρ, (hgrad x hx).2, (hgrad x hx).1]
    exact h
  have hbd : (∫ x, (lineDensity s.h s.u x - 1) * φ x ∂ds) ≤
      2*A * (∫ x, g x * inner ℝ (x-z) x ∂ds) := by
    rw [← integral_const_mul]
    have hi : Integrable (fun x ↦ g x * inner ℝ (x-z) x) ds :=
      int_ds (hg.trace.mul
        ((continuousOn_id.sub (continuousOn_const (c := z))).inner continuousOn_id))
    refine integral_mono_ae (int_ds ((s.contB.sub continuousOn_const).mul hφ.trace))
      (hi.const_mul _) ?_
    filter_upwards [ds_mem] with x hx
    have hx' := sphere_subset_closedBall hx
    change (s.h x * ρ x - 1) * φ x ≤ _
    by_cases hn : η x = 0
    · simp [g, φ, hn]
    have hr : 0 < ρ x := exp_pos _
    have hφp : 0 ≤ φ x := mul_nonneg hr.le (sq_nonneg _)
    have hhh := hh x hx ((hv x hx').2.1.mp ((hv x hx').1.lt_of_ne (Ne.symm hn)))
    apply le_trans (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans
      (mul_le_mul_of_nonneg_right hhh hr.le)) hφp)
    exact le_of_eq (by dsimp only [g]; ring)
  rw [shifted_flux z g hg] at hbd
  have hnon : 0 ≤ᵐ[area] H := area_mem.mono fun x hx ↦ (hpoint x hx).1
  have hle : (∫ x, H x ∂area) ≤ 0 := by
    have hi : Integrable (fun x ↦ F x + 2 * P x) area := iF.add (iP.const_mul 2)
    unfold H
    rw [integral_sub hi (iZ.const_mul _), integral_add iF (iP.const_mul _),
      integral_const_mul,integral_const_mul]
    unfold F P Z
    rw [s.weak φ hφ]
    linarith only [hbd]
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnon iH).mp
    (le_antisymm hle (integral_nonneg_of_ae hnon))
  have hz : η =ᵐ[area] (0 : Scalar) := by
    filter_upwards [area_mem,heq] with x hx hex
    exact le_antisymm (le_of_not_gt fun h ↦ (hpoint x hx).2 h |>.ne' <| hex) (hv x hx).1
  have hz' : η =ᵐ[volume.restrict X] (0 : Scalar) := by
    rw [X, Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 1)]
    exact hz
  have hzero := Measure.eqOn_of_ae_eq hz' hη.cont continuousOn_const (by
    rw [X, interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero])
  intro x hx
  exact le_of_not_gt fun h ↦ ((hv x hx).2.1.mpr h).ne' (hzero hx)

/-- **偏心双曲圆盘的比较下界**　取圆盘弱解 $`s`，$`A>0,b\in\mathbb R,z\in\mathbb C`。
若 $`A|x-z|^2<b` 时在闭盘有 $`|K(x)|>4Ab`，在圆周有
$`h(x)\le2A\langle x-z,x\rangle`，则对一切 $`x\in X`，
$`e^{-u(x)/2}+A|x-z|^2\ge b`。 -/
theorem gauge_lower (s : Solution) {A b : ℝ} {z : ℂ} (ha : 0 < A)
    (hk : ∀ x ∈ X, A * ‖x-z‖^2 < b → 4*A*b < |s.K x|)
    (hh : ∀ x ∈ Y, A * ‖x-z‖^2 < b → s.h x ≤ 2*A * inner ℝ (x-z) x) :
    ∀ x ∈ X, b ≤ gauge s A z x :=
  gauge_lower_on_sublevel s ha hk fun x hx h ↦
    hh x hx ((lt_add_of_pos_left _ (exp_pos _)).trans h)

end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakLower
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Selection
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Iteration
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option doc.verso true

/-!
# 归一化圆盘上一点附近的截断估计
记 $`W=X\cap\overline B_{2r}(q)`。下列单侧弱不等式是原方程在
$`|K|\le M,h\ge0` 时对非负测试函数给出的下界。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def cap (q : ℂ) (r : ℝ) := X ∩ closedBall q (2*r)
@[expose] def LowerWeak (v : Scalar) (M : ℝ) : Prop :=
  ∀ φ : Scalar, Test φ → (∀ x ∈ X, 0 ≤ φ x) →
    -(2*M) * (∫ x, exp (v x) * φ x ∂area) - 2 * (∫ x, φ x ∂ds) ≤
      ∫ x, inner ℝ (∇ v x) (∇ φ x) ∂area

variable {q : ℂ} {r C b M : ℝ} {v χ : Scalar}

/-- **小邻域的可测性与面积**　若 $`q\in\mathbb C,r>0`，则 $`W` 可测且
$`|D\cap W|\le4\pi r^2`。 -/
theorem cap_area (q : ℂ) (hr : 0 < r) :
    MeasurableSet (cap q r) ∧ area.real (cap q r) ≤ π * (2*r)^2 := by
  have hm : MeasurableSet (cap q r) := measurableSet_closedBall.inter measurableSet_closedBall
  refine ⟨hm,?_⟩
  rw [area,measureReal_restrict_apply hm]
  exact (measureReal_mono (inter_subset_left.trans inter_subset_right)
    measure_closedBall_lt_top.ne).trans_eq (Complex.volume_real_closedBall q (by positivity))

/-- **小邻域的截断通量上界**　设 $`q\in\mathbb C,r,C,b>0`，$`v,\chi` 为圆盘测试函数，
$`0\le\chi\le1`，$`\chi=1` 于半径 $`r` 内，$`\chi=0` 于半径 $`2r` 外，
$`|\nabla\chi|\le C/r`，$`|\nabla v|\le b` 于 $`X\setminus B_r(q)`。
则 $`\int_D\nabla v\cdot\nabla\chi+2\int_Y\chi\le
4\pi r^2((b+2)C/r+4)`。 -/
theorem cap_flux (hv : Test v) (hχ : Test χ) (hr : 0 < r) (hC : 0 < C) (hb : 0 < b)
    (hh : ∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (dist x q ≤ r → χ x = 1) ∧
      (2*r ≤ dist x q → χ x = 0) ∧ ‖∇ χ x‖ ≤ C/r)
    (hgrad : ∀ x ∈ X, r ≤ dist x q → ‖∇ v x‖ ≤ b) :
    (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) + 2 * (∫ x, χ x ∂ds) ≤
      π * (2*r)^2 * ((b+2)*C/r+4) := by
  obtain ⟨hm,ha⟩ := cap_area q hr
  let D := (b+2)*C/r+4
  have hd : 0 ≤ D := by unfold D; positivity
  have i₁ : Integrable (fun x ↦ inner ℝ (∇ v x) (∇ χ x)) area :=
    int_area (hv.grad.inner hχ.grad)
  have i₂ : Integrable (fun x ↦ inner ℝ (∇ χ x) x + 2 * χ x) area :=
    int_area ((hχ.grad.inner continuousOn_id).add (continuousOn_const.mul hχ.cont))
  rw [disk_flux χ hχ, ← integral_const_mul, ← integral_add i₁ (i₂.const_mul _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hd)
  rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
  apply integral_mono_ae (i₁.add (i₂.const_mul _)) ((integrable_const _).indicator hm)
  have hD : ∀ᵐ x ∂area, x ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  filter_upwards [hD] with x hx
  have hx' := ball_subset_closedBall hx
  obtain ⟨_,hh1,hi,ho,hg⟩ := hh x hx'
  have hdist : ContinuousAt (fun z ↦ dist z q) x := continuousAt_id.dist continuousAt_const
  simp only [Pi.add_apply]
  by_cases hhx : x ∈ cap q r
  · rw [indicator_of_mem hhx]
    have h1 : inner ℝ (∇ v x) (∇ χ x) ≤ b * (C/r) := by
      rcases lt_or_ge (dist x q) r with hin | hout
      · have he : χ =ᶠ[𝓝 x] Function.const ℂ 1 := by
          filter_upwards [isOpen_ball.mem_nhds hx, hdist.eventually_lt continuousAt_const hin]
            with z hz hz'
          exact (hh z (ball_subset_closedBall hz)).2.2.1 hz'.le
        rw [he.gradient_eq, gradient_const, inner_zero_right]
        positivity
      exact (real_inner_le_norm _ _).trans (mul_le_mul (hgrad x hx' hout) hg (norm_nonneg _) hb.le)
    have h2 := (real_inner_le_norm (∇ χ x) x).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (mem_closedBall_zero_iff.mp hx')).trans hg)
    rw [mul_div_assoc]
    linarith only [h1,h2,hh1]
  have hout : 2*r < dist x q := lt_of_not_ge fun h ↦ hhx ⟨hx', mem_closedBall.mpr h⟩
  have he : χ =ᶠ[𝓝 x] Function.const ℂ 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx, continuousAt_const.eventually_lt hdist hout]
      with z hz hz'
    exact (hh z (ball_subset_closedBall hz)).2.2.2.1 hz'.le
  rw [he.gradient_eq, gradient_const, ho hout.le, indicator_of_notMem hhx]
  simp

/-- **由小通量控制截断能量**　取 $`M\ge0,r>0,\rho,b,k,\delta\in\mathbb R,k\ge b,q\in\mathbb C`。
设测试函数 $`v` 满足上述单侧弱式并在 $`X\setminus B_{\rho}(q)` 上满足 $`v\le b`。
若测试函数 $`0\le\chi\le1` 在半径 $`\rho` 内为一、半径 $`2r` 外为零（含端点），
且 $`\int_D\nabla v\cdot\nabla\chi+2\int_Y\chi\le\delta`，则存在测试函数 $`T`，
在 $`X\setminus B_{\rho}(q)` 上为零，在 $`X\cap\{v>k+1\}` 上为一，
在 $`X\cap\{v\le k\}` 上梯度为零，并满足 $`\int_D|\nabla T|^2\le2(\delta+2Me F_k(W))`。 -/
theorem cap_energy_of_flux (hv : Test v) (hw : LowerWeak v M) (hM : 0 ≤ M)
    (hχ : Test χ) (hr : 0 < r) {ρ : ℝ}
    (hh : ∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (dist x q ≤ ρ → χ x = 1) ∧
      (2*r ≤ dist x q → χ x = 0))
    (hg : ∀ x ∈ X, ρ ≤ dist x q → v x ≤ b) {δ : ℝ}
    (hb' : (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) + 2 * (∫ x, χ x ∂ds) ≤ δ)
    {k : ℝ} (hk : b ≤ k) :
    ∃ f : Scalar, Test f ∧ (∀ x ∈ X, ρ ≤ dist x q → f x = 0) ∧
      (∀ x ∈ X, k + 1 < v x → f x = 1) ∧ (∀ x ∈ X, v x ≤ k → ∇ f x = 0) ∧
      (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤
        2 * (δ + 2*M*exp 1 * levelArea v (cap q r) k) := by
  let f := fun x ↦ truncStep (v x - k)
  obtain ⟨hc,hs⟩ := truncStep_spec
  have hf : Test f := fun x hx ↦ hc.contDiffAt.comp x ((hv x hx).sub contDiffAt_const)
  have h0 (x : ℂ) : 0 ≤ f x := (hs _).1
  have hz (x : ℂ) (hx : x ∈ X) (hd : ρ ≤ dist x q) : f x = 0 :=
    ((hs _).2.2.2.2.2.1 (sub_nonpos.mpr ((hg x hx hd).trans hk))).1
  have h1 (x : ℂ) (hl : k+1 ≤ v x) : f x = 1 :=
    (hs _).2.2.2.2.2.2 (by linarith)
  have hd (x : ℂ) (hx : x ∈ X) : ∇ f x = truncSlope (v x - k) • ∇ v x := by
    have h := (hs (v x-k)).2.2.1.comp_hasFDerivAt x
      (((hv x hx).differentiableAt one_ne_zero).hasFDerivAt.sub_const k)
    exact h.hasGradientAt.gradient.trans (by simp [gradient])
  refine ⟨f,hf,hz,fun x _ h ↦ h1 x h.le,fun x hx h ↦ ?_,?_⟩
  · rw [hd x hx, ((hs _).2.2.2.2.2.1 (sub_nonpos.mpr h)).2,zero_smul]
  have hi : Integrable (fun x ↦ inner ℝ (∇ v x) (∇ f x)) area :=
    int_area (hv.grad.inner hf.grad)
  have hiχ : Integrable (fun x ↦ inner ℝ (∇ v x) (∇ χ x)) area :=
    int_area (hv.grad.inner hχ.grad)
  have hgr : (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤ 2 * ∫ x, inner ℝ (∇ v x) (∇ f x) ∂area := by
    rw [← integral_const_mul]
    apply integral_mono_ae (int_area (hf.grad.norm.pow 2)) (hi.const_mul _)
    filter_upwards [area_mem] with x hx
    change ‖∇ f x‖ ^ 2 ≤ _
    rw [← real_inner_self_eq_norm_sq,hd x hx,real_inner_smul_left,inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (hs _).2.2.2.2.1
      (mul_nonneg (hs _).2.2.2.1 (sq_nonneg _))
  let φ := fun x ↦ χ x - f x
  have hφ : Test φ := fun x hx ↦ (hχ x hx).sub (hf x hx)
  have hpn (x : ℂ) (hx : x ∈ X) : 0 ≤ φ x := by
    apply sub_nonneg.mpr
    rcases le_total ρ (dist x q) with he | he
    · rw [hz x hx he]; exact (hh x hx).1
    rw [(hh x hx).2.2.1 he]
    exact (hs _).2.1
  have hw' := hw φ hφ hpn
  have he : (∫ x, inner ℝ (∇ v x) (∇ φ x) ∂area) =
      (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) - ∫ x, inner ℝ (∇ v x) (∇ f x) ∂area := by
    rw [← integral_sub hiχ hi]
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    have hh' := (((hχ x hx).differentiableAt one_ne_zero).hasFDerivAt.sub
      ((hf x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    change fderiv ℝ φ x = _ at hh'
    simp [gradient,hh',inner_sub_right]
  rw [he] at hw'
  have hline : (∫ x, φ x ∂ds) ≤ ∫ x, χ x ∂ds :=
    integral_mono (int_ds hφ.trace) (int_ds hχ.trace) fun x ↦ sub_le_self _ (h0 x)
  have hbulk : (∫ x, exp (v x) * φ x ∂area) ≤ exp 1 * levelArea v (cap q r) k := by
    have hm := (cap_area q hr).1
    rw [levelArea, ← integral_indicator hm, ← integral_const_mul]
    refine integral_mono_ae (int_area (hv.cont.rexp.mul hφ.cont))
      (((integrable_level hv.cont k).indicator hm).const_mul _) ?_
    filter_upwards [area_mem] with x hx
    have hp : φ x ≤ χ x := sub_le_self _ (h0 x)
    by_cases h : x ∈ cap q r
    · rw [indicator_of_mem h]
      by_cases hu : k + 1 ≤ v x
      · have hneg : φ x ≤ 0 := sub_nonpos.mpr ((hh x hx).2.1.trans_eq (h1 x hu).symm)
        exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hneg).trans (by positivity)
      refine (mul_le_of_le_one_right (exp_pos _).le (hp.trans (hh x hx).2.1)).trans ?_
      rw [← exp_add,exp_le_exp,← sub_le_iff_le_add']
      exact le_min (by linarith) (by linarith)
    · have ht : 2*r ≤ dist x q := (lt_of_not_ge fun h' ↦ h ⟨hx,mem_closedBall.mpr h'⟩).le
      rw [indicator_of_notMem h,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (hp.trans_eq ((hh x hx).2.2.2 ht))
  exact hgr.trans (by linarith only [hb',hline,hw',mul_le_mul_of_nonneg_left hbulk hM])

/-- **归一化方程的高层截断估计**　取 $`M\ge0,b,C,r>0,k\ge b,q\in\mathbb C`。
设测试函数 $`v` 满足 $`\int_D\nabla v\cdot\nabla\varphi\ge
-2M\int_D e^v\varphi-2\int_Y\varphi`（任意非负测试函数），在 $`X\setminus B_r(q)`
有 $`v,|\nabla v|\le b`。若测试函数 $`0\le\chi\le1` 在半径 $`r` 内等于一、
在半径 $`2r` 外为零且 $`|\nabla\chi|\le C/r`，则存在测试函数 $`T`，在 $`X\setminus B_r(q)` 上为零，
在 $`X\cap\{v>k+1\}` 上为一，在 $`X\cap\{v\le k\}` 上梯度为零，
并满足 $`\int_D|\nabla T|^2\le2[4\pi r^2((b+2)C/r+4)+2Me F_k(W)]`。 -/
theorem cap_energy (hv : Test v) (hw : LowerWeak v M) (hM : 0 ≤ M)
    (hχ : Test χ) (hr : 0 < r) (hC : 0 < C) (hb : 0 < b)
    (hh : ∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (dist x q ≤ r → χ x = 1) ∧
      (2*r ≤ dist x q → χ x = 0) ∧ ‖∇ χ x‖ ≤ C/r)
    (hg : ∀ x ∈ X, r ≤ dist x q → v x ≤ b ∧ ‖∇ v x‖ ≤ b)
    {k : ℝ} (hk : b ≤ k) :
    ∃ f : Scalar, Test f ∧ (∀ x ∈ X, r ≤ dist x q → f x = 0) ∧
      (∀ x ∈ X, k + 1 < v x → f x = 1) ∧ (∀ x ∈ X, v x ≤ k → ∇ f x = 0) ∧
      (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤
        2 * (π * (2*r)^2 * ((b+2)*C/r+4) + 2*M*exp 1 * levelArea v (cap q r) k) := by
  exact cap_energy_of_flux hv hw hM hχ hr
    (fun x hx ↦ ⟨(hh x hx).1,(hh x hx).2.1,(hh x hx).2.2.1,(hh x hx).2.2.2.1⟩)
    (fun x hx h ↦ (hg x hx h).1) (cap_flux hv hχ hr hC hb hh (fun x hx h ↦ (hg x hx h).2)) hk

end GeometricAnalysis.NegativeLiouville
end

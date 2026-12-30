module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakTest
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux

set_option doc.verso true

/-!
# 圆盘峰值截断的能量估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **峰值截断与径向通量的点态估计**

令 $`0<\ell,d\le1`，$`N>0`，$`t\le1`，$`x,y,u,v\in\mathbb C`，
$`|x|\le1`，$`|x-y|\le\ell`。若
$`d|v|^2\le2\langle u-8(x-y)/\ell^2,v\rangle`，则
$`\ell^2d^2|v|^2\le4\ell^2d\langle u,v\rangle-8\ell dN(\langle v,x\rangle+2t)+(16+4N)^2+16N`。 -/
theorem peak_point {l d N t : ℝ} {x y u v : ℂ} (hl : 0 < l) (hl' : l ≤ 1)
    (hd : 0 < d) (hd' : d ≤ 1) (hN : 0 < N) (ht : t ≤ 1) (hx : ‖x‖ ≤ 1)
    (hy : dist x y ≤ l)
    (h : d * ‖v‖ ^ 2 ≤ 2 * inner ℝ (u - (8 / l ^ 2) • (x-y)) v) :
    l ^ 2 * d ^ 2 * ‖v‖ ^ 2 ≤ 4 * l ^ 2 * d * inner ℝ u v -
      8 * l * d * N * (inner ℝ v x + 2 * t) + ((16 + 4*N)^2 + 16*N) := by
  rw [inner_sub_left, real_inner_smul_left] at h
  have hy' : -(l * ‖v‖) ≤ inner ℝ (x-y) v := neg_le.mp
    ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _))))
  have hv : inner ℝ v x + 2 * t ≤ ‖v‖ + 2 :=
    add_le_add ((real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx))
      (by linarith)
  have h0 : d * ‖v‖ ^ 2 ≤ 2 * (inner ℝ u v + 8 / l * ‖v‖) := by
    refine h.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (by norm_num))
    have hn := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 8 / l ^ 2 by positivity)
    rw [show 8 / l ^ 2 * -(l * ‖v‖) = -(8 / l * ‖v‖) by field_simp] at hn
    linarith
  have h1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ l ^ 2 * d by positivity)
  rw [show l ^ 2 * d * (2 * (inner ℝ u v + 8 / l * ‖v‖)) =
    2 * l ^ 2 * d * inner ℝ u v + 16 * l * d * ‖v‖ by field_simp; ring] at h1
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ 8 * l * d * N by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left hd.le hl').trans hd') hN.le
  linarith only [h1,h2,h3,sq_nonneg (l*d*‖v‖-(16+4*N))]

/-- **缩小峰值尺度时弱式的通量上界**

设 $`s` 为圆盘弱解，$`y\in\mathbb C`，$`0<\theta\le1,\ \ell=\theta e^{-u(y)/2}`，$`M>0`，
$`h\le M` 于圆周，$`u\le u(y)+2` 于 $`X\cap\overline{B_\ell(y)}`。
若测试函数 $`f\ge0` 于 $`X`，在 $`X\setminus B_\ell(y)` 上为零，则
$`\int_D\nabla u\cdot\nabla f\le(2Me/\ell)\int_D(\nabla f\cdot x+2f)`。 -/
theorem peak_weak_scaled {M l θ : ℝ} {s : Solution} {y : ℂ} {f : Scalar}
    (hM : 0 < M) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (he : l = θ * exp (-(s.u y) / 2)) (hh : ∀ x ∈ Y, s.h x ≤ M)
    (hup : ∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) (hf : Test f)
    (hn : ∀ x ∈ X, 0 ≤ f x) (hz : ∀ x ∈ X, l ≤ dist x y → f x = 0) :
    (∫ x, inner ℝ (∇ s.u x) (∇ f x) ∂area) ≤
      2 * (M * exp 1 / l) * (∫ x, inner ℝ (∇ f x) x + 2 * f x ∂area) := by
  have hi : 0 ≤ ∫ x, density s.K s.u x * f x ∂area :=
    integral_nonneg_of_ae (area_mem.mono fun x hx ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (exp_pos _).le) (hn x hx))
  rw [s.weak f hf, ← disk_flux f hf, mul_assoc]
  refine (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg
    (by norm_num : (-2:ℝ) ≤ 0) hi)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← integral_const_mul]
  refine integral_mono_ae (int_ds ((s.contB.sub continuousOn_const).mul hf.trace))
    ((int_ds hf.trace).const_mul _) ?_
  filter_upwards [ds_mem] with x hx
  have hx' := sphere_subset_closedBall hx
  rcases le_total l (dist x y) with h | h
  · rw [hz x hx' h, mul_zero, mul_zero]
  refine mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans ?_) (hn x hx')
  have hl : 0 < l := he.symm ▸ mul_pos hθ (exp_pos _)
  have hle : l ≤ exp (-(s.u y) / 2) := he.trans_le (mul_le_of_le_one_left (exp_pos _).le hθ')
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hl hle)
  rw [lineDensity, mul_div_assoc, ← exp_sub]
  exact mul_le_mul (hh x hx) (exp_le_exp.mpr (by linarith [hup x hx' h])) (exp_pos _).le hM.le

/-- **峰值测试下弱式的通量上界**

设 $`s` 为圆盘弱解，$`y\in\mathbb C`，$`\ell=e^{-u(y)/2}`，$`M>0`，
$`h\le M` 于圆周，$`u\le u(y)+2` 于 $`X\cap\overline{B_\ell(y)}`。
若测试函数 $`f\ge0` 于 $`X`，在 $`X\setminus B_\ell(y)` 上为零，则
$`\int_D\nabla u\cdot\nabla f\le(2Me/\ell)\int_D(\nabla f\cdot x+2f)`。 -/
theorem peak_weak {M l : ℝ} {s : Solution} {y : ℂ} {f : Scalar}
    (hM : 0 < M) (he : l = exp (-(s.u y) / 2)) (hh : ∀ x ∈ Y, s.h x ≤ M)
    (hup : ∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) (hf : Test f)
    (hn : ∀ x ∈ X, 0 ≤ f x) (hz : ∀ x ∈ X, l ≤ dist x y → f x = 0) :
    (∫ x, inner ℝ (∇ s.u x) (∇ f x) ∂area) ≤
      2 * (M * exp 1 / l) * (∫ x, inner ℝ (∇ f x) x + 2 * f x ∂area) :=
  peak_weak_scaled hM zero_lt_one le_rfl (by simpa using he) hh hup hf hn hz

set_option maxHeartbeats 600000 in
-- 梯度能量、通量和指示函数三项同时按几乎处处不等式积分。
/-- **缩小峰值尺度时截断的统一能量估计**

给定 $`M>0`，存在 $`C>0`，使对每个圆盘弱解 $`s`、$`y\in\mathbb C`、
$`0<\theta\le1,\ \ell=\theta e^{-u(y)/2}<1/4`，若 $`h\le M` 于圆周且
$`u\le u(y)+2` 于 $`X\cap\overline{B_\ell(y)}`，则对任意 $`0\le k<k+d\le1`
存在测试函数 $`f`，满足 $`f=0` 于 $`X\setminus B_\ell(y)`，
$`f=1` 于 $`L_{k+d}`，$`\nabla f=0` 于 $`X\setminus L_k`，且
$`\int_D|\nabla f|^2\le C|D\cap L_k|/(\ell^2d^2)`。
这里 $`L_t=X\cap B_\ell(y)\cap\{u(x)-u(y)+1-4|x-y|^2/\ell^2>t\}`。 -/
theorem peak_energy_scaled {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Solution) (y : ℂ) (l θ k d : ℝ),
      0 < θ → θ ≤ 1 → l = θ * exp (-(s.u y) / 2) → l < 1/4 → (∀ x ∈ Y, s.h x ≤ M) →
      (∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) →
      0 ≤ k → 0 < d → k + d ≤ 1 → ∃ f : Scalar, Test f ∧
        (∀ x ∈ X, l ≤ dist x y → f x = 0) ∧ (∀ x ∈ peakSet s y l (k+d), f x = 1) ∧
        (∀ x ∈ X, x ∉ peakSet s y l k → ∇ f x = 0) ∧
        (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤ C / (l^2*d^2) * area.real (peakSet s y l k) := by
  let N := M * exp 1
  have hN : 0 < N := by unfold N; positivity
  let C := (16 + 4*N)^2 + 16*N
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro s y l θ k d hθ hθ' he hl' hh hup hk hd hd'
  have hl : 0 < l := he.symm ▸ mul_pos hθ (exp_pos _)
  obtain ⟨f, hf, hn, h1, h0, hg⟩ := peak_test hl hd hk hup
  have hz (x : ℂ) (hx : x ∈ X) (h : l ≤ dist x y) : f x = 0 :=
    (h0 x hx fun hm ↦ h.not_gt (mem_ball.mp hm.1.2)).1
  refine ⟨f, hf, hz, h1, fun x hx hm ↦ (h0 x hx hm).2, ?_⟩
  let L := peakSet s y l k
  have hL : MeasurableSet L := peak_meas s y l k
  let F (x : ℂ) := inner ℝ (∇ s.u x) (∇ f x)
  let G (x : ℂ) := inner ℝ (∇ f x) x + 2 * f x
  have hF : Integrable F area := int_area (s.reg.grad.inner hf.grad)
  have hG : Integrable G area :=
    int_area ((hf.grad.inner continuousOn_id).add (continuousOn_const.mul hf.cont))
  have hC : Integrable (L.indicator (fun _ ↦ C)) area := (integrable_const _).indicator hL
  have hW : (∫ x, F x ∂area) ≤ 2 * (N / l) * (∫ x, G x ∂area) :=
    peak_weak_scaled hM hθ hθ' he hh hup hf (fun x hx ↦ (hn x hx).1) hz
  have hI : (∫ x, l^2*d^2 * ‖∇ f x‖ ^ 2 ∂area) ≤
      ∫ x, 4 * l ^ 2 * d * F x - 8 * l * d * N * G x +
        L.indicator (fun _ ↦ C) x ∂area := by
    refine integral_mono_ae ((int_area (hf.grad.norm.pow 2)).const_mul _)
      (((hF.const_mul _).sub (hG.const_mul _)).add hC) ?_
    filter_upwards [area_mem] with x hx
    by_cases hm : x ∈ L
    · rw [indicator_of_mem hm]
      exact peak_point hl (by linarith) hd (by linarith) hN (hn x hx).2
        (mem_closedBall_zero_iff.mp hx) (mem_ball.mp hm.1.2).le
        (by rw [← peak_grad s y l hx]; exact hg x hx)
    · obtain ⟨hfx,hgx⟩ := h0 x hx hm
      dsimp only [F,G]
      rw [hfx,hgx,indicator_of_notMem hm]
      simp
  have hadd : Integrable (fun x ↦ 4 * l ^ 2 * d * F x - 8 * l * d * N * G x) area :=
    (hF.const_mul _).sub (hG.const_mul _)
  rw [integral_const_mul, integral_add hadd hC,
    integral_sub (hF.const_mul _) (hG.const_mul _), integral_const_mul, integral_const_mul,
    integral_indicator hL, setIntegral_const, smul_eq_mul] at hI
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (l^2 * d^2)]
  have hW' := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4*l^2*d by positivity)
  rw [show 4*l^2*d * (2*(N/l)*(∫ x, G x ∂area)) =
    8*l*d*N*(∫ x, G x ∂area) by field_simp; ring] at hW'
  exact hI.trans ((add_le_of_nonpos_left (sub_nonpos.mpr hW')).trans_eq (mul_comm _ _))

/-- **峰值截断的尺度一致能量估计**

给定 $`M>0`，存在 $`C>0`，使对每个圆盘弱解 $`s`、$`y\in\mathbb C`、
$`\ell=e^{-u(y)/2}<1/4`，若 $`h\le M` 于圆周且
$`u\le u(y)+2` 于 $`X\cap\overline{B_\ell(y)}`，则对任意 $`0\le k<k+d\le1`
存在测试函数 $`f`，满足 $`f=0` 于 $`X\setminus B_\ell(y)`，
$`f=1` 于 $`L_{k+d}`，$`\nabla f=0` 于 $`X\setminus L_k`，且
$`\int_D|\nabla f|^2\le C|D\cap L_k|/(\ell^2d^2)`。
这里 $`L_t=X\cap B_\ell(y)\cap\{u(x)-u(y)+1-4|x-y|^2/\ell^2>t\}`。 -/
theorem peak_energy {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Solution) (y : ℂ) (l k d : ℝ),
      l = exp (-(s.u y) / 2) → l < 1/4 → (∀ x ∈ Y, s.h x ≤ M) →
      (∀ x ∈ X, dist x y ≤ l → s.u x ≤ s.u y + 2) →
      0 ≤ k → 0 < d → k + d ≤ 1 → ∃ f : Scalar, Test f ∧
        (∀ x ∈ X, l ≤ dist x y → f x = 0) ∧ (∀ x ∈ peakSet s y l (k+d), f x = 1) ∧
        (∀ x ∈ X, x ∉ peakSet s y l k → ∇ f x = 0) ∧
        (∫ x, ‖∇ f x‖ ^ 2 ∂area) ≤ C / (l^2*d^2) * area.real (peakSet s y l k) := by
  obtain ⟨C, hC, H⟩ := peak_energy_scaled hM
  refine ⟨C, hC, ?_⟩
  intro s y l k d he
  exact H s y l 1 k d zero_lt_one le_rfl (by simpa using he)

end GeometricAnalysis.NegativeLiouville
end

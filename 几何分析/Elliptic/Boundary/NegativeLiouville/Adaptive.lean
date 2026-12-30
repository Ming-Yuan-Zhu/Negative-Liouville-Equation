module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.NoLoss
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Capacity
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Pullback
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 单点容量与去点区域的函数值控制
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **依赖函数值的截断**　取 $`b>0`，定义
$`H_b(s,t)=s^2(3-2s)-s^2(1-s)^2t/b`。 -/
@[expose] def adaptive (b s t : ℝ) := s^2 * (3 - 2*s) - (s*(1-s))^2 * (b⁻¹ * t)

/-- **截断的值域与梯度配方**　设 $`b>0,0\le s\le1,t\in\mathbb R`，
当 $`0<s<1` 时 $`|t|\le b`。记 $`d=s(1-s),c=6-2(1-2s)t/b`。
则 $`0\le H_b(s,t)\le1`，对任意 $`u,w\in\mathbb C`，
$`\langle u,dcw-(d^2/b)u\rangle\le16b|w|^2`。 -/
theorem adaptive_square {b s t : ℝ} (hb : 0 < b) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 < s → s < 1 → |t| ≤ b) (u w : ℂ) :
    0 ≤ adaptive b s t ∧ adaptive b s t ≤ 1 ∧
    inner ℝ u (((s*(1-s))*(6 - 2*(1-2*s)*(b⁻¹*t))) • w -
      ((s*(1-s))^2*b⁻¹) • u) ≤ 16*b*‖w‖^2 := by
  rcases hs.eq_or_lt with h | h
  · subst s
    norm_num [adaptive]; positivity
  rcases hs'.eq_or_lt with h' | h'
  · subst s
    norm_num [adaptive]; positivity
  have hi : |b⁻¹*t| ≤ 1 := by
    rw [abs_mul,abs_inv,abs_of_pos hb,inv_mul_le_iff₀ hb,mul_one]
    exact ht h h'
  obtain ⟨hl,hu⟩ := abs_le.mp hi
  have h₁ : (1-s)^2 * (b⁻¹*t) ≤ 1 :=
    (mul_le_of_le_one_right (sq_nonneg _) hu).trans (by nlinarith)
  have h₂ : -1 ≤ s^2 * (b⁻¹*t) := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sq_nonneg s)]
  constructor
  · unfold adaptive
    linarith only [mul_le_mul_of_nonneg_left (show (1-s)^2 * (b⁻¹*t) ≤ 3-2*s by
      linarith) (sq_nonneg s)]
  constructor
  · unfold adaptive
    linarith only [mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ 1+2*s+s^2*(b⁻¹*t) by linarith)]
  let c := 6 - 2*(1-2*s)*(b⁻¹*t)
  let d := s*(1-s)
  have hc : |c| ≤ 8 := by
    have hj : |1-2*s| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
    have hk := mul_le_mul hj hi (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at hk
    unfold c
    obtain ⟨hlo,hn⟩ := abs_le.mp hk
    apply abs_le.mpr
    constructor <;> linarith
  have hh := sq_nonneg ‖d • u - (b*c/2) • w‖
  rw [norm_sub_sq_real, real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hh
  have hh' : c^2 ≤ 64 := by nlinarith [sq_abs c,abs_nonneg c]
  change inner ℝ u ((d*c) • w - (d^2*b⁻¹) • u) ≤ _
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp
  linarith only [hh, mul_le_mul_of_nonneg_right hh' (mul_nonneg (sq_nonneg b) (sq_nonneg ‖w‖))]

/-- **截断测试的通量控制**　设 $`v,\eta` 为圆盘测试函数，$`b>0,0\le\eta\le1`，
在 $`X\cap\{0<\eta<1\}` 上 $`|v|\le b`。则 $`\chi=H_b(\eta,v)` 是测试函数，
在 $`X` 上 $`0\le\chi\le1` 且 $`\int_D\nabla v\cdot\nabla\chi\le16b\int_D|\nabla\eta|^2`。 -/
theorem adaptive_flux {b : ℝ} {v η : Scalar} (hb : 0 < b) (hv : Test v) (he : Test η)
    (hh : ∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1 ∧ (0 < η x → η x < 1 → |v x| ≤ b)) :
    let χ := fun x ↦ adaptive b (η x) (v x)
    Test χ ∧ (∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) ≤ 16*b * ∫ x, ‖∇ η x‖ ^ 2 ∂area := by
  intro χ
  have hχ : Test χ := by
    intro x hx
    have hs := he x hx
    exact ((hs.pow 2).mul (contDiffAt_const.sub (contDiffAt_const.mul hs))).sub
      (((hs.mul (contDiffAt_const.sub hs)).pow 2).mul (contDiffAt_const.mul (hv x hx)))
  have hp (x : ℂ) (hx : x ∈ X) := adaptive_square hb (hh x hx).1 (hh x hx).2.1
    (hh x hx).2.2 (∇ v x) (∇ η x)
  refine ⟨hχ, fun x hx ↦ ⟨(hp x hx).1,(hp x hx).2.1⟩,?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (int_area (hv.grad.inner hχ.grad))
    ((int_area (he.grad.norm.pow 2)).const_mul _) ?_
  filter_upwards [area_mem] with x hx
  refine le_trans (le_of_eq ?_) (hp x hx).2.2
  have d := ((he x hx).differentiableAt one_ne_zero).hasFDerivAt
  have e := ((hv x hx).differentiableAt one_ne_zero).hasFDerivAt
  have H : fderiv ℝ χ x = _ :=
    (((d.pow 2).mul ((d.const_mul 2).const_sub 3)).sub
      (((d.mul (d.const_sub 1)).pow 2).mul (e.const_mul b⁻¹))).fderiv
  simp only [gradient,H,Pi.mul_apply,map_add,map_sub,map_neg,map_smulₛₗ,conj_trivial,
    show (2 : ℕ) - 1 = 1 by rfl,pow_one,inner_sub_right,inner_add_right,
    inner_neg_right,real_inner_smul_right]
  ring

/-- **只用函数值的去点邻域面积估计**　对任意 $`q\in\mathbb C,b>0,M\ge0`，
存在 $`0<\rho<1/4,L\in\mathbb R`，使每个圆盘测试函数 $`v` 若满足
$`\int_D\nabla v\cdot\nabla\varphi\ge-2M\int_D e^v\varphi-2\int_Y\varphi`
（任意非负测试函数），且在 $`X\setminus B_\rho(q)` 上 $`|v|\le b`，则
$`\int_D e^v\le L`。 -/
theorem cap_bound_values (q : ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ ρ < 1/4 ∧ ∀ v : Scalar, Test v → LowerWeak v M →
      (∀ x ∈ X, ρ ≤ dist x q → |v x| ≤ b) → (∫ x, exp (v x) ∂area) ≤ L := by
  obtain ⟨C,hC,hcut⟩ := exists_cutoff
  obtain ⟨r,L,hr,hr',hcap⟩ := cap_bound_of_flux q hb hM (show 0 < 2*C by positivity)
  obtain ⟨ξ,hξ,hξ'⟩ := hcut q r hr
  have hds : 2 * (∫ x, ξ x ∂ds) ≤ π * (2*r)^2 * ((b+2)*C/r+4) := by
    have h := cap_flux (v := Function.const ℂ 0) (fun _ _ ↦ contDiffAt_const)
      hξ hr hC hb hξ' (fun _ _ _ ↦ by simp [hb.le])
    simpa only [gradient_const,inner_zero_left,integral_zero,zero_add] using h
  let ε := π * (2*r)^2 * ((b+2)*C/r) / (16*b)
  obtain ⟨ρ,η,hρ,hρ',hη,hs,hen⟩ := capacity_cutoff q hr (show 0 < ε by unfold ε; positivity)
  refine ⟨ρ,L,hρ,hρ'.trans hr',?_⟩
  intro v hv hw hg
  let χ := fun x ↦ adaptive b (η x) (v x)
  have ht (x : ℂ) (hx : x ∈ X) (_ : 0 < η x) (h : η x < 1) : |v x| ≤ b :=
    hg x hx (le_of_not_gt fun hd ↦ h.ne ((hs x hx).2.2.1 hd.le))
  obtain ⟨hχ,hχ',hflux⟩ := adaptive_flux hb hv hη
    (fun x hx ↦ ⟨(hs x hx).1,(hs x hx).2.1,ht x hx⟩)
  have hzero (x : ℂ) (hx : x ∈ X) (hd : r ≤ dist x q) : χ x = 0 := by
    simp [χ, adaptive, (hs x hx).2.2.2 hd]
  have hle : (∫ x, χ x ∂ds) ≤ ∫ x, ξ x ∂ds := by
    apply integral_mono_ae (int_ds hχ.trace) (int_ds hξ.trace)
    filter_upwards [ds_mem] with x hx
    have hx' := sphere_subset_closedBall hx
    rcases le_total r (dist x q) with h | h
    · exact (hzero x hx' h).le.trans (hξ' x hx').1
    exact (hχ' x hx').2.trans_eq ((hξ' x hx').2.2.1 h).symm
  refine hcap ρ hρ hρ'.le v hv hw (fun x hx h ↦ (le_abs_self _).trans (hg x hx h)) χ hχ
    (fun x hx ↦ ⟨(hχ' x hx).1,(hχ' x hx).2,?_,fun h ↦ hzero x hx (by linarith)⟩) ?_
  · intro hd
    norm_num [χ, adaptive, (hs x hx).2.2.1 hd]
  have hi := hflux.trans (mul_le_mul_of_nonneg_left hen (by positivity))
  unfold ε at hi
  rw [mul_div_cancel₀ _ (by positivity : 16 * b ≠ 0)] at hi
  change (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) ≤ _ at hi
  refine (add_le_add hi ((mul_le_mul_of_nonneg_left hle zero_le_two).trans hds)).trans_eq ?_
  ring

/-- **只用归一化解值的全局面积控制**　设圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`。若 $`a_n\in D,q\in\mathbb C,b>0` 且对每个 $`r>0`，
当 $`n` 充分大时 $`|u_n^{a_n}|\le b` 于 $`X\setminus B_r(q)`，则
$`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem bounded_of_values {s : ℕ → Solution} {K h : Scalar}
    (cv : Converges s K h) {q : ℂ} {b : ℝ} {a : ℕ → ℂ}
    (hb : 0 < b) (ha : ∀ n, ‖a n‖ < 1)
    (hn : ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop, ∀ x ∈ X, r ≤ dist x q →
      |pulled (s n) (a n) x| ≤ b) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨c,M,hc,hM,hcoe⟩ := cv.bounds
  obtain ⟨r,L,hr,_,hcap⟩ := cap_bound_values q hb hM
  apply IsBoundedUnder.bddAbove_range
  refine ⟨L,eventually_map.mpr ?_⟩
  filter_upwards [hcoe,hn r hr] with n hco hg
  change (s n).volumeOn X ≤ L
  rw [← pulled_volume (s n) (ha n)]
  exact hcap _ (pulled_reg _ (ha n)) (pulled_lower _ (ha n)
    (fun x hx ↦ (hco.1 x hx).2) (fun x hx ↦ hc.le.trans (hco.2 x hx).1)) hg

end GeometricAnalysis.NegativeLiouville
end

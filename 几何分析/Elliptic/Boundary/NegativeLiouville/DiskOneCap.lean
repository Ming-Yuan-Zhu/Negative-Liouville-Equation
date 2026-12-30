module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Adaptive
import TauCeti.Analysis.Calculus.Gradient

set_option doc.verso true

/-!
# 去点控制下的面积一致绝对连续性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **小通量推出小邻域面积衰减**　设 $`q\in\mathbb C`，$`b,C,\varepsilon>0`，
$`M\ge0`。存在 $`0<r<1/4`，使对每个 $`0<\rho\le r` 及满足
$`\int_D\nabla v\cdot\nabla\psi\ge -2M\int_D e^v\psi-2\int_Y\psi`
（所有非负测试函数）的测试函数 $`v`，若 $`v\le b` 于 $`X\setminus B_\rho(q)`，
测试函数 $`0\le\chi\le1` 在半径 $`\rho` 内为一、半径 $`2r` 外为零（含端点），
且 $`\int_D\nabla v\cdot\nabla\chi+2\int_Y\chi\le4\pi r^2((b+2)C/r+4)`，
则 $`\int_{D\cap\overline B_{2r}(q)}e^v<\varepsilon`。 -/
theorem cap_small_of_flux (q : ℂ) {b M C ε : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hC : 0 < C)
    (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∀ v : Scalar, Test v → LowerWeak v M → (∀ x ∈ X, ρ ≤ dist x q → v x ≤ b) →
      ∀ χ : Scalar, Test χ →
        (∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (dist x q ≤ ρ → χ x = 1) ∧ (2*r ≤ dist x q → χ x = 0)) →
        (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) + 2 * (∫ x, χ x ∂ds) ≤
          π * (2*r)^2 * ((b+2)*C/r+4) → (∫ x in cap q r, exp (v x) ∂area) < ε := by
  obtain ⟨P,hP,hsob⟩ := small_support_measure_le
  let Q := P * 2 * (1 + 2*M*exp 1)
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨r,hr,hr',hsmall⟩ := small_cap_radius (Q + ε⁻¹) C b
  let δ := π * (2*r)^2 * ((b+2)*C/r+4)
  have hd : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨hm,ha⟩ := cap_area q hr
  let V := (2*exp 1 - 1) * area.real (cap q r) * exp b
  have he : 1 ≤ exp 1 := one_le_exp zero_le_one
  have hV : 0 ≤ V := mul_nonneg (mul_nonneg (by linarith) measureReal_nonneg) (exp_pos _).le
  have hle : exp 1 * (Q + ε⁻¹) * (δ + V) ≤ 1/2 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by linarith))
        (exp_pos _).le)) (by positivity)
  have hlt : V < ε := by
    rw [← div_lt_one hε,div_eq_inv_mul]
    have hn : ε⁻¹ ≤ exp 1 * (Q + ε⁻¹) :=
      (le_add_of_nonneg_left hQ.le).trans (le_mul_of_one_le_left (by positivity) he)
    exact (mul_le_mul hn (le_add_of_nonneg_left hd) hV
      (by positivity)).trans_lt (hle.trans_lt (by norm_num))
  have hstep₀ : exp 1 * Q * (δ + V) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity : 0 ≤ ε⁻¹)) (exp_pos _).le)
        (add_nonneg hd hV)).trans hle
  refine ⟨r,hr,hr',?_⟩
  intro ρ _ hρ v hv hw hg χ hχ hh hflux
  have hmeas (k : ℝ) : MeasurableSet (cap q r ∩ {x | k < v x}) := by
    have h := (hv.cont.preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_Iic (a := k))).measurableSet
    have he : cap q r ∩ {x | k < v x} = cap q r \ (X ∩ v ⁻¹' Iic k) := by
      ext x
      exact ⟨fun hx ↦ ⟨hx.1, fun h' ↦ (not_le.mpr hx.2) h'.2⟩,
        fun hx ↦ ⟨hx.1, lt_of_not_ge fun h' ↦ hx.2 ⟨hx.1.1, h'⟩⟩⟩
    rw [he]
    exact hm.diff h
  have hstep (k : ℝ) (hk : b ≤ k) :
      area.real (cap q r ∩ {x | k+1 < v x}) ≤ Q * (δ + levelArea v (cap q r) k) *
        area.real (cap q r ∩ {x | k < v x}) := by
    obtain ⟨f,hf,hz,h1,hgr,he⟩ := cap_energy_of_flux hv hw hM hχ hr hh hg hflux hk
    have h := hsob q f _ _ hf (hmeas k) (hmeas (k+1))
      (fun x hx hdx ↦ hz x hx (hρ.trans (hr'.le.trans hdx))) (fun x hx h ↦ h1 x hx h.2)
      (fun x hx h ↦ hgr x hx (le_of_not_gt fun ht ↦ h
        ⟨⟨hx,mem_closedBall.mpr (by
          have hlt := lt_of_not_ge (fun hrx ↦ ht.not_ge ((hg x hx hrx).trans hk))
          linarith)⟩,ht⟩))
    have hF : 0 ≤ levelArea v (cap q r) k := integral_nonneg fun _ ↦ (exp_pos _).le
    have hh' : δ + 2*M*exp 1*levelArea v (cap q r) k ≤
        (1 + 2*M*exp 1) * (δ + levelArea v (cap q r) k) := by
      linarith only [hF, show 0 ≤ 2*M*exp 1*δ by positivity]
    refine h.trans ((mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left hh' zero_le_two)) (by positivity)).trans_eq ?_)
    unfold Q
    ring
  exact (iteration_on hv.cont hm hQ.le hstep₀ hstep).trans_lt hlt

/-- **去点函数值控制推出小邻域面积衰减**　给定 $`q\in\mathbb C,b,\tau>0,M\ge0`，
存在 $`0<\rho<r` 使每个满足单侧弱式 $`\int_D\nabla v\cdot\nabla\psi\ge
-2M\int_D e^v\psi-2\int_Y\psi`（所有非负测试函数）的测试函数 $`v`，
若在 $`X\setminus B_\rho(q)` 上有 $`|v|\le b`，则
$`\int_{D\cap\overline B_{2r}(q)}e^v<\tau`。 -/
theorem cap_small_values (q : ℂ) {b M τ : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hτ : 0 < τ) :
    ∃ ρ r : ℝ, 0 < ρ ∧ ρ < r ∧ ∀ v : Scalar, Test v → LowerWeak v M →
      (∀ x ∈ X, ρ ≤ dist x q → |v x| ≤ b) → (∫ x in cap q r, exp (v x) ∂area) < τ := by
  obtain ⟨C,hC,hcut⟩ := exists_cutoff
  obtain ⟨r,hr,_,hcap⟩ := cap_small_of_flux q hb hM (show 0 < 2*C by positivity) hτ
  obtain ⟨ξ,hξ,hξ'⟩ := hcut q r hr
  have hds : 2 * (∫ x, ξ x ∂ds) ≤ π * (2*r)^2 * ((b+2)*C/r+4) := by
    have h := cap_flux (v := Function.const ℂ 0) (fun _ _ ↦ contDiffAt_const)
      hξ hr hC hb hξ' (fun _ _ _ ↦ by simp [hb.le])
    simpa only [gradient_const,inner_zero_left,integral_zero,zero_add] using h
  let ε := π * (2*r)^2 * ((b+2)*C/r) / (16*b)
  obtain ⟨ρ,η,hρ,hρ',hη,hs,hen⟩ := capacity_cutoff q hr (show 0 < ε by unfold ε; positivity)
  refine ⟨ρ,r,hρ,hρ',?_⟩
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

end GeometricAnalysis.NegativeLiouville
end

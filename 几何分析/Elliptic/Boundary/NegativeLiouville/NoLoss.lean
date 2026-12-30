module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Cap

set_option doc.verso true

/-!
# 单侧弱式与小邻域面积上界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **选择小邻域**　设 $`P,C,b\in\mathbb R`。存在 $`0<r<1/4` 使得
$`eP[4\pi r^2((b+2)C/r+4)+(2e-1)4\pi r^2e^b]\le1/2`。 -/
theorem small_cap_radius (P C b : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧
      exp 1 * P * (π * (2*r)^2 * ((b+2)*C/r+4) + (2*exp 1-1)* (π*(2*r)^2) * exp b) ≤ 1/2 := by
  let F (r : ℝ) := exp 1 * P * (π * 4 * r * ((b+2)*C+4*r) +
    (2*exp 1-1) * (π*(2*r)^2) * exp b)
  have hc : Continuous F := by unfold F; fun_prop
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, F r ≤ 1/2 :=
    (hc.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto).eventually_le_const
      (show F 0 < 1/2 by norm_num [F])
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨r,hr,hr',ht⟩ := (hpos.and (hsmall.and h)).exists
  refine ⟨r,hr,hr',le_trans (le_of_eq ?_) ht⟩
  unfold F
  field_simp
  ring

/-- **小通量下的全盘面积上界**　若 $`q\in\mathbb C,b,C>0,M\ge0`，则存在
$`0<r<1/4,L\in\mathbb R`，使对任意 $`0<\rho\le r` 和满足单侧弱式的测试函数 $`v`，
若 $`v\le b` 在 $`X\setminus B_\rho(q)` 上成立，测试函数 $`0\le\chi\le1`
在 $`X\cap\overline B_\rho(q)` 为一、在 $`X\setminus B_{2r}(q)` 为零，且
$`\int_D\nabla v\cdot\nabla\chi+2\int_Y\chi\le4\pi r^2((b+2)C/r+4)`，
则 $`\int_D e^v\le L`。 -/
theorem cap_bound_of_flux (q : ℂ) {b M C : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hC : 0 < C) :
    ∃ r L : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ r →
      ∀ v : Scalar, Test v → LowerWeak v M → (∀ x ∈ X, ρ ≤ dist x q → v x ≤ b) →
      ∀ χ : Scalar, Test χ →
        (∀ x ∈ X, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (dist x q ≤ ρ → χ x = 1) ∧ (2*r ≤ dist x q → χ x = 0)) →
        (∫ x, inner ℝ (∇ v x) (∇ χ x) ∂area) + 2 * (∫ x, χ x ∂ds) ≤
          π * (2*r)^2 * ((b+2)*C/r+4) → (∫ x, exp (v x) ∂area) ≤ L := by
  obtain ⟨P,hP,hsob⟩ := small_support_measure_le
  let Q := P * 2 * (1 + 2*M*exp 1)
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨r,hr,hr',hsmall⟩ := small_cap_radius Q C b
  let δ := π * (2*r)^2 * ((b+2)*C/r+4)
  have hd : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨hm,ha⟩ := cap_area q hr
  have hle : exp 1 * Q * (δ + (2*exp 1-1) * area.real (cap q r) * exp b) ≤ 1/2 := by
    apply le_trans _ hsmall
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by
        linarith [one_le_exp (show (0:ℝ) ≤ 1 by norm_num)])) (exp_pos _).le)) (by positivity)
  refine ⟨r,(2*exp 1-1) * area.real (cap q r) * exp b + area.real univ * exp b,hr,hr',?_⟩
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
  have hi := int_area hv.cont.rexp
  rw [← integral_add_compl hm hi]
  refine add_le_add (iteration_on hv.cont hm hQ.le hle hstep) ?_
  refine (integral_mono_ae hi.restrict (integrable_const (exp b)) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae area_mem, ae_restrict_mem hm.compl] with x hx hn
    exact exp_le_exp.mpr (hg x hx (by
      have := lt_of_not_ge (fun h ↦ hn ⟨hx, mem_closedBall.mpr h⟩)
      linarith))
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono (subset_univ _)) (exp_pos _).le

/-- **由小邻域外的统一控制推出全盘面积上界**　对任意 $`q\in\mathbb C,b>0,M\ge0`，
存在 $`0<r<1/4` 与 $`L\in\mathbb R`。若圆盘测试函数 $`v` 满足
$`\int_D \nabla v\cdot\nabla\varphi\ge -2M\int_D e^v\varphi-2\int_Y\varphi`
（对每个非负测试函数），且 $`v,|\nabla v|\le b` 在 $`X\setminus B_r(q)` 上成立，
则 $`\int_D e^v\le L`。 -/
theorem cap_bound (q : ℂ) {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    ∃ r L : ℝ, 0 < r ∧ r < 1/4 ∧ ∀ v : Scalar, Test v → LowerWeak v M →
      (∀ x ∈ X, r ≤ dist x q → v x ≤ b ∧ ‖∇ v x‖ ≤ b) → (∫ x, exp (v x) ∂area) ≤ L := by
  obtain ⟨C,hC,hcut⟩ := exists_cutoff
  obtain ⟨r,L,hr,hr',hh⟩ := cap_bound_of_flux q hb hM hC
  obtain ⟨χ,hχ,he⟩ := hcut q r hr
  refine ⟨r,L,hr,hr',?_⟩
  intro v hv hw hg
  exact hh r hr le_rfl v hv hw (fun x hx h ↦ (hg x hx h).1) χ hχ
    (fun x hx ↦ ⟨(he x hx).1,(he x hx).2.1,(he x hx).2.2.1,(he x hx).2.2.2.1⟩)
    (cap_flux hv hχ hr hC hb he (fun x hx h ↦ (hg x hx h).2))

end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.SupercriticalCut
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalFlux
public import «几何分析».Elliptic.Boundary.NegativeLiouville.WeightedIso
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Energy
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 超临界点的局部吸收估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ}

/-- **超临界点的局部通量控制**　设 $`K_n\to K<0,h_n\to h>0` 分别在闭盘、
圆周 $`C^1` 收敛，$`p\in S_1`。存在 $`a,B,H,r>0`，$`aH>B`，实数 $`C`
和 $`C^2` 平方截断 $`\eta=\chi^2`，使闭盘上 $`0\le\eta\le1` 且
$`\eta|_{X\cap\overline B_r(p)}=1`，$`\eta|_{X\setminus B_{4r}(p)}=0`，圆周上 $`\partial_\nu\eta=0`。
充分大 $`n` 时在 $`U_{4r}` 上有 $`a^2\le|K_n|\le B`，边界上 $`\eta\ne0` 处有 $`h_n\ge H`，
且 $`H J_n\le B I_n+C`，其中 $`I_n=\int_D\eta e^{u_n},J_n=\int_Y\eta e^{u_n/2}`。 -/
theorem supercritical_flux (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    ∃ (a B H r C : ℝ) (χ η : Scalar), 0 < a ∧ 0 < B ∧ 0 < H ∧ B < a*H ∧ 0 < r ∧
      ContDiff ℝ 2 χ ∧ ContDiff ℝ 2 η ∧ η = (fun x ↦ χ x ^ 2) ∧
      (∀ x ∈ X, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ Y, fderiv ℝ η x x = 0) ∧
      (∀ x ∈ X, dist x p ≤ r → η x = 1) ∧ (∀ x ∈ X, 4*r ≤ dist x p → η x = 0) ∧ ∀ᶠ n in atTop,
        (∀ x ∈ X, dist x p < 4*r → a^2 ≤ |(s n).K x| ∧ |(s n).K x| ≤ B) ∧
        (∀ x ∈ Y, η x ≠ 0 → H ≤ (s n).h x) ∧
        H * weightedLength η (s n).u ≤ B * weightedArea η (s n).u + C := by
  obtain ⟨a,B,H,r,χ,η,ha,hB,hH,hgap,hr,hχ,he,heq,hb,hn,h1,hz,hco⟩ :=
    cv.supercritical_cut hp
  obtain ⟨C,hf⟩ := cv.weighted_flux hB.le he hb hn (H := H)
    (hco.mono fun n h ↦ ⟨fun x hx hne ↦ (h.1 x hx (lt_of_not_ge fun h ↦ hne (hz x hx h))).2,h.2⟩)
  refine ⟨a,B,H,r,C,χ,η,ha,hB,hH,hgap,hr,hχ,he,heq,hb,hn,h1,hz,?_⟩
  exact (hco.and hf).mono fun _ h ↦ ⟨h.1.1,h.1.2,h.2⟩

/-- **固定内区的面积和边长比较**　设 $`s` 为圆盘弱解，$`p\in\mathbb C,r\in\mathbb R`，
$`\eta` 在闭盘连续、非负且在 $`U=X\cap B_r(p)` 上等于一，则
$`\int_U e^u\,dA\le\int_D\eta e^u\,dA` 及
$`\int_U e^{u/2}\,ds\le\int_Y\eta e^{u/2}\,ds`。 -/
theorem local_le_weighted (s : Solution) {r : ℝ} {η : Scalar} (he : ContinuousOn η X)
    (hb : ∀ x ∈ X, 0 ≤ η x) (h1 : ∀ x ∈ U p r, η x = 1) :
    s.volumeOn (U p r) ≤ weightedArea η s.u ∧
    (∫ x in U p r, exp (s.u x/2) ∂ds) ≤ weightedLength η s.u := by
  constructor
  · have hi : Integrable (fun x ↦ η x * exp (s.u x)) area := int_area (he.mul s.reg.cont.rexp)
    refine le_trans ?_ (setIntegral_le_integral (s := U p r) hi
      (area_mem.mono fun x hx ↦ mul_nonneg (hb x hx) (exp_pos _).le))
    exact le_of_eq (setIntegral_congr_fun (measU p r) fun x hx ↦ by simp [h1 x hx])
  · have hi : Integrable (fun x ↦ η x * exp (s.u x/2)) ds :=
      int_ds ((he.mono sphere_subset_closedBall).mul (s.reg.trace.div_const 2).rexp)
    refine le_trans ?_ (setIntegral_le_integral (s := U p r) hi
      (ds_mem.mono fun x hx ↦ mul_nonneg (hb x (sphere_subset_closedBall hx)) (exp_pos _).le))
    exact le_of_eq (setIntegral_congr_fun (measU p r) fun x hx ↦ by simp [h1 x hx])

/-- **通量界与负曲率等周估计的吸收**　设 $`K_n\to K<0,h_n\to h>0` 在闭盘及
圆周分别 $`C^1` 收敛，$`p\in S_1`。若对任意 $`C^2` 函数 $`\chi`（$`R>0`，在 $`X\setminus B_R(p)` 为零）和
$`a,\varepsilon>0`，只要充分大 $`n` 时在 $`X\cap B_R(p)` 有
$`a^2\le|K_n|`，就存在 $`C` 使充分大 $`n` 满足
$`(a-\varepsilon)\int_D\chi^2 e^{u_n}\le\int_Y\chi^2 e^{u_n/2}+C`，
则存在 $`r>0,L\in\mathbb R` 使充分大 $`n` 在 $`U=X\cap B_r(p)`
上的面积与边长均至多为 $`L`。 -/
theorem local_bound_of_weighted_iso (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (iso : ∀ (χ : Scalar) (R a ε : ℝ), ContDiff ℝ 2 χ → 0 < a → 0 < ε →
      0 < R → (∀ x ∈ X, R ≤ dist x p → χ x = 0) →
      (∀ᶠ n in atTop, ∀ x ∈ X, dist x p < R → a^2 ≤ |(s n).K x|) →
      ∃ C : ℝ, ∀ᶠ n in atTop,
        (a - ε) * weightedArea (fun x ↦ χ x ^ 2) (s n).u ≤
          weightedLength (fun x ↦ χ x ^ 2) (s n).u + C) :
    ∃ r L : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (s n).volumeOn (U p r) ≤ L ∧ (∫ x in U p r, exp ((s n).u x/2) ∂ds) ≤ L := by
  obtain ⟨a,B,H,r,C,χ,η,ha,hB,hH,hgap,hr,hχ,he,heq,hb,_,h1,hz,hco⟩ :=
    supercritical_flux cv hp
  subst η
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀ hH).mpr hgap)
  have htH := (div_lt_iff₀ hH).mp ht
  obtain ⟨D,hD⟩ := iso χ (4*r) a (a-t) hχ ha (sub_pos.mpr ht')
    (by positivity) (fun x hx hd ↦ sq_eq_zero_iff.mp (hz x hx hd))
    (hco.mono fun _ hn x hx hne ↦ (hn.1 x hx hne).1)
  let A := (C + H*D)/(t*H-B)
  refine ⟨r,max A ((B*A+C)/H),hr,?_⟩
  filter_upwards [hco,hD] with n hn hd
  have hfl := hn.2.2
  rw [sub_sub_cancel] at hd
  have hi : weightedArea (fun x ↦ χ x ^ 2) (s n).u ≤ A := by
    unfold A
    rw [le_div_iff₀ (sub_pos.mpr htH)]
    linarith only [mul_le_mul_of_nonneg_left hd hH.le,hfl]
  have hj : weightedLength (fun x ↦ χ x ^ 2) (s n).u ≤ (B*A+C)/H := by
    rw [le_div_iff₀ hH,mul_comm]
    exact hfl.trans (add_le_add (mul_le_mul_of_nonneg_left hi hB.le) le_rfl)
  have hloc := local_le_weighted (p := p) (r := r) (s n) he.continuous.continuousOn
    (fun x hx ↦ (hb x hx).1) (fun x hx ↦ h1 x hx.1 (mem_ball.mp hx.2).le)
  exact ⟨hloc.1.trans (hi.trans (le_max_left _ _)), hloc.2.trans (hj.trans (le_max_right _ _))⟩

/-- **存在散度下界向量场时的局部质量控制**　设 $`K_n\to K<0,h_n\to h>0` 在闭盘
及圆周分别 $`C^1` 收敛，$`p\in S_1`。若对任意 $`C^2` 函数 $`\chi`（$`R>0`，在 $`X\setminus B_R(p)` 为零）和 $`a>0`，
只要充分大 $`n` 时在 $`X\cap B_R(p)` 上有 $`a^2\le|K_n|`，就对充分大
$`n` 存在闭盘各点附近 $`C^1` 的向量场 $`V_n`，在该集合上满足
$`|V_n|\le e^{u_n/2},\mathrm{div}\,V_n\ge a e^{u_n}`，则存在 $`r>0,L\in\mathbb R`
使充分大 $`n` 在 $`U=X\cap B_r(p)` 上的面积与边长均至多为 $`L`。 -/
theorem local_bound_of_divergence (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (fields : ∀ (χ : Scalar) (R a : ℝ), ContDiff ℝ 2 χ → 0 < a →
      0 < R → (∀ x ∈ X, R ≤ dist x p → χ x = 0) →
      (∀ᶠ n in atTop, ∀ x ∈ X, dist x p < R → a^2 ≤ |(s n).K x|) →
      ∀ᶠ n in atTop, ∃ V : ℂ → ℂ, (∀ x ∈ X, ContDiffAt ℝ 1 V x) ∧
        ∀ x ∈ X, dist x p < R → ‖V x‖ ≤ exp ((s n).u x / 2) ∧
          a * exp ((s n).u x) ≤ (fderiv ℝ V x 1).re + (fderiv ℝ V x Complex.I).im) :
    ∃ r L : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (s n).volumeOn (U p r) ≤ L ∧ (∫ x in U p r, exp ((s n).u x/2) ∂ds) ≤ L := by
  apply local_bound_of_weighted_iso cv hp
  intro χ R a ε hχ ha hε hR hz hK
  obtain ⟨C,hC⟩ := weighted_iso hε χ hχ
  refine ⟨C,?_⟩
  filter_upwards [fields χ R a hχ ha hR hz hK] with n hn
  obtain ⟨V,hV,h⟩ := hn
  exact hC _ (s n).reg a V hV (fun x hx hne ↦
    h x hx (lt_of_not_ge fun hd ↦ hne (hz x hx hd)))

end GeometricAnalysis.NegativeLiouville
end

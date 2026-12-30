module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Noncoexistence
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Tilt
public import «几何分析».Elliptic.Boundary.NegativeLiouville.CompareDirichlet
public import «几何分析».Elliptic.Boundary.NegativeLiouville.ConstantIso
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 无指数假设的有限质量与无限质量爆破不共存
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian ContDiff

/-- **负曲率度量的局部加权等周界**　给定 $`a,\varepsilon,t>0`，$`t<a-\varepsilon`，
$`\chi,\phi\in C^2(\mathbb C,\mathbb R)`。若 $`\Delta\phi=0` 于开盘，
$`\phi\le0` 于闭盘，$`t\le(a-\varepsilon)e^\phi` 于 $`X\cap\{\chi\ne0\}`，
则存在 $`C` 使每个满足 $`a^2e^\phi\le |K|` 于闭盘的弱解有
$`t\int_D\chi^2 e^u\le \int_Y\chi^2e^{u/2}+C`。 -/
theorem tilted_isoperimetric {a t ε : ℝ} {χ φ : Scalar}
    (ha : 0 < a) (hε : 0 < ε) (ht : 0 < t) (ht' : t < a-ε)
    (hχ : ContDiff ℝ 2 χ) (hφ : ContDiff ℝ 2 φ) (hΔ : ∀ z ∈ ball (0:ℂ) 1, Δ φ z = 0)
    (hneg : ∀ x ∈ X, φ x ≤ 0)
    (hs : ∀ x ∈ X, χ x ≠ 0 → t ≤ (a-ε)*exp (φ x)) :
    ∃ C : ℝ, ∀ s : Solution, (∀ x ∈ X, a^2 * exp (φ x) ≤ |s.K x|) →
      t * weightedArea (fun x ↦ χ x ^ 2) s.u ≤ weightedLength (fun x ↦ χ x ^ 2) s.u + C := by
  obtain ⟨C,hiso⟩ := constant_iso hε ha χ hχ
  refine ⟨C,?_⟩
  intro s hk
  have hk' (x : ℂ) (hx : x ∈ X) : s.K x ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (hk x hx))
  have hu : Test (s.u + φ) := fun x hx ↦
    (s.reg x hx).add (hφ.contDiffAt.of_le (by decide))
  obtain ⟨w,hw,he,hl⟩ := solve_disk_metric _ hu ha
  have hc := s.compare_metric hk' ha hφ.continuous.continuousOn
    (fun _ hz ↦ ⟨hφ.contDiffAt,hΔ _ hz⟩) hk hw he
    (fun z hz ↦ ⟨(hl z hz).1.of_le (by simp),(hl z hz).2⟩)
  obtain ⟨F,_,hF,hmet⟩ := disk_development (sq_pos_of_pos ha) hl
  let η := fun x ↦ χ x^2
  have hη : ContinuousOn η X := (hχ.continuous.pow 2).continuousOn
  have hi : t * weightedArea η s.u ≤ (a-ε) * weightedArea η w := by
    rw [weightedArea,weightedArea,← integral_const_mul,← integral_const_mul]
    apply integral_mono_ae ((int_area (hη.mul s.reg.cont.rexp)).const_mul _)
      ((int_area (hη.mul hw.rexp)).const_mul _)
    filter_upwards [area_mem] with x hx
    change t * (χ x^2 * exp (s.u x)) ≤ (a-ε) * (χ x^2 * exp (w x))
    by_cases h : χ x = 0
    · simp [h]
    have h₁ := mul_le_mul_of_nonneg_right (hs x hx h)
      (show 0 ≤ χ x^2 * exp (s.u x) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hc x hx))
      (mul_nonneg (ht.trans ht').le (sq_nonneg (χ x)))
    rw [exp_add] at h₂
    linarith only [h₁,h₂]
  have hj : weightedLength η w ≤ weightedLength η s.u := by
    have hy := hη.mono (show Y ⊆ X from sphere_subset_closedBall)
    apply integral_mono_ae (int_ds (hy.mul ((hw.mono sphere_subset_closedBall).div_const 2).rexp))
      (int_ds (hy.mul (s.reg.trace.div_const 2).rexp))
    filter_upwards [ds_mem] with x hx
    change η x * exp (w x / 2) ≤ η x * exp (s.u x / 2)
    rw [he hx,Pi.add_apply]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      linarith [hneg x (sphere_subset_closedBall hx)])) (sq_nonneg (χ x))
  exact hi.trans ((hiso w hw F hF hmet).trans (add_le_add hj le_rfl))

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ}

/-- **无指数假设的超临界邻域质量界**　设圆盘弱解列满足 $`K_n\to K<0,h_n\to h>0`
分别在闭盘与圆周 $`C^1` 收敛，$`p\in S_1`。则存在 $`r>0,L\in\mathbb R`，
对充分大 $`n` 同时有 $`\int_{D\cap B_r(p)}e^{u_n}\le L` 和
$`\int_{Y\cap B_r(p)} e^{u_n/2}\le L`。 -/
theorem supercritical_local_bound (cv : Converges s K h) (hp : p ∈ S₁ s K h) :
    ∃ r L : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      (s n).volumeOn (U p r) ≤ L ∧ (∫ x in U p r, exp ((s n).u x/2) ∂ds) ≤ L := by
  obtain ⟨a,B,H,t,r,ε,C,φ,χ,η,ha,hB,hH,ht,hr,hε,hgap,ht',hφ,hχ,he,hΔ,hneg,
    heq,h1,hs,hco⟩ := comparison_parameters cv hp
  subst η
  obtain ⟨D,hD⟩ := tilted_isoperimetric ha hε ht ht' hχ hφ
    (fun z _ ↦ hΔ z) hneg (fun x hx hn ↦ hs x hx (pow_ne_zero 2 hn))
  let A := (C + H*D)/(t*H-B)
  refine ⟨r,max A ((B*A+C)/H),hr,?_⟩
  filter_upwards [hco] with n hn
  have hfl := hn.2
  have hd := hD (s n) hn.1
  have hi : weightedArea (fun x ↦ χ x ^ 2) (s n).u ≤ A := by
    unfold A
    rw [le_div_iff₀ (sub_pos.mpr hgap)]
    linarith only [mul_le_mul_of_nonneg_left hd hH.le,hfl]
  have hj : weightedLength (fun x ↦ χ x ^ 2) (s n).u ≤ (B*A+C)/H := by
    rw [le_div_iff₀ hH,mul_comm]
    exact hfl.trans (add_le_add (mul_le_mul_of_nonneg_left hi hB.le) le_rfl)
  have hloc := local_le_weighted (p := p) (r := r) (s n) he.continuous.continuousOn
    (fun x _ ↦ sq_nonneg (χ x)) (fun x hx ↦ h1 x hx.1 (mem_ball.mp hx.2))
  exact ⟨hloc.1.trans (hi.trans (le_max_left _ _)), hloc.2.trans (hj.trans (le_max_right _ _))⟩

/-- **无指数假设的有限面积与爆破集结构**　单位圆盘弱解列满足
$`-\Delta u_n=-2|K_n|e^{u_n}`，$`\partial_\nu u_n+2=2h_n e^{u_n/2}`。
若 $`K_n\to K<0,h_n\to h>0` 分别在闭盘及圆周 $`C^1` 收敛，且同一序列上
$`S_1\ne\varnothing`，则 $`\sup_n\int_D e^{u_n}<\infty`，
$`S_0=\varnothing,\ S=S_1` 且 $`S` 有限。 -/
theorem finite_area_without_index (cv : Converges s K h) (hs : (S₁ s K h).Nonempty) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  obtain ⟨p,hp⟩ := hs
  obtain ⟨r,L,hr,hL⟩ := supercritical_local_bound cv hp
  exact finite_of_local_length cv hp hr (C := L) (hL.mono fun _ h ↦ h.2)

/-- **去掉 Morse 指数条件的爆破不共存定理**　设圆盘弱解列满足
$`K_n\to K<0,h_n\to h>0` 分别在闭盘、圆周 $`C^1` 收敛，且同一序列上
$`S_1\ne\varnothing`。则 $`\sup_n\int_D e^{u_n}<\infty` 且 $`S_0=\varnothing`。 -/
theorem noncoexistence_without_index (cv : Converges s K h) (hs : (S₁ s K h).Nonempty) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧ S₀ s K h = ∅ := by
  obtain ⟨hb,he,_⟩ := finite_area_without_index cv hs
  exact ⟨hb,he⟩

end GeometricAnalysis.NegativeLiouville
end

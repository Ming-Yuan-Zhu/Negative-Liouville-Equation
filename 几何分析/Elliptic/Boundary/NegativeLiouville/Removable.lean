module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Developing
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingZeros
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingPick
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevVariation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Extraction
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Absorption
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 有限边长展开映射的缺点可去性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {q p : ℂ} {κ H c : ℝ} {v : Scalar} {F : ℂ → ℂ}

/-- **有限边长排除展开映射在缺点趋零**　若上述超临界展开满足
$`e^{v/2}\in L^1(ds)`，则存在 $`r>0`，在 $`X\cap B_r(q)\setminus\{q\}`
上有 $`c/2\le |F|`。 -/
theorem Developing.lower_near (d : Developing q κ H c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ X, z ≠ q → dist z q < r → c/2 ≤ ‖F z‖ := by
  obtain ⟨r,hr,hex⟩ := exclude_poisson_lower d.boundary (d.variation hl)
  refine ⟨r,hr,?_⟩
  intro z hz hne hd
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h|h
  · exact le_of_not_gt fun he ↦ hex z (mem_ball_zero_iff.mpr h) hd
      (developing_pick d.boundary d.radius d.small d.analytic d.disk d.circle h he.le)
  rw [d.circle z (mem_sphere_zero_iff_norm.mpr h) hne]
  exact (half_lt_self d.radius).le

/-- **有限边长给出无分支的解析延拓**　若上述超临界展开满足
$`e^{v/2}\in L^1(ds)`，则存在闭盘各点附近全纯的 $`G`，使 $`|G|<1`，
$`G'\ne0` 于闭盘，且 $`G=F` 于 $`X\setminus\{q\}` 各点附近。 -/
theorem Developing.extend (d : Developing q κ H c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds) :
    ∃ G : ℂ → ℂ, (∀ x ∈ X, AnalyticAt ℂ G x) ∧ (∀ x ∈ X, ‖G x‖ < 1) ∧
      (∀ x ∈ X, deriv G x ≠ 0) ∧ ∀ x ∈ X, x ≠ q → G =ᶠ[𝓝 x] F := by
  obtain ⟨r,hr,h⟩ := d.lower_near hl
  obtain ⟨G,hG,he⟩ := developing_extend d.boundary d.radius d.analytic d.disk d.circle hr h
  have hqX := sphere_subset_closedBall d.boundary
  have hy : ∀ x ∈ Y, x ≠ q → ‖G x‖ = c := by
    intro x hx hn
    rw [(he x (sphere_subset_closedBall hx) hn).eq_of_nhds,d.circle x hx hn]
  have hq := circle_continue d.boundary (hG q hqX).continuousAt hy
  have hb (x : ℂ) (hx : x ∈ X) : ‖G x‖ < 1 := by
    by_cases hn : x = q
    · rw [hn,hq]; exact d.small
    rw [(he x hx hn).eq_of_nhds]
    exact d.disk x hx hn
  refine ⟨G,hG,hb,?_,he⟩
  intro x hx
  by_cases hn : x = q
  · subst x
    have hnorm := mem_sphere_zero_iff_norm.mp d.boundary
    have hne : (0 : ℂ) ≠ q := by intro h; simp [← h] at hnorm
    have hcen : ‖G 0‖ < c := by
      rw [(he 0 (mem_closedBall_self zero_le_one) hne).eq_of_nhds]; exact d.center
    have hneg : -q ∈ Y := mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans hnorm)
    refine developing_deriv_ne hneg d.radius d.small (fun z hz _ ↦ hG z hz)
      (fun z hz _ ↦ hb z hz) ?_ (by simp : ‖(0 : ℂ)‖ < 1) hcen q d.boundary
      (CharZero.eq_neg_self_iff.not.mpr hne.symm)
    intro z hz _
    by_cases hh : z = q
    · rwa [hh]
    exact hy z hz hh
  rw [(he x hx hn).deriv_eq]
  exact d.immersion x hx hn

/-- **有限边长的展开度量有双侧界**　若上述超临界展开满足
$`e^{v/2}\in L^1(ds)`，则存在 $`b\in\mathbb R`，使 $`|v|\le b` 于
$`X\setminus\{q\}`。 -/
theorem Developing.bounded (d : Developing q κ H c v F)
    (hl : Integrable (fun x ↦ exp (v x / 2)) ds) :
    ∃ b : ℝ, ∀ x ∈ X, x ≠ q → |v x| ≤ b := by
  obtain ⟨G,hG,hb,hd,he⟩ := d.extend hl
  let P : Scalar := fun x ↦ 4 * ‖deriv G x‖^2 / (1-‖G x‖^2)^2 / κ
  have hk := d.pos
  have hp : ContinuousOn P X := by
    intro x hx
    have h := (hG x hx).continuousAt.norm
    have h' := (hG x hx).deriv.continuousAt.norm
    have hne : 0 < 1-‖G x‖^2 := by nlinarith [hb x hx,norm_nonneg (G x)]
    exact (((continuousAt_const.mul (h'.pow 2)).div
      ((continuousAt_const.sub (h.pow 2)).pow 2) (pow_ne_zero 2 hne.ne')).div_const
        κ).continuousWithinAt
  have hv : ContinuousOn (fun x ↦ log (P x)) X := by
    apply hp.log
    intro x hx
    have hne : 0 < 1-‖G x‖^2 := by nlinarith [hb x hx,norm_nonneg (G x)]
    have hd' := norm_pos_iff.mpr (hd x hx)
    unfold P
    positivity
  obtain ⟨b,h⟩ := ((isCompact_closedBall _ _).image_of_continuousOn hv.abs).bddAbove
  refine ⟨b,fun x hx hn ↦ ?_⟩
  have ht : P x = exp (v x) := by
    unfold P
    rw [(he x hx hn).deriv_eq,(he x hx hn).eq_of_nhds,← d.metric x hx hn]
    field_simp
  simpa only [ht,log_exp] using (show |log (P x)| ≤ b from h (mem_image_of_mem _ hx))

end GeometricAnalysis.NegativeLiouville
end

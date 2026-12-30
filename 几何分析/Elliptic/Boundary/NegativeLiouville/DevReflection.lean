module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevelopingZeros
import TauCeti.Analysis.Complex.Conformal.Removability.Circle
import Mathlib.Analysis.Complex.RemovableSingularity

set_option doc.verso true

/-!
# 常模边界值的圆周反射

记 $`D` 为单位开盘，$`X=\overline D` 且 $`Y=\partial D`。
以 $`\widetilde G` 表示闭盘上等于 $`G` 而盘外取
$`c^2/\overline{G(1/\bar z)}` 的函数，分母为零时取零。
-/

public noncomputable section
open Filter Metric Set
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.NegativeLiouville

variable {q z : ℂ} {G : ℂ → ℂ} {c : ℝ}

/-- **圆周反射在常模边界点处的连续性**　设 $`q\in\mathbb C,\ c>0` 且
$`G:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 连续，
$`z\in Y\setminus\{q\}` 满足 $`|G(z)|=c`。
则 $`\widetilde G` 在 $`z` 连续。 -/
theorem devDouble_continuousAt (hc : 0 < c) (hG : ContinuousOn G (X \ {q}))
    (hz : z ∈ Y) (hne : z ≠ q) (hy : ‖G z‖ = c) :
    ContinuousAt (devDouble c G) z := by
  let R := fun w : ℂ ↦ (conj w)⁻¹
  have hz' := mem_sphere_zero_iff_norm.mp hz
  have hp : z ≠ 0 := norm_ne_zero_iff.mp (hz'.trans_ne one_ne_zero)
  have he : R z = z := by unfold R; rw [← Complex.inv_eq_conj hz', inv_inv]
  have hR : ContinuousAt R z := Complex.continuous_conj.continuousAt.inv₀ (by simpa using hp)
  have hR' : Tendsto R (𝓝 z) (𝓝 z) := by simpa only [he] using hR.tendsto
  have hGin := (hG z ⟨mem_closedBall_zero_iff.mpr hz'.le,hne⟩).tendsto
  have hn : G z ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne hc.ne')
  have href : (c : ℂ)^2 / conj (G z) = G z := by
    symm
    rw [eq_div_iff (by simpa using hn),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hy,Complex.ofReal_pow]
  have hout : Tendsto (fun w ↦ (c : ℂ)^2 / conj (G w)) (𝓝[X \ {q}] z) (𝓝 (G z)) := by
    have hh := (tendsto_const_nhds (x := (c:ℂ)^2)).div
      (Complex.continuous_conj.continuousAt.tendsto.comp hGin) (by simpa using hn)
    rw [href] at hh
    exact hh
  change Tendsto (devDouble c G) (𝓝 z) (𝓝 (devDouble c G z))
  rw [show devDouble c G z = G z from ite_eq_left hz'.le]
  refine tendsto_def.mpr fun V hV ↦ ?_
  have h₁ := eventually_nhdsWithin_iff.mp
    (hGin.eventually (show ∀ᶠ x in 𝓝 (G z), x ∈ V from hV))
  have h₂ := eventually_nhdsWithin_iff.mp
    (hout.eventually (show ∀ᶠ x in 𝓝 (G z), x ∈ V from hV))
  filter_upwards [h₁,hR'.eventually h₂,isOpen_ne.mem_nhds hne,
    hR'.eventually (isOpen_ne.mem_nhds hne)] with w hi ho hne₁ hne₂
  change devDouble c G w ∈ V
  by_cases hw : ‖w‖ ≤ 1
  · rw [devDouble, ite_eq_left hw]
    exact hi ⟨mem_closedBall_zero_iff.mpr hw,hne₁⟩
  rw [devDouble, ite_eq_right hw]
  have hnorm : ‖R w‖ < 1 := by
    unfold R
    rw [norm_inv, Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge hw)
  exact ho ⟨mem_closedBall_zero_iff.mpr hnorm.le,hne₂⟩

/-- **去点圆周上常模的展开映射全纯延拓**　设 $`q\in Y,\ 0<c<1`。
若 $`G:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 连续，在 $`D` 中全纯，
且对所有 $`z\in Y\setminus\{q\}` 有 $`|G(z)|=c`，
则存在 $`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 的每点附近全纯，
并在 $`X\setminus\{q\}` 上满足 $`F=G`。 -/
theorem developing_reflection (hq : q ∈ Y) (hc : 0 < c) (_hc' : c < 1)
    (hG : ContinuousOn G (X \ {q})) (ha : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1))
    (hy : ∀ z ∈ Y, z ≠ q → ‖G z‖ = c) :
    ∃ F : ℂ → ℂ, (∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z) ∧ EqOn F G (X \ {q}) := by
  refine ⟨devDouble c G, ?_, fun _ hw ↦ ite_eq_left (mem_closedBall_zero_iff.mp hw.1)⟩
  have hin (w : ℂ) (hw : ‖w‖ < 1) : AnalyticAt ℂ (devDouble c G) w := by
    refine (ha w (mem_ball_zero_iff.mpr hw)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hw] with u hu
    exact (ite_eq_left hu.le).symm
  intro z hz hne
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h | h
  · exact hin _ h
  have hz' := mem_sphere_zero_iff_norm.mpr h
  let R := fun w : ℂ ↦ (conj w)⁻¹
  have hp : z ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have he : R z = z := by unfold R; rw [← Complex.inv_eq_conj h, inv_inv]
  have hR : ContinuousAt R z := Complex.continuous_conj.continuousAt.inv₀ (by simpa using hp)
  have hR' : Tendsto R (𝓝 z) (𝓝 z) := by simpa only [he] using hR.tendsto
  have hn : G z ≠ 0 := norm_ne_zero_iff.mp ((hy z hz' hne).trans_ne hc.ne')
  have hgn : ∀ᶠ u in 𝓝 z, u ∈ X \ {q} → G u ≠ 0 :=
    eventually_nhdsWithin_iff.mp ((hG z ⟨hz,hne⟩).tendsto.eventually (isOpen_ne.mem_nhds hn))
  let V := {w | ContinuousAt (devDouble c G) w ∧
    (w ∉ Y → DifferentiableAt ℂ (devDouble c G) w)}
  have hV : V ∈ 𝓝 z := by
    filter_upwards [hR'.eventually hgn,isOpen_ne.mem_nhds hne] with w hg hw
    rcases lt_trichotomy ‖w‖ 1 with hi | hb | ho
    · exact ⟨(hin _ hi).continuousAt,fun _ ↦ (hin _ hi).differentiableAt⟩
    · have hwy := mem_sphere_zero_iff_norm.mpr hb
      exact ⟨devDouble_continuousAt hc hG hwy hw (hy w hwy hw),fun H ↦ (H hwy).elim⟩
    have hr : ‖R w‖ < 1 := by
      unfold R
      rw [norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ ho
    have hrq : R w ≠ q := fun heq ↦ hr.ne (heq ▸ mem_sphere_zero_iff_norm.mp hq)
    have hrn := hg ⟨mem_closedBall_zero_iff.mpr hr.le,hrq⟩
    have hout : AnalyticAt ℂ (devDouble c G) w := by
      apply (devReflect_analytic (c := c) (norm_pos_iff.mp (zero_lt_one.trans ho))
        (ha _ (mem_ball_zero_iff.mpr hr)) hrn).congr
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt ho] with u hu
      exact (ite_eq_right hu.not_ge).symm
    exact ⟨hout.continuousAt,fun _ ↦ hout.differentiableAt⟩
  obtain ⟨Ω,hΩ,ho,hzΩ⟩ := _root_.mem_nhds_iff.mp hV
  have hcont : ContinuousOn (devDouble c G) Ω := fun _ hw ↦ (hΩ hw).1.continuousWithinAt
  have hdiff : DifferentiableOn ℂ (devDouble c G) (Ω \ sphere (0 : ℂ) 1) :=
    fun _ hw ↦ ((hΩ hw.1).2 hw.2).differentiableWithinAt
  exact (TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_diff_sphere
    ho hcont hdiff).analyticAt (ho.mem_nhds hzΩ)

end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.CircleIntegral

set_option doc.verso true

/-!
# 展开映射在边界缺点处的可去性

记 $`R(z)=1/\bar z`（$`z\ne0`），$`R(0)=0`，
$`F^\#(z)=c^2/\overline{F(R(z))}`，分母为零时取零。
$`\widetilde F` 在闭盘 $`X` 上取 $`F`，在盘外取 $`F^\#`。
-/

public noncomputable section
open Filter Metric Set
open scoped Topology ComplexConjugate
namespace GeometricAnalysis.NegativeLiouville

@[expose] def devReflect (c : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  (c : ℂ)^2 / conj (F ((conj z)⁻¹))

@[expose] def devDouble (c : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  if ‖z‖ ≤ 1 then F z else devReflect c F z

variable {q z : ℂ} {F : ℂ → ℂ} {c r : ℝ}

/-- **展开映射的反演分支全纯性**　设 $`c\in\mathbb R`，$`z\ne0`，若
$`F:\mathbb C\to\mathbb C` 在 $`R(z)` 附近全纯且 $`F(R(z))\ne0`，
则 $`F^\#` 在 $`z` 附近全纯。 -/
theorem devReflect_analytic (hz : z ≠ 0) (hf : AnalyticAt ℂ F ((conj z)⁻¹))
    (hn : F ((conj z)⁻¹) ≠ 0) : AnalyticAt ℂ (devReflect c F) z := by
  have hh : AnalyticAt ℂ (F ∘ Inv.inv) (conj z) :=
    hf.comp (analyticAt_inv (by simpa using hz))
  have hg : AnalyticAt ℂ (conj ∘ (F ∘ Inv.inv) ∘ conj) z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [Complex.continuous_conj.continuousAt.eventually
      (Complex.analyticAt_iff_eventually_differentiableAt.mp hh)] with x hx
    exact differentiableAt_conj_conj_iff.mpr hx
  exact analyticAt_const.div hg (by simpa using hn)

/-- **圆周去点后的聚点**　若 $`q\in\mathbb C`，$`z\in Y\setminus\{q\}`，
则任意包含 $`z` 的邻域均包含 $`Y\setminus\{q,z\}` 中的点。 -/
theorem frequently_mem_Y (hz : z ∈ Y) (hne : z ≠ q) :
    ∃ᶠ w in 𝓝[≠] z, w ∈ Y ∧ w ≠ q := by
  have hz' : circleMap 0 1 z.arg = z := by
    simpa only [mem_sphere_zero_iff_norm.mp hz] using circleMap_zero_norm_arg z
  have hp : z ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_ne one_ne_zero)
  have ht : Tendsto (circleMap 0 1) (𝓝[≠] z.arg) (𝓝[≠] z) := by
    have h := (hasDerivAt_circleMap 0 1 z.arg).tendsto_nhdsNE
      (mul_ne_zero (hz'.trans_ne hp) Complex.I_ne_zero)
    rwa [hz'] at h
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne))]
    with t h using ⟨circleMap_mem_sphere 0 zero_le_one t,h⟩

/-- **反演延拓保留去点闭盘上原函数的芽**　设 $`q\in\mathbb C,\ c>0`，
$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 各点附近全纯，
在 $`Y\setminus\{q\}` 上满足 $`|F|=c`。则每个 $`z\in X\setminus\{q\}`
都有邻域使得 $`\widetilde F=F` 在其中成立。 -/
theorem devDouble_agrees (hc : 0 < c) (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c) (hz : z ∈ X) (hne : z ≠ q) :
    devDouble c F =ᶠ[𝓝 z] F := by
  rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with h | h
  · filter_upwards [continuous_norm.continuousAt.eventually_lt_const h] with w hw
    exact ite_eq_left hw.le
  have hz' := mem_sphere_zero_iff_norm.mpr h
  have hp : z ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  have he : (conj z)⁻¹ = z := by rw [← Complex.inv_eq_conj h,inv_inv]
  have hn (w : ℂ) (hw : w ∈ Y) (hw' : w ≠ q) : F w ≠ 0 :=
    norm_ne_zero_iff.mp ((hy w hw hw').trans_ne hc.ne')
  have ha : AnalyticAt ℂ (devReflect c F) z :=
    devReflect_analytic hp (by rw [he]; exact hf z hz hne) (by rw [he]; exact hn z hz' hne)
  have hag : F =ᶠ[𝓝 z] devReflect c F := by
    refine ((hf z hz hne).frequently_eq_iff_eventually_eq ha).mp
      ((frequently_mem_Y hz' hne).mono ?_)
    rintro w ⟨hw,hw'⟩
    rw [devReflect,← Complex.inv_eq_conj (mem_sphere_zero_iff_norm.mp hw),inv_inv,
      eq_div_iff (by simpa using hn w hw hw'),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      hy w hw hw',Complex.ofReal_pow]
  filter_upwards [hag] with w hw
  rw [devDouble,← hw,ite_self]

/-- **去点邻域中展开映射的反演延拓有界**　设 $`q\in Y,\ c,r>0`，
$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 各点附近全纯且 $`|F|<1`，
在 $`Y\setminus\{q\}` 上满足 $`|F|=c`。若
$`|F|\ge c/2` 于 $`X\cap B_r(q)\setminus\{q\}`，
则在某个去心邻域 $`0<|z-q|<\delta` 中，
$`\widetilde F` 全纯且 $`|\widetilde F|\le\max(1,2c)`。 -/
theorem devDouble_punctured (hq : q ∈ Y) (hc : 0 < c)
    (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z) (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c) (hr : 0 < r)
    (hl : ∀ z ∈ X, z ≠ q → dist z q < r → c/2 ≤ ‖F z‖) :
    ∀ᶠ z in 𝓝[≠] q, AnalyticAt ℂ (devDouble c F) z ∧ ‖devDouble c F z‖ ≤ max 1 (2*c) := by
  let R := fun z : ℂ ↦ (conj z)⁻¹
  have hq' := mem_sphere_zero_iff_norm.mp hq
  have hp : q ≠ 0 := norm_ne_zero_iff.mp (hq'.trans_ne one_ne_zero)
  have he : R q = q := by unfold R; rw [← Complex.inv_eq_conj hq',inv_inv]
  have hcont : ContinuousAt R q := Complex.continuous_conj.continuousAt.inv₀ (by simpa using hp)
  have hnear : ∀ᶠ z in 𝓝 q, R z ∈ ball q r :=
    hcont.tendsto.eventually (isOpen_ball.mem_nhds (he.symm ▸ mem_ball_self hr))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hnear,self_mem_nhdsWithin] with z hz hne
  by_cases h : z ∈ X
  · have hag := devDouble_agrees hc hf hy h hne
    refine ⟨(hf z h hne).congr hag.symm,?_⟩
    rw [hag.self_of_nhds]
    exact (hb z h hne).le.trans (le_max_left _ _)
  have hex : 1 < ‖z‖ := lt_of_not_ge (fun hh ↦ h (mem_closedBall_zero_iff.mpr hh))
  have hnz := norm_pos_iff.mp (zero_lt_one.trans hex)
  have hnorm : ‖R z‖ < 1 := by
    rw [show R z = (conj z)⁻¹ by rfl,norm_inv,Complex.norm_conj]
    exact inv_lt_one_of_one_lt₀ hex
  have hx := mem_closedBall_zero_iff.mpr hnorm.le
  have hne' : R z ≠ q := fun heq ↦ hnorm.ne (heq ▸ hq')
  have hlow := hl _ hx hne' (mem_ball.mp hz)
  have hpos := (half_pos hc).trans_le hlow
  have hag : devDouble c F =ᶠ[𝓝 z] devReflect c F := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hex] with w hw
    exact ite_eq_right hw.not_ge
  refine ⟨(devReflect_analytic hnz (hf _ hx hne') (norm_pos_iff.mp hpos)).congr hag.symm,
    le_max_of_le_right ?_⟩
  rw [hag.self_of_nhds,devReflect,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hc.le,
    Complex.norm_conj,div_le_iff₀ hpos]
  change c^2 ≤ 2*c*‖F (R z)‖
  nlinarith

/-- **模有正下界时展开映射的边界奇点可去**　设 $`q\in Y,\ c,r>0`，
$`F:\mathbb C\to\mathbb C` 在 $`X\setminus\{q\}` 各点附近全纯且 $`|F|<1`，
在 $`Y\setminus\{q\}` 上满足 $`|F|=c`。若
$`|F|\ge c/2` 于 $`X\cap B_r(q)\setminus\{q\}`，
则存在 $`G:\mathbb C\to\mathbb C`，在整个闭盘各点附近全纯，
并在每个 $`z\in X\setminus\{q\}` 的某一邻域与 $`F` 相同。 -/
theorem developing_extend (hq : q ∈ Y) (hc : 0 < c)
    (hf : ∀ z ∈ X, z ≠ q → AnalyticAt ℂ F z) (hb : ∀ z ∈ X, z ≠ q → ‖F z‖ < 1)
    (hy : ∀ z ∈ Y, z ≠ q → ‖F z‖ = c) (hr : 0 < r)
    (hl : ∀ z ∈ X, z ≠ q → dist z q < r → c/2 ≤ ‖F z‖) :
    ∃ G : ℂ → ℂ, (∀ z ∈ X, AnalyticAt ℂ G z) ∧ ∀ z ∈ X, z ≠ q → G =ᶠ[𝓝 z] F := by
  let f := devDouble c F
  let G := Function.update f q (limUnder (𝓝[≠] q) f)
  have he (z : ℂ) (hz : z ∈ X) (hne : z ≠ q) : G =ᶠ[𝓝 z] F := by
    refine EventuallyEq.trans ?_ (devDouble_agrees hc hf hy hz hne)
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw using Function.update_of_ne hw _ _
  refine ⟨G,?_,he⟩
  intro z hz
  rcases eq_or_ne z q with rfl | h
  · let U := {w : ℂ | w ≠ z → AnalyticAt ℂ f w ∧ ‖f w‖ ≤ max 1 (2*c)}
    have hu : U ∈ 𝓝 z := eventually_nhdsWithin_iff.mp (devDouble_punctured hq hc hf hb hy hr hl)
    have hd : DifferentiableOn ℂ f (U \ {z}) :=
      fun _ hw ↦ (hw.1 hw.2).1.differentiableAt.differentiableWithinAt
    have hbound : BddAbove (norm ∘ f '' (U \ {z})) := by
      refine ⟨max 1 (2*c),?_⟩
      rintro _ ⟨w,hw,rfl⟩
      exact (hw.1 hw.2).2
    exact (Complex.differentiableOn_update_limUnder_of_bddAbove hu hd hbound).analyticAt hu
  exact (hf z hz h).congr (he z hz h).symm

end GeometricAnalysis.NegativeLiouville
end

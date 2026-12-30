module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Problem
public import Mathlib.Analysis.Complex.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison

set_option doc.verso true

/-!
# 内圆上的振荡与调和唯一性
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {f P Q : Scalar}

/-- **零边值误差的内圆一致估计**　若 $`f` 在闭盘上连续且在单位圆上为零，
则对每个 $`\varepsilon>0`，当 $`r\to1^-` 时最终对每个实数 $`t`
有 $`|f(re^{it})|\le\varepsilon`。 -/
theorem orbit_circle_small (hf : ContinuousOn f X) (he : ∀ z ∈ Y, f z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ t, |f (circleMap 0 r t)| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hf) ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (1:ℝ) hδ)] with r hr hr' hrδ
  intro t
  have h : 0 < r := hr
  have h' : r < 1 := hr'
  have hy : circleMap 0 1 t ∈ Y := circleMap_mem_sphere _ zero_le_one _
  have hx : circleMap 0 r t ∈ X :=
    closedBall_subset_closedBall h'.le (sphere_subset_closedBall (circleMap_mem_sphere _ h.le _))
  have hh := hd _ hx _ (sphere_subset_closedBall hy) (by
    rw [dist_eq_norm,circleMap_zero,circleMap_zero,← sub_mul,← Complex.ofReal_sub,
      norm_mul,Complex.norm_real,Complex.norm_exp]
    simpa [dist_eq_norm] using (mem_ball.mp hrδ))
  rw [he _ hy,dist_zero_right,Real.norm_eq_abs] at hh
  exact hh.le

/-- **调和函数的内圆振荡估计**　设实函数 $`f` 在单位开盘调和，$`0<r<1`。
若 $`\partial_t(f-P)(re^{it})=Q(re^{it})` 对所有实数 $`t` 成立，
且 $`|P|,|Q|\le\varepsilon` 于半径 $`r` 的圆，则
$`|f(z)-(f-P)(r)|\le(1+\pi)\varepsilon` 对所有 $`|z|\le r` 成立。 -/
theorem orbit_oscillation (hf : HarmonicOnNhd f (ball (0:ℂ) 1)) {ε r : ℝ}
    (hr : 0 < r) (hr' : r < 1)
    (hd : ∀ t, HasDerivAt (fun t ↦ f (circleMap 0 r t) - P (circleMap 0 r t))
      (Q (circleMap 0 r t)) t)
    (hp : ∀ t, |P (circleMap 0 r t)| ≤ ε) (hq : ∀ t, |Q (circleMap 0 r t)| ≤ ε)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) r) :
    |f z - (f (circleMap 0 r 0) - P (circleMap 0 r 0))| ≤ (1+π)*ε := by
  let C := f (circleMap 0 r 0) - P (circleMap 0 r 0)
  have hm := hf.sub (harmonicOnNhd_const C)
  have he := (abs_nonneg _).trans (hp 0)
  refine TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier (isCompact_closedBall 0 r)
    (hm.continuousOn.mono (closedBall_subset_ball hr')) ?_ ?_ hz
  · rw [interior_closedBall _ hr.ne']
    exact hm.mono (ball_subset_ball hr'.le)
  intro w hw
  rw [frontier_closedBall _ hr.ne'] at hw
  have hw' : circleMap 0 r w.arg = w := by
    rw [← mem_sphere_zero_iff_norm.mp hw,circleMap_zero_norm_arg]
  have hi := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t ↦ Q (circleMap 0 r t)) (C := ε)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ by rw [Real.norm_eq_abs];exact hq t)
    (mem_univ 0) (mem_univ w.arg)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,hw'] at hi
  have hwq := hp w.arg
  rw [hw'] at hwq
  change |f w - C| ≤ _
  have hi' : |f w - P w - C| ≤ ε*π :=
    hi.trans (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi w) he)
  rw [show f w - C = P w + (f w - P w - C) by ring]
  exact (abs_add_le _ _).trans ((add_le_add hwq hi').trans_eq (by ring))

/-- **带零迹修正的角向唯一性**　设 $`f` 在开盘调和，$`P,Q` 在闭盘连续且
在单位圆上为零。若对每个 $`0<r<1,t\in\mathbb R` 有
$`\partial_t(f-P)(re^{it})=Q(re^{it})`，则开盘上 $`f(z)=f(0)`。 -/
theorem orbit_harmonic_constant (hf : HarmonicOnNhd f (ball (0:ℂ) 1))
    (hp : ContinuousOn P X) (hq : ContinuousOn Q X)
    (hp' : ∀ z ∈ Y, P z = 0) (hq' : ∀ z ∈ Y, Q z = 0)
    (hd : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t, HasDerivAt (fun t ↦ f (circleMap 0 r t) - P (circleMap 0 r t))
      (Q (circleMap 0 r t)) t) (z : ℂ) (hz : z ∈ ball 0 1) :
    f z = f 0 := by
  by_contra hn
  have hm : 0 < |f z - f 0| := abs_pos.mpr (sub_ne_zero.mpr hn)
  let ε := |f z - f 0| / (4*(1+π))
  have he : 0 < ε := by unfold ε; positivity
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, ‖z‖ < r ∧ r < 1 :=
    Filter.Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (mem_ball_zero_iff.mp hz))) self_mem_nhdsWithin
  obtain ⟨r,⟨hrz,hr'⟩,h₁,h₂⟩ :=
    (hr.and ((orbit_circle_small hp hp' he).and (orbit_circle_small hq hq' he))).exists
  have hr₀ := lt_of_le_of_lt (norm_nonneg z) hrz
  have hu := orbit_oscillation hf hr₀ hr' (hd r ⟨hr₀,hr'⟩) h₁ h₂
    (mem_closedBall_zero_iff.mpr hrz.le)
  have hv := orbit_oscillation hf hr₀ hr' (hd r ⟨hr₀,hr'⟩) h₁ h₂
    (mem_closedBall_self hr₀.le)
  have ha : (1+π)*ε = |f z - f 0|/4 := by unfold ε; field_simp
  rw [ha,abs_le] at hu hv
  rcases abs_cases (f z - f 0) with h|h <;> linarith

end GeometricAnalysis.NegativeLiouville
end


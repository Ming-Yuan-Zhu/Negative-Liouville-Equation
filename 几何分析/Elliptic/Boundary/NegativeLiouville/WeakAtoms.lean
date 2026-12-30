module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Exterior
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option doc.verso true

/-!
# 局部曲率原子与小球质量
-/

public noncomputable section
open Metric Filter MeasureTheory Set Real
open scoped Topology
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **两种曲率质量在局部弱收敛到单点原子**

对圆盘弱解列 $`s=(K_n,h_n,u_n)`，$`p\in\mathbb C`，$`R,\alpha,\beta\in\mathbb R`，
每个闭支集包含于 $`B_R(p)` 的测试函数 $`\varphi` 均满足
$`\int_D |K_n|e^{u_n}\varphi\to\alpha\varphi(p)` 和
$`\int_{\partial D}h_ne^{u_n/2}\varphi\to\beta\varphi(p)`。 -/
@[expose] def Atoms (s : ℕ → Solution) (p : ℂ) (R α β : ℝ) : Prop :=
  ∀ φ : Scalar, Test φ → tsupport φ ⊆ ball p R →
    Tendsto (fun n ↦ ∫ x, density (s n).K (s n).u x * φ x ∂area) atTop (𝓝 (α * φ p)) ∧
    Tendsto (fun n ↦ ∫ x, lineDensity (s n).h (s n).u x * φ x ∂ds) atTop (𝓝 (β * φ p))

/-- **光滑测试下的局部原子收敛推出小球质量收敛**

设 $`\mu` 为集中于闭盘 $`X` 的复平面 Borel 测度，$`p\in\mathbb C`，
$`\gamma\in\mathbb R`，$`0<r<R`，$`f_n\in L^1(\mu;\mathbb R)` 对充分大
$`n` 几乎处处非负。若对每个测试函数 $`\varphi` 有 $`f_n\varphi\in L^1(\mu)`，
且当其闭支集包含于 $`B_R(p)` 时有 $`\int f_n\varphi\,d\mu\to\gamma\varphi(p)`，
则 $`\int_{X\cap B_r(p)} f_n\,d\mu\to\gamma`。 -/
theorem mass_of_test_atom {μ : Measure ℂ} {p : ℂ} {R r γ : ℝ} {f : ℕ → Scalar}
    (hm : ∀ᵐ x ∂μ, x ∈ X) (hi : ∀ n, Integrable (f n) μ)
    (ht : ∀ n φ, Test φ → Integrable (fun x ↦ f n x * φ x) μ)
    (hn : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hw : ∀ φ : Scalar, Test φ → tsupport φ ⊆ ball p R →
      Tendsto (fun n ↦ ∫ x, f n x * φ x ∂μ) atTop (𝓝 (γ * φ p)))
    (hr : 0 < r) (hr' : r < R) :
    Tendsto (fun n ↦ ∫ x in U p r, f n x ∂μ) atTop (𝓝 γ) := by
  obtain ⟨d,hd,hd'⟩ := exists_between hr'
  let χ : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let ψ : ContDiffBump p := ⟨r,d,hr,hd⟩
  have hχ : Test χ := fun _ _ ↦ (show ContDiff ℝ 1 χ from χ.contDiff).contDiffAt
  have hψ : Test ψ := fun _ _ ↦ (show ContDiff ℝ 1 ψ from ψ.contDiff).contDiffAt
  have hχlim := hw χ hχ (χ.tsupport_eq.subset.trans (closedBall_subset_ball hr'))
  have hψlim := hw ψ hψ (ψ.tsupport_eq.subset.trans (closedBall_subset_ball hd'))
  rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le), mul_one] at hχlim
  rw [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le), mul_one] at hψlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hχlim hψlim ?_ ?_
  · filter_upwards [hn] with n hfn
    rw [← integral_indicator (measU p r)]
    refine integral_mono_ae (ht n _ hχ) ((hi n).indicator (measU _ _)) ?_
    filter_upwards [hm,hfn] with x hx hf
    by_cases hu : x ∈ U p r
    · rw [indicator_of_mem hu]
      exact mul_le_of_le_one_right hf χ.le_one
    · have hdist : r ≤ dist x p := le_of_not_gt fun h ↦ hu ⟨hx,mem_ball.mpr h⟩
      rw [indicator_of_notMem hu, χ.zero_of_le_dist hdist, mul_zero]
  · filter_upwards [hn] with n hfn
    rw [← integral_indicator (measU p r)]
    refine integral_mono_ae ((hi n).indicator (measU _ _)) (ht n _ hψ) ?_
    filter_upwards [hfn] with x hf
    by_cases hu : x ∈ U p r
    · rw [indicator_of_mem hu, ψ.one_of_mem_closedBall (ball_subset_closedBall hu.2), mul_one]
    · rw [indicator_of_notMem hu]
      exact mul_nonneg hf ψ.nonneg

/-- **局部双原子的圆盘质量极限**

设圆盘弱解列的系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，
$`p\in\mathbb C`，$`\alpha,\beta\in\mathbb R`。若在 $`B_R(p)` 中两种曲率
质量对所有闭支集包含于该球的测试函数分别弱收敛到 $`\alpha\delta_p,\beta\delta_p`，
则对每个 $`0<r<R` 都有 $`A_n(X\cap B_r(p))\to\alpha`，
$`B_n(X\cap B_r(p))\to\beta`。 -/
theorem Atoms.masses {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {R α β : ℝ}
    (ha : Atoms s p R α β) (cv : Converges s K h) {r : ℝ} (hr : 0 < r) (hr' : r < R) :
    Tendsto (fun n ↦ (s n).A (U p r)) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ (s n).B (U p r)) atTop (𝓝 β) := by
  constructor
  · exact mass_of_test_atom (f := fun n ↦ density (s n).K (s n).u) area_mem
      (fun n ↦ int_area (s n).contA)
      (fun n _ hφ ↦ int_area ((s n).contA.mul hφ.cont))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (exp_pos _).le)
      (fun φ hφ hs ↦ (ha φ hφ hs).1) hr hr'
  · obtain ⟨c,_,hc,_,hbound⟩ := cv.bounds
    refine mass_of_test_atom (f := fun n ↦ lineDensity (s n).h (s n).u)
      (ds_mem.mono fun _ hx ↦ sphere_subset_closedBall hx)
      (fun n ↦ int_ds (s n).contB)
      (fun n _ hφ ↦ int_ds ((s n).contB.mul hφ.trace)) ?_
      (fun φ hφ hs ↦ (ha φ hφ hs).2) hr hr'
    filter_upwards [hbound] with n hn
    filter_upwards [ds_mem] with x hx
    exact mul_nonneg (hc.le.trans (hn.2 x hx).1) (exp_pos _).le

end GeometricAnalysis.NegativeLiouville
end

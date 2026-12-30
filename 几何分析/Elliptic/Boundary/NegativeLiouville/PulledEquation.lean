module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.PeakMap
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Pullback
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

set_option doc.verso true

/-!
# 自同构拉回后的弱方程及去点圆盘上的极限

记 $`m_a(z)=(z-a)/(1-\bar a z)`、$`J_a=|m'_a|` 及
$`u^a=u\circ m_a+2\log J_a`。记 $`X=\overline D` 和 $`Y=\partial D`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a : ℂ} {φ : Scalar}

/-- **圆盘自同构拉回后的完整弱方程**

给定圆盘弱解 $`s=(K,h,u)` 及 $`a\in D`，对任一测试函数 $`\varphi` 均有
$`\int_D\nabla u^a\cdot\nabla\varphi\,dA=-2\int_D|K\circ m_a|e^{u^a}\varphi\,dA
+2\int_Y((h\circ m_a)e^{u^a/2}-1)\varphi\,ds`。 -/
theorem pulled_weak (s : Solution) (ha : ‖a‖ < 1) (hφ : Test φ) :
    (∫ x, inner ℝ (∇ (pulled s a) x) (∇ φ x) ∂area) =
      -2 * (∫ x, density (s.K ∘ mob a) (pulled s a) x * φ x ∂area) +
       2 * (∫ x, (lineDensity (s.h ∘ mob a) (pulled s a) x - 1) * φ x ∂ds) := by
  have hn : ‖-a‖ < 1 := by rwa [norm_neg]
  let ψ := φ ∘ mob (-a)
  have hψ : Test ψ := hφ.mob_comp hn
  have he : (∫ x, density (s.K ∘ mob a) (pulled s a) x * φ x ∂area) =
      ∫ x, density s.K s.u x * ψ x ∂area := by
    refine Eq.trans ?_ (mob_area ha (f := fun x ↦ density s.K s.u x * ψ x)
      (s.contA.mul hψ.cont))
    apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    simp only [density, exp_pulled s ha hx, ψ, Function.comp_apply, mob_inv ha hx]
    ring
  let g := fun x ↦ (lineDensity s.h s.u x - 1) * ψ x
  have hg : ContinuousOn g Y := (s.contB.sub continuousOn_const).mul hψ.trace
  have hi : Integrable (fun x ↦ jac a x * g (mob a x)) ds :=
    int_ds ((jac_reg ha).trace.mul (hg.comp (f := mob a)
      (fun x hx ↦ (mob_reg ha x (sphere_subset_closedBall hx)).continuousAt.continuousWithinAt)
      (fun _ hx ↦ mob_Y ha hx)))
  have hj : (∫ x, (lineDensity (s.h ∘ mob a) (pulled s a) x - 1) * φ x ∂ds) =
      (∫ x, g x ∂ds) + ∫ x, (jac a x - 1) * φ x ∂ds := by
    rw [← mob_arc_continuous ha hg,
      ← integral_add hi (int_ds (f := fun x ↦ (jac a x - 1) * φ x)
        (((jac_reg ha).trace.sub continuousOn_const).mul hφ.trace))]
    apply integral_congr_ae
    filter_upwards [ds_mem] with x hx
    have hx' : x ∈ X := sphere_subset_closedBall hx
    have h : exp (pulled s a x / 2) = exp (s.u (mob a x) / 2) * jac a x := by
      rw [pulled, add_div, mul_div_cancel_left₀ _ two_ne_zero, exp_add,
        exp_log (jac_pos ha hx')]
    simp only [g, lineDensity, ψ, Function.comp_apply, mob_inv ha hx', h]
    ring
  rw [pulled_gradient s ha hφ, s.weak _ hψ, he, hj]
  unfold g ψ
  ring

open GeometricAnalysis.DiskGeometry.PID

/-- **圆盘上将梯度转移到测试函数的分部积分**

设 $`u` 为圆盘测试函数，$`\varphi:\mathbb C\to\mathbb R` 在 $`X` 各点附近为 $`C^2`。
则 $`\int_D\nabla u\cdot\nabla\varphi\,dA=\int_Y u\,\nabla\varphi\cdot x\,ds
-\int_D u\Delta\varphi\,dA`。 -/
theorem disk_transpose {u : Scalar} (hu : Test u)
    (hφ : ∀ x ∈ X, ContDiffAt ℝ 2 φ x) :
    (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
      (∫ x, u x * inner ℝ (∇ φ x) x ∂ds) - ∫ x, u x * Δ φ x ∂area := by
  have h₁ : Test φ := fun x hx ↦ (hφ x hx).of_le (by decide)
  have hc (x : ℂ) (hx : x ∈ X) : ContDiffAt ℝ 1 (∇ φ) x :=
    (hφ x hx).gradient_right (by decide)
  have hdiv (x : ℂ) : areaDiv (∇ φ) x = Δ φ x := by
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
    simp [Fin.sum_univ_two, Complex.inner, areaDiv]
  have hΔ : ContinuousOn (Δ φ) X :=
    fun x hx ↦ (hφ x hx).continuousAt_laplacian.continuousWithinAt
  have hi : Integrable (fun x ↦ inner ℝ (∇ u x) (∇ φ x)) area :=
    int_area (hu.grad.inner h₁.grad)
  have hj : Integrable (fun x ↦ u x * Δ φ x) area := int_area (hu.cont.mul hΔ)
  rw [eq_sub_iff_add_eq, add_comm, ← integral_add hj hi]
  have h := flux_general (fun x ↦ u x • ∇ φ x) (fun x hx ↦ (hu x hx).smul (hc x hx))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [area_mem] with x hx
    change _ = areaDiv (fun z ↦ u z • ∇ φ z) x
    rw [areaDiv_smul ((hu x hx).differentiableAt one_ne_zero)
      ((hc x hx).differentiableAt one_ne_zero), hdiv, inner_gradient_left]
  · apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_smul_left]

/-- **拉回方程的转置弱式**

设 $`s=(K,h,u)` 为圆盘解，$`a\in D`，$`\varphi:\mathbb C\to\mathbb R` 在
$`X` 各点附近为 $`C^2`。则
$`\int_Y u^a\,\partial_\nu\varphi\,ds-\int_D u^a\Delta\varphi\,dA
=-2\int_D|K\circ m_a|e^{u^a}\varphi\,dA
+2\int_Y((h\circ m_a)e^{u^a/2}-1)\varphi\,ds`。 -/
theorem pulled_transpose (s : Solution) (ha : ‖a‖ < 1)
    (hφ : ∀ x ∈ X, ContDiffAt ℝ 2 φ x) :
    (∫ x, pulled s a x * inner ℝ (∇ φ x) x ∂ds) -
        (∫ x, pulled s a x * Δ φ x ∂area) =
      -2 * (∫ x, density (s.K ∘ mob a) (pulled s a) x * φ x ∂area) +
       2 * (∫ x, (lineDensity (s.h ∘ mob a) (pulled s a) x - 1) * φ x ∂ds) :=
  (disk_transpose (pulled_reg s ha) hφ).symm.trans
    (pulled_weak s ha (fun x hx ↦ (hφ x hx).of_le (by decide)))

variable {p : ℂ}

/-- **闭支集避开例外点的连续权积分极限**

设有限测度 $`\mu` 几乎处处落在 $`W\subseteq X`，权函数 $`w:\mathbb C\to\mathbb R`
在 $`X` 上连续，$`p\in\mathbb C` 且 $`-p\notin\operatorname{supp}w`。
若 $`F_n` 最终可积，在 $`W\setminus\{-p\}` 上逐点收敛到 $`f`，并且对任一
$`r>0` 在 $`W\setminus B_r(-p)` 上最终一致有界，则
$`\int F_n w\,d\mu\to\int f w\,d\mu`。 -/
theorem punctured_integral_limit {μ : Measure ℂ} [IsFiniteMeasure μ] {W : Set ℂ}
    {F : ℕ → Scalar} {f w : Scalar} (hm : ∀ᵐ x ∂μ, x ∈ W) (hW : W ⊆ X)
    (hw : ContinuousOn w X) (hs : -p ∉ tsupport w)
    (hi : ∀ᶠ n in atTop, Integrable (F n) μ)
    (ht : ∀ x ∈ W, x ≠ -p → Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hb : ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ W, r ≤ dist x (-p) → |F n x| ≤ B) :
    Tendsto (fun n ↦ ∫ x, F n x * w x ∂μ) atTop (𝓝 (∫ x, f x * w x ∂μ)) := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (isClosed_tsupport w).isOpen_compl (-p) hs
  obtain ⟨B,hB⟩ := hb r hr
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hw
  have hX : ∀ᵐ x ∂μ, x ∈ X := hm.mono fun _ hx ↦ hW hx
  have hwi : Integrable w μ := by
    have h : IntegrableOn w X μ := hw.integrableOn_compact (isCompact_closedBall _ _)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hX] at h
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ |B| * |A|)
    (hi.mono fun n hn ↦ hn.aestronglyMeasurable.mul hwi.aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [hB] with n hn
    filter_upwards [hm] with x hx
    rcases lt_or_ge (dist x (-p)) r with h | h
    · rw [image_eq_zero_of_notMem_tsupport (hsub (mem_ball.mpr h)), mul_zero, norm_zero]
      positivity
    rw [norm_mul, Real.norm_eq_abs (F n x)]
    exact mul_le_mul ((hn _ hx h).trans (le_abs_self _))
      ((hA _ (hW hx)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  filter_upwards [hm] with x hx
  by_cases h : x = -p
  · subst x
    simp [image_eq_zero_of_notMem_tsupport hs]
  exact (ht x hx h).mul_const _

variable {s : ℕ → Solution} {y : ℕ → ℂ} {v K h : Scalar}

/-- **边界峰放大后非线性项的弱极限**

设圆盘解列 $`s_n` 的系数分别在闭盘与圆周 $`C^1` 收敛到 $`K<0,h>0`，
$`y_n` 是趋于 $`p` 的边界近似极大点。记 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`，
$`v_n=u_n^{a_n}`。若 $`v_n\to v` 在 $`X\setminus\{-p\}` 上逐点成立，
则对每个闭支集避开 $`-p` 的测试函数 $`\varphi`，
$`-2\int_D|K_n\circ m_{a_n}|e^{v_n}\varphi+2\int_Y((h_n\circ m_{a_n})e^{v_n/2}-1)\varphi
\to -2\int_D|K(p)|e^v\varphi+2\int_Y(h(p)e^{v/2}-1)\varphi`。 -/
theorem BoundaryPeak.rhs_limit (hy : BoundaryPeak s p y) (cv : Converges s K h)
    (ht : ∀ x ∈ X, x ≠ -p →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x)))
    (hφ : Test φ) (hs : -p ∉ tsupport φ) :
    Tendsto (fun n ↦
      -2 * (∫ x, density ((s n).K ∘ mob (peakParam s y n))
        (pulled (s n) (peakParam s y n)) x * φ x ∂area) +
       2 * (∫ x, (lineDensity ((s n).h ∘ mob (peakParam s y n))
        (pulled (s n) (peakParam s y n)) x - 1) * φ x ∂ds)) atTop
      (𝓝 (-2 * (∫ x, |K p| * exp (v x) * φ x ∂area) +
        2 * (∫ x, (h p * exp (v x / 2) - 1) * φ x ∂ds))) := by
  let a := peakParam s y
  let F := fun n ↦ density ((s n).K ∘ mob (a n)) (pulled (s n) (a n))
  let G := fun n x ↦ lineDensity ((s n).h ∘ mob (a n)) (pulled (s n) (a n)) x - 1
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  obtain ⟨c,M,hc,hM,hcoeff⟩ := cv.bounds
  have ha : ∀ᶠ n in atTop, ‖a n‖ < 1 := (hy.map_bound zero_lt_one).mono fun _ hn ↦ hn.1
  let b := fun r : ℝ ↦ 1 + 2*(log 8 + log (1+(4/r)^2))
  have hA : Tendsto (fun n ↦ ∫ x, F n x * φ x ∂area) atTop
      (𝓝 (∫ x, |K p| * exp (v x) * φ x ∂area)) := by
    refine punctured_integral_limit (f := fun x ↦ |K p| * exp (v x))
      area_mem Subset.rfl hφ.cont hs ?_ ?_ ?_
    · filter_upwards [ha] with n hn
      have hm : ContinuousOn (mob (a n)) X :=
        fun z hz ↦ (mob_reg hn z hz).continuousAt.continuousWithinAt
      have hK := (s n).regK.continuousOn.comp hm (fun _ hx ↦ mob_X hn hx)
      exact int_area (hK.abs.mul (pulled_reg _ hn).cont.rexp)
    · intro x hx he
      have hk := moving_coefficient (sphere_subset_closedBall hp) cv.regK.continuousOn cv.K0
        (hy.mob_tendsto hx he) (ha.mono fun _ hn ↦ mob_X hn hx)
      exact hk.abs.mul (ht x hx he).rexp
    · intro r hr
      refine ⟨M * exp (b r), ?_⟩
      filter_upwards [hy.map_bound hr, hcoeff] with n hn hkn
      intro x hx hd
      simp only [F, density, Function.comp_apply, abs_mul, abs_of_pos (exp_pos _), abs_abs]
      exact mul_le_mul (hkn.1 _ (mob_X hn.1 hx)).2
        (exp_le_exp.mpr (hn.2 x hx hd).2) (exp_pos _).le hM
  have hB : Tendsto (fun n ↦ ∫ x, G n x * φ x ∂ds) atTop
      (𝓝 (∫ x, (h p * exp (v x / 2) - 1) * φ x ∂ds)) := by
    refine punctured_integral_limit (f := fun x ↦ h p * exp (v x / 2) - 1)
      ds_mem sphere_subset_closedBall hφ.cont hs ?_ ?_ ?_
    · filter_upwards [ha] with n hn
      have hm : ContinuousOn (mob (a n)) Y :=
        fun z hz ↦ (mob_reg hn z (sphere_subset_closedBall hz)).continuousAt.continuousWithinAt
      have hh := (s n).conth.comp hm (fun _ hx ↦ mob_Y hn hx)
      exact int_ds ((hh.mul ((pulled_reg _ hn).trace.div_const 2).rexp).sub continuousOn_const)
    · intro x hx he
      have hx' : x ∈ X := sphere_subset_closedBall hx
      have hh := moving_coefficient hp cv.conth cv.h0
        (hy.mob_tendsto hx' he) (ha.mono fun _ hn ↦ mob_Y hn hx)
      exact (hh.mul ((ht x hx' he).div_const 2).rexp).sub_const 1
    · intro r hr
      refine ⟨M * exp (b r / 2) + |(1:ℝ)|, ?_⟩
      filter_upwards [hy.map_bound hr, hcoeff] with n hn hkn
      intro x hx hd
      have hh := hkn.2 _ (mob_Y hn.1 hx)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      change |(s n).h (mob (peakParam s y n) x) * exp (_ / 2)| ≤ _
      rw [abs_mul, abs_of_pos (hc.trans_le hh.1), abs_of_pos (exp_pos _)]
      exact mul_le_mul hh.2 (exp_le_exp.mpr
        (div_le_div_of_nonneg_right (hn.2 x (sphere_subset_closedBall hx) hd).2 zero_le_two))
        (exp_pos _).le hM
  exact (hA.const_mul _).add (hB.const_mul _)

/-- **边界峰在去点闭盘上的极限转置弱方程**

设 $`s_n=(K_n,h_n,u_n)` 为圆盘弱解列，$`K_n\to K<0` 在 $`X` 上、
$`h_n\to h>0` 在 $`Y` 上均为 $`C^1` 收敛，$`y_n` 是趋于 $`p` 的边界近似极大点。
记 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`。若对任意 $`r>0`，
$`u_n^{a_n}\to v` 在 $`X\setminus B_r(-p)` 上一致成立，则对每个在 $`X` 各点
附近为 $`C^2` 且闭支集避开 $`-p` 的 $`\varphi:\mathbb C\to\mathbb R`，
$`\int_Y v\,\partial_\nu\varphi\,ds-\int_D v\Delta\varphi\,dA
=-2\int_D |K(p)| e^v\varphi\,dA+2\int_Y(h(p)e^{v/2}-1)\varphi\,ds`。 -/
theorem BoundaryPeak.transpose_limit (hy : BoundaryPeak s p y) (cv : Converges s K h)
    (h0 : ∀ r : ℝ, 0 < r → TendstoUniformlyOn
      (fun n ↦ pulled (s n) (peakParam s y n)) v atTop (X \ ball (-p) r))
    (hφ : ∀ x ∈ X, ContDiffAt ℝ 2 φ x) (hs : -p ∉ tsupport φ) :
    (∫ x, v x * inner ℝ (∇ φ x) x ∂ds) - (∫ x, v x * Δ φ x ∂area) =
      -2 * (∫ x, |K p| * exp (v x) * φ x ∂area) +
       2 * (∫ x, (h p * exp (v x / 2) - 1) * φ x ∂ds) := by
  let a := peakParam s y
  let F := fun n ↦ pulled (s n) (a n)
  have ha : ∀ᶠ n in atTop, ‖a n‖ < 1 := (hy.map_bound zero_lt_one).mono fun _ hn ↦ hn.1
  have hf : ∀ᶠ n in atTop, Test (F n) := ha.mono fun _ hn ↦ pulled_reg _ hn
  have ht : ∀ x ∈ X, x ≠ -p → Tendsto (fun n ↦ F n x) atTop (𝓝 (v x)) := by
    intro x hx he
    exact (h0 _ (dist_pos.mpr he)).tendsto_at ⟨hx, fun h ↦ lt_irrefl _ (mem_ball.mp h)⟩
  have hb : ∀ r : ℝ, 0 < r → ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ x ∈ X, r ≤ dist x (-p) → |F n x| ≤ B := by
    intro r hr
    have hv : ContinuousOn v (X \ ball (-p) r) :=
      (h0 r hr).continuousOn (hf.mono fun _ hn ↦ hn.cont.mono sdiff_subset).frequently
    obtain ⟨B,hB⟩ :=
      ((isCompact_closedBall _ _).diff isOpen_ball).exists_bound_of_continuousOn hv
    refine ⟨B+1, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h0 r hr) 1 zero_lt_one] with n hn
    intro x hx hd
    have hx' : x ∈ X \ ball (-p) r := ⟨hx, fun h ↦ hd.not_gt (mem_ball.mp h)⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_norm_add_const_of_dist_le
      ((dist_comm _ _).le.trans (hn x hx').le)).trans (add_le_add (hB x hx') le_rfl)
  have h₁ : Test φ := fun x hx ↦ (hφ x hx).of_le (by decide)
  have hΔ : ContinuousOn (Δ φ) X :=
    fun x hx ↦ (hφ x hx).continuousAt_laplacian.continuousWithinAt
  have hA := punctured_integral_limit area_mem Subset.rfl hΔ
    (fun h ↦ hs (TauCeti.tsupport_laplacian_subset _ h))
    (hf.mono fun _ hn ↦ int_area hn.cont) ht hb
  have hν : -p ∉ tsupport (fun x ↦ inner ℝ (∇ φ x) x) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hs] with x hx
    exact (congrArg (fun z ↦ inner ℝ z x) (TauCeti.gradient_of_notMem_tsupport
      (show x ∉ tsupport φ from hx))).trans (inner_zero_left _)
  have hB : Tendsto (fun n ↦ ∫ x, F n x * inner ℝ (∇ φ x) x ∂ds) atTop
      (𝓝 (∫ x, v x * inner ℝ (∇ φ x) x ∂ds)) := by
    refine punctured_integral_limit ds_mem sphere_subset_closedBall (h₁.grad.inner continuousOn_id)
      hν (hf.mono fun _ hn ↦ int_ds hn.trace)
      (fun x hx ↦ ht _ (sphere_subset_closedBall hx)) ?_
    intro r hr
    obtain ⟨B,hB⟩ := hb r hr
    exact ⟨B, hB.mono fun _ hn x hx ↦ hn x (sphere_subset_closedBall hx)⟩
  apply tendsto_nhds_unique_of_eventuallyEq (hB.sub hA) (hy.rhs_limit cv ht h₁ hs)
  exact ha.mono fun n hn ↦ pulled_transpose (s n) hn hφ

end GeometricAnalysis.NegativeLiouville
end

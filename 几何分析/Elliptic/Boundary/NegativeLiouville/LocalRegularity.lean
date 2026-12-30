module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Energy
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Flux
public import «几何分析».DiskAnalysis.Green
import «几何分析».DiskAnalysis.DiskGeometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import Mathlib.Analysis.InnerProductSpace.Trace

set_option doc.verso true

/-!
# 负曲率方程的局部 Neumann 势分解

记 $`X=\overline D,\ Y=\partial D,\ J=(-\pi,\pi],\ \gamma(\theta)=e^{i\theta}`，
$`E=X\setminus B_r(q)`。$`dA` 和 $`ds` 分别为圆盘面积和圆周弧长。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ENNReal
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **在去掉的小球内补偿总源项**　给定 $`q\in Y,r>0,M\ge0`，存在 $`L>0`，
使对任意 $`f\in C(X),g\in C(Y)`，若 $`|f|\le M` 于 $`E`，$`|g|\le M` 于
$`Y\cap E`，则存在 $`(F,G)\in L^4(D)\times L^4(J)` 满足
$`A\|F\|_4+B\|G\|_4\le L`（$`A,B` 为圆盘 Neumann 核的面、线估计常数），
$`\int_D F\,dA+\int_JG\,d\theta=0`，
$`F=f` 在 $`D\cap E` 上几乎处处成立，$`G=g\circ\gamma` 在
$`J\cap\gamma^{-1}(E)` 上几乎处处成立。 -/
theorem local_correction {q : ℂ} {r M : ℝ} (hq : q ∈ Y) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ f g : Scalar, ContinuousOn f X → ContinuousOn g Y →
      (∀ x ∈ X, r ≤ dist x q → |f x| ≤ M) → (∀ x ∈ Y, r ≤ dist x q → |g x| ≤ M) →
      ∃ d : Data, sourceSize d ≤ L ∧ (∫ x, d.1 x ∂area) + (∫ t, d.2 t ∂arc) = 0 ∧
        (∀ᵐ x ∂area, r ≤ dist x q → d.1 x = f x) ∧
        (∀ᵐ t ∂arc, r ≤ dist (circleMap 0 1 t) q → d.2 t = g (circleMap 0 1 t)) := by
  let V := ball q r
  have hv : MeasurableSet V := measurableSet_ball
  have ha : 0 < area.real V := positive_neighborhood hq hr
  let C := M + (M * area.real univ + M * arc.real univ) / area.real V
  have hC : 0 ≤ C := by unfold C; positivity
  let A := (measureUnivNNReal area : ℝ) ^ (4 : ℝ≥0∞).toReal⁻¹ * C
  let B := (measureUnivNNReal arc : ℝ) ^ (4 : ℝ≥0∞).toReal⁻¹ * M
  let L := areaBound * A + arcMoment ^ (3/4 : ℝ) * B
  refine ⟨|L| + 1,by positivity,?_⟩
  intro f g hf hg hfb hgb
  let γ := circleMap 0 1
  have hy (t : ℝ) : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
  let f₀ := Vᶜ.indicator f
  let g₀ := (γ ⁻¹' V)ᶜ.indicator (g ∘ γ)
  have hfi : Integrable f₀ area := (int_area hf).indicator hv.compl
  have hgm : AEStronglyMeasurable g₀ arc :=
    ((hg.comp_continuous (continuous_circleMap 0 1) hy).aestronglyMeasurable).indicator
      (hv.preimage (continuous_circleMap 0 1).measurable).compl
  have hfn : ∀ᵐ x ∂area, ‖f₀ x‖ ≤ M := by
    filter_upwards [area_mem] with x hx
    by_cases h : x ∈ Vᶜ
    · rw [show f₀ x = f x from indicator_of_mem h _, Real.norm_eq_abs]
      exact hfb x hx (le_of_not_gt fun he ↦ h (mem_ball.mpr he))
    rw [show f₀ x = 0 from indicator_of_notMem h _, norm_zero]
    exact hM
  have hgn : ∀ᵐ t ∂arc, ‖g₀ t‖ ≤ M := by
    filter_upwards with t
    by_cases h : t ∈ (γ ⁻¹' V)ᶜ
    · rw [show g₀ t = g (γ t) from indicator_of_mem h _, Real.norm_eq_abs]
      exact hgb _ (hy t) (le_of_not_gt fun he ↦ h (mem_ball.mpr he))
    rw [show g₀ t = 0 from indicator_of_notMem h _, norm_zero]
    exact hM
  let c := ((∫ x, f₀ x ∂area) + ∫ t, g₀ t ∂arc) / area.real V
  have hc : M + ‖c‖ ≤ C := by
    unfold C c
    rw [norm_div,Real.norm_of_nonneg ha.le]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (norm_integral_le_of_norm_le_const hfn)
        (norm_integral_le_of_norm_le_const hgn))) ha.le)
  let f₁ := V.indicator (fun _ : ℂ ↦ c)
  have hi : Integrable f₁ area := (integrable_const _).indicator hv
  have hn : ∀ᵐ x ∂area, ‖f₀ x - f₁ x‖ ≤ C := by
    filter_upwards [hfn] with x hx
    refine (norm_sub_le _ _).trans ((add_le_add hx ?_).trans hc)
    by_cases h : x ∈ V
    · rw [show f₁ x = c from indicator_of_mem h _]
    rw [show f₁ x = 0 from indicator_of_notMem h _, norm_zero]
    exact norm_nonneg _
  have hF : MemLp (fun x ↦ f₀ x - f₁ x) 4 area :=
    MemLp.of_bound (hfi.sub hi).aestronglyMeasurable C hn
  have hG : MemLp g₀ 4 arc := MemLp.of_bound hgm M hgn
  let d : Data := (hF.toLp _,hG.toLp _)
  have hd : (d.1 : Scalar) =ᵐ[area] fun x ↦ f₀ x - f₁ x := hF.coeFn_toLp
  have he : (d.2 : ℝ → ℝ) =ᵐ[arc] g₀ := hG.coeFn_toLp
  refine ⟨d,?_,?_,?_,?_⟩
  · refine le_trans (b := L) ?_ ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
    refine add_le_add (mul_le_mul_of_nonneg_left (show ‖d.1‖ ≤ A from ?_) area_source.nonneg)
      (mul_le_mul_of_nonneg_left (show ‖d.2‖ ≤ B from ?_) arc_source.nonneg)
    · exact Lp.norm_le_of_ae_bound hC ((hd.and hn).mono fun x h ↦ by rw [h.1]; exact h.2)
    · exact Lp.norm_le_of_ae_bound hM ((he.and hgn).mono fun x h ↦ by rw [h.1]; exact h.2)
  · rw [integral_congr_ae hd,integral_congr_ae he,integral_sub hfi hi]
    unfold f₁
    rw [integral_indicator hv,setIntegral_const,smul_eq_mul,show area.real V * c = _ from
      mul_div_cancel₀ _ ha.ne']
    ring
  · filter_upwards [hd] with x hx
    intro hx'
    have hh : x ∉ V := fun h ↦ hx'.not_gt (mem_ball.mp h)
    rw [hx,show f₀ x = f x from indicator_of_mem (mem_compl hh) _,
      show f₁ x = 0 from indicator_of_notMem hh _, sub_zero]
  · filter_upwards [he] with t ht
    intro ht'
    have hh : t ∈ (γ ⁻¹' V)ᶜ := fun h ↦ ht'.not_gt (mem_ball.mp h)
    rw [ht]
    exact indicator_of_mem hh _

open GeometricAnalysis.DiskGeometry.PID

/-- **对法向导数为零的测试函数分部积分**　对任意圆盘测试函数 $`u` 和
$`\varphi\in C^2(\mathbb C,\mathbb R)`，若 $`\partial_\nu\varphi=0` 于 $`Y`，
则 $`\int_Du\Delta\varphi\,dA+\int_D\nabla u\cdot\nabla\varphi\,dA=0`。 -/
theorem local_green {u φ : Scalar} (hu : Test u) (hφ : ContDiff ℝ 2 φ)
    (hn : ∀ x ∈ Y, fderiv ℝ φ x x = 0) :
    (∫ x, u x * Δ φ x ∂area) + (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) = 0 := by
  have h₁ : Test φ := fun _ _ ↦ hφ.contDiffAt.of_le (by decide)
  have hc (x : ℂ) : ContDiffAt ℝ 1 (∇ φ) x :=
    hφ.contDiffAt.gradient_right (by decide)
  have hdiv (x : ℂ) : areaDiv (∇ φ) x = Δ φ x := by
    rw [TauCeti.laplacian_eq_trace_fderiv_gradient,
      LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
    simp [Fin.sum_univ_two, Complex.inner, areaDiv]
  rw [← integral_add (f := fun x ↦ u x * Δ φ x)
    (int_area (hu.cont.mul hφ.continuous_laplacian.continuousOn))
    (int_area (hu.grad.inner h₁.grad))]
  refine Eq.trans ?_ (area_divergence (V := fun x ↦ u x • ∇ φ x)
    (fun x hx ↦ (hu x (mem_closedBall_zero_iff.mpr hx)).smul (hc x)) ?_)
  · refine integral_congr_ae ?_
    filter_upwards [area_mem] with x hx
    rw [areaDiv_smul ((hu x hx).differentiableAt one_ne_zero)
      ((hc x).differentiableAt one_ne_zero),hdiv,inner_gradient_left]
  · intro x hx
    rw [real_inner_smul_left,inner_gradient_left,hn x (mem_sphere_zero_iff_norm.mpr hx),mul_zero]

/-- **局部消源及势的统一 Hölder 界**　给定 $`q\in Y,r>0,M\ge0`，
存在 $`C>0`，对每个圆盘测试函数 $`u` 和 $`f\in C(X),g\in C(Y)`，
若对任意圆盘测试函数 $`\varphi` 有
$`\int_D\nabla u\cdot\nabla\varphi\,dA=\int_D f\varphi\,dA+\int_Y g\varphi\,ds`，
且 $`|f|\le M` 于 $`E`，$`|g|\le M` 于 $`Y\cap E`，则存在 $`P\in C(X)`，
使对一切 $`x,y\in X` 有 $`|P(x)|\le C` 及 $`|P(x)-P(y)|\le C\sqrt{|x-y|}`。
对每个在 $`X\cap B_r(q)` 消失且在 $`Y` 上法向导数为零的
$`\varphi\in C^2(\mathbb C,\mathbb R)`，均有 $`\int_D (u-P)\Delta\varphi\,dA=0`。 -/
theorem local_potential {q : ℂ} {r M : ℝ} (hq : q ∈ Y) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u f g : Scalar, Test u → ContinuousOn f X → ContinuousOn g Y →
      (∀ φ : Scalar, Test φ → (∫ x, inner ℝ (∇ u x) (∇ φ x) ∂area) =
        (∫ x, f x * φ x ∂area) + ∫ x, g x * φ x ∂ds) →
      (∀ x ∈ X, r ≤ dist x q → |f x| ≤ M) → (∀ x ∈ Y, r ≤ dist x q → |g x| ≤ M) →
      ∃ P : Scalar, ContinuousOn P X ∧ (∀ x ∈ X, |P x| ≤ C) ∧
        (∀ x ∈ X, ∀ y ∈ X, dist (P x) (P y) ≤ C * √(dist x y)) ∧
        ∀ φ : Scalar, ContDiff ℝ 2 φ → (∀ x ∈ X, dist x q < r → φ x = 0) →
          (∀ x ∈ Y, fderiv ℝ φ x x = 0) → (∫ x, (u x - P x) * Δ φ x ∂area) = 0 := by
  obtain ⟨L,hL,hcorr⟩ := local_correction hq hr hM
  refine ⟨4 / π * L,by positivity,?_⟩
  intro u f g hu hf hg hw hfb hgb
  obtain ⟨d,hd,hzero,h₁,h₂⟩ := hcorr f g hf hg hfb hgb
  let P := diskExtension (TC d)
  have hc : ContinuousOn P X := continuousOn_diskExtension _
  refine ⟨P,hc,?_,?_,?_⟩
  · intro x _
    change |T d (diskValue x)| ≤ _
    rw [← Real.norm_eq_abs]
    refine ((T d).norm_coe_le_norm _).trans ((T_norm_le _).trans ?_)
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) pi_pos.le) hL.le)
  · intro x hx y hy
    have he : dist (diskValue x) (diskValue y) = dist x y := by
      rw [Subtype.dist_eq, diskValue_eq (mem_closedBall_zero_iff.mp hx),
        diskValue_eq (mem_closedBall_zero_iff.mp hy)]
    refine (T_holder d (diskValue x) (diskValue y)).trans ?_
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
      (by positivity)
  intro φ hφ hz hn
  have htest : Test φ := fun _ _ ↦ hφ.contDiffAt.of_le (by decide)
  have hu' := local_green hu hφ hn
  rw [hw φ htest] at hu'
  have htc := TC_test (u := d) (q := TC d) (c := 0) (by rw [map_zero,zero_add]) hφ
  rw [hzero,mul_zero] at htc
  have harea : (∫ x, d.1 x * φ x + P x * Δ φ x ∂area) =
      (∫ x, f x * φ x ∂area) + (∫ x, P x * Δ φ x ∂area) := by
    rw [← integral_add (f := fun x ↦ f x * φ x) (g := fun x ↦ P x * Δ φ x)
      (int_area (hf.mul htest.cont)) (int_area (hc.mul hφ.continuous_laplacian.continuousOn))]
    refine integral_congr_ae ?_
    filter_upwards [area_mem,h₁] with x hx h
    rcases lt_or_ge (dist x q) r with he | he
    · rw [hz x hx he, mul_zero, mul_zero]
    rw [h he]
  let γ := circleMap 0 1
  have harc : (∫ t, d.2 t * φ (γ t) - P (γ t) * fderiv ℝ φ (γ t) (γ t) ∂arc) =
      (∫ x, g x * φ x ∂ds) := by
    rw [ds, integral_map (f := fun x ↦ g x * φ x) (continuous_circleMap 0 1).aemeasurable
      (int_ds (hg.mul htest.trace)).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [h₂] with t ht
    have hy : γ t ∈ Y := circleMap_mem_sphere 0 zero_le_one t
    change _ = g (γ t) * φ (γ t)
    rw [hn _ hy, mul_zero, sub_zero]
    rcases lt_or_ge (dist (γ t) q) r with he | he
    · rw [hz _ (sphere_subset_closedBall hy) he,mul_zero,mul_zero]
    exact congrArg (· * φ (γ t)) (ht he)
  change (∫ x, d.1 x * φ x + P x * Δ φ x ∂area) +
    (∫ t, d.2 t * φ (γ t) - P (γ t) * fderiv ℝ φ (γ t) (γ t) ∂arc) = 0 at htc
  rw [harea,harc] at htc
  simp_rw [sub_mul]
  rw [integral_sub (f := fun x ↦ u x * Δ φ x) (g := fun x ↦ P x * Δ φ x)
    (int_area (hu.cont.mul hφ.continuous_laplacian.continuousOn))
    (int_area (hc.mul hφ.continuous_laplacian.continuousOn))]
  linarith only [hu',htc]

end GeometricAnalysis.NegativeLiouville
end

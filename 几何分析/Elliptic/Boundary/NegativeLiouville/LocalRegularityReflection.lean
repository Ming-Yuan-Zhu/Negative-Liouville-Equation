module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LocalRegularity
public import TauCeti.Geometry.Euclidean.Inversion
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian

set_option doc.verso true

/-!
# 局部 Neumann 调和余项的圆周反演延拓

记 $`\iota(x)=x/|x|^2`（$`x\ne0`），$`\iota(0)=0`。
反演延拓用映射 $`F` 给出，闭盘内取恒等映射，盘外取 $`\iota`。
对测试函数 $`\varphi`，记 $`\varphi^*(x)=\varphi(\iota(x))`（$`x\ne0`），
$`\varphi^*(0)=0`。
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace EuclideanGeometry
open scoped Topology Gradient Laplacian Distributions
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

@[expose] def foldDisk (x : ℂ) := if dist x 0 ≤ 1 then x else inversion 0 1 x

@[expose] def reflectTest (φ : Scalar) : Scalar := Function.update (φ ∘ inversion 0 1) 0 0

/-- **反演延拓的取值与连续性**　映射 $`F:\mathbb C\to X` 连续，在 $`X` 上为恒等，
且对任意 $`x\in X` 有 $`F(\iota(x))=x`。 -/
theorem foldDisk_spec :
    Continuous foldDisk ∧ (∀ x, foldDisk x ∈ X) ∧
      ∀ x ∈ X, foldDisk x = x ∧ foldDisk (inversion 0 1 x) = x := by
  refine ⟨(TauCeti.lipschitzWith_one_ite_inversion (0 : ℂ) zero_le_one).continuous,?_,?_⟩
  · intro x
    unfold foldDisk
    split_ifs with hx
    · exact hx
    rw [mem_closedBall_zero_iff,norm_inversion_zero_one]
    exact (inv_lt_one_of_one_lt₀ (by simpa using not_le.mp hx)).le
  intro x hx
  refine ⟨ite_eq_left hx,?_⟩
  by_cases h : x = 0
  · simp [h,foldDisk]
  rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with he | he
  · rw [inversion_of_mem_sphere (mem_sphere_zero_iff_norm.mpr he)]
    exact ite_eq_left hx
  have hn : 1 < dist (inversion 0 1 x) 0 := by
    rw [dist_zero_right,norm_inversion_zero_one]
    exact (one_lt_inv₀ (norm_pos_iff.mpr h)).mpr he
  rw [foldDisk, ite_eq_right hn.not_ge, inversion_inversion 0 one_ne_zero]

/-- **反演测试函数的正则性与拉普拉斯变换**　对任意
$`\varphi\in C_c^2(\mathbb C,\mathbb R)`，有 $`\varphi^*\in C^2(\mathbb C,\mathbb R)`，
$`\partial_\nu(\varphi+\varphi^*)=0` 于 $`Y`，且对所有 $`x\ne0` 有
$`\Delta\varphi^*(x)=|\det D\iota(x)|\Delta\varphi(\iota(x))`。 -/
theorem reflectTest_spec {φ : Scalar} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ) :
    ContDiff ℝ 2 (reflectTest φ) ∧ (∀ x ∈ Y, fderiv ℝ (φ + reflectTest φ) x x = 0) ∧
      ∀ x : ℂ, x ≠ 0 → Δ (reflectTest φ) x =
        |(fderiv ℝ (inversion (0 : ℂ) 1) x).det| * Δ φ (inversion 0 1 x) := by
  have he {x : ℂ} (hx : x ≠ 0) : reflectTest φ =ᶠ[𝓝 x] φ ∘ inversion 0 1 := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Function.update_of_ne hy _ _
  have hc : ContDiff ℝ 2 (reflectTest φ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst x
      have h : ∀ᶠ x in 𝓝[≠] (0:ℂ), inversion 0 1 x ∉ tsupport φ :=
        tendsto_inversion_nhdsNE_center_cobounded one_ne_zero
          (Bornology.isBounded_def.mp hs.isCompact.isBounded)
      refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.mp h] with y hy
      by_cases h0 : y = 0
      · simp [reflectTest,h0]
      rw [(he h0).self_of_nhds, Function.comp_apply]
      exact image_eq_zero_of_notMem_tsupport (hy h0)
    exact (hφ.contDiffAt.comp x (contDiffAt_inversion hx)).congr_of_eventuallyEq (he hx)
  refine ⟨hc,?_,?_⟩
  · intro x hx
    have hn := mem_sphere_zero_iff_norm.mp hx
    have hne : x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
    rw [fderiv_add (hφ.differentiable (by decide) x) (hc.differentiable (by decide) x),
      (he hne).fderiv_eq, fderiv_comp x (hφ.differentiable (by decide) _)
        ((contDiffAt_inversion (n := 2) hne).differentiableAt (by decide)),
      inversion_of_mem_sphere hx, fderiv_inversion]
    simp [hn,Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  intro x hx
  have hk : φ ∘ inversion 0 1 = TauCeti.kelvinTransform φ := by
    ext y
    simp [TauCeti.kelvinTransform_apply,Complex.finrank_real_complex]
  rw [(laplacian_congr_nhds (he hx)).self_of_nhds,hk,
    TauCeti.laplacian_kelvinTransform hx hφ.contDiffAt, ContinuousLinearMap.det,
    det_fderiv_inversion, Complex.finrank_real_complex,dist_zero_right,abs_neg]
  rw [abs_of_nonneg (by positivity), smul_eq_mul, one_div,inv_pow,
    show -(↑(2:ℕ):ℝ) - 2 = -(↑(4:ℕ) : ℝ) by norm_num,
    Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]

/-- **反演的盘外面积代换**　对任意 $`g:\mathbb C\to\mathbb R`，
$`\int_{\mathbb C\setminus X}g\,dA=\int_D|\det D\iota|\,g\circ\iota\,dA`，
其中积分按 Lean 的全定义约定。 -/
theorem outside_integral (g : Scalar) :
    (∫ x in Xᶜ, g x) =
      ∫ x, |(fderiv ℝ (inversion (0 : ℂ) 1) x).det| * g (inversion 0 1 x) ∂area := by
  let V := ball (0:ℂ) 1 \ {0}
  have hv : MeasurableSet V := measurableSet_ball.diff (measurableSet_singleton _)
  have he : inversion 0 1 '' V = Xᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [mem_compl_iff, X, mem_closedBall_zero_iff, not_le,norm_inversion_zero_one]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hy.2)).mpr (mem_ball_zero_iff.mp hy.1)
    intro hx
    have hx' : 1 < ‖x‖ := lt_of_not_ge (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))
    refine ⟨inversion 0 1 x,⟨?_,?_⟩,inversion_inversion 0 one_ne_zero x⟩
    · rw [mem_ball_zero_iff,norm_inversion_zero_one]
      exact inv_lt_one_of_one_lt₀ hx'
    exact fun h ↦ (norm_pos_iff.mp (zero_lt_one.trans hx'))
      ((inversion_eq_center one_ne_zero).mp h)
  have hd (x : ℂ) (hx : x ∈ V) : HasFDerivWithinAt (inversion 0 1)
      (fderiv ℝ (inversion (0:ℂ) 1) x) V x :=
    ((contDiffAt_inversion (n := 2) (show x ≠ 0 from hx.2)).differentiableAt
      (by decide)).hasFDerivAt.hasFDerivWithinAt
  have hae : V =ᵐ[volume] ball (0:ℂ) 1 := by
    filter_upwards [volume.ae_ne (0:ℂ)] with x hx
    simp [V,hx]
  rw [← he,integral_image_eq_integral_abs_det_fderiv_smul volume hv hd
    (inversion_injective 0 one_ne_zero).injOn, setIntegral_congr_set hae]
  rfl

/-- **拉普拉斯配对在圆周反演下的合并**　若 $`H\in C(X)`，
$`\varphi\in C_c^2(\mathbb C,\mathbb R)`，则
$`\int_{\mathbb C}\Delta\varphi(x)H(F(x))\,dA=\int_D H\Delta(\varphi+\varphi^*)\,dA`。 -/
theorem reflect_pair {H φ : Scalar} (hh : ContinuousOn H X) (hφ : ContDiff ℝ 2 φ)
    (hs : HasCompactSupport φ) :
    (∫ x, Δ φ x • (H ∘ foldDisk) x) = ∫ x, H x * Δ (φ + reflectTest φ) x ∂area := by
  obtain ⟨hc,hX,hf⟩ := foldDisk_spec
  obtain ⟨ht,_,hΔ⟩ := reflectTest_spec hφ hs
  have hi : Integrable (fun x ↦ Δ φ x • (H ∘ foldDisk) x) :=
    (hφ.continuous_laplacian.mul (hh.comp_continuous hc hX)).integrable_of_hasCompactSupport
      hs.laplacian.mul_right
  rw [← integral_add_compl (s := X) measurableSet_closedBall hi,
    setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball (0 : ℂ) 1),outside_integral]
  have hi₁ : Integrable (fun x ↦ H x * Δ φ x) area :=
    int_area (hh.mul hφ.continuous_laplacian.continuousOn)
  have hi₂ : Integrable (fun x ↦ H x * Δ (reflectTest φ) x) area :=
    int_area (hh.mul ht.continuous_laplacian.continuousOn)
  refine Eq.trans (b := (∫ x, H x * Δ φ x ∂area) +
    (∫ x, H x * Δ (reflectTest φ) x ∂area)) ?_ ?_
  · congr 1
    · refine integral_congr_ae ?_
      filter_upwards [area_mem] with x hx
      rw [Function.comp_apply, (hf x hx).1, smul_eq_mul,mul_comm]
    refine integral_congr_ae ?_
    filter_upwards [area_mem, ae_restrict_of_ae (volume.ae_ne (0 : ℂ))] with x hx hn
    rw [Function.comp_apply,(hf x hx).2,hΔ x hn,smul_eq_mul]
    ring
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [hφ.contDiffAt.laplacian_add ht.contDiffAt,mul_add]

/-- **局部齐次 Neumann 条件给出调和反演延拓**　设 $`H\in C(X)`，
$`q\in\mathbb C,r\in\mathbb R`。若对一切在 $`X\cap B_r(q)` 消失且在
$`Y` 上法向导数为零的 $`\varphi\in C^2(\mathbb C,\mathbb R)`，
有 $`\int_D H\Delta\varphi\,dA=0`，
则 $`H\circ F` 在开集 $`\{x:|F(x)-q|>r\}` 上调和。 -/
theorem reflect_harmonic {H : Scalar} {q : ℂ} {r : ℝ} (hh : ContinuousOn H X)
    (hw : ∀ φ : Scalar, ContDiff ℝ 2 φ → (∀ x ∈ X, dist x q < r → φ x = 0) →
      (∀ x ∈ Y, fderiv ℝ φ x x = 0) → (∫ x, H x * Δ φ x ∂area) = 0) :
    HarmonicOnNhd (H ∘ foldDisk) {x | r < dist (foldDisk x) q} := by
  obtain ⟨hc,hX,hf⟩ := foldDisk_spec
  have hH := hh.comp_continuous hc hX
  let Ω : TopologicalSpace.Opens ℂ :=
    ⟨{x | r < dist (foldDisk x) q},isOpen_lt continuous_const (hc.dist continuous_const)⟩
  refine (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := Ω)
    hH.continuousOn).mpr (TauCeti.weaklyHarmonicOn_iff.mpr
      ⟨hH.locallyIntegrable.locallyIntegrableOn _,?_⟩)
  intro φ
  have hφ : ContDiff ℝ 2 (φ : Scalar) := φ.contDiff.of_le (by simp)
  obtain ⟨h₁,h₂,_⟩ := reflectTest_spec hφ φ.hasCompactSupport
  rw [reflect_pair hh hφ φ.hasCompactSupport]
  refine hw _ (hφ.add h₁) ?_ h₂
  intro x hx hd
  have hz (y : ℂ) (he : foldDisk y = x) : φ y = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hs ↦ ?_
    have h : r < dist (foldDisk y) q := φ.tsupport_subset hs
    exact hd.not_ge (he ▸ h.le)
  rw [Pi.add_apply,hz _ (hf x hx).1,zero_add]
  by_cases h : x = 0
  · simp [reflectTest,h]
  rw [reflectTest,Function.update_of_ne h]
  exact hz _ (hf x hx).2

end GeometricAnalysis.NegativeLiouville
end

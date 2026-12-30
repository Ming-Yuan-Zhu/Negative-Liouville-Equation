module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OrbitContinuation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CoefficientExtension
import TauCeti.Analysis.Calculus.TangentCone.Basic

set_option doc.verso true

/-!
# 负曲率圆盘的非零绕数存在定理
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K H h : Scalar}

/-- **非零绕数的光滑调和代表**　设 $`K` 在闭盘附近为 $`C^1`，圆周上的
$`h` 光滑且 $`h>\sqrt{|K|}`。若 $`H` 在盘内调和，在闭盘连续且迹为 $`h`，
$`\nabla\Phi_{K,H}` 的边界绕数非零，则存在全平面光滑的 $`V`，在盘内调和，
迹为 $`h`，且 $`\nabla\Phi_{K,V}=\nabla\Phi_{K,H}` 于圆周。 -/
theorem harmonic_winding_smooth_rep (hK : Test K)
    (hreg : ContDiff ℝ ∞ (h ∘ circleMap 0 1)) (hh : ∀ x ∈ Y, √|K x| < h x)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ V : Scalar, ContDiff ℝ ∞ V ∧ HarmonicContOnCl V (ball (0:ℂ) 1) ∧
      EqOn h V Y ∧ EqOn (∇ (Phi K V)) (∇ (Phi K H)) Y := by
  obtain ⟨V,hV,hv,he'⟩ := harmonic_extension_global hreg
  refine ⟨V,hV,hv,he',?_⟩
  have h₀ := harmonic_extension_unique hv hhar (he'.symm.trans he)
  have heq : EqOn (Phi K V) (Phi K H) X := by
    intro z hz
    simp only [Phi,h₀ hz]
  intro z hz
  have hz' := sphere_subset_closedBall hz
  have hU := TauCeti.uniqueDiffOn_closedBall (0:ℂ) zero_lt_one z hz'
  have ht : DifferentiableAt ℝ (Phi K H) z := by
    by_contra hn
    exact (boundaryWinding_regular hw).2 z hz (gradient_eq_zero_of_not_differentiableAt hn)
  have hp : 0 < (V z)^2 + K z := by
    have hs := pow_lt_pow_left₀ (hh z hz) (sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [sq_sqrt (abs_nonneg _),he' hz] at hs
    linarith [neg_le_abs (K z)]
  have h₁ := smooth_Phi (hV.contDiffAt.of_le (by simp)) (hK z hz') hp
  have hd := fderivWithin_congr' (𝕜 := ℝ) heq hz'
  rw [(h₁.differentiableAt one_ne_zero).fderivWithin hU,ht.fderivWithin hU] at hd
  simp only [gradient,hd]

/-- **给定调和延拓时的存在性**　设 $`D=B_1(0)\subset\mathbb C`，
$`K` 在闭盘附近光滑且严格负，$`h` 在圆周上光滑且逐点满足 $`h>\sqrt{|K|}`。
令 $`H` 为 $`h` 在盘内的调和延拓，连续到闭盘，在圆周附近取
$`\Phi=H+\sqrt{H^2+K}`。若 $`\nabla\Phi` 在圆周上的向量环路连续、
无零点且绕原点的绕数非零，则存在系数恰为 $`K,h` 的弱解
$`u\in C^1(\overline D)\cap C^\infty(D)`，逐点满足
$`-\Delta u=2Ke^u` 于 $`D` 且 $`\partial_\nu u+2=2he^{u/2}` 于圆周。 -/
theorem exists_solution_of_harmonic_winding (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x)
    (hreg : ContDiff ℝ ∞ (h ∘ circleMap 0 1)) (hk : ∀ x ∈ X, K x < 0)
    (hh : ∀ x ∈ Y, √|K x| < h x)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (he : EqOn h H Y)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧
      (∀ z ∈ ball 0 1, ContDiffAt ℝ ∞ s.u z ∧ -Δ s.u z = 2 * K z * exp (s.u z)) ∧
      (∀ z ∈ Y, fderiv ℝ s.u z z + 2 = 2 * h z * exp (s.u z / 2)) := by
  let h₁ : Test K := fun z hz ↦ (hK z hz).of_le (by simp)
  obtain ⟨U,hU,hu,heU,hgrad⟩ := harmonic_winding_smooth_rep h₁ hreg hh hhar he hw
  have hw' := (boundaryWinding_congr hgrad).trans_ne hw
  have hca : (5/4:ℝ) < 2 := by norm_num
  have hac : (2:ℝ) < 2*(5/4) := by norm_num
  obtain ⟨V,G,hV,hG,hv,heV,_,_,_,_,_,⟨r₀,hr₀,hr⟩,hc,_⟩ :=
    unit_base_reduction hK hreg hk hh (fun _ _ ↦ hU.contDiffAt.of_le (by simp)) hu heU hw'
  let h₂ : Test V := fun _ _ ↦ hV.contDiffAt.of_le (by simp)
  let h₃ : Test G := fun z hz ↦ (hG z hz).of_le (by simp)
  obtain ⟨ρ,hρ,C,hC,hb⟩ := exists_orbit_tube hca hac h₁ h₃ h₂ hc r₀ hr₀
  have hρ' : ρ ∈ Ioo (0:ℝ) 1 := ⟨hr₀.1.trans hρ.1,hρ.2⟩
  obtain ⟨w,hfix⟩ := orbit_continuation hca hac h₁ h₃ h₂ hv hρ'
    ((hr ρ hρ).trans_ne hw') hC
    (fun t ht w hf ↦ hb t ht w (subset_closure ⟨t,ht,hf⟩) hf)
  exact general_solution_at_one h₁ h₃ h₂
    (fun z hz ↦ (hK z (ball_subset_closedBall hz)).contDiffWithinAt)
    (fun z hz ↦ (hk z (ball_subset_closedBall hz)).le) heV hfix

/-- 圆周数据在盘内的调和延拓。只使用它在闭盘上的值。 -/
@[expose] def harmonicLift (h : Scalar) : Scalar :=
  Classical.epsilon fun H : Scalar ↦ HarmonicContOnCl H (ball 0 1) ∧ EqOn h H Y

/-- 任意连续到闭盘的调和延拓与所选代表在闭盘上一致。 -/
theorem harmonicLift_eqOn (hhar : HarmonicContOnCl H (ball 0 1)) (he : EqOn h H Y) :
    EqOn (harmonicLift h) H X := by
  have hex : ∃ G : Scalar, HarmonicContOnCl G (ball 0 1) ∧ EqOn h G Y := ⟨H, hhar, he⟩
  have hG := Classical.epsilon_spec hex
  exact harmonic_extension_unique hG.1 hhar (hG.2.symm.trans he)

/-- 边界势梯度的绕数。取闭盘内导数，保留法向分量并排除盘外取值的影响。
沿用 boundaryWinding 的约定，边界场不连续或有零点时绕数取零。 -/
@[expose] def curvatureWinding (K h : Scalar) : ℤ :=
  boundaryWinding (gradientWithin (Phi K (harmonicLift h)) X)

/-- 用任意一阶光滑代表计算同一个绕数。 -/
theorem curvatureWinding_eq {F : Scalar}
    (eF : EqOn F K X) (hF : Test F) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball 0 1)) (eh : EqOn h H Y)
    (hh : ∀ z ∈ Y, √|K z| < h z) :
    curvatureWinding K h = boundaryWinding (∇ (Phi F H)) := by
  have he : EqOn (Phi K (harmonicLift h)) (Phi F H) X := by
    intro z hz
    simp only [Phi, harmonicLift_eqOn hhar eh hz, eF hz]
  apply boundaryWinding_congr
  intro z hz
  have hx := sphere_subset_closedBall hz
  have hp : 0 < (H z)^2 + F z := by
    rw [← eh hz, eF hx]
    have hs := pow_lt_pow_left₀ (hh z hz) (sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    rw [sq_sqrt (abs_nonneg _)] at hs
    linarith [neg_le_abs (K z)]
  have hd := (smooth_Phi (hH z hx) (hF z hx) hp).differentiableAt one_ne_zero
  have hu := TauCeti.uniqueDiffOn_closedBall (0 : ℂ) zero_lt_one z hx
  rw [gradientWithin, gradient, fderivWithin_congr' he hx, hd.fderivWithin hu]

/-- 弱解已含闭盘一阶正则性。经典解还要求开盘内光滑，方程和外法向条件逐点成立。 -/
@[expose] def Solution.IsClassical (s : Solution) : Prop :=
  (∀ z ∈ ball 0 1, ContDiffAt ℝ ∞ s.u z ∧ -Δ s.u z = 2 * s.K z * exp (s.u z)) ∧
  (∀ z ∈ Y, fderiv ℝ s.u z z + 2 = 2 * s.h z * exp (s.u z / 2))

/-- **定理一：非零绕数下的存在性**　若高斯曲率在闭盘上光滑且严格负，
测地曲率在圆周上光滑，曲率比逐点大于一，边界势的梯度绕数非零，
则存在具有给定两种曲率的经典解。 -/
theorem exists_solution_of_winding
    (hK : ContDiffOn ℝ ∞ K X) (hh : ContDiff ℝ ∞ (h ∘ circleMap 0 1))
    (hneg : ∀ z ∈ X, K z < 0) (hgap : ∀ z ∈ Y, 1 < ratio K h z)
    (hw : curvatureWinding K h ≠ 0) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧ s.IsClassical := by
  obtain ⟨F, hF, eF⟩ := extend_disk_smooth hK
  obtain ⟨V, hV, hhar, eh⟩ := harmonic_extension_global hh
  have hg : ∀ z ∈ Y, √|K z| < h z := by
    intro z hz
    have hp := sqrt_pos.mpr (abs_pos.mpr (hneg z (sphere_subset_closedBall hz)).ne)
    simpa only [one_mul] using (lt_div_iff₀ hp).mp (hgap z hz)
  rw [curvatureWinding_eq eF (fun _ _ ↦ hF.contDiffAt.of_le (by simp))
    (fun _ _ ↦ hV.contDiffAt.of_le (by simp)) hhar eh hg] at hw
  obtain ⟨s, hs, sh, hi, hb⟩ := exists_solution_of_harmonic_winding
    (fun _ _ ↦ hF.contDiffAt) hh (fun z hz ↦ (eF hz).trans_lt (hneg z hz))
    (fun z hz ↦ by rw [eF (sphere_subset_closedBall hz)]; exact hg z hz) hhar eh hw
  have es : EqOn K s.K X := by rw [hs]; exact eF.symm
  refine ⟨s.withK es, rfl, sh, ?_, ?_⟩
  · intro z hz
    change ContDiffAt ℝ ∞ s.u z ∧ -Δ s.u z = 2 * K z * exp (s.u z)
    simpa only [eF (ball_subset_closedBall hz)] using hi z hz
  · intro z hz
    change fderiv ℝ s.u z z + 2 = 2 * s.h z * exp (s.u z / 2)
    rw [sh]
    exact hb z hz

end GeometricAnalysis.NegativeLiouville
end

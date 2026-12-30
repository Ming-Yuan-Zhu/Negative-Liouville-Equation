module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Operator
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option doc.verso true

/-!
# 负曲率方程的紧线性化

取 $`C=C(\overline D,\mathbb R)`，$`P` 为圆周均值，$`J` 为常值嵌入，
$`M` 为总源量除以 $`2\pi`，$`T_C` 为归一化 Neumann 积分算子，
$`\gamma(\theta)=e^{i\theta}`。以下导数均针对未知函数。
-/

public noncomputable section
open MeasureTheory Filter Real
open scoped ContDiff
open GeometricAnalysis.DiskTools GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **连续函数代数中指数的点值**　任取 $`f\in C,x\in\overline D`，
$`(\exp_C f)(x)=\exp(f(x))`。 -/
theorem curvature_exp_apply (f : DiskFunction) (x : DiskPoint) :
    NormedSpace.exp f x = exp (f x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (ContinuousMap.evalCLM ℝ x).continuous f

/-- **内部源在连续函数空间中的严格微分**　对 $`k,w\in C`，函数
$`u\mapsto-2|k|e^u` 在 $`w` 处严格可微，导数将 $`v\in C` 映到
$`-2|k|e^w v`。 -/
theorem curvatureAreaSource_derivative (k w : DiskFunction) :
    ∃ A : DiskFunction →L[ℝ] DiskFunction,
      HasStrictFDerivAt (fun u ↦ curvatureAreaSource (k,u)) A w ∧
      ∀ (v : DiskFunction) (x : DiskPoint), A v x = -2 * ((|k x| * exp (w x)) * v x) := by
  have h := (hasStrictFDerivAt_exp (𝕂 := ℝ) (x := w)).const_smul ((-2:ℝ) • |k|)
  refine ⟨_,h.congr_of_eventuallyEq (Eventually.of_forall ?_),?_⟩
  · intro u
    ext x
    change ((-2:ℝ) * |k x|) * (NormedSpace.exp u x) = -2 * |k x| * exp (u x)
    rw [curvature_exp_apply]
  intro v x
  change ((-2:ℝ) * |k x|) * (NormedSpace.exp w x * v x) = _
  rw [curvature_exp_apply]
  ring

/-- **边界源在连续函数空间中的严格微分**　对 $`b,w\in C`，函数
$`u\mapsto2(be^{u/2}-1)` 在 $`w` 处严格可微，导数将 $`v\in C` 映到
$`b e^{w/2} v`。 -/
theorem curvatureLineSource_derivative (b w : DiskFunction) :
    ∃ B : DiskFunction →L[ℝ] DiskFunction,
      HasStrictFDerivAt (fun u ↦ curvatureLineSource (b,u)) B w ∧
      ∀ (v : DiskFunction) (x : DiskPoint), B v x = (b x * exp (w x / 2)) * v x := by
  have h₀ := (hasStrictFDerivAt_exp (𝕂 := ℝ)).comp w
    ((hasStrictFDerivAt_id (𝕜 := ℝ) w).const_smul (1/2 : ℝ))
  have h := ((h₀.const_smul b).sub_const 1).const_smul (2:ℝ)
  refine ⟨_,h.congr_of_eventuallyEq (Eventually.of_forall ?_),?_⟩
  · intro u
    ext x
    change 2 * (b x * NormedSpace.exp ((1/2:ℝ) • u) x - 1) = 2 * (b x * exp (u x / 2) - 1)
    rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
  intro v x
  change 2 * (b x * (NormedSpace.exp ((1/2:ℝ) • w) x * ((1/2:ℝ) * v x))) = _
  rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
  ring

/-- **双源的严格 Fréchet 微分**　对 $`k,b,w\in C`，曲率源映射
$`N(k,b,\cdot):C\to L^4(D)\times L^4((-\pi,\pi])` 在 $`w` 处严格可微。
每个 $`v\in C` 对应 $`d=DN(k,b,w)[v]` 的两分量几乎处处分别为
$`-2|k|e^wv` 与 $`(be^{w/2}v)\circ\gamma`。 -/
theorem curvatureSource_strictDerivative (k b w : DiskFunction) :
    ∃ D : DiskFunction →L[ℝ] Data,
      HasStrictFDerivAt (curvatureSource k b) D w ∧
      ∀ v : DiskFunction, let d := D v
        (d.1 =ᵐ[area] (fun z ↦ -2 * ((|diskExtension k z| * exp (diskExtension w z)) *
          diskExtension v z))) ∧
        (d.2 =ᵐ[arc] (fun t ↦ (diskExtension b (circleMap 0 1 t) *
          exp (diskExtension w (circleMap 0 1 t) / 2)) * diskExtension v (circleMap 0 1 t))) := by
  obtain ⟨A,hA,ha⟩ := curvatureAreaSource_derivative k w
  obtain ⟨B,hB,hb⟩ := curvatureLineSource_derivative b w
  have hf := (diskSourceLp area_source).hasStrictFDerivAt.comp w hA
  have hg := (diskSourceLp arc_source).hasStrictFDerivAt.comp w hB
  refine ⟨_,hf.prodMk hg,?_⟩
  intro v
  refine ⟨(diskSourceLp_apply area_source (A v)).trans ?_,
    (diskSourceLp_apply arc_source (B v)).trans ?_⟩
  · exact Eventually.of_forall fun z ↦ ha v (diskValue z)
  exact Eventually.of_forall fun t ↦ hb v (diskValue (circleMap 0 1 t))

/-- **曲率紧算子的严格 Fréchet 微分**　对 $`k,b,w\in C`，
$`\mathcal T(k,b,\cdot)` 在 $`w` 处的严格导数 $`L` 为紧算子。每个 $`v\in C`
都有 $`Lv=J(Pv+Md)+T_Cd`，其中双源 $`d` 的分量几乎处处分别为
$`-2|k|e^wv` 和 $`(be^{w/2}v)\circ\gamma`。 -/
theorem curvatureOperator_strictDerivative (k b w : DiskFunction) :
    ∃ L : DiskFunction →L[ℝ] DiskFunction,
      HasStrictFDerivAt (curvatureOperator k b) L w ∧ IsCompactOperator L ∧
      ∀ v : DiskFunction, ∃ d : Data,
        L v = constantDisk (boundaryMean v + totalSource d) + TC d ∧
        (d.1 =ᵐ[area] (fun z ↦ -2 * ((|diskExtension k z| * exp (diskExtension w z)) *
          diskExtension v z))) ∧
        (d.2 =ᵐ[arc] (fun t ↦ (diskExtension b (circleMap 0 1 t) *
          exp (diskExtension w (circleMap 0 1 t) / 2)) * diskExtension v (circleMap 0 1 t))) := by
  obtain ⟨D,hD,hd⟩ := curvatureSource_strictDerivative k b w
  let B := boundaryMean + totalSource ∘L D
  have hB := boundaryMean.hasStrictFDerivAt.add (totalSource.hasStrictFDerivAt.comp w hD)
  refine ⟨constantDisk ∘L B + TC ∘L D,
    (constantDisk.hasStrictFDerivAt.comp w hB).add (TC.hasStrictFDerivAt.comp w hD),
    ((isCompactOperator_of_locallyCompactSpace_rng constantDisk).comp_clm B).add
      (TC_compact.comp_clm D),fun v ↦ ⟨D v,rfl,hd v⟩⟩

/-- **曲率算子的导数及其不动向量的源项表示**　对 $`k,b,w\in C`，存在紧算子
$`L=D\mathcal T(k,b,w)`。若 $`v\in C` 满足 $`Lv=v`，则存在双源 $`d`，
几乎处处分别为 $`-2|k|e^wv` 和 $`(be^{w/2}v)\circ\gamma`，使
$`Md=0,\ v=J(Pv)+T_Cd`。 -/
theorem curvatureOperator_derivative (k b w : DiskFunction) :
    ∃ L : DiskFunction →L[ℝ] DiskFunction,
      HasFDerivAt (curvatureOperator k b) L w ∧ IsCompactOperator L ∧
      ∀ v : DiskFunction, L v = v → ∃ d : Data,
        totalSource d = 0 ∧ v = constantDisk (boundaryMean v) + TC d ∧
        (d.1 =ᵐ[area] (fun z ↦ -2 * ((|diskExtension k z| * exp (diskExtension w z)) *
          diskExtension v z))) ∧
        (d.2 =ᵐ[arc] (fun t ↦ (diskExtension b (circleMap 0 1 t) *
          exp (diskExtension w (circleMap 0 1 t) / 2)) * diskExtension v (circleMap 0 1 t))) := by
  obtain ⟨L,hL,hc,hd⟩ := curvatureOperator_strictDerivative k b w
  refine ⟨L,hL.hasFDerivAt,hc,?_⟩
  intro v hv
  obtain ⟨d,he,hf,hg⟩ := hd v
  rw [hv] at he
  have hm := congrArg boundaryMean he.symm
  rw [map_add,boundaryMean_constant,boundaryMean_TC,add_zero,add_eq_left] at hm
  rw [hm,add_zero] at he
  exact ⟨d,hm,he,hf,hg⟩

/-- **固定系数时的曲率算子光滑性**　任取 $`k,b\in C`，
映射 $`w\mapsto\mathcal T(k,b,w)` 在 $`C` 上为 $`C^\infty`。 -/
theorem curvatureOperator_contDiff (k b : DiskFunction) :
    ContDiff ℝ ∞ (curvatureOperator k b) := by
  have he : ContDiff ℝ ∞ (NormedSpace.exp : DiskFunction → DiskFunction) :=
    contDiff_iff_contDiffAt.mpr fun w ↦ (NormedSpace.exp_analytic w).contDiffAt
  have hf : ContDiff ℝ ∞ (fun w ↦ curvatureAreaSource (k,w)) := by
    have heq : (fun w ↦ curvatureAreaSource (k,w)) =
        (fun w ↦ ((-2:ℝ) • |k|) * NormedSpace.exp w) := by
      funext w
      ext x
      change -2 * |k x| * exp (w x) = ((-2:ℝ) * |k x|) * (NormedSpace.exp w x)
      rw [curvature_exp_apply]
    rw [heq]
    exact contDiff_const.mul he
  have hg : ContDiff ℝ ∞ (fun w ↦ curvatureLineSource (b,w)) := by
    have heq : (fun w ↦ curvatureLineSource (b,w)) =
        (fun w : DiskFunction ↦ (2:ℝ) • (b * NormedSpace.exp ((1/2:ℝ) • w) - 1)) := by
      funext w
      ext x
      change 2 * (b x * exp (w x / 2) - 1) = 2 * (b x * NormedSpace.exp ((1/2:ℝ) • w) x - 1)
      rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
    rw [heq]
    exact ((contDiff_const.mul (he.comp (contDiff_id.const_smul (1/2:ℝ)))).sub
      contDiff_const).const_smul _
  have hN : ContDiff ℝ ∞ (curvatureSource k b) :=
    ((diskSourceLp area_source).contDiff.comp hf).prodMk
      ((diskSourceLp arc_source).contDiff.comp hg)
  exact (constantDisk.contDiff.comp (boundaryMean.contDiff.add
    (totalSource.contDiff.comp hN))).add (TC.contDiff.comp hN)

/-- **曲率算子在任意基点连续可微**　任取 $`k,b,w\in C`，
映射 $`\mathcal T(k,b,\cdot)` 在 $`w` 处为 $`C^1`。 -/
theorem curvatureOperator_smooth (k b w : DiskFunction) :
    ContDiffAt ℝ 1 (curvatureOperator k b) w :=
  (curvatureOperator_contDiff k b).contDiffAt.of_le (by simp)

end GeometricAnalysis.NegativeLiouville
end


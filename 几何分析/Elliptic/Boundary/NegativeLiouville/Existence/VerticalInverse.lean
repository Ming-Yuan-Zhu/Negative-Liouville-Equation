module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.VerticalFredholm
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.TiltResidual
import «几何分析».DiskAnalysis.Auxiliary

set_option doc.verso true

/-!
# 常数据轨道上的横向同构和一阶响应
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K G H : Scalar} {c a : ℝ} {x : ℂ} {u : DiskFunction}
local notation "𝓔" => DiskFunction × ℂ

/-- **轨道上增广残差的横向同构**　设 $`c<a<2c`，$`K,G,H` 在闭盘附近为
$`C^1`，$`H` 在盘内调和。给定 $`x\in D`，$`u=U_x` 于闭盘，令
$`D=DR(0,u,0)`，$`A(v,b)=D(0,v,b)`。则 $`I-A` 紧，$`A` 有有界逆，
且 $`(A^{-1}D(1,0,0))_2=(a-c)M(x)/a`。 -/
theorem tilt_invertible (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hx : ‖x‖ < 1)
    (hu : EqOn (diskExtension u) (orbitProfile c a x) X) :
    let D := fderiv ℝ (tiltResidual c a (restrictTest hK) (restrictTest hG) (restrictTest hH))
      (0,u,0)
    let A := verticalPart D
    IsCompactOperator (ContinuousLinearMap.id ℝ 𝓔 - A) ∧ A.IsInvertible ∧
      (A.inverse (D (1,0))).2 = ((a-c)/a) • initialVector c a K G H x := by
  intro D A
  have hfix := (initial_fixed_iff hca hac hK hG hH u).mpr ⟨x,hx,hu⟩
  obtain ⟨L,J,hL,hJ,hcomp,hker,_⟩ := initial_operator_kernel hca hac hK hG hH hfix
  obtain ⟨d,hparam,_⟩ := curvatureOperator_diskPath_variation hca hac
    (restrictTest hK) (restrictTest hG) (restrictTest hH) u
  obtain ⟨T,hT,hde⟩ := tiltOperator_derivative hca hac hparam hL.hasFDerivAt
  have he (v : DiskFunction) (b : ℂ) : A (v,b) =
      (v - (L v + tiltLift u b), fderiv ℝ orbitGauge u v) := by
    change D (0,v,b) = _
    dsimp only [D]
    rw [tiltResidual_derivative hca hac,hT.hasFDerivAt.fderiv,hde,zero_smul,zero_add]
  have hc := vertical_compact (A := A) (B := tiltLift u) hcomp
    (fun v b ↦ congrArg Prod.fst (he v b))
  have hrel {r : ℝ} {v : DiskFunction} {b : ℂ} (hd : D (r,v,b) = 0) :
      b = (-((a-c)/a)*r) • initialVector c a K G H x := by
    dsimp only [D] at hd
    rw [tiltResidual_derivative hca hac] at hd
    apply tilt_compatibility hca hac hK hG hH hhar hx hu (v := v)
    exact (sub_eq_zero.mp (congrArg Prod.fst hd)).symm
  have hi : A.IsInvertible := by
    apply GeometricAnalysis.DiskTools.invertible_of_compact_defect A hc
    rintro ⟨v,b⟩ hv
    have hb := hrel (r := 0) (v := v) (b := b) hv
    rw [mul_zero,zero_smul] at hb
    subst b
    rw [he,map_zero,add_zero] at hv
    have hl : L v = v := (sub_eq_zero.mp (congrArg Prod.fst hv)).symm
    have hj : J v = 0 := (orbitGauge_deriv hJ v).mp (congrArg Prod.snd hv)
    have hz : v = 0 := (hker 0).unique ⟨hl,hj⟩ ⟨map_zero _,map_zero _⟩
    rw [hz]; rfl
  refine ⟨hc,hi,?_⟩
  let w := A.inverse (D (1,0))
  have hh := hrel (r := 1) (v := -w.1) (b := -w.2) (vertical_response hi)
  rw [mul_one,neg_smul,neg_inj] at hh
  exact hh

end GeometricAnalysis.NegativeLiouville
end


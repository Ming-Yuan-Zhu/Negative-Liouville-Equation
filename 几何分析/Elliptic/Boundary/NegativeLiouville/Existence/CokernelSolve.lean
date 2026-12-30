module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelPair

set_option doc.verso true

/-!
# 增广线性化的像约束
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {K G H : Scalar} {c a : ℝ} {x : ℂ} {u v : DiskFunction}

/-- **增广曲率算子的一阶相容条件**　取 $`c<a<2c`，$`K,G,H` 在闭盘附近为
$`C^1`，$`H` 在盘内调和。若 $`x\in D,u=U_x` 于闭盘，且
$`D\widetilde T(0,u,0)[r,v,b]=v`，则
$`b=-r(a-c)M(x)/a`。 -/
theorem tilt_compatibility (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hx : ‖x‖ < 1)
    (hu : EqOn (diskExtension u) (orbitProfile c a x) X)
    {r : ℝ} {b : ℂ}
    (hv : fderiv ℝ (tiltOperator c a (restrictTest hK) (restrictTest hG) (restrictTest hH))
      (0,u,0) (r,v,b) = v) :
    b = (-((a-c)/a)*r) • initialVector c a K G H x := by
  obtain ⟨s,hk,hh,hs,hB,hA⟩ := initial_solution hca hac hx
  have hu' : EqOn (diskExtension u) s.u X := by rw [hs]; exact hu
  let k := diskPathK c a (restrictTest hK) (restrictTest hG) 0
  let h := diskPathH c (restrictTest hH) 0
  obtain ⟨hk',hh'⟩ := diskPath_eqOn (restrictTest_on hK) (restrictTest_on hG)
    (restrictTest_on hH) c a 0
  rw [(path_endpoints c a K H G).1] at hk'
  rw [(path_endpoints c a K H G).2.1] at hh'
  obtain ⟨L,hL,_,hd⟩ := curvatureOperator_strictDerivative k h u
  obtain ⟨e,hD,he₁,he₂⟩ := curvatureOperator_diskPath_variation hca hac
    (restrictTest hK) (restrictTest hG) (restrictTest hH) u
  obtain ⟨A,hA',ha⟩ := tiltOperator_derivative hca hac hD hL.hasFDerivAt
  obtain ⟨d,hd',hd₁,hd₂⟩ := hd v
  obtain ⟨f,hf,hf₁,hf₂⟩ := tiltLift_source u b
  let l := r • e + d + f
  have hl : v = constantDisk (boundaryMean v + totalSource l) + TC l := by
    rw [hA'.hasFDerivAt.fderiv,ha,hd',hf] at hv
    refine hv.symm.trans ?_
    simp only [l,map_add,map_smul,smul_add]
    abel
  have hm := congrArg boundaryMean hl.symm
  rw [map_add,boundaryMean_constant,boundaryMean_TC,add_zero,add_eq_left] at hm
  rw [hm,add_zero] at hl
  let F := fun z ↦ r * (K z - (a^2-2*a*c) - G z)
  let Q := fun z ↦ r * (H z - c) + linearTrace b z
  have hF : Test F := fun z hz ↦
    contDiffAt_const.mul (((hK z hz).sub contDiffAt_const).sub (hG z hz))
  have hQ : Test Q := fun z hz ↦
    (contDiffAt_const.mul ((hH z hz).sub contDiffAt_const)).add (linearTrace_test b z hz)
  have hY : EqOn s.h (fun _ ↦ c) Y := by rw [hh]; exact fun _ _ ↦ rfl
  apply cokernel_moment hca hac hK hG hH hhar hx s hB hA
  intro w
  obtain ⟨Z,hZ,hI,hN,hW⟩ := s.kw_jacobi hca hac hk hY w
  apply source_moment_split hK hG hH s a c r b w
  apply kw_source_pair s.reg hF hQ hZ w hW
  refine cokernel_test s hca hac hk hY hm hl hF hQ ?_ ?_ Z hZ hI hN
  · change (r • e.1 + d.1 + f.1) =ᵐ[area] _
    filter_upwards [area_mem,Lp.coeFn_add (r • e.1 + d.1) f.1,
      Lp.coeFn_add (r • e.1) d.1,Lp.coeFn_smul r e.1,he₁,hd₁,hf₁] with z hz h₁ h₂ h₃ he hd hf
    have hn : a^2 - 2*a*c < 0 := by
      nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hac)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h₁ h₂ h₃ hf
    simp only [h₁,h₂,h₃,he,hd,hf,k,hk' hz,abs_of_neg hn,hu' hz,restrictTest_on hK hz,
      restrictTest_on hG hz,F]
    ring
  · change (r • e.2 + d.2 + f.2) =ᵐ[arc] _
    filter_upwards [Lp.coeFn_add (r • e.2 + d.2) f.2,
      Lp.coeFn_add (r • e.2) d.2,Lp.coeFn_smul r e.2,he₂,hd₂,hf₂] with t h₁ h₂ h₃ he hd hf
    have hz : circleMap 0 1 t ∈ X := sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one _)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h₁ h₂ h₃
    simp only [h₁,h₂,h₃,he,hd,hf,h,hh' hz,hu' hz,restrictTest_on hH hz,Q]
    ring

end GeometricAnalysis.NegativeLiouville
end


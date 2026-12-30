module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearRegular
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearSlice
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearOperator
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.SliceBound

set_option doc.verso true

/-!
# 曲率算子在常系数轨道上的横向估计
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c : ℝ} {k b u : DiskFunction}

/-- **曲率算子导数在四点归一化下无核**　设 $`c<a<2c`，$`k=a^2-2ac` 在闭盘、
$`b=c` 在圆周，$`u\in C(X)` 满足 $`T(u)=u`，其中 $`T=\mathcal T(k,b,\cdot)`。
则 $`T,P` 在 $`u` 处严格可微，$`L=DT(u)` 为紧算子，且
$`Lv=v,DP(u)v=0` 对 $`v\in C(X)` 仅有零解。 -/
theorem constant_derivative_slice (hca : c < a) (hac : a < 2*c)
    (hk : EqOn (diskExtension k) (fun _ ↦ a^2-2*a*c) X)
    (hh : EqOn (diskExtension b) (fun _ ↦ c) Y)
    (hu : curvatureOperator k b u = u) :
    ∃ (L : DiskFunction →L[ℝ] DiskFunction) (J : DiskFunction →L[ℝ] (ℝ × ℝ)),
      HasStrictFDerivAt (curvatureOperator k b) L u ∧ HasStrictFDerivAt orbitSlice J u ∧
      IsCompactOperator L ∧ ∀ v, L v = v → J v = 0 → v = 0 := by
  obtain ⟨L,hL,hc,hv⟩ := curvatureOperator_derivative k b u
  obtain ⟨L',hL',_⟩ := curvatureOperator_strictDerivative k b u
  obtain ⟨J,hJ,hj⟩ := orbitSlice_derivative u
  have hll := hL'.hasFDerivAt.unique hL
  subst L'
  refine ⟨L,J,hL',hJ,hc,?_⟩
  intro v hl hz
  obtain ⟨s,hk',hh',he⟩ := solution_of_fixed
    (K := fun _ ↦ a^2-2*a*c) (H := fun _ ↦ c) (h := fun _ ↦ c)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ rfl) hk hh hu
  have hhy : EqOn s.h (fun _ ↦ c) Y := fun z _ ↦ congrFun hh' z
  have ha : 0 < a := by linarith
  have hn : a^2-2*a*c < 0 := by nlinarith [mul_pos ha (sub_pos.mpr hac)]
  have heq := s.classical (by rw [hk'];exact contDiffOn_const)
    (by rw [hk'];exact fun _ _ ↦ hn.le) (fun _ _ ↦ contDiffAt_const) hhy
  let A := fun z ↦ (2*a*c-a^2) * exp (s.u z)
  let B := fun z ↦ c * exp (s.u z / 2)
  have hA : Test A := fun z h ↦ contDiffAt_const.mul (s.reg _ h).exp
  have hB : Test B := fun z h ↦ contDiffAt_const.mul ((s.reg _ h).div_const 2).exp
  obtain ⟨d,hd,hd',hf,hg⟩ := hv v hl
  have hf' : d.1 =ᵐ[area] (fun z ↦ -2 * (A z * diskExtension v z)) := by
    filter_upwards [hf,area_mem] with z h hz
    unfold A
    rw [h,hk hz,abs_of_neg hn,neg_sub,he hz]
  have hg' : d.2 =ᵐ[arc] (fun t ↦ B (circleMap 0 1 t) * diskExtension v (circleMap 0 1 t)) := by
    filter_upwards [hg] with t h
    have hy := circleMap_mem_sphere (0:ℂ) zero_le_one t
    unfold B
    rw [h,hh hy,he (sphere_subset_closedBall hy)]
  obtain ⟨ψ,hψ,hw,hD,hY⟩ := linear_regular hA hB
    (fun z h ↦ contDiffAt_const.mul (heq.1 z h).1.exp) hd hd' hf' hg'
  have htest (z : ℂ) (h : z ∈ ({1,Complex.I} : Set ℂ)) :
      (invFactor s.u * ψ) z = (invFactor s.u * ψ) (-z) := by
    have hx : z ∈ X := by
      rcases h with h|h
      · rw [show z = 1 from h];simp [X]
      · rw [show z = Complex.I from h];simp [X]
    have hx' : -z ∈ X := mem_closedBall_zero_iff.mpr (by
      rw [norm_neg]; exact mem_closedBall_zero_iff.mp hx)
    rw [Pi.mul_apply,Pi.mul_apply,invFactor,invFactor,he hx,he hx',hw hx,hw hx']
    exact (hj v).mp hz z h
  have hv0 := s.jacobi_slice hca hac hk' hhy hψ (fun z h ↦ (hD z h).1)
    (fun z h ↦ (hD z h).2) hY (htest 1 (by simp)) (htest Complex.I (by simp))
  ext z
  have hdv : diskValue z = z := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp z.property))
  have h := (hw z.property).symm.trans (hv0 z z.property)
  rw [diskExtension,hdv] at h
  exact h

/-- **常系数轨道附近的归一化两点估计**　设 $`c<a<2c`，$`k=a^2-2ac` 在闭盘、
$`b=c` 在圆周，$`T=\mathcal T(k,b,\cdot)`，$`u\in C(X)` 为任一不动点。
存在 $`d>0`，使 $`v,w` 均充分靠近 $`u` 时有
$`d\|v-w\|_\infty\le\|(v-Tv)-(w-Tw)\|_\infty+\|P(v)-P(w)\|_\infty`。 -/
theorem constant_slice_estimate (hca : c < a) (hac : a < 2*c)
    (hk : EqOn (diskExtension k) (fun _ ↦ a^2-2*a*c) X)
    (hh : EqOn (diskExtension b) (fun _ ↦ c) Y)
    (hu : curvatureOperator k b u = u) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ p : DiskFunction × DiskFunction in 𝓝 (u,u),
      d * ‖p.1-p.2‖ ≤ ‖(p.1-curvatureOperator k b p.1) -
        (p.2-curvatureOperator k b p.2)‖ + ‖orbitSlice p.1-orbitSlice p.2‖ := by
  obtain ⟨_,_,hL,hJ,hc,h⟩ := constant_derivative_slice hca hac hk hh hu
  exact compact_slice_local hL hJ hc h

end GeometricAnalysis.NegativeLiouville
end


module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedSolution
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Uniform
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OperatorPath
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OperatorBound

set_option doc.verso true

/-!
# 常负曲率变形的不动点集合
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {H : Scalar} {c : ℝ}

/-- **测试函数的闭盘限制**　$`R f=f|_X\in C(X)`。 -/
@[expose] def restrictTest {f : Scalar} (hf : Test f) : DiskFunction :=
  ⟨_,continuousOn_iff_continuous_domRestrict.mp hf.cont⟩

/-- **限制后延拓在闭盘上保持原值**　若 $`f` 是测试函数，则
$`\operatorname{Ext}(R f)=f` 于 $`X`。 -/
theorem restrictTest_on {f : Scalar} (hf : Test f) :
    EqOn (diskExtension (restrictTest hf)) f X := by
  intro z hz
  change f (diskValue z) = f z
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hz)]

/-- **固定负一曲率的算子路径**　给定 $`c\in\mathbb R` 和测试函数 $`H`，
$`T_r(w)=\mathcal T(-1,(1-r)c+rH,w)`。 -/
@[expose] def affineOperator (c : ℝ) (hH : Test H) (r : ℝ) (w : DiskFunction) :=
  curvatureOperator (constantDisk (-1)) (diskPathH c (restrictTest hH) r) w

/-- **仿射算子的不动点为原方程的解**　设 $`c,r\in\mathbb R`，
$`H` 为测试函数，$`h|_Y=(1-r)c+rH|_Y`。若 $`T_r(w)=w`，则存在
$`K=-1`、边界系数为 $`h` 的原弱解，其在闭盘上的限制等于 $`w`。 -/
theorem affine_solution {h : Scalar} {r : ℝ} {w : DiskFunction} (hH : Test H)
    (hh : EqOn h (pathH c H r) Y) (hw : affineOperator c hH r w = w) :
    ∃ s : Solution, s.K = (fun _ ↦ -1) ∧ s.h = h ∧ EqOn s.u (diskExtension w) X := by
  refine solution_of_fixed (fun _ _ ↦ contDiffAt_const)
    (fun x hx ↦ contDiffAt_const.add (contDiffAt_const.mul (hH x hx))) hh ?_ ?_ hw
  · intro x _
    change (-1:ℝ) * 1 = -1
    rw [mul_one]
  · intro x hx
    have hr := restrictTest_on hH (sphere_subset_closedBall hx)
    change (1-r)*c + r*diskExtension (restrictTest hH) x = h x
    rw [hr,hh hx]
    rfl

/-- **正参数仿射路径的全部不动点相对紧**　若 $`c>1`，$`H` 在闭盘每点光滑，
在开盘调和，且在圆周上满足 $`H>1`、$`\nabla(H+\sqrt{H^2-1})\ne0`，
则存在 $`R>0`，使所有 $`0<r\le1` 的不动点 $`T_r(w)=w` 均满足
$`\|w\|_\infty<R`，且这些不动点的并集在 $`C(X)` 中的闭包紧。 -/
theorem affine_compact (hc : 1 < c) (hH : ∀ z ∈ X, ContDiffAt ℝ ∞ H z)
    (hh : HarmonicContOnCl H (ball (0:ℂ) 1)) (hp : ∀ z ∈ Y, 1 < H z)
    (hn : ∀ z ∈ Y, ∇ (Phi (fun _ ↦ -1) H) z ≠ 0) :
    let ht : Test H := fun z hz ↦ (hH z hz).of_le (by simp)
    ∃ R : ℝ, 0 < R ∧
      (∀ r ∈ Ioc (0:ℝ) 1, ∀ w, affineOperator c ht r w = w → ‖w‖ < R) ∧
      IsCompact (closure {w | ∃ r ∈ Ioc (0:ℝ) 1, affineOperator c ht r w = w}) := by
  intro ht
  obtain ⟨L,hL⟩ := affine_upper hc hH hh hp hn
  let P := diskPathH c (restrictTest ht)
  let k := constantDisk (-1)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn P (Icc 0 1) from P.continuous.continuousOn)
  obtain ⟨R,hR,hest⟩ := curvatureOperator_norm_of_upper (max ‖k‖ B) L
  have bound (r : ℝ) (hr : r ∈ Ioc (0:ℝ) 1) (w : DiskFunction)
      (hw : affineOperator c ht r w = w) : ‖w‖ < R := by
    refine hest k (P r) w (le_max_left _ _) ((hB r ⟨hr.1.le,hr.2⟩).trans (le_max_right _ _))
      ?_ hw
    obtain ⟨u,hk,hb,hu⟩ := affine_solution (h := pathH c H r) ht (fun _ _ ↦ rfl) hw
    intro x
    have hx : (x : ℂ) ∈ X := x.property
    have he : diskValue x = x := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp hx))
    have h := hL r hr u hk (fun _ _ ↦ congrFun hb _) _ hx
    rwa [hu hx,diskExtension,he] at h
  refine ⟨R,hR,bound,(curvatureOperator_affinePath k (restrictTest ht) c R).2.of_isClosed_subset
    isClosed_closure (closure_mono ?_)⟩
  rintro w ⟨r,hr,hw⟩
  exact ⟨(r,w),⟨⟨hr.1.le,hr.2⟩,mem_closedBall_zero_iff.mpr (bound r hr w hw).le⟩,hw⟩

end GeometricAnalysis.NegativeLiouville
end


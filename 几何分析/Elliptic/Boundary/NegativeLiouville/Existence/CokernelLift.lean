module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearOperatorJoint

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option doc.verso true

/-!
# 圆周一次谐波对曲率算子的扰动

记 $`C=C(\overline D,\mathbb R)`，$`J` 为常值嵌入，$`M` 为总源量除以 $`2\pi`，
$`T_C` 为归一化 Neumann 算子，$`\gamma(\theta)=e^{i\theta}`。本模块中
$`K_t=(1-t)(a^2-2ac)+tK-t(1-t)G,\ H_t=(1-t)c+tH`。
-/

public noncomputable section
open Filter Real Set MeasureTheory Metric InnerProductSpace
open scoped ContDiff Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **圆周一次谐波的线性延拓**　$`g_b(z)=\langle b,z\rangle_{\mathbb R}`。 -/
@[expose] def linearTrace (b z : ℂ) : ℝ := inner ℝ b z

/-- **一次谐波可作测试函数**　对每个 $`b\in\mathbb C`，$`g_b` 在闭盘各点附近为
$`C^1`。 -/
theorem linearTrace_test (b : ℂ) : Test (linearTrace b) :=
  fun _ _ ↦ (innerSL ℝ b).contDiff.contDiffAt

/-- **一次谐波的导数**　对每个 $`b,z\in\mathbb C`，
$`Dg_b(z)=\langle b,\cdot\rangle_{\mathbb R}`。 -/
theorem linearTrace_fderiv (b z : ℂ) :
    fderiv ℝ (linearTrace b) z = innerSL ℝ b := (innerSL ℝ b).hasFDerivAt.fderiv

/-- **闭盘上的一次谐波算子**　$`\mathbb C\to C,\ b\mapsto g_b|_{\overline D}`。 -/
@[expose] def linearTraceDisk : ℂ →L[ℝ] DiskFunction :=
  LinearMap.toContinuousLinearMap
    { toFun := fun b ↦ ⟨fun x ↦ linearTrace b x,
        (innerSL ℝ b).continuous.comp continuous_subtypeVal⟩
      map_add' := by
        intro b d
        ext x
        exact inner_add_left b d (x : ℂ)
      map_smul' := by
        intro r b
        ext x
        exact real_inner_smul_left (x := b) (y := (x : ℂ)) r }

/-- **一次谐波的闭盘代表元**　若 $`b\in\mathbb C`、$`z\in\overline D`，
则 $`g_b|_{\overline D}` 的圆盘代表元在 $`z` 处取值 $`g_b(z)`。 -/
theorem linearTraceDisk_apply (b : ℂ) {z : ℂ} (hz : z ∈ X) :
    diskExtension (linearTraceDisk b) z = linearTrace b z := by
  change linearTrace b (diskValue z) = _
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hz)]

/-- **带一次谐波边界参数的曲率算子**　对 $`c,a\in\mathbb R,K,G,H\in C`，定义
$`F(t,u,b)=\mathcal T(K_t,H_t+g_b,u)`，其中 $`t\in\mathbb R,u\in C,b\in\mathbb C`。 -/
@[expose] def tiltOperator (c a : ℝ) (K G H : DiskFunction) (p : ℝ × DiskFunction × ℂ) :=
  curvatureOperator (diskPathK c a K G p.1)
    (diskPathH c H p.1 + linearTraceDisk p.2.2) p.2.1

/-- **边界参数为零时的算子**　任取 $`c,a,t\in\mathbb R,K,G,H,u\in C`，
有 $`F(t,u,0)=\mathcal T(K_t,H_t,u)`。 -/
theorem tiltOperator_zero (c a : ℝ) (K G H : DiskFunction) (t : ℝ) (u : DiskFunction) :
    tiltOperator c a K G H (t,u,0) =
      curvatureOperator (diskPathK c a K G t) (diskPathH c H t) u := by
  simp [tiltOperator]

/-- **扰动算子在起点的联合光滑性**　若 $`c<a<2c`，则对每组
$`K,G,H,u\in C`，$`F` 在 $`(0,u,0)` 处为 $`C^\infty`。 -/
theorem tiltOperator_smooth {c a : ℝ} (hca : c < a) (hac : a < 2*c)
    (K G H u : DiskFunction) :
    ContDiffAt ℝ ∞ (tiltOperator c a K G H) (0,u,0) := by
  obtain ⟨h₁,h₂⟩ := diskPath_contDiff c a K G H
  have hk (x : DiskPoint) : diskPathK c a K G 0 x < 0 := by
    change (1-0)*(a^2-2*a*c)+0*K x-0*(1-0)*G x < 0
    nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hac)]
  let p : ℝ × DiskFunction × ℂ := (0,u,0)
  exact (curvatureOperator_joint_smooth _ (diskPathH c H 0 + linearTraceDisk 0) u hk).comp p
    ((h₁.contDiffAt.comp p contDiffAt_fst).prodMk
      (((h₂.contDiffAt.comp p contDiffAt_fst).add
        (linearTraceDisk.contDiff.contDiffAt.comp p contDiffAt_snd.snd)).prodMk contDiffAt_snd.fst))

/-- **边界扰动的点值源项**　任取 $`u\in C`，取
$`R_u:\mathbb C\to C,\ R_u b=2e^{u/2}g_b`。 -/
@[expose] def tiltLine (u : DiskFunction) : ℂ →L[ℝ] DiskFunction :=
  (2:ℝ) • (ContinuousLinearMap.mul ℝ DiskFunction
    (NormedSpace.exp ((1/2:ℝ) • u)) ∘L linearTraceDisk)

/-- **边界扰动源项的计算**　任给 $`u\in C,b\in\mathbb C,x\in\overline D`，
$`R_u b(x)=2g_b(x)e^{u(x)/2}`。 -/
theorem tiltLine_apply (u : DiskFunction) (b : ℂ) (x : DiskPoint) :
    tiltLine u b x = 2 * linearTrace b x * exp (u x / 2) := by
  change 2 * (NormedSpace.exp ((1/2:ℝ) • u) x * linearTrace b x) = _
  rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
  ring

/-- **边界扰动的双源**　对 $`u\in C,b\in\mathbb C`，
$`d_u b=(0,(R_u b)\circ\gamma)\in L^4(D)\times L^4((-\pi,\pi])`。 -/
@[expose] def tiltData (u : DiskFunction) : ℂ →L[ℝ] Data :=
  (0 : ℂ →L[ℝ] Lp ℝ 4 area).prod (diskSourceLp arc_source ∘L tiltLine u)

/-- **边界扰动双源的几乎处处表示**　对每个 $`u\in C,b\in\mathbb C`，
$`d_u b` 的第一分量在盘内几乎处处为零，第二分量几乎处处为
$`(2g_b e^{u/2})\circ\gamma`。 -/
theorem tiltData_apply (u : DiskFunction) (b : ℂ) :
    ((tiltData u b).1 =ᵐ[area] (0 : ℂ → ℝ)) ∧
    ((tiltData u b).2 =ᵐ[arc] (fun θ ↦ let z := circleMap 0 1 θ
      2 * linearTrace b z * exp (diskExtension u z / 2))) := by
  refine ⟨Lp.coeFn_zero _ _ _, (diskSourceLp_apply arc_source (tiltLine u b)).trans ?_⟩
  refine Eventually.of_forall fun θ ↦ ?_
  have hz := sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) zero_le_one θ)
  change tiltLine u b (diskValue (circleMap 0 1 θ)) = _
  rw [tiltLine_apply,diskValue_eq (mem_closedBall_zero_iff.mp hz)]
  rfl

/-- **边界扰动给出源项的精确增量**　任取 $`k,h,u\in C,b\in\mathbb C`，
有 $`N(k,h+g_b,u)=N(k,h,u)+d_u b`。 -/
theorem curvatureSource_tilt (k h u : DiskFunction) (b : ℂ) :
    curvatureSource k (h + linearTraceDisk b) u = curvatureSource k h u + tiltData u b := by
  have he : curvatureLineSource (h + linearTraceDisk b,u) =
      curvatureLineSource (h,u) + tiltLine u b := by
    ext x
    change 2 * ((h x + linearTrace b x) * exp (u x / 2) - 1) =
      2 * (h x * exp (u x / 2) - 1) + tiltLine u b x
    rw [tiltLine_apply]
    ring
  apply Prod.ext
  · exact (add_zero _).symm
  change diskSourceLp arc_source (curvatureLineSource (h + linearTraceDisk b,u)) =
    diskSourceLp arc_source (curvatureLineSource (h,u)) + diskSourceLp arc_source (tiltLine u b)
  rw [he,map_add]

/-- **边界参数的线性提升**　给定 $`u\in C`，置
$`B_u b=J(M(d_u b))+T_C(d_u b)`。 -/
@[expose] def tiltLift (u : DiskFunction) : ℂ →L[ℝ] DiskFunction :=
  constantDisk ∘L totalSource ∘L tiltData u + TC ∘L tiltData u

/-- **固定未知函数时的精确仿射式**　任取 $`c,a,t\in\mathbb R,K,G,H,u\in C` 和
$`b\in\mathbb C`，有 $`F(t,u,b)=F(t,u,0)+B_u b`。 -/
theorem tiltOperator_affine (c a t : ℝ) (K G H u : DiskFunction) (b : ℂ) :
    tiltOperator c a K G H (t,u,b) = tiltOperator c a K G H (t,u,0) + tiltLift u b := by
  rw [tiltOperator_zero,tiltOperator,curvatureOperator,curvatureOperator]
  dsimp only
  rw [curvatureSource_tilt,map_add totalSource,← add_assoc,map_add constantDisk,map_add TC]
  change _ = _ + (constantDisk (totalSource (tiltData u b)) + TC (tiltData u b))
  abel

/-- **边界提升的双源表示**　对于任意 $`u\in C,b\in\mathbb C`，存在双源 $`d`，
使 $`B_u b=J(Md)+T_Cd`，其中双源两分量几乎处处分别为零与
$`(2g_b e^{u/2})\circ\gamma`。 -/
theorem tiltLift_source (u : DiskFunction) (b : ℂ) :
    ∃ d : Data, tiltLift u b = constantDisk (totalSource d) + TC d ∧
      (d.1 =ᵐ[area] (0 : ℂ → ℝ)) ∧ (d.2 =ᵐ[arc] (fun θ ↦ let z := circleMap 0 1 θ
        2 * linearTrace b z * exp (diskExtension u z / 2))) :=
  ⟨tiltData u b,rfl,tiltData_apply u b⟩

/-- **边界参数方向的严格微分**　任给 $`c,a,t\in\mathbb R,K,G,H,u\in C` 和
$`b\in\mathbb C`，映射 $`y\mapsto F(t,u,y)` 在 $`b` 处有严格导数 $`B_u`。 -/
theorem tiltOperator_boundary_derivative (c a t : ℝ) (K G H u : DiskFunction) (b : ℂ) :
    HasStrictFDerivAt (fun y ↦ tiltOperator c a K G H (t,u,y)) (tiltLift u) b := by
  refine ((tiltLift u).hasStrictFDerivAt.const_add
    (tiltOperator c a K G H (t,u,0))).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun y ↦ (tiltOperator_affine c a t K G H u y).symm

/-- **扰动算子在起点的完整导数**　设 $`c<a<2c,K,G,H,u\in C`，
$`D` 为 $`t\mapsto\mathcal T(K_t,H_t,u)` 在 $`0` 处的导数，
$`L` 为 $`w\mapsto\mathcal T(K_0,H_0,w)` 在 $`u` 处的实 Fréchet 导数。
则 $`F` 在 $`(0,u,0)` 处存在严格导数 $`A`，且
$`A(t,v,b)=tD+Lv+B_u b` 对每个 $`t\in\mathbb R,v\in C,b\in\mathbb C` 成立。 -/
theorem tiltOperator_derivative {c a : ℝ} (hca : c < a) (hac : a < 2*c)
    {K G H u D : DiskFunction} {L : DiskFunction →L[ℝ] DiskFunction}
    (hD : HasDerivAt (fun t ↦ curvatureOperator (diskPathK c a K G t) (diskPathH c H t) u) D 0)
    (hL : HasFDerivAt (curvatureOperator (diskPathK c a K G 0) (diskPathH c H 0)) L u) :
    ∃ A : ℝ × DiskFunction × ℂ →L[ℝ] DiskFunction,
      HasStrictFDerivAt (tiltOperator c a K G H) A (0,u,0) ∧
      ∀ (t : ℝ) (v : DiskFunction) (b : ℂ), A (t,v,b) = t • D + L v + tiltLift u b := by
  let F := tiltOperator c a K G H
  let A := fderiv ℝ F (0,u,0)
  have hA : HasStrictFDerivAt F A (0,u,0) :=
    (tiltOperator_smooth hca hac K G H u).hasStrictFDerivAt_fderiv (by simp)
  have h₁ : A (1,0,0) = D := by
    have h : HasDerivAt (fun t ↦ F (t,u,0)) (A (1,0,0)) 0 :=
      hA.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t,u,(0:ℂ))) (0:ℝ)
        (HasDerivAt.prodMk (hasDerivAt_id' (0:ℝ)) (hasDerivAt_const (0:ℝ) (u,(0:ℂ))))
    refine h.unique ?_
    simpa only [F,tiltOperator_zero] using hD
  have h₂ (v : DiskFunction) : A (0,v,0) = L v := by
    let J := (ContinuousLinearMap.inr ℝ ℝ (DiskFunction × ℂ)) ∘L
      ContinuousLinearMap.inl ℝ DiskFunction ℂ
    have h : HasFDerivAt (fun x ↦ F (0,x,0)) (A ∘L J) u :=
      hA.hasFDerivAt.comp (f := J) u J.hasFDerivAt
    have h' : HasFDerivAt (fun x ↦ F (0,x,0)) L u := by
      simpa only [F,tiltOperator_zero] using hL
    exact DFunLike.congr_fun (h.unique h') v
  have h₃ (b : ℂ) : A (0,0,b) = tiltLift u b := by
    let J := (ContinuousLinearMap.inr ℝ ℝ (DiskFunction × ℂ)) ∘L
      ContinuousLinearMap.inr ℝ DiskFunction ℂ
    have hJ : HasFDerivAt (fun y : ℂ ↦ ((0:ℝ),u,y)) J 0 := by
      simpa [J] using (J.hasFDerivAt (x := 0)).const_add ((0:ℝ),u,(0:ℂ))
    have h : HasFDerivAt (fun y ↦ F (0,u,y)) (A ∘L J) 0 :=
      hA.hasFDerivAt.comp (f := fun y : ℂ ↦ ((0:ℝ),u,y)) (0:ℂ) hJ
    exact DFunLike.congr_fun
      (h.unique (tiltOperator_boundary_derivative c a 0 K G H u 0).hasFDerivAt) b
  refine ⟨A,hA,?_⟩
  intro t v b
  rw [show (t,v,b) = t • ((1:ℝ),(0:DiskFunction),(0:ℂ)) + (0,v,0) + (0,0,b) by
    ext <;> simp,map_add,map_add,map_smul,h₁,h₂,h₃]

/-- **随同伦参数缩放的边界增量**　对任意 $`c,a,t\in\mathbb R,K,G,H,u\in C` 和
$`b\in\mathbb C`，有
$`\mathcal T(K_t,H_t+t g_b,u)=\mathcal T(K_t,H_t,u)+t B_u b`。 -/
theorem tiltOperator_scaled (c a t : ℝ) (K G H u : DiskFunction) (b : ℂ) :
    curvatureOperator (diskPathK c a K G t) (diskPathH c H t + t • linearTraceDisk b) u =
      curvatureOperator (diskPathK c a K G t) (diskPathH c H t) u + t • tiltLift u b := by
  have h := tiltOperator_affine c a t K G H u (t • b)
  rw [tiltOperator_zero,map_smul,tiltOperator] at h
  simpa only [map_smul] using h

/-- **缩放边界扰动的一阶变分**　设 $`c,a\in\mathbb R,K,G,H,u\in C`，
$`t\mapsto\mathcal T(K_t,H_t,u)` 在 $`0` 处的导数为 $`D`。
任取 $`b\in\mathbb C`，$`t\mapsto\mathcal T(K_t,H_t+tg_b,u)` 在 $`0` 处的导数为
$`D+B_u b`。 -/
theorem tiltOperator_scaled_derivative {c a : ℝ} {K G H u D : DiskFunction}
    (hD : HasDerivAt (fun t ↦ curvatureOperator (diskPathK c a K G t) (diskPathH c H t) u) D 0)
    (b : ℂ) :
    HasDerivAt (fun t ↦ curvatureOperator (diskPathK c a K G t)
      (diskPathH c H t + t • linearTraceDisk b) u) (D + tiltLift u b) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).smul_const (tiltLift u b)
  rw [one_smul] at h
  refine (hD.add h).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  exact tiltOperator_scaled c a t K G H u b

end GeometricAnalysis.NegativeLiouville
end


module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Original
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.CokernelLift

set_option doc.verso true

/-!
# 一次谐波扰动与四点约束的联合残差
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a : ℝ}

/-- **四点约束的复坐标**　取 $`P(v)=P_1(v)+iP_i(v)`，其中
$`P_z(v)=e^{-v(z)/2}-e^{-v(-z)/2}`。 -/
@[expose] def orbitGauge (v : DiskFunction) : ℂ := Complex.equivRealProdCLM.symm (orbitSlice v)

/-- **四点约束的坐标等价**　对 $`u,v\in C(X)`，有
$`P(u)=P(v)` 当且仅当 $`(P_1,P_i)(u)=(P_1,P_i)(v)`。 -/
theorem orbitGauge_eq_iff {u v : DiskFunction} :
    orbitGauge u = orbitGauge v ↔ orbitSlice u = orbitSlice v :=
  Complex.equivRealProdCLM.symm.injective.eq_iff

/-- **四点约束的光滑性**　$`P:C(X)\to\mathbb C` 为实 $`C^\infty` 映射。 -/
theorem smooth_orbitGauge : ContDiff ℝ ∞ orbitGauge := by
  have hd (z : ℂ) : ContDiff ℝ ∞ (fun v : DiskFunction ↦ diskExtension v z) :=
    (ContinuousMap.evalCLM ℝ (diskValue z) : DiskFunction →L[ℝ] ℝ).contDiff
  have hf (z : ℂ) : ContDiff ℝ ∞ (sliceValue z) :=
    ((hd z).neg.div_const 2).exp.sub ((hd (-z)).neg.div_const 2).exp
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.contDiff.comp
    ((hf 1).prodMk (hf Complex.I))

/-- **四点坐标的微分核**　给定 $`u,v\in C(X)`。若 $`J` 是
$`(P_1,P_i)` 在 $`u` 处的严格微分，则 $`DP(u)[v]=0` 当且仅当 $`Jv=0`。 -/
theorem orbitGauge_deriv {u : DiskFunction} {J : DiskFunction →L[ℝ] (ℝ × ℝ)}
    (hj : HasStrictFDerivAt orbitSlice J u) (v : DiskFunction) :
    fderiv ℝ orbitGauge u v = 0 ↔ J v = 0 := by
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have h : HasFDerivAt orbitGauge (L ∘L J) u :=
    L.hasFDerivAt.comp u hj.hasFDerivAt
  rw [h.fderiv]
  change Complex.equivRealProdCLM.symm (J v) = 0 ↔ _
  exact Complex.equivRealProdCLM.symm.map_eq_zero_iff

/-- **一次谐波扰动的联合残差**　给定 $`c,a\in\mathbb R,K,G,H\in C(X)`，
记 $`F(t,u,b)` 为一次谐波扰动的曲率算子。取
$`R(t,u,b)=(u-F(t,u,b),P(u))`。 -/
@[expose] def tiltResidual (c a : ℝ) (K G H : DiskFunction) (p : ℝ × DiskFunction × ℂ) :=
  (p.2.1 - tiltOperator c a K G H p, orbitGauge p.2.1)

/-- **联合残差的连续性**　对 $`c,a\in\mathbb R,K,G,H\in C(X)`，
$`R:\mathbb R\times C(X)\times\mathbb C\to C(X)\times\mathbb C` 连续。 -/
theorem continuous_tiltResidual (c a : ℝ) (K G H : DiskFunction) :
    Continuous (tiltResidual c a K G H) := by
  let P := fun p : ℝ × DiskFunction × ℂ ↦ (diskPathK c a K G p.1,
    diskPathH c H p.1 + linearTraceDisk p.2.2,p.2.1)
  have hp : Continuous P := by unfold P; fun_prop
  have hf := continuous_curvatureOperator.comp hp
  change Continuous (tiltOperator c a K G H) at hf
  have hu : Continuous (fun p : ℝ × DiskFunction × ℂ ↦ p.2.1) := continuous_snd.fst
  exact (hu.sub hf).prodMk (smooth_orbitGauge.continuous.comp hu)

/-- **联合残差在基准点的正则性**　设 $`c<a<2c`，$`K,G,H,u\in C(X)`。
则 $`R` 在 $`(0,u,0)` 处为实 $`C^1`。 -/
theorem smooth_tiltResidual (hca : c < a) (hac : a < 2*c) (K G H u : DiskFunction) :
    ContDiffAt ℝ 1 (tiltResidual c a K G H) (0,u,0) :=
  (contDiffAt_snd.fst.sub ((tiltOperator_smooth hca hac K G H u).of_le (by simp))).prodMk
    ((smooth_orbitGauge.of_le (by simp)).contDiffAt.comp (0,u,0) contDiffAt_snd.fst)

/-- **联合残差在基准点的微分**　设 $`c<a<2c`，$`K,G,H,u\in C(X)`。
则任给 $`r\in\mathbb R,v\in C(X),b\in\mathbb C`，有
$`DR(0,u,0)[r,v,b]=(v-DF(0,u,0)[r,v,b],DP(u)[v])`。 -/
theorem tiltResidual_derivative (hca : c < a) (hac : a < 2*c) (K G H u : DiskFunction)
    (r : ℝ) (v : DiskFunction) (b : ℂ) :
    fderiv ℝ (tiltResidual c a K G H) (0,u,0) (r,v,b) =
      (v - fderiv ℝ (tiltOperator c a K G H) (0,u,0) (r,v,b), fderiv ℝ orbitGauge u v) := by
  let L : ℝ × DiskFunction × ℂ →L[ℝ] DiskFunction :=
    ContinuousLinearMap.fst ℝ DiskFunction ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (DiskFunction × ℂ)
  let p : ℝ × DiskFunction × ℂ := (0,u,0)
  have hf := ((tiltOperator_smooth hca hac K G H u).differentiableAt (by simp)).hasFDerivAt
  have hg := (smooth_orbitGauge.differentiable (by simp) (L p)).hasFDerivAt
  have hd : HasFDerivAt (tiltResidual c a K G H)
      ((L - fderiv ℝ (tiltOperator c a K G H) p).prod (fderiv ℝ orbitGauge u ∘L L)) p :=
    (L.hasFDerivAt.sub hf).prodMk (hg.comp p L.hasFDerivAt)
  rw [hd.fderiv]
  rfl

/-- **四点复坐标在有界集上有界**　对每个 $`R\in\mathbb R`，存在 $`B\in\mathbb R`，
使得 $`u\in C(X)` 且 $`\|u\|_\infty\le R` 时有 $`|P(u)|\le B`。 -/
theorem orbitGauge_bound (R : ℝ) :
    ∃ B : ℝ, ∀ u : DiskFunction, ‖u‖ ≤ R → ‖orbitGauge u‖ ≤ B := by
  let L := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  refine ⟨‖L‖ * (exp (R/2) + exp (R/2)),?_⟩
  intro u hu
  have he (z : ℂ) : ‖exp (-diskExtension u z / 2)‖ ≤ exp (R/2) := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans
      ((u.norm_coe_le_norm (diskValue z)).trans hu)) zero_le_two
  have hb (z : ℂ) : ‖sliceValue z u‖ ≤ exp (R/2) + exp (R/2) :=
    (norm_sub_le _ _).trans (add_le_add (he z) (he (-z)))
  refine (L.le_opNorm (orbitSlice u)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [orbitSlice,Prod.norm_def]
  exact max_le (hb _) (hb _)

/-- **联合残差与恒等算子的差在有界集上的紧性**　任给
$`c,a\in\mathbb R,K,G,H\in C(X)`，若 $`A\subset\mathbb R\times C(X)\times\mathbb C` 有界，
则 $`\{(u,b)-R(t,u,b):(t,u,b)\in A\}` 的闭包紧。 -/
theorem tiltResidual_compact (c a : ℝ) (K G H : DiskFunction)
    (A : Set (ℝ × DiskFunction × ℂ)) (hA : Bornology.IsBounded A) :
    IsCompact (closure ((fun q ↦ q.2 - tiltResidual c a K G H q) '' A)) := by
  obtain ⟨R,hR⟩ := hA.exists_norm_le
  let k := fun p : ℝ × ℂ ↦ diskPathK c a K G p.1
  let h := fun p : ℝ × ℂ ↦ diskPathH c H p.1 + linearTraceDisk p.2
  have hk : Continuous k := by unfold k; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have hC := (curvatureOperator_path (isCompact_closedBall (0:ℝ × ℂ) R)
    hk.continuousOn hh.continuousOn R).2
  obtain ⟨B,hB⟩ := orbitGauge_bound R
  have hD := hC.prod (isCompact_closedBall (0:ℂ) (R+B))
  apply hD.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hD.isClosed
  rintro _ ⟨⟨t,u,b⟩,hp,rfl⟩
  have hr := hR (t,u,b) hp
  simp only [Prod.norm_def,max_le_iff] at hr
  constructor
  · change u - (u - tiltOperator c a K G H (t,u,b)) ∈ _
    rw [sub_sub_cancel]
    apply subset_closure
    refine ⟨((t,b),u),⟨mem_closedBall_zero_iff.mpr ?_,mem_closedBall_zero_iff.mpr hr.2.1⟩,rfl⟩
    rw [Prod.norm_def]
    exact max_le hr.1 hr.2.2
  · change b - orbitGauge u ∈ closedBall 0 (R+B)
    exact mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans
      (add_le_add hr.2.2 (hB u hr.2.1)))

end GeometricAnalysis.NegativeLiouville
end


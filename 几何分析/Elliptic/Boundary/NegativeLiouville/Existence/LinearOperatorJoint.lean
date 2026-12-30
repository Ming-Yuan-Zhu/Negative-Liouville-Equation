module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.LinearOperator
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.OperatorPath

set_option doc.verso true

/-!
# 负系数开集上的联合光滑性

记 $`C=C(\overline D,\mathbb R)`，$`J` 为常值嵌入，$`M` 为总源量除以 $`2\pi`，
$`T_C` 为归一化 Neumann 算子，$`\gamma(\theta)=e^{i\theta}`。本模块中
$`K_t=(1-t)(a^2-2ac)+tK-t(1-t)G,\ H_t=(1-t)c+tH`。
-/

public noncomputable section
open Filter Real Set MeasureTheory
open scoped ContDiff Topology
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **负系数处双源算子的联合光滑性**　若 $`k,b,w\in C` 且 $`k<0` 于闭盘，
则 $`(K,h,u)\mapsto N(K,h,u)` 在 $`(k,b,w)` 处为 $`C^\infty`。 -/
theorem curvatureSource_joint_smooth (k b w : DiskFunction) (hk : ∀ x : DiskPoint, k x < 0) :
    ContDiffAt ℝ ∞ (fun p : DiskFunction × DiskFunction × DiskFunction ↦
      curvatureSource p.1 p.2.1 p.2.2) (k,b,w) := by
  let E := DiskFunction × DiskFunction × DiskFunction
  have hn : ∀ᶠ p : E in 𝓝 (k,b,w), ∀ x ∈ (univ : Set DiskPoint), p.1 x < 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun y : (DiskFunction × DiskFunction × DiskFunction) × DiskPoint ↦
        y.1.1 y.2) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (hk x))
  have he : ContDiff ℝ ∞ (NormedSpace.exp : DiskFunction → DiskFunction) :=
    contDiff_iff_contDiffAt.mpr fun u ↦ (NormedSpace.exp_analytic u).contDiffAt
  have h₁ : ContDiff ℝ ∞ (fun p : E ↦ p.1) := contDiff_fst
  have h₂ : ContDiff ℝ ∞ (fun p : E ↦ p.2.1) := contDiff_snd.fst
  have h₃ : ContDiff ℝ ∞ (fun p : E ↦ p.2.2) := contDiff_snd.snd
  have hf : ContDiffAt ℝ ∞ (fun p : E ↦ curvatureAreaSource (p.1,p.2.2)) (k,b,w) := by
    refine ((h₁.const_smul (2:ℝ)).mul (he.comp h₃)).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hn] with p hp
    ext x
    change -2 * |p.1 x| * exp (p.2.2 x) = (2 * p.1 x) * NormedSpace.exp p.2.2 x
    rw [abs_of_neg (hp x (mem_univ x)),curvature_exp_apply]
    ring
  have hg : ContDiffAt ℝ ∞ (fun p : E ↦ curvatureLineSource (p.2.1,p.2.2)) (k,b,w) := by
    have hs := (h₂.mul (he.comp (h₃.const_smul (1/2:ℝ)))).sub (contDiff_const (c := 1))
    refine (hs.const_smul (2:ℝ)).contDiffAt.congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro p
    ext x
    change 2 * (p.2.1 x * exp (p.2.2 x / 2) - 1) =
      2 * (p.2.1 x * NormedSpace.exp ((1/2:ℝ) • p.2.2) x - 1)
    rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
  exact ((diskSourceLp area_source).contDiff.contDiffAt.comp _ hf).prodMk
    ((diskSourceLp arc_source).contDiff.contDiffAt.comp _ hg)

/-- **负系数处曲率算子的联合光滑性**　若 $`k,b,w\in C` 且 $`k<0` 于闭盘，
则 $`(K,h,u)\mapsto\mathcal T(K,h,u)` 在 $`(k,b,w)` 处为 $`C^\infty`。 -/
theorem curvatureOperator_joint_smooth (k b w : DiskFunction) (hk : ∀ x : DiskPoint, k x < 0) :
    ContDiffAt ℝ ∞ (fun p : DiskFunction × DiskFunction × DiskFunction ↦
      curvatureOperator p.1 p.2.1 p.2.2) (k,b,w) := by
  have hN := curvatureSource_joint_smooth k b w hk
  have h₃ : ContDiffAt ℝ ∞ (fun p : DiskFunction × DiskFunction × DiskFunction ↦ p.2.2)
      (k,b,w) := contDiffAt_snd.snd
  exact (constantDisk.contDiff.contDiffAt.comp _ ((boundaryMean.contDiff.contDiffAt.comp _ h₃).add
    (totalSource.contDiff.contDiffAt.comp _ hN))).add (TC.contDiff.contDiffAt.comp _ hN)

/-- **系数路径在连续函数空间中的光滑性**　任取 $`c,a\in\mathbb R` 和
$`K,G,H\in C`。映射 $`t\mapsto K_t` 与 $`t\mapsto H_t` 从 $`\mathbb R`
到 $`C` 均为 $`C^\infty`。 -/
theorem diskPath_contDiff (c a : ℝ) (K G H : DiskFunction) :
    ContDiff ℝ ∞ (diskPathK c a K G) ∧ ContDiff ℝ ∞ (diskPathH c H) := by
  have hf (d : ℝ) (b : DiskFunction) : ContDiff ℝ ∞ (diskPathH d b) := by
    have heq : ⇑(diskPathH d b) =
        fun s : ℝ ↦ (1-s) • (ContinuousMap.const DiskPoint d) + s • b := by
      rfl
    rw [heq]
    exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  refine ⟨?_,hf c H⟩
  have heq : ⇑(diskPathK c a K G) =
      fun s : ℝ ↦ diskPathH (a^2-2*a*c) K s - (s*(1-s)) • G := by
    rfl
  rw [heq]
  exact (hf _ _).sub ((contDiff_id.mul (contDiff_const.sub contDiff_id)).smul contDiff_const)

/-- **保势同伦在负曲率参数处的联合光滑性**　任取 $`c,a,s\in\mathbb R` 和
$`K,G,H,w\in C`。若闭盘上 $`K_s<0`，则
$`(t,u)\mapsto\mathcal T(K_t,H_t,u)` 在 $`(s,w)` 处为 $`C^\infty`。 -/
theorem curvatureOperator_diskPath_smooth (c a s : ℝ) (K G H w : DiskFunction)
    (hk : ∀ x : DiskPoint, diskPathK c a K G s x < 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × DiskFunction ↦
      curvatureOperator (diskPathK c a K G p.1) (diskPathH c H p.1) p.2) (s,w) := by
  obtain ⟨h₁,h₂⟩ := diskPath_contDiff c a K G H
  exact (curvatureOperator_joint_smooth _ (diskPathH c H s) w hk).comp (s,w)
    ((h₁.contDiffAt.comp (s,w) contDiffAt_fst).prodMk
      ((h₂.contDiffAt.comp (s,w) contDiffAt_fst).prodMk contDiffAt_snd))

/-- **保势同伦在常系数端点的联合光滑性**　若 $`c<a<2c`，则对
$`K,G,H,w\in C`，$`(t,u)\mapsto\mathcal T(K_t,H_t,u)` 在
$`(0,w)` 处为 $`C^\infty`。 -/
theorem curvatureOperator_diskPath_initial {c a : ℝ} (hca : c < a) (hac : a < 2*c)
    (K G H w : DiskFunction) :
    ContDiffAt ℝ ∞ (fun p : ℝ × DiskFunction ↦
      curvatureOperator (diskPathK c a K G p.1) (diskPathH c H p.1) p.2) (0,w) := by
  apply curvatureOperator_diskPath_smooth
  intro x
  change (1-0)*(a^2-2*a*c)+0*K x-0*(1-0)*G x < 0
  nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hac)]

/-- **保势同伦在常系数端点的参数导数**　设 $`c<a<2c` 且 $`K,G,H,w\in C`。
置 $`k_0=a^2-2ac`。存在双源 $`d`，其分量几乎处处分别为
$`2(K-k_0-G)e^w` 和 $`(2(H-c)e^{w/2})\circ\gamma`，并且
$`\left.\frac{d}{dt}\right|_{t=0}\mathcal T(K_t,H_t,w)=J(Md)+T_Cd`。 -/
theorem curvatureOperator_diskPath_variation {c a : ℝ} (hca : c < a) (hac : a < 2*c)
    (K G H w : DiskFunction) :
    ∃ d : Data,
      HasDerivAt (fun t ↦ curvatureOperator (diskPathK c a K G t) (diskPathH c H t) w)
        (constantDisk (totalSource d) + TC d) 0 ∧
      (d.1 =ᵐ[area] (fun z ↦ 2 * (diskExtension K z - (a^2-2*a*c) - diskExtension G z) *
        exp (diskExtension w z))) ∧
      (d.2 =ᵐ[arc] (fun t ↦ 2 * (diskExtension H (circleMap 0 1 t) - c) *
        exp (diskExtension w (circleMap 0 1 t) / 2))) := by
  let k := a^2-2*a*c
  let Kt := diskPathK c a K G
  let Ht := diskPathH c H
  let f₀ := curvatureAreaSource (Kt 0,w)
  let f₁ := (2:ℝ) • ((K - ContinuousMap.const DiskPoint k - G) * NormedSpace.exp w)
  let f₂ := (2:ℝ) • (G * NormedSpace.exp w)
  let g₀ := curvatureLineSource (Ht 0,w)
  let g₁ := (2:ℝ) • ((H - ContinuousMap.const DiskPoint c) * NormedSpace.exp ((1/2:ℝ) • w))
  have hk : k < 0 := by
    unfold k
    nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr hac)]
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ (univ : Set DiskPoint), Kt t x < 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun y : ℝ × DiskPoint ↦ Kt y.1 y.2) := by fun_prop
    have h0 : Kt 0 x < 0 := by
      change (1-0)*k+0*K x-0*(1-0)*G x < 0
      simpa using hk
    exact hc.continuousAt.eventually (gt_mem_nhds h0)
  have ht := hasDerivAt_id' (0:ℝ)
  have hf : HasDerivAt (fun t ↦ curvatureAreaSource (Kt t,w)) f₁ 0 := by
    have h := ((ht.smul_const f₁).add ((ht.mul ht).smul_const f₂)).const_add f₀
    simp only [one_smul,mul_zero,zero_mul,zero_smul,add_zero] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hn] with t htt
    ext x
    change -2 * |Kt t x| * exp (w x) = -2 * |Kt 0 x| * exp (w x) +
      (t * f₁ x + (t*t) * f₂ x)
    rw [abs_of_neg (htt x (mem_univ x)),abs_of_neg (hn.self_of_nhds x (mem_univ x))]
    change -2 * -((1-t)*k+t*K x-t*(1-t)*G x) * exp (w x) =
      -2 * -((1-0)*k+0*K x-0*(1-0)*G x) * exp (w x) +
        (t * (2 * ((K x - k - G x) * NormedSpace.exp w x)) +
          t*t * (2 * (G x * NormedSpace.exp w x)))
    rw [curvature_exp_apply]
    ring
  have hg : HasDerivAt (fun t ↦ curvatureLineSource (Ht t,w)) g₁ 0 := by
    have h := (ht.smul_const g₁).const_add g₀
    rw [one_smul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro t
    ext x
    change 2 * (((1-t)*c + t * H x) * exp (w x / 2) - 1) =
      2 * (((1-0)*c + 0 * H x) * exp (w x / 2) - 1) +
        t * (2 * ((H x - c) * NormedSpace.exp ((1/2:ℝ) • w) x))
    rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div]
    ring
  let d : Data := (diskSourceLp area_source f₁,diskSourceLp arc_source g₁)
  have hd : HasDerivAt (fun t ↦ curvatureSource (Kt t) (Ht t) w) d 0 :=
    ((diskSourceLp area_source).hasFDerivAt.comp_hasDerivAt 0 hf).prodMk
      ((diskSourceLp arc_source).hasFDerivAt.comp_hasDerivAt 0 hg)
  refine ⟨d,?_,(diskSourceLp_apply area_source f₁).trans ?_,
    (diskSourceLp_apply arc_source g₁).trans ?_⟩
  · have hm := (totalSource.hasFDerivAt.comp_hasDerivAt 0 hd).const_add (boundaryMean w)
    exact (constantDisk.hasFDerivAt.comp_hasDerivAt 0 hm).add
      (TC.hasFDerivAt.comp_hasDerivAt 0 hd)
  · refine Eventually.of_forall fun z ↦ ?_
    let x := diskValue z
    change 2 * ((K x - k - G x) * NormedSpace.exp w x) =
      2 * (K x - k - G x) * exp (w x)
    rw [curvature_exp_apply,mul_assoc]
  refine Eventually.of_forall fun t ↦ ?_
  let x := diskValue (circleMap 0 1 t)
  change 2 * ((H x - c) * NormedSpace.exp ((1/2:ℝ) • w) x) =
    2 * (H x - c) * exp (w x / 2)
  rw [curvature_exp_apply,smul_apply,smul_eq_mul,one_div,inv_mul_eq_div,mul_assoc]

end GeometricAnalysis.NegativeLiouville
end


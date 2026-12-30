module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Compact
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.GeneralUpper
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.WindingCompact

set_option doc.verso true

/-!
# 一般路径的算子紧性与度同伦的球面间隙
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open GeometricAnalysis.DiskTools.Neumann

variable {K G H h : Scalar} {c a L : ℝ}

/-- **保势路径上的曲率算子**　设 $`K,G,H\in\mathrm{Test}`，记
$`T_t(w)=\mathcal T(K_t,H_t,w)`，其中
$`K_t=(1-t)(a^2-2ac)+tK-t(1-t)G,\ H_t=(1-t)c+tH`。 -/
@[expose] def generalOperator (c a : ℝ) (hK : Test K) (hG : Test G) (hH : Test H)
    (t : ℝ) (w : DiskFunction) :=
  curvatureOperator (diskPathK c a (restrictTest hK) (restrictTest hG) t)
    (diskPathH c (restrictTest hH) t) w

/-- **保势路径不动点给出原弱解**　设 $`K,G,H\in\mathrm{Test}`，
$`c,a,t\in\mathbb R`，$`h=H_t` 于圆周。若 $`T_t(w)=w`，则存在原弱解
$`s=(K_t,h,u)` 满足 $`u=w` 于闭盘。 -/
theorem general_solution {t : ℝ} {w : DiskFunction} (hK : Test K) (hG : Test G)
    (hH : Test H) (hh : EqOn h (pathH c H t) Y) (hw : generalOperator c a hK hG hH t w = w) :
    ∃ s : Solution, s.K = pathK c a K G t ∧ s.h = h ∧ EqOn s.u (diskExtension w) X := by
  obtain ⟨hk,hb⟩ := diskPath_eqOn (restrictTest_on hK) (restrictTest_on hG)
    (restrictTest_on hH) c a t
  exact solution_of_fixed
    (fun x hx ↦ (contDiffAt_const.add (contDiffAt_const.mul (hK x hx))).sub
      (contDiffAt_const.mul (hG x hx)))
    (fun x hx ↦ contDiffAt_const.add (contDiffAt_const.mul (hH x hx)))
    hh hk ((hb.mono sphere_subset_closedBall).trans hh.symm) hw

/-- **保势路径正参数不动点的相对紧性**　设 $`K,G,H\in\mathrm{Test}`。
若所有 $`0<t\le1` 的原弱解在闭盘共同满足 $`u\le L`，
则存在 $`R>0`，使 $`0<t\le1` 的全部不动点 $`T_t(w)=w` 均满足
$`\|w\|_\infty<R`，且这些不动点在 $`C(X)` 中所成集合的闭包紧。 -/
theorem general_compact (hK : Test K) (hG : Test G) (hH : Test H)
    (hL : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t ∈ Ioc (0:ℝ) 1, ∀ w, generalOperator c a hK hG hH t w = w → ‖w‖ < R) ∧
      IsCompact (closure {w | ∃ t ∈ Ioc (0:ℝ) 1, generalOperator c a hK hG hH t w = w}) := by
  let P := diskPathH c (restrictTest hH)
  let k := diskPathK c a (restrictTest hK) (restrictTest hG)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn k (Icc 0 1) from k.continuous.continuousOn)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn P (Icc 0 1) from P.continuous.continuousOn)
  obtain ⟨R,hR,hest⟩ := curvatureOperator_norm_of_upper (max A B) L
  have bound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (w : DiskFunction)
      (hw : generalOperator c a hK hG hH t w = w) : ‖w‖ < R := by
    refine hest (k t) (P t) w ((hA t ⟨ht.1.le,ht.2⟩).trans (le_max_left _ _))
      ((hB t ⟨ht.1.le,ht.2⟩).trans (le_max_right _ _)) ?_ hw
    obtain ⟨u,hk,hb,hu⟩ := general_solution (h := pathH c H t) hK hG hH (fun _ _ ↦ rfl) hw
    intro x
    have hx : (x : ℂ) ∈ X := x.property
    have he : diskValue x = x := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp hx))
    have h := hL t ht u hk (fun _ _ ↦ congrFun hb _) _ hx
    rwa [hu hx,diskExtension,he] at h
  have hc := (curvatureOperator_diskPath (restrictTest hK) (restrictTest hG) (restrictTest hH)
    c a 0 R).2
  refine ⟨R,hR,bound,hc.of_isClosed_subset isClosed_closure (closure_mono ?_)⟩
  rintro w ⟨t,ht,hw⟩
  exact ⟨(t,w),⟨⟨ht.1.le,ht.2⟩,mem_closedBall_zero_iff.mpr (bound t ht w hw).le⟩,hw⟩

/-- **紧映射族的不动点图与球面间隙**　设 $`E` 为实赋范空间，$`F:\mathbb R\times E\to E`
连续，$`0<r\le t\le1` 时的不动点 $`F(t,w)=w` 均满足 $`\|w\|<R`，
且 $`F([r,1]\times\overline B_R)` 的闭包紧。则该区间的不动点图紧，且存在
$`\delta>0` 使 $`t\in[r,1],\ \|w\|=R` 时 $`\|F(t,w)-w\|\ge\delta`。 -/
theorem fixed_graph_gap {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → E} {r R : ℝ} (hr : 0 < r) (hF : Continuous F)
    (hb : ∀ t ∈ Icc r 1, ∀ w, F (t,w) = w → ‖w‖ < R)
    (hk : IsCompact (closure (F '' (Icc r 1 ×ˢ closedBall 0 R)))) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc r 1 ∧ F p = p.2} ∧
      ∃ δ > 0, ∀ t ∈ Icc r 1, ∀ w, ‖w‖ = R → δ ≤ dist (F (t,w)) w := by
  constructor
  · apply ((show IsCompact (Icc r 1) from isCompact_Icc).prod hk).of_isClosed_subset
    · exact ((show IsClosed (Icc r 1) from isClosed_Icc).preimage
        (show Continuous (Prod.fst : ℝ × E → ℝ) from continuous_fst)).inter
          (isClosed_eq hF continuous_snd)
    intro p hp
    exact ⟨hp.1,subset_closure ⟨p,⟨hp.1,mem_closedBall_zero_iff.mpr
      (hb _ hp.1 _ hp.2).le⟩,hp.2⟩⟩
  · let A : Set (ℝ × E) := Icc r 1 ×ˢ sphere 0 R
    have ha : IsClosed A := isClosed_Icc.prod isClosed_sphere
    have hn (p : ℝ × E) (hp : p ∈ A) : F p ≠ p.2 := by
      intro he
      exact (hb p.1 hp.1 p.2 he).ne (mem_sphere_zero_iff_norm.mp hp.2)
    obtain ⟨δ,hδ,hgap⟩ := compact_displacement_gap ha
      (fun _ hp ↦ ⟨hr.le.trans hp.1.1,hp.1.2⟩) hF.continuousOn hk
      (fun p hp ↦ subset_closure ⟨p,⟨hp.1,sphere_subset_closedBall hp.2⟩,rfl⟩) hn
    exact ⟨δ,hδ,fun t ht w hw ↦ hgap (t,w) ⟨ht,mem_sphere_zero_iff_norm.mpr hw⟩⟩

/-- **正参数闭区间的不动点图紧与球面位移间隙**　设 $`K,G,H\in\mathrm{Test}`，
所有 $`0<t\le1` 的相应原弱解满足 $`u\le L` 于闭盘。存在 $`R>0`，使对每个
$`r>0`，集合 $`\{(t,w):r\le t\le1,\ T_t(w)=w\}` 紧，
并存在 $`\delta_r>0`，使 $`r\le t\le1,\ \|w\|_\infty=R` 时
$`\|T_t(w)-w\|_\infty\ge\delta_r`。 -/
theorem general_graph_and_gap (hK : Test K) (hG : Test G) (hH : Test H)
    (hL : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L) :
    ∃ R > 0, ∀ r : ℝ, 0 < r →
      IsCompact {p : ℝ × DiskFunction | p.1 ∈ Icc r 1 ∧
        generalOperator c a hK hG hH p.1 p.2 = p.2} ∧
      ∃ δ > 0, ∀ t ∈ Icc r 1, ∀ w, ‖w‖ = R → δ ≤ dist (generalOperator c a hK hG hH t w) w := by
  obtain ⟨R,hR,hb,_⟩ := general_compact hK hG hH hL
  let F := fun p : ℝ × DiskFunction ↦ generalOperator c a hK hG hH p.1 p.2
  let k := diskPathK c a (restrictTest hK) (restrictTest hG)
  let b := diskPathH c (restrictTest hH)
  let P := fun p : ℝ × DiskFunction ↦ (k p.1,b p.1,p.2)
  have hP : Continuous P :=
    (k.continuous.comp continuous_fst).prodMk ((b.continuous.comp continuous_fst).prodMk
      continuous_snd)
  have hF := continuous_curvatureOperator.comp hP
  change Continuous F at hF
  refine ⟨R,hR,fun r hr ↦ fixed_graph_gap (F := F) (R := R) hr hF ?_ ?_⟩
  · exact fun t ht ↦ hb t ⟨hr.trans_le ht.1,ht.2⟩
  · exact (curvatureOperator_diskPath (restrictTest hK) (restrictTest hG)
      (restrictTest hH) c a r R).2

end GeometricAnalysis.NegativeLiouville
end


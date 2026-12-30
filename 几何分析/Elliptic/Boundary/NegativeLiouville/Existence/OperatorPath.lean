module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Operator
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathBlend

set_option doc.verso true

/-!
# 曲率路径对应的紧算子族

记 $`C=C(X,\mathbb R)`。参数区间允许从任意正参数起步。
-/

public noncomputable section

open Filter Metric Set Real
open GeometricAnalysis.DiskTools.Neumann

namespace GeometricAnalysis.NegativeLiouville

/-- **连续系数族的紧变形**　设 $`S` 为拓扑空间中的紧集，
$`K,h:S\to C` 连续，$`R\in\mathbb R`。则 $`(s,w)\mapsto\mathcal T(K(s),h(s),w)`
在 $`S\times\overline B_C(0,R)` 上连续且像相对紧。 -/
theorem curvatureOperator_path {α : Type*} [TopologicalSpace α]
    {S : Set α} {K h : α → DiskFunction}
    (hS : IsCompact S) (hK : ContinuousOn K S) (hh : ContinuousOn h S) (R : ℝ) :
    let L := fun p : α × DiskFunction ↦ curvatureOperator (K p.1) (h p.1) p.2
    ContinuousOn L (S ×ˢ closedBall 0 R) ∧
      IsCompact (closure (L '' (S ×ˢ closedBall 0 R))) := by
  have h₁ : ContinuousOn (fun p : α × DiskFunction ↦ K p.1) (S ×ˢ closedBall 0 R) :=
    hK.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have h₂ : ContinuousOn (fun p : α × DiskFunction ↦ h p.1) (S ×ˢ closedBall 0 R) :=
    hh.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hL := continuous_curvatureOperator.comp_continuousOn
    (h₁.prodMk (h₂.prodMk continuous_snd.continuousOn))
  obtain ⟨B,hB⟩ := ((hS.image_of_continuousOn hK).union
    (hS.image_of_continuousOn hh)).isBounded.exists_norm_le
  have hC := curvatureOperator_compact (ι := α × DiskFunction)
    (K := fun p ↦ K p.1) (h := fun p ↦ h p.1)
    (w := fun p ↦ p.2) (S := S ×ˢ closedBall 0 R) (R := max B R)
    (fun p hp ↦ (hB _ (Or.inl ⟨p.1,hp.1,rfl⟩)).trans (le_max_left _ _))
    (fun p hp ↦ (hB _ (Or.inr ⟨p.1,hp.1,rfl⟩)).trans (le_max_left _ _))
    (fun p hp ↦ (mem_closedBall_zero_iff.mp hp.2).trans (le_max_right _ _))
  exact ⟨hL,hC⟩

/-- **闭盘上的边界系数路径**　对 $`H\in C`、$`c\in\mathbb R`，取
$`H_s=(1-s)c+sH`。 -/
@[expose] def diskPathH (c : ℝ) (H : DiskFunction) : C(ℝ,DiskFunction) :=
  (⟨fun p ↦ (1-p.1)*c + p.1 * H p.2,by fun_prop⟩ : C(ℝ × DiskPoint,ℝ)).curry

/-- **闭盘上的内部系数路径**　对 $`K,G\in C`、$`c,a\in\mathbb R`，取
$`K_s=(1-s)(a^2-2ac)+sK-s(1-s)G`。 -/
@[expose] def diskPathK (c a : ℝ) (K G : DiskFunction) : C(ℝ,DiskFunction) :=
  (⟨fun p ↦ (1-p.1)*(a^2-2*a*c) + p.1 * K p.2 - p.1*(1-p.1)*G p.2,
    by fun_prop⟩ : C(ℝ × DiskPoint,ℝ)).curry

/-- **闭盘系数路径和原标量路径相符**　若 $`K,G,H\in C` 分别与
$`K',G',H':\mathbb C\to\mathbb R` 在 $`X` 上相等，则对 $`c,a,s\in\mathbb R`，
有 $`K_s=K'_s,\ H_s=H'_s` 于 $`X`。 -/
theorem diskPath_eqOn {K G H : DiskFunction} {K' G' H' : Scalar}
    (hK : EqOn (diskExtension K) K' X) (hG : EqOn (diskExtension G) G' X)
    (hH : EqOn (diskExtension H) H' X) (c a s : ℝ) :
    EqOn (diskExtension (diskPathK c a K G s)) (pathK c a K' G' s) X ∧
      EqOn (diskExtension (diskPathH c H s)) (pathH c H' s) X := by
  constructor
  · intro x hx
    unfold pathK
    rw [← hK hx,← hG hx]
    rfl
  intro x hx
  unfold pathH
  rw [← hH hx]
  rfl

/-- **保势路径的不动点紧变形**　对每个 $`K,G,H\in C` 与 $`c,a,s,R\in\mathbb R`，
$`(t,w)\mapsto\mathcal T(K_t,H_t,w)` 在 $`[s,1]\times\overline B_C(0,R)`
上连续且像相对紧。 -/
theorem curvatureOperator_diskPath (K G H : DiskFunction) (c a s R : ℝ) :
    let L := fun p : ℝ × DiskFunction ↦
      curvatureOperator (diskPathK c a K G p.1) (diskPathH c H p.1) p.2
    ContinuousOn L (Icc s 1 ×ˢ closedBall 0 R) ∧
      IsCompact (closure (L '' (Icc s 1 ×ˢ closedBall 0 R))) :=
  curvatureOperator_path isCompact_Icc (diskPathK c a K G).continuous.continuousOn
    (diskPathH c H).continuous.continuousOn R

/-- **常内部曲率变形的紧性**　对每个 $`H\in C` 和 $`R\in\mathbb R`，
$`(t,w)\mapsto\mathcal T(-t,H,w)` 在 $`[0,1]\times\overline B_C(0,R)`
上连续且像相对紧。 -/
theorem curvatureOperator_constPath (H : DiskFunction) (R : ℝ) :
    let L := fun p : ℝ × DiskFunction ↦ curvatureOperator (constantDisk (-p.1)) H p.2
    ContinuousOn L (Icc 0 1 ×ˢ closedBall 0 R) ∧
      IsCompact (closure (L '' (Icc 0 1 ×ˢ closedBall 0 R))) :=
  curvatureOperator_path isCompact_Icc
    (constantDisk.continuous.comp continuous_neg).continuousOn continuousOn_const R

/-- **固定内曲率的仿射边界变形**　对 $`K,H\in C` 和 $`c,R\in\mathbb R`，
$`(t,w)\mapsto\mathcal T(K,H_t,w)` 在 $`[0,1]\times\overline B_C(0,R)`
上连续且像相对紧。 -/
theorem curvatureOperator_affinePath (K H : DiskFunction) (c R : ℝ) :
    let L := fun p : ℝ × DiskFunction ↦ curvatureOperator K (diskPathH c H p.1) p.2
    ContinuousOn L (Icc 0 1 ×ˢ closedBall 0 R) ∧
      IsCompact (closure (L '' (Icc 0 1 ×ˢ closedBall 0 R))) :=
  curvatureOperator_path isCompact_Icc continuousOn_const (diskPathH c H).continuous.continuousOn R

end GeometricAnalysis.NegativeLiouville
end

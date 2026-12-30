module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.NormalCondition
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.GeneralCompact

set_option doc.verso true

/-!
# 保势变形的爆破位置与统一先验界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {c a r : ℝ} {s : ℕ → Solution} {t : ℕ → ℝ} {p : ℂ} {K G H : Scalar}

/-- **保势路径的爆破点必为原势的临界点**　设 $`c<a<2c`，$`K,H,G` 在闭盘附近
为 $`C^1`，$`H` 在开盘调和，$`0<t_n\le1,t_n\to r\in[0,1]`。
设标量弱解列的系数是保势路径的 $`K_{t_n}\le0,H_{t_n}`，分别在闭盘和圆周
$`C^1` 收敛到 $`K_r<0,H_r>0`。若 $`p\in S_1`，$`K(p)<0`，
$`H(p)>\sqrt{|K(p)|}`，$`G` 在 $`p` 附近等于路径修正项，
则 $`\nabla\Phi(K,H)(p)=0`，包括 $`r=0`。 -/
theorem kw_path_critical (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hH : Test H) (hG : Test G)
    (ht : ∀ n, t n ∈ Ioc 0 1) (hr : r ∈ Icc 0 1) (ht' : Tendsto t atTop (𝓝 r))
    (hsk : ∀ n, (s n).K = pathK c a K G (t n))
    (hsh : ∀ n, EqOn (s n).h (pathH c H (t n)) Y)
    (cv : Converges s (pathK c a K G r) (pathH c H r))
    (hp : p ∈ S₁ s (pathK c a K G r) (pathH c H r))
    (hk : K p < 0) (hh : √|K p| < H p)
    (he : G =ᶠ[𝓝 p] pathCorrection c a K H)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) (hn : ∀ n, ∀ z ∈ X, (s n).K z ≤ 0) :
    ∇ (Phi K H) p = 0 := by
  have htan := kw_path_tangent hca hac hK hH hG ht hr ht' hsk hsh cv hp hk hh he
  obtain ⟨σ,y,v,hσ,hl⟩ := extract_peak_limit cv hp.1
  let P := pathH a (Phi K H) r p
  have hgap : pathH c H r p < P := (path_quadratic hca hac hr hk hh).1
  have hP : 0 < P := (cv.pos p hp.2.1).trans hgap
  have hPe : Phi (pathK c a K G r) (pathH c H r) p = P :=
    (path_branch hca hac hr hk hh he.self_of_nhds).2.2
  let E := fun (u : ℝ) z ↦ fderiv ℝ K z - (1-u) • fderiv ℝ G z
  have rel (w : ℂ) :
      (fderiv ℝ H p + (1/(2*P)) • E r p) w = 0 ↔ fderiv ℝ (Phi K H) p w = 0 := by
    have hrel := kw_path_affine_relation hca hac hK hH hG hp.2.1 hk hh he r w
    change _ + 2*P*_ = 2*(P-pathH c H r p)*_ at hrel
    change fderiv ℝ H p w + 1/(2*P)*(fderiv ℝ K p w - (1-r)*fderiv ℝ G p w) = 0 ↔ _
    have hδ := sub_pos.mpr hgap
    field_simp
    constructor
    · intro h
      apply (mul_eq_zero.mp (show 2*(P-pathH c H r p)*fderiv ℝ (Phi K H) p w = 0
        by linarith only [h,hrel])).resolve_left (by positivity)
    · intro h
      rw [h,mul_zero] at hrel
      linarith only [hrel]
  have hE : ContinuousOn ↿E (Icc (0:ℝ) 1 ×ˢ X) := by
    have h₁ : ContinuousOn (fderiv ℝ K) X :=
      fun z hz ↦ ((hK z hz).continuousAt_fderiv (by decide)).continuousWithinAt
    have h₂ : ContinuousOn (fderiv ℝ G) X :=
      fun z hz ↦ ((hG z hz).continuousAt_fderiv (by decide)).continuousWithinAt
    apply ContinuousOn.sub
    · exact h₁.comp continuousOn_snd (fun _ h ↦ h.2)
    · exact (continuousOn_const.sub continuousOn_fst).smul
        (h₂.comp continuousOn_snd (fun _ h ↦ h.2))
  have hEc (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ContinuousOn (E u) X :=
    hE.comp (f := fun z ↦ (u,z)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ h ↦ ⟨hu,h⟩)
  have htσ (j : ℕ) : (t ∘ σ) j ∈ Icc (0:ℝ) 1 := ⟨(ht _).1.le,(ht _).2⟩
  have hlim := path_uniform (f := E) (isCompact_closedBall _ _) hE htσ hr
    (ht'.comp hσ.tendsto_atTop)
  have hnormal := hl.normal_condition (cv.subseq hσ) ⟨S_subseq hσ hp.1,hp.2⟩ hH hhar
    (fun j ↦ hEc _ (htσ j)) (hEc r hr) hlim
    (fun j w _ hα ↦ (s (σ j)).kw_path_pull hK hH hG (ht _).1.ne' (hsk _) (hsh _)
      (hn _) w hα) (by rw [hPe]; exact (rel _).mpr htan)
  rw [hPe] at hnormal
  exact kw_grad_zero hp.2.1 ((rel _).mp hnormal) htan

/-- **一般负曲率保势路径的统一上界**　设 $`c<a<2c`，$`K,H` 在闭盘每点光滑，
$`H` 在开盘调和，$`K<0` 于闭盘，$`H>\sqrt{|K|}` 且 $`\nabla\Phi\ne0` 于圆周。
则存在闭盘附近光滑的修正 $`G`，在圆周附近等于路径修正项，及 $`L\in\mathbb R`。
对 $`0\le t\le1`，$`K_t<0` 于闭盘，圆周上 $`H_t>\sqrt{|K_t|}`，
$`\Phi_t=(1-t)a+t\Phi,\ \nabla\Phi_t=t\nabla\Phi`。对所有 $`0<t\le1`，
系数为 $`K_t,H_t|_Y` 的标量弱解在闭盘均满足 $`u\le L`。 -/
theorem winding_path_upper (hca : c < a) (hac : a < 2 * c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x)
    (hn : ∀ x ∈ Y, ∇ (Phi K H) x ≠ 0)
    (hhar : HarmonicContOnCl H (ball (0:ℂ) 1)) :
    ∃ (G : Scalar) (L : ℝ), (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, pathK c a K G t x < 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Y, √|pathK c a K G t x| < pathH c H t x ∧
        Phi (pathK c a K G t) (pathH c H t) x = pathH a (Phi K H) t x ∧
        ∇ (Phi (pathK c a K G t) (pathH c H t)) x = t • ∇ (Phi K H) x) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
        EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L := by
  refine exists_general_upper hca hac hK hH hk hh hn ?_
  intro G hG hneg s t r p ht hr ht' hsk hsh cv hp hk' hh' he
  refine kw_path_critical hca hac (fun x hx ↦ (hK x hx).of_le (by simp))
    (fun x hx ↦ (hH x hx).of_le (by simp)) (fun x hx ↦ (hG x hx).of_le (by simp))
    ht hr ht' hsk hsh cv hp hk' hh' he hhar ?_
  intro n z hz
  rw [hsk]
  exact (hneg _ ⟨(ht n).1.le,(ht n).2⟩ z hz).le

end GeometricAnalysis.NegativeLiouville
end


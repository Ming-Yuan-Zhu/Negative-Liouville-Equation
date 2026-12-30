module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.KWGeneralPath
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Location

set_option doc.verso true

/-!
# 一般负曲率保势路径的上界与临界点判据
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a : ℝ}

/-- **一般路径上界失效产生同列超临界爆破**　设 $`K,H,G` 在闭盘每点光滑，
$`K_t=(1-t)(a^2-2ac)+tK-t(1-t)G`、$`H_t=(1-t)c+tH` 在 $`0\le t\le1` 满足
$`K_t<0` 于闭盘、$`H_t>\sqrt{|K_t|}` 于圆周。若 $`0<t\le1` 的对应原弱解
没有共同上界，则存在 $`t_n\in(0,1]` 趋于 $`r\in[0,1]`、对应弱解列 $`s_n` 及
$`p\in S_1`，且系数分别在闭盘与圆周 $`C^1` 收敛到 $`K_r,H_r`。 -/
theorem general_failure (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x)
    (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x)
    (hneg : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, pathK c a K G t x < 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Y, √|pathK c a K G t x| < pathH c H t x)
    (hu : ¬ ∃ L : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L) :
    ∃ (s : ℕ → Solution) (t : ℕ → ℝ) (r : ℝ) (p : ℂ),
      (∀ n, t n ∈ Ioc 0 1) ∧ r ∈ Icc 0 1 ∧ Tendsto t atTop (𝓝 r) ∧
      (∀ n, (s n).K = pathK c a K G (t n)) ∧
      (∀ n, EqOn (s n).h (pathH c H (t n)) Y) ∧
      Converges s (pathK c a K G r) (pathH c H r) ∧
      p ∈ S₁ s (pathK c a K G r) (pathH c H r) := by
  push Not at hu
  choose t ht u hk hb z hz hl using fun n : ℕ ↦ hu n
  have ht' : ∀ n, t n ∈ Icc 0 1 := fun n ↦ ⟨(ht n).1.le,(ht n).2⟩
  obtain ⟨r,hr,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq ht'
  have cv : Converges (u ∘ σ) (pathK c a K G r) (pathH c H r) :=
    converges_path hK hG hH (fun n ↦ ht' _) hr hlim (hneg r hr)
      (fun _ hx ↦ (sqrt_nonneg _).trans_lt (hpos _ hr _ hx)) (fun n ↦ hk _) (fun n ↦ hb _)
  obtain ⟨p,hp,τ,hτ,hz'⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (show ∀ n, (z ∘ σ) n ∈ X from fun _ ↦ hz _)
  have htop : Tendsto (fun n ↦ (u n).u (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hl n).le) tendsto_natCast_atTop_atTop
  have hs : p ∈ S ((u ∘ σ) ∘ τ) := ⟨hp,(z ∘ σ) ∘ τ,fun n ↦ hz _,hz',
    htop.comp (hσ.comp hτ).tendsto_atTop⟩
  have hy := (blowup_location (cv.subseq hτ) hs).1
  have hm := sqrt_pos.mpr (abs_pos.mpr (hneg r hr p hp).ne)
  exact ⟨_,(t ∘ σ) ∘ τ,r,p,fun n ↦ ht _,hr,hlim.comp hτ.tendsto_atTop,
    fun n ↦ hk _,fun n ↦ hb _,cv.subseq hτ,hs,hy,(one_lt_div hm).mpr (hpos r hr p hy)⟩

/-- **保势路径的一致上界判据**　设 $`K,H,G` 在闭盘每点光滑，
$`K<0` 于闭盘、$`H>\sqrt{|K|}` 且 $`\nabla\Phi\ne0` 于圆周。
设圆周附近 $`G=(\Phi-a)^2-2(\Phi-a)(H-c)`，并且对所有 $`t\in[0,1]`，
$`K_t<0` 于闭盘、$`H_t>\sqrt{|K_t|}` 于圆周。若对每列
$`t_n\in(0,1]` 趋于 $`r\in[0,1]` 的相应弱解，当系数 $`C^1` 收敛到
$`K_r,H_r` 时，每个超临界爆破点 $`p` 均有 $`\nabla\Phi(p)=0`，
则路径在全部 $`t\in(0,1]` 上的原弱解具有统一上界。 -/
theorem general_upper (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x)
    (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x) (hG : ∀ x ∈ X, ContDiffAt ℝ ∞ G x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x)
    (he : ∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H)
    (hneg : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, pathK c a K G t x < 0)
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Y, √|pathK c a K G t x| < pathH c H t x)
    (hn : ∀ x ∈ Y, ∇ (Phi K H) x ≠ 0)
    (hcrit : ∀ (s : ℕ → Solution) (t : ℕ → ℝ) (r : ℝ) (p : ℂ),
      (∀ n, t n ∈ Ioc 0 1) → r ∈ Icc 0 1 → Tendsto t atTop (𝓝 r) →
      (∀ n, (s n).K = pathK c a K G (t n)) →
      (∀ n, EqOn (s n).h (pathH c H (t n)) Y) →
      Converges s (pathK c a K G r) (pathH c H r) →
      p ∈ S₁ s (pathK c a K G r) (pathH c H r) →
      K p < 0 → √|K p| < H p →
      G =ᶠ[𝓝 p] pathCorrection c a K H → ∇ (Phi K H) p = 0) :
    ∃ L : ℝ, ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L := by
  by_contra hu
  obtain ⟨s,t,r,p,ht,hr,hlim,hsk,hsh,cv,hp⟩ := general_failure hK hH hG hneg hpos hu
  exact hn p hp.2.1 (hcrit s t r p ht hr hlim hsk hsh cv hp
    (hk p hp.1.1) (hh p hp.2.1) (he p hp.2.1))

/-- **具有一致解上界的负曲率保势路径**　令 $`c<a<2c`，$`K,H` 在闭盘每点
光滑，$`K<0` 于闭盘、$`H>\sqrt{|K|}` 且 $`\nabla\Phi\ne0` 于圆周。
假定对任意在闭盘每点光滑且使各 $`K_t<0` 的 $`G`，以及 $`t_n\in(0,1]`
趋于 $`r\in[0,1]` 的相应弱解列，若系数 $`C^1` 收敛到 $`K_r,H_r`，则每个
$`G=(\Phi-a)^2-2(\Phi-a)(H-c)` 在其附近成立的超临界爆破点 $`p` 均满足
$`\nabla\Phi(p)=0`。则存在这样一个光滑 $`G`，上述修正公式在整个圆周附近成立，
对所有 $`0\le t\le1` 有 $`K_t<0` 于闭盘，圆周上
$`H_t>\sqrt{|K_t|},\ \Phi_t=(1-t)a+t\Phi,\ \nabla\Phi_t=t\nabla\Phi`，
且所有 $`0<t\le1` 的对应原弱解在闭盘有统一上界。 -/
theorem exists_general_upper (hca : c < a) (hac : a < 2 * c)
    (hK : ∀ x ∈ X, ContDiffAt ℝ ∞ K x) (hH : ∀ x ∈ X, ContDiffAt ℝ ∞ H x)
    (hk : ∀ x ∈ X, K x < 0) (hh : ∀ x ∈ Y, √|K x| < H x)
    (hn : ∀ x ∈ Y, ∇ (Phi K H) x ≠ 0)
    (hcrit : ∀ G : Scalar, (∀ x ∈ X, ContDiffAt ℝ ∞ G x) →
      (∀ u ∈ Icc (0:ℝ) 1, ∀ x ∈ X, pathK c a K G u x < 0) →
      ∀ (s : ℕ → Solution) (t : ℕ → ℝ) (r : ℝ) (p : ℂ),
      (∀ n, t n ∈ Ioc 0 1) → r ∈ Icc 0 1 → Tendsto t atTop (𝓝 r) →
      (∀ n, (s n).K = pathK c a K G (t n)) →
      (∀ n, EqOn (s n).h (pathH c H (t n)) Y) →
      Converges s (pathK c a K G r) (pathH c H r) →
      p ∈ S₁ s (pathK c a K G r) (pathH c H r) →
      K p < 0 → √|K p| < H p →
      G =ᶠ[𝓝 p] pathCorrection c a K H → ∇ (Phi K H) p = 0) :
    ∃ (G : Scalar) (L : ℝ), (∀ x ∈ X, ContDiffAt ℝ ∞ G x) ∧
      (∀ x ∈ Y, G =ᶠ[𝓝 x] pathCorrection c a K H) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, pathK c a K G t x < 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ Y, √|pathK c a K G t x| < pathH c H t x ∧
        Phi (pathK c a K G t) (pathH c H t) x = pathH a (Phi K H) t x ∧
        ∇ (Phi (pathK c a K G t) (pathH c H t)) x = t • ∇ (Phi K H) x) ∧
      ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
        EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L := by
  obtain ⟨G,hG,he,hm⟩ := exists_path_correction c a hK hH hk hh
  have hneg (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℂ) (hx : x ∈ X) : pathK c a K G t x < 0 := by
    obtain ⟨r,hr,hr',hr''⟩ := hm x hx
    exact path_negative hca hac ht hr (hk x hx) hr' hr''
  have hpos (t : ℝ) (ht : t ∈ Icc 0 1) (x : ℂ) (hx : x ∈ Y) :=
    path_branch hca hac ht (hk x (sphere_subset_closedBall hx)) (hh x hx) (he x hx).eq_of_nhds
  obtain ⟨L,hL⟩ := general_upper hK hH hG hk hh he hneg
    (fun _ ht _ hx ↦ (hpos _ ht _ hx).2.1) hn (hcrit G hG hneg)
  refine ⟨G,L,hG,he,hneg,?_,hL⟩
  intro t ht x hx
  have hy := sphere_subset_closedBall hx
  obtain ⟨_,h₁,h₂⟩ := hpos t ht x hx
  exact ⟨h₁,h₂,gradient_path hca hac ht (hK x hy).continuousAt (hH x hy).continuousAt
    (hk x hy) (hh x hx) (he x hx)⟩

end GeometricAnalysis.NegativeLiouville
end


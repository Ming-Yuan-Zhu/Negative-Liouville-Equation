module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Exterior

set_option doc.verso true

/-!
# 局部质量差与发散子列
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {r : ℝ}

/-- **局部正整数量子必为单个量子**　设圆盘弱解列的系数分别在闭盘和圆周上
$`C^1` 收敛到 $`K<0,h>0`，$`p\in Y,r>0`。若人工交界上一致趋于 $`-\infty`，
$`A_n(U)+B_n(U)` 有统一上界，且 $`B_n(U)-A_n(U)\to2\pi m`，其中
$`m\in\mathbb N,m\ge1`，则总面积一致有界，$`m=1`，
$`\int_{D\cap E}e^{u_n},A_n(E),B_n(E)` 都趋于零。 -/
theorem local_quantum (cv : Converges s K h) (hp : p ∈ Y) (hr : 0 < r)
    (hl : InterfaceLow s p r)
    (hb : BddAbove (range fun n ↦ (s n).A (U p r) + (s n).B (U p r)))
    {m : ℕ} (hm : 1 ≤ m)
    (hd : Tendsto (fun n ↦ (s n).B (U p r) - (s n).A (U p r)) atTop (𝓝 (2 * π * m))) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧ m = 1 ∧
    Tendsto (fun n ↦ (s n).volumeOn (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).A (E p r)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (s n).B (E p r)) atTop (𝓝 0) := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hle : 2 * π - 2 * π * m ≤ 0 :=
    sub_nonpos.mpr (le_mul_of_one_le_right (by positivity) hmr)
  have hδ := (hd.const_sub (2 * π)).max (tendsto_const_nhds (x := (0 : ℝ)))
  rw [max_eq_right hle] at hδ
  have hd' : Tendsto (fun n ↦ (s n).deficit p r) atTop (𝓝 0) := by
    simpa only [Solution.deficit, sub_sub_eq_add_sub, sub_add_eq_add_sub] using hδ
  obtain ⟨hv,hb',ha,he,hlim⟩ := exterior_vanishing cv hp hr hb hl hd'
  refine ⟨hb',?_,hv,ha,he⟩
  have ht : (m : ℝ) = 1 := mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
    ((tendsto_nhds_unique hd hlim).trans (mul_one _).symm)
  exact_mod_cast ht

/-- **局部两种质量极限与交界衰减**　对 $`p\in\mathbb C`，存在 $`0<r<2`，
$`m\in\mathbb N,m\ge1` 和 $`\beta\in\mathbb R` 使
$`A_n(U)\to m\beta`，$`B_n(U)\to m(\beta+2\pi)`，
$`u_n\to-\infty` 在 $`X\cap\partial B_r(p)` 上一致成立。 -/
@[expose] def LocalMassLimits (s : ℕ → Solution) (p : ℂ) : Prop :=
  ∃ (r : ℝ) (m : ℕ) (β : ℝ), 0 < r ∧ r < 2 ∧ 1 ≤ m ∧ InterfaceLow s p r ∧
    Tendsto (fun n ↦ (s n).A (U p r)) atTop (𝓝 (m * β)) ∧
    Tendsto (fun n ↦ (s n).B (U p r)) atTop (𝓝 (m * (β + 2 * π)))

/-- **局部两种质量极限推出总面积一致有界**　若圆盘弱解列的系数在闭盘、圆周分别
$`C^1` 收敛到 $`K<0,h>0`，且 $`p\in Y` 处满足上述局部两种质量极限和交界衰减，
则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem LocalMassLimits.bounded (hl : LocalMassLimits s p)
    (cv : Converges s K h) (hp : p ∈ Y) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  obtain ⟨r,m,β,hr,_,hm,hlo,ha,hb⟩ := hl
  have ht := hb.sub ha
  rw [show (m : ℝ) * (β + 2 * π) - m * β = 2 * π * m by ring] at ht
  exact (local_quantum cv hp hr hlo (ha.add hb).bddAbove_range hm ht).1

/-- **无上界时选出趋于无穷的子列**　对 $`v:\mathbb N\to\mathbb R`，若值域无上界，
则存在严格递增的 $`\sigma:\mathbb N\to\mathbb N` 使 $`v_{\sigma(n)}\to+\infty`。 -/
theorem unbounded_subsequence {v : ℕ → ℝ} (h : ¬ BddAbove (range v)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (v ∘ σ) atTop atTop := by
  apply subseq_tendsto_of_neBot
  refine atTop_basis.inf_neBot_iff.mpr ?_
  intro b _ W hW
  have hf : ∃ᶠ n in atTop, b ≤ v n := by
    intro hn
    exact h (IsBoundedUnder.bddAbove_range ⟨b, eventually_map.mpr
      (hn.mono fun _ hg ↦ (lt_of_not_ge hg).le)⟩)
  obtain ⟨n,hn,hw⟩ := (hf.and_eventually (show ∀ᶠ n in atTop, v n ∈ W from hW)).exists
  exact ⟨v n, hn, hw⟩

/-- **发散子列上的局部信息足以控制整列**

设圆盘弱解列的系数分别在闭盘和圆周上 $`C^1` 收敛到 $`K<0,h>0`，$`p\in S_1`。
假设对每个总面积趋于正无穷的严格递增子列 $`\sigma`，都能再取严格递增子列
$`\tau`，使 $`u_{\sigma(\tau(n))}` 在 $`p` 处满足局部两种质量极限和交界衰减。
则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem bounded_of_local_subsequences (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hl : ∀ σ : ℕ → ℕ, StrictMono σ →
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ LocalMassLimits (s ∘ σ ∘ τ) p) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  by_contra hu
  obtain ⟨σ,hσ,hinf⟩ := unbounded_subsequence hu
  obtain ⟨τ,hτ,ht⟩ := hl σ hσ hinf
  exact not_bddAbove_of_tendsto_atTop (hinf.comp hτ.tendsto_atTop)
    (ht.bounded (cv.subseq (hσ.comp hτ)) hp.2.1)

end GeometricAnalysis.NegativeLiouville
end

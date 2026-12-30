module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Pullback
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Morse
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Local
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Concentration
public import «几何分析».Elliptic.Boundary.NegativeLiouville.FiniteSet
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Location
public import «几何分析».Elliptic.Boundary.NegativeLiouville.CriticalDisk

set_option doc.verso true

/-!
# 有限面积下的爆破集与带局部条件的不共存定理
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {m : ℕ} {p : ℂ}

/-- **有界面积下的爆破集**　设圆盘弱解列满足 $`K_n\to K<0` 于 $`C^1(X)`、
$`h_n\to h>0` 于 $`C^1(Y)`。若 $`\sup_n\int_D e^{u_n}<\infty`，
则 $`S_0=\varnothing`，$`S=S_1`，且 $`S` 有限。 -/
theorem finite_area_conclusions (cv : Converges s K h)
    (hb : BddAbove (range fun n ↦ (s n).volumeOn X)) :
    S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite :=
  ⟨S₀_empty_of_bounded cv hb, blowup_eq_supercritical cv hb, S_finite_of_bounded cv hb⟩

/-- **局部质量极限条件下的不共存**　圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`p\in S_1`。若每条总面积趋于正无穷的子列
都可再取子列，使某个 $`0<r<2` 的人工交界上一致趋于 $`-\infty`，且
$`A_n(U)\to j\gamma,B_n(U)\to j(\gamma+2\pi)`（$`j\in\mathbb N,j\ge1,\gamma\in\mathbb R`），
则整列总面积一致有界，$`S_0=\varnothing`。 -/
theorem noncoexistence_of_local_subsequences (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    (hl : ∀ σ : ℕ → ℕ, StrictMono σ →
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ LocalMassLimits (s ∘ σ ∘ τ) p) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧ S₀ s K h = ∅ := by
  have hb := bounded_of_local_subsequences cv hp hl
  exact ⟨hb,S₀_empty_of_bounded cv hb⟩

/-- **归一化剖面条件**　圆盘弱解列有 $`a_n\in D`、$`q\in\mathbb C` 和
在闭盘各点附近为 $`C^1` 的实函数 $`v`，对每个 $`r>0`，
$`u_n^{a_n}\to v,\ \nabla u_n^{a_n}\to\nabla v` 在 $`X\setminus B_r(q)` 上一致成立。 -/
@[expose] def HasProfile (s : ℕ → Solution) : Prop :=
  ∃ (a : ℕ → ℂ) (q : ℂ) (v : Scalar), (∀ n, ‖a n‖ < 1) ∧ Test v ∧
    (∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n ↦ pulled (s n) (a n)) v atTop (X \ ball q r)) ∧
    (∀ r : ℝ, 0 < r →
      TendstoUniformlyOn (fun n ↦ ∇ (pulled (s n) (a n))) (∇ v) atTop (X \ ball q r))

/-- **超临界点的两种充分条件**　若圆盘弱解列的系数在闭盘和圆周分别 $`C^1`
收敛到 $`K<0,h>0`，$`p\in Y`，且满足下列任一条件，即存在 $`R>0,\alpha,\beta\in\mathbb R`
使两种曲率质量在 $`B_R(p)` 内弱收敛到 $`\alpha\delta_p,\beta\delta_p` 且
$`\beta-\alpha\ge2\pi`，或满足归一化剖面条件，则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem bounded_of_atoms_or_profile (cv : Converges s K h) (hp : p ∈ Y)
    (hl : (∃ R α β : ℝ, 0 < R ∧ 2 * π ≤ β - α ∧ Atoms s p R α β) ∨ HasProfile s) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  rcases hl with ⟨R,α,β,hR,hd,ha⟩ | ⟨a,q,v,ha,hv,h₀,h₁⟩
  · exact (ha.concentration cv hp hd (show 0 < R/4 by positivity) (by linarith)).1
  · exact bounded_of_profile cv ha hv h₀ h₁

/-- **有限指数序列的稳定区域**　$`P` 是至多含 $`m` 点的圆周有限子集，
$`X\setminus P` 中每点有一个邻域使解列最终稳定，$`P` 中每点的任意正半径
邻域内解列最终不稳定。 -/
@[expose] def StableAway (s : ℕ → Solution) (P : Set ℂ) (m : ℕ) : Prop :=
  P ⊆ Y ∧ P.Finite ∧ P.ncard ≤ m ∧
    (∀ z ∈ X \ P, ∃ r > 0, ∀ᶠ n in atTop, (s n).Stable (ball z r)) ∧
    (∀ z ∈ P, ∀ r > 0, ∀ᶠ n in atTop, ¬ (s n).Stable (ball z r))

/-- **面积无界时超临界点所在的稳定子列**　设圆盘弱解列的系数分别在闭盘和
圆周 $`C^1` 收敛到 $`K<0,h>0`，每项 Morse 指数至多为 $`m\in\mathbb N`，$`p\in S_1`。
若总面积无上界，则存在严格递增的 $`\sigma:\mathbb N\to\mathbb N` 和有限集
$`P\subset Y, |P|\le m`，使子列总面积趋于正无穷，$`p` 仍属其 $`S_1`，
子列满足上述稳定区域条件，且其任意严格递增子列既不满足归一化剖面条件，
也不存在 $`R>0,\alpha,\beta\in\mathbb R,\beta-\alpha\ge2\pi` 使两种曲率质量在
$`B_R(p)` 内弱收敛到 $`\alpha\delta_p,\beta\delta_p`。 -/
theorem divergent_stable_subsequence (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hp : p ∈ S₁ s K h) (hu : ¬ BddAbove (range fun n ↦ (s n).volumeOn X)) :
    ∃ (σ : ℕ → ℕ) (P : Set ℂ), StrictMono σ ∧
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop ∧
      p ∈ S₁ (s ∘ σ) K h ∧ StableAway (s ∘ σ) P m ∧
      ∀ τ : ℕ → ℕ, StrictMono τ →
        ¬ ((∃ R α β : ℝ, 0 < R ∧ 2 * π ≤ β - α ∧ Atoms (s ∘ σ ∘ τ) p R α β) ∨
          HasProfile (s ∘ σ ∘ τ)) := by
  obtain ⟨ρ,hρ,hdiv⟩ := unbounded_subsequence hu
  obtain ⟨η,hη,P,hP⟩ := stable_subseq (s := s ∘ ρ) (m := m) (fun n ↦ hi (ρ n))
  have hσ := hρ.comp hη
  have ht := hdiv.comp hη.tendsto_atTop
  refine ⟨ρ ∘ η,P,hσ,ht,⟨S_subseq hσ hp.1,hp.2⟩,hP,?_⟩
  intro τ hτ hw
  exact not_bddAbove_of_tendsto_atTop (ht.comp hτ.tendsto_atTop)
    (bounded_of_atoms_or_profile (cv.subseq (hσ.comp hτ)) hp.2.1 hw)

/-- **有限 Morse 指数与局部提取条件下的不共存**

设圆盘弱解列的系数分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，每项 Morse 指数
至多为 $`m\in\mathbb N`，且 $`S_1\ne\varnothing`。对每条总面积趋于正无穷、
具有上述稳定区域 $`X\setminus P` 的子列 $`s_\sigma`，假设对每个 $`p\in S_1(s_\sigma)`
均可细取子列，满足归一化剖面条件或存在 $`R>0,\alpha,\beta\in\mathbb R`，
使两种曲率质量在 $`B_R(p)` 内弱收敛到 $`\alpha\delta_p,\beta\delta_p` 且
$`\beta-\alpha\ge2\pi`。则整列总面积一致有界，$`S_0=\varnothing`，
$`S=S_1` 且 $`S` 有限。 -/
theorem noncoexistence_of_extraction (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hs : (S₁ s K h).Nonempty)
    (hl : ∀ (σ : ℕ → ℕ) (P : Set ℂ), StrictMono σ →
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop →
      StableAway (s ∘ σ) P m → ∀ p ∈ S₁ (s ∘ σ) K h,
        ∃ τ : ℕ → ℕ, StrictMono τ ∧
          ((∃ R α β : ℝ, 0 < R ∧ 2 * π ≤ β - α ∧ Atoms (s ∘ σ ∘ τ) p R α β) ∨
            HasProfile (s ∘ σ ∘ τ))) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  have hb : BddAbove (range fun n ↦ (s n).volumeOn X) := by
    by_contra hu
    obtain ⟨p,hp⟩ := hs
    obtain ⟨σ,P,hσ,ht,hp',hP,hn⟩ := divergent_stable_subsequence cv hi hp hu
    obtain ⟨τ,hτ,hw⟩ := hl σ P hσ ht hP p hp'
    exact hn τ hτ hw
  exact ⟨hb,finite_area_conclusions cv hb⟩

end GeometricAnalysis.NegativeLiouville
end

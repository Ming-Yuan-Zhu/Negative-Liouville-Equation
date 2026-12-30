module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Main
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Zoom
public import «几何分析».Elliptic.Boundary.NegativeLiouville.BubbleScale
public import «几何分析».Elliptic.Boundary.NegativeLiouville.IndexMap

set_option doc.verso true

/-!
# 单个负曲率半平面泡与全盘面积
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {s : ℕ → Solution} {K h : Scalar} {p : ℂ} {y : ℕ → ℂ} {l : ℕ → ℝ} {m : ℕ}

/-- **边界峰的自然尺度**　设 $`s_n` 是圆盘弱解列，$`y_n\in\mathbb C`，令
$`\ell_n=\exp(-u_n(y_n)/2)`。 -/
@[expose] def peakScale (s : ℕ → Solution) (y : ℕ → ℂ) (n : ℕ) :=
  exp (-(s n).u (y n) / 2)

/-- **边界近似极大点**　$`p\in\mathbb C`，$`y_n\in Y,y_n\to p`，
$`\ell_n=\exp(-u_n(y_n)/2)\to0`。对每个 $`R,\varepsilon>0`，
充分大的 $`n` 满足 $`u_n\le u_n(y_n)+\varepsilon` 于
$`X\cap\overline B_{R\ell_n}(y_n)`。 -/
@[expose] def BoundaryPeak (s : ℕ → Solution) (p : ℂ) (y : ℕ → ℂ) : Prop :=
  (∀ n, y n ∈ Y) ∧ Tendsto y atTop (𝓝 p) ∧ Tendsto (peakScale s y) atTop (𝓝 0) ∧
    ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
      ∀ x ∈ X, dist x (y n) ≤ R * peakScale s y n → (s n).u x ≤ (s n).u (y n) + ε

/-- **爆破点的边界近似极大点选取**　若圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`p\in S`，则在同一序列上存在上述边界近似极大点列。 -/
theorem exists_boundaryPeak (cv : Converges s K h) (hp : p ∈ S s) :
    ∃ y : ℕ → ℂ, BoundaryPeak s p y := by
  obtain ⟨y,R,a,hy,hyp,_,ht,hR,_,ha,hup⟩ := select_boundary_peak_sharp cv hp
  refine ⟨y,hy,hyp,ht,?_⟩
  intro B ε _ he
  filter_upwards [tendsto_atTop.mp hR B,ha.eventually_le_const he,hup] with n hn hn' hm
  intro x hx hd
  exact (hm x hx (hd.trans (mul_le_mul_of_nonneg_right hn (exp_pos _).le))).trans
    (add_le_add le_rfl hn')

/-- **边界峰的标准半平面极限**　给定负曲率标准泡 $`w`，记
$`z_n(x)=i(1-\overline{y_n}x)/\ell_n`。对每个 $`R,\varepsilon>0`，
所有充分大的 $`n` 满足 $`|u_n(x)+2\log\ell_n-w(z_n(x))|<\varepsilon`
于 $`X\cap\overline B_{R\ell_n}(y_n)`，其中 $`\ell_n=\exp(-u_n(y_n)/2)`。 -/
@[expose] def BubbleLimit (s : ℕ → Solution) (y : ℕ → ℂ) (w : HalfBubble) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ n in atTop,
    ∀ x ∈ X, dist x (y n) ≤ R * peakScale s y n →
      |(s n).u x + 2*log (peakScale s y n) - w.u (halfCoord (y n) (peakScale s y n) x)| < ε

/-- **单个半平面泡排除全盘面积发散**　圆盘弱解列的系数分别在闭盘和圆周
$`C^1` 收敛到 $`K<0,h>0`，$`y_n\in Y,y_n\to p\in\mathbb C`，
$`\ell_n=e^{-u_n(y_n)/2}\to0`。若自然尺度上的函数值有上述标准半平面极限 $`w`，
则 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem BubbleLimit.bounded {w : HalfBubble} (hw : BubbleLimit s y w) (cv : Converges s K h)
    (hy : ∀ n, y n ∈ Y) (hyp : Tendsto y atTop (𝓝 p))
    (ht : Tendsto (peakScale s y) atTop (𝓝 0)) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  refine ScaleControl.bounded (l := peakScale s y) ?_ cv hy hyp (fun n ↦ exp_pos _) ht
  obtain ⟨C,hC,hb⟩ := w.scale_bound
  refine ⟨C+1,by positivity,?_⟩
  intro R hR
  filter_upwards [hw R 1 hR zero_lt_one] with n hn
  intro x hx hd
  have hm := abs_le.mp (hb (y n) (peakScale s y n) x (hy n) (exp_pos _) hx)
  have he := abs_lt.mp (hn x hx hd)
  exact abs_le.mpr (by constructor <;> linarith only [hm.1,hm.2,he.1,he.2])

/-- **单泡提取条件下的不共存**

设圆盘弱解列的系数分别在闭盘和圆周 $`C^1` 收敛到 $`K<0,h>0`，逐项 Morse 指数
至多为 $`m\in\mathbb N`，且 $`S_1\ne\varnothing`。假设每条子列 $`s_\sigma`
若总面积趋于正无穷且具有稳定区域 $`X\setminus P`（$`P\subset Y,|P|\le m`，
其余各点局部最终稳定，$`P` 各点任意邻域最终不稳定），则其每个 $`p\in S_1(s_\sigma)`
处的每列边界近似极大点都可细取子列，在自然尺度上得到负曲率标准半平面极限。
则整列总面积一致有界，$`S_0=\varnothing`，$`S=S_1` 且 $`S` 有限。 -/
theorem noncoexistence_of_bubble_extraction (cv : Converges s K h)
    (hi : ∀ n, (s n).IndexLE m) (hs : (S₁ s K h).Nonempty)
    (extract : ∀ (σ : ℕ → ℕ) (P : Set ℂ), StrictMono σ →
      Tendsto (fun n ↦ (s (σ n)).volumeOn X) atTop atTop →
      StableAway (s ∘ σ) P m → ∀ z ∈ S₁ (s ∘ σ) K h, ∀ y : ℕ → ℂ,
        BoundaryPeak (s ∘ σ) z y →
        ∃ (τ : ℕ → ℕ) (w : HalfBubble), StrictMono τ ∧
          BubbleLimit (s ∘ σ ∘ τ) (y ∘ τ) w) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  have hb : BddAbove (range fun n ↦ (s n).volumeOn X) := by
    by_contra hu
    obtain ⟨z,hz⟩ := hs
    obtain ⟨σ,P,hσ,ht,hz',hP,_⟩ := divergent_stable_subsequence cv hi hz hu
    obtain ⟨y,hy⟩ := exists_boundaryPeak (cv.subseq hσ) hz'.1
    obtain ⟨τ,w,hτ,hw⟩ := extract σ P hσ ht hP z hz' y hy
    exact not_bddAbove_of_tendsto_atTop (ht.comp hτ.tendsto_atTop)
      (hw.bounded (cv.subseq (hσ.comp hτ)) (fun n ↦ hy.1 (τ n))
        (hy.2.1.comp hτ.tendsto_atTop) (hy.2.2.1.comp hτ.tendsto_atTop))
  exact ⟨hb,finite_area_conclusions cv hb⟩

end GeometricAnalysis.NegativeLiouville
end

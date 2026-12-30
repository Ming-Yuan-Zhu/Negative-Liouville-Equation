module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.StableMass
public import «几何分析».Elliptic.Boundary.NegativeLiouville.PulledEquation
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Diagonal
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Adaptive
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Main
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 超临界峰在去点圆盘上的极限方程
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open scoped Laplacian
variable {s : ℕ → Solution} {K h v : Scalar} {y : ℕ → ℂ} {p : ℂ}

/-- **边界峰沿子列保持**　若 $`y_n` 是弱解列 $`s_n` 在 $`p` 的边界近似极大点，
$`\sigma:\mathbb N\to\mathbb N` 严格递增，则 $`y_{\sigma(n)}` 仍是
$`s_{\sigma(n)}` 在 $`p` 的边界近似极大点。 -/
theorem BoundaryPeak.subseq (hy : BoundaryPeak s p y) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    BoundaryPeak (s ∘ σ) p (y ∘ σ) :=
  ⟨fun n ↦ hy.1 (σ n), hy.2.1.comp hσ.tendsto_atTop, hy.2.2.1.comp hσ.tendsto_atTop,
    fun R ε hR hε ↦ hσ.tendsto_atTop.eventually (hy.2.2.2 R ε hR hε)⟩

/-- **边界峰的去点极限**　对 $`s_n,y_n,p,K,h,v`，要求 $`y_n` 是 $`p` 处边界峰，
$`v` 在 $`X\setminus\{-p\}` 上连续，$`v(p)=-2\log 2`，且 $`u_n^{a_n}\to v`
在各 $`X\setminus B_r(-p)` 上一致，$`r>0`。在去点闭盘上
$`v(z)\le 2\log(2/|z+p|^2)`，并满足系数为 $`|K(p)|,h(p)` 的转置弱式，
其中测试函数在闭盘各点附近 $`C^2` 且闭支集避开 $`-p`。 -/
structure PeakLimit (s : ℕ → Solution) (y : ℕ → ℂ) (p : ℂ) (K h v : Scalar) : Prop where
  peak : BoundaryPeak s p y
  reg : ContinuousOn v (X \ {-p})
  anchor : v p = -2 * log 2
  uniform : ∀ r : ℝ, 0 < r → TendstoUniformlyOn
    (fun n ↦ pulled (s n) (peakParam s y n)) v atTop (X \ ball (-p) r)
  upper : ∀ x ∈ X, x ≠ -p → v x ≤ 2 * log (2 / dist x (-p)^2)
  weak : ∀ φ : Scalar, (∀ x ∈ X, ContDiffAt ℝ 2 φ x) → -p ∉ tsupport φ →
    (∫ x, v x * inner ℝ (∇ φ x) x ∂ds) - (∫ x, v x * Δ φ x ∂area) =
      -2 * (∫ x, |K p| * exp (v x) * φ x ∂area) +
       2 * (∫ x, (h p * exp (v x / 2) - 1) * φ x ∂ds)

/-- **峰极限逐点收敛**　对上述任一去点极限及 $`x\in X\setminus\{-p\}`，
$`u_n^{a_n}(x)\to v(x)`。 -/
theorem PeakLimit.pointwise (hl : PeakLimit s y p K h v) (x : ℂ) (hx : x ∈ X)
    (hne : x ≠ -p) : Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x)) :=
  (hl.uniform _ (dist_pos.mpr hne)).tendsto_at ⟨hx, fun h ↦ (lt_irrefl _ (mem_ball.mp h))⟩

/-- **有界峰极限排除面积发散**　当 $`K_n\to K<0,h_n\to h>0` 分别在闭盘和
圆周 $`C^1` 收敛，且上述去点极限在 $`X\setminus\{-p\}` 上满足
$`|v|\le b`，$`b\in\mathbb R` 时，有 $`\sup_n\int_D e^{u_n}<\infty`。 -/
theorem PeakLimit.bounded (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    {b : ℝ} (hb : ∀ x ∈ X, x ≠ -p → |v x| ≤ b) :
    BddAbove (range fun n ↦ (s n).volumeOn X) := by
  let a (n : ℕ) := if ‖peakParam s y n‖ < 1 then peakParam s y n else 0
  have ha (n : ℕ) : ‖a n‖ < 1 := by unfold a; split <;> simp_all only [norm_zero,zero_lt_one]
  refine bounded_of_values (q := -p) cv (b := |b| + 1) (by positivity) ha fun r hr ↦ ?_
  filter_upwards [hl.peak.map_bound hr,Metric.tendstoUniformlyOn_iff.mp
    (hl.uniform r hr) 1 zero_lt_one] with n hn hn' x hx hd
  have hn'' := hn' x ⟨hx,not_lt.mpr hd⟩
  rw [Real.dist_eq, abs_lt] at hn''
  have h := abs_le.mp (hb x hx (dist_pos.mp (hr.trans_le hd)))
  rw [show a n = peakParam s y n from ite_eq_left hn.1, abs_le]
  constructor <;> linarith [le_abs_self b]

/-- **等度连续的边界峰可取去点极限**　若 $`K_n\to K<0,h_n\to h>0` 分别
在闭盘及圆周 $`C^1` 收敛，$`y_n` 为 $`p` 处边界峰，且拉回函数列
在 $`X\setminus\{-p\}` 逐点渐近等度连续，则存在严格递增 $`\sigma`
和函数 $`v`，使 $`s_{\sigma(n)},y_{\sigma(n)}` 有上述去点极限 $`v`。 -/
theorem BoundaryPeak.limit_of_equicontinuous (hy : BoundaryPeak s p y)
    (cv : Converges s K h)
    (he : EquicontinuousOff (fun n ↦ pulled (s n) (peakParam s y n)) (-p)) :
    ∃ (σ : ℕ → ℕ) (v : Scalar), StrictMono σ ∧ PeakLimit (s ∘ σ) (y ∘ σ) p K h v := by
  obtain ⟨σ,v,hσ,hσv,hu⟩ := hy.diagonal he
  have hy' := hy.subseq hσ
  have hp : p ∈ Y := isClosed_sphere.mem_of_tendsto hy.2.1 (Eventually.of_forall hy.1)
  have hn : p ≠ -p := CharZero.eq_neg_self_iff.not.mpr
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hp).trans_ne one_ne_zero))
  have ht (z : ℂ) (hz : z ∈ X) (hne : z ≠ -p) :
      Tendsto (fun n ↦ pulled (s (σ n)) (peakParam s y (σ n)) z) atTop (𝓝 (v z)) :=
    (hu _ (dist_pos.mpr hne)).tendsto_at ⟨hz, fun h ↦ lt_irrefl _ (mem_ball.mp h)⟩
  exact ⟨σ,v,hσ,hy',hσv,tendsto_nhds_unique (ht p (sphere_subset_closedBall hp) hn)
    ((hy.pulled_at_center he).comp hσ.tendsto_atTop),hu,
    fun z hz hn ↦ hy'.limit_upper hz hn (ht z hz hn),
    fun _ ↦ hy'.transpose_limit (cv.subseq hσ) hu⟩

/-- **发散子列的峰极限必无界**　当 $`K_n\to K<0,h_n\to h>0` 分别在闭盘和
圆周 $`C^1` 收敛，总面积趋于无穷时，对上述任一去点极限和每个 $`b\in\mathbb R`，
存在 $`x\in X\setminus\{-p\}` 使 $`b<|v(x)|`。 -/
theorem PeakLimit.unbounded (hl : PeakLimit s y p K h v) (cv : Converges s K h)
    (hd : Tendsto (fun n ↦ (s n).volumeOn X) atTop atTop) (b : ℝ) :
    ∃ x ∈ X, x ≠ -p ∧ b < |v x| := by
  by_contra! hb
  exact not_bddAbove_of_tendsto_atTop hd (hl.bounded cv hb)

end GeometricAnalysis.NegativeLiouville
end

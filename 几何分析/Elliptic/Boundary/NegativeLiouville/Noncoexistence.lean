module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.OpenDevelopment
public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitBoundary
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevTraceJet
public import «几何分析».Elliptic.Boundary.NegativeLiouville.DevRecenter
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Turning
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 负曲率圆盘上两类爆破点的不共存
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville


variable {s : ℕ → Solution} {K h v : Scalar} {p : ℂ} {y : ℕ → ℂ} {m : ℕ}

/-- **超临界弱极限存在归心的全纯展开**　给定上述去点峰极限 $`v`，
若 $`p\in Y,\ K(p)<0,\ h(p)>\sqrt{|K(p)|}`，则存在 $`0<c<1` 及在
$`X\setminus\{-p\}` 各点附近全纯的 $`F`，满足 $`h(p)=\sqrt{|K(p)|}(1+c^2)/(2c)`，
$`|F|<1`，$`|K(p)|e^v=4|F'|^2/(1-|F|^2)^2` 且 $`|F|=c` 于 $`Y\setminus\{-p\}`。 -/
theorem PeakLimit.development (hl : PeakLimit s y p K h v) (hp : p ∈ Y)
    (hk : K p < 0) (hs : √|K p| < h p) :
    ∃ c F, Developing (-p) |K p| (h p) c v F := by
  have hq : -p ∈ Y := mem_sphere_zero_iff_norm.mpr
    ((norm_neg _).trans (mem_sphere_zero_iff_norm.mp hp))
  have hκ := abs_pos.mpr hk.ne
  obtain ⟨c,hc,hc',hH⟩ := supercritical_radius hκ hs
  obtain ⟨F,_,hF,hm⟩ := hl.open_development hk.ne
  have hv (z : ℂ) (hz : z ∈ X) (hne : z ≠ -p) : ContDiffWithinAt ℝ 1 v X z := by
    rcases (mem_closedBall.mp hz).lt_or_eq with hd|hd
    · exact ((hl.interior z (mem_ball.mpr hd)).1.of_le (by decide)).contDiffWithinAt
    exact (hl.boundary (mem_sphere.mpr hd) hne).1
  obtain ⟨G,J,L,hG,_,_,he,hj⟩ := extend_disk_jet hq hκ hv hF hm
  have ht (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : G =ᶠ[𝓝 z] F :=
    (isOpen_ball.eventually_mem hz).mono fun _ h ↦ he h
  have ha : AnalyticOnNhd ℂ G (ball (0:ℂ) 1) :=
    fun z hz ↦ (hF z hz).congr (ht z hz).symm
  obtain ⟨a,hA,hy⟩ := center_boundary (G := G) (J := J) (L := L) (v := v)
      hq hκ hc hc' hH (by
    intro z hz hn
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hj z (sphere_subset_closedBall hz) hn
    rw [(hl.boundary hz hn).2] at h₅
    exact ⟨h₁,h₂,h₃,h₄,h₅⟩)
  refine ⟨c,developing_recenter hq hκ hc hc' hH hl.reg hG ha ?_
    (fun z hz hn ↦ (hj z hz hn).1) hA hy⟩
  intro z hz
  rw [(ht z hz).deriv_eq,he hz]
  exact hm z hz

/-- **有界 Morse 指数下的有限面积和爆破集结构**　考虑单位圆盘弱解序列
$`-\Delta u_n=-2|K_n|e^{u_n}`，$`\partial_\nu u_n+2=2h_n e^{u_n/2}`。
若 $`K_n\to K<0,h_n\to h>0` 在闭盘和圆周分别 $`C^1` 收敛，
$`\operatorname{ind}(u_n)\le m` 对每个 $`n` 成立且 $`S_1\ne\varnothing`，
则 $`\sup_n\int_D e^{u_n}<\infty`，$`S_0=\varnothing`，$`S=S_1`，且 $`S` 有限。 -/
theorem finite_area_of_supercritical (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hs : (S₁ s K h).Nonempty) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  apply finite_of_development cv hi hs
  intro z hz σ y v _ hl
  have hk := cv.neg z hz.1.1
  apply hl.development hz.2.1 hk
  simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hz.2.2

/-- **有限质量与无限质量爆破点不共存**　若圆盘弱解列的系数 $`K_n\to K<0`
及 $`h_n\to h>0` 分别在闭盘及圆周 $`C^1` 收敛，对所有 $`n` 有
$`\operatorname{ind}(u_n)\le m` 且同一序列上 $`S_1\ne\varnothing`，
则 $`\sup_n\int_D e^{u_n}<\infty` 并且 $`S_0=\varnothing`。 -/
theorem noncoexistence (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m)
    (hs : (S₁ s K h).Nonempty) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧ S₀ s K h = ∅ := by
  obtain ⟨hb,he,_⟩ := finite_area_of_supercritical cv hi hs
  exact ⟨hb,he⟩

/-- **无指数下一个超临界点附近的边长控制足够**　设圆盘弱解列满足
$`K_n\to K<0,h_n\to h>0` 分别在闭盘及圆周 $`C^1` 收敛，$`p\in S_1`。
若有 $`r>0,C\in\mathbb R` 使充分大的 $`n` 满足
$`\int_{Y\cap B_r(p)}e^{u_n/2}\le C`，则 $`\sup_n\int_D e^{u_n}<\infty`，
$`S_0=\varnothing,\ S=S_1` 且 $`S` 有限。 -/
theorem finite_of_local_length (cv : Converges s K h) (hp : p ∈ S₁ s K h)
    {r C : ℝ} (hr : 0 < r)
    (he : ∀ᶠ n in atTop, (∫ x in U p r, exp ((s n).u x / 2) ∂ds) ≤ C) :
    BddAbove (range fun n ↦ (s n).volumeOn X) ∧
      S₀ s K h = ∅ ∧ S s = S₁ s K h ∧ (S s).Finite := by
  suffices hb : BddAbove (range fun n ↦ (s n).volumeOn X) from
    ⟨hb,finite_area_conclusions cv hb⟩
  by_contra hu
  obtain ⟨σ,y,v,hσ,hd,hl,_⟩ := divergent_peak cv hp.1 hu
  have hk := cv.neg p hp.1.1
  obtain ⟨_,_,d⟩ := hl.development hp.2.1 hk (by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr (abs_pos.mpr hk.ne))).mp hp.2.2)
  exact not_bddAbove_of_tendsto_atTop hd (hl.bounded_of_local_length (cv.subseq hσ) d
    hr (C := C) (hσ.tendsto_atTop.eventually he))

end GeometricAnalysis.NegativeLiouville
end

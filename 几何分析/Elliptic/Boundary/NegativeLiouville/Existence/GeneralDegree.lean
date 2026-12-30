module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.GeneralCompact
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.AffineDegreeProjection
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.FixedRegularInverse

import Mathlib.Topology.TietzeExtension

set_option doc.verso true

/-!
# 一般保势路径的有限维度判据及经典原方程
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

open Module TauCeti GeometricAnalysis.DiskTools.Neumann
open scoped Laplacian

variable {K G H h : Scalar} {c a L : ℝ}

/-- **保势路径紧算子的连续族**　设 $`K,G,H\in\mathrm{Test}`，取
$`F(t,w)=\mathcal T(K_t,H_t,w)`，其中 $`K_t=(1-t)(a^2-2ac)+tK-t(1-t)G`、
$`H_t=(1-t)c+tH`。 -/
@[expose] def generalOperatorFamily (c a : ℝ) (hK : Test K) (hG : Test G) (hH : Test H) :
    C(ℝ × DiskFunction,DiskFunction) :=
  let k := diskPathK c a (restrictTest hK) (restrictTest hG)
  let b := diskPathH c (restrictTest hH)
  let P := fun p : ℝ × DiskFunction ↦ (k p.1,b p.1,p.2)
  ⟨_,continuous_curvatureOperator.comp (show Continuous P from
    (k.continuous.comp continuous_fst).prodMk ((b.continuous.comp continuous_fst).prodMk
      continuous_snd))⟩

/-- **保势路径紧像的有限维一致逼近**　设 $`K,G,H\in\mathrm{Test}`，
$`c,a,r,R\in\mathbb R`，$`\varepsilon>0`。给定
$`A=\overline{F([r,1]\times\overline B_R)}`，存在有限维子空间
$`M\subset C(X)` 及连续映射 $`P:C(X)\to M` 满足 $`P(0)=0` 且
$`\|P(y)-y\|\le\varepsilon` 对所有 $`y\in A` 成立。 -/
theorem general_operator_approx (c a r R : ℝ) (hK : Test K) (hG : Test G) (hH : Test H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Submodule ℝ DiskFunction, FiniteDimensional ℝ M ∧ ∃ P : C(DiskFunction,M), P 0 = 0 ∧
      ∀ y ∈ closure (generalOperatorFamily c a hK hG hH '' (Icc r 1 ×ˢ closedBall 0 R)),
        dist (P y : DiskFunction) y ≤ ε := by
  have hc := (curvatureOperator_diskPath (restrictTest hK) (restrictTest hG) (restrictTest hH)
    c a r R).2
  exact compact_approx_zero hc hε

/-- **保势路径终点不动点给出原经典解**　设 $`K,G,H\in\mathrm{Test}`，
$`K\le0` 且在开盘光滑，$`h=H` 于圆周。若 $`F(1,w)=w`，则存在原弱解
$`s=(K,h,u)`，其中 $`u\in C^\infty(D)` 且
$`-\Delta u=2K e^u` 和 $`\partial_\nu u+2=2h e^{u/2}` 分别于开盘及圆周逐点成立。 -/
theorem general_solution_at_one (hK : Test K) (hG : Test G) (hH : Test H)
    (hsm : ContDiffOn ℝ ∞ K (ball 0 1)) (hn : ∀ x ∈ ball 0 1, K x ≤ 0)
    (he : EqOn h H Y) {w : DiskFunction} (hw : generalOperator c a hK hG hH 1 w = w) :
    ∃ s : Solution, s.K = K ∧ s.h = h ∧
      (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * K x * exp (s.u x)) ∧
      (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * h x * exp (s.u x / 2)) := by
  obtain ⟨_,_,hk,hh⟩ := path_endpoints c a K H G
  have he' : EqOn h (pathH c H 1) Y := by rw [hh];exact he
  obtain ⟨s,hk',hh',_⟩ := general_solution hK hG hH he' hw
  have hsk : s.K = K := hk'.trans hk
  refine ⟨s,hsk,hh',?_⟩
  rw [← hsk,← hh']
  exact s.classical (by rw [hsk];exact hsm) (by rw [hsk];exact hn) hH (by rw [hh'];exact he)

/-- **一般保势路径的有限维起点度判据**　设 $`K,G,H\in\mathrm{Test}`，$`K`
在开盘光滑且非正，$`h=H` 于圆周，$`0<t\le1` 的对应原弱解均满足 $`u\le L`。
对充分大的 $`R` 及每个 $`0<r\le1`，存在 $`\delta>0`，使任一有限维子空间
$`M\subset C(X)`、连续映射 $`P:C(X)\to M` 与同调定向 $`o`，
若 $`\|P(y)-y\|\le\delta` 对所有 $`y\in\overline{F([r,1]\times\overline B_R)}`
成立且 $`\deg_o(w-P(F(r,w)),B_M(0,R),0)\ne0`，则存在原弱解
$`s=(K,h,u)`，其中 $`u\in C^\infty(D)` 且 $`-\Delta u=2Ke^u`、
$`\partial_\nu u+2=2he^{u/2}` 分别于开盘及圆周逐点成立。 -/
theorem general_projected_degree_reduction (hK : Test K) (hG : Test G) (hH : Test H)
    (hsm : ContDiffOn ℝ ∞ K (ball 0 1)) (hn : ∀ x ∈ ball 0 1, K x ≤ 0)
    (he : EqOn h H Y)
    (hL : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L) :
    let F := generalOperatorFamily c a hK hG hH
    ∀ᶠ R : ℝ in atTop, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Submodule ℝ DiskFunction) [FiniteDimensional ℝ M] (P : C(DiskFunction,M))
        (o : HomologicalOrientation M M (finrank ℝ M)),
        (∀ y ∈ closure (F '' (Icc r 1 ×ˢ closedBall 0 R)), dist (P y : DiskFunction) y ≤ δ) →
        projectedDegree F P o r R ≠ 0 →
          ∃ s : Solution, s.K = K ∧ s.h = h ∧
            (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * K x * exp (s.u x)) ∧
            (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * h x * exp (s.u x / 2)) := by
  intro F
  obtain ⟨A,hA,hb,_⟩ := general_compact hK hG hH hL
  filter_upwards [eventually_ge_atTop A] with R hR
  intro r hr
  have hk : IsCompact (closure (F '' (Icc r 1 ×ˢ closedBall 0 R))) :=
    (curvatureOperator_diskPath (restrictTest hK) (restrictTest hG) (restrictTest hH)
      c a r R).2
  have hnf (t : ℝ) (ht : t ∈ Icc r 1) (w : DiskFunction) (hw : w ∈ sphere 0 R) :
      F (t,w) ≠ w := fun heq ↦ ((hb t ⟨hr.1.trans_le ht.1,ht.2⟩ w heq).trans_le hR).ne
        (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨δ,hδ,hdeg⟩ := fixedPoint_of_projected_degree F hr (hA.trans_le hR) hk hnf
  refine ⟨δ,hδ,?_⟩
  intro M hM P o hP hd
  obtain ⟨w,_,hw⟩ := hdeg M P o hP hd
  exact general_solution_at_one (c := c) (a := a) (w := w) hK hG hH hsm hn he hw

/-- **边界势梯度环路的连续填充**　若 $`\nabla\Phi|_Y` 的绕数非零，则存在
$`V:\mathbb C\to\mathbb C` 连续，满足 $`V|_Y=\nabla\Phi|_Y` 且边界绕数非零。
这里 $`\Phi` 在圆盘内部无需光滑。 -/
theorem gradient_loop_extension (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∃ V : ℂ → ℂ, Continuous V ∧ EqOn V (∇ (Phi K H)) Y ∧ boundaryWinding V ≠ 0 := by
  have hc := (boundaryWinding_regular hw).1
  let F : C(Y,ℂ) :=
    ⟨Y.domRestrict (∇ (Phi K H)),continuousOn_iff_continuous_domRestrict.mp hc⟩
  let L : C(Y,ℝ) := ⟨fun x ↦ (F x).re,F.continuous.re⟩
  let M : C(Y,ℝ) := ⟨fun x ↦ (F x).im,F.continuous.im⟩
  obtain ⟨A,hA⟩ := L.exists_restrict_eq isClosed_sphere
  obtain ⟨B,hB⟩ := M.exists_restrict_eq isClosed_sphere
  let V := fun x ↦ Complex.equivRealProdCLM.symm (A x,B x)
  have he : EqOn V (∇ (Phi K H)) Y := by
    intro z hz
    have ha : A z = (∇ (Phi K H) z).re := DFunLike.congr_fun hA (⟨z,hz⟩ : Y)
    have hb : B z = (∇ (Phi K H) z).im := DFunLike.congr_fun hB (⟨z,hz⟩ : Y)
    unfold V
    rw [ha,hb]
    exact Complex.equivRealProdCLM.symm_apply_apply _
  exact ⟨V,Complex.equivRealProdCLM.symm.continuous.comp (A.continuous.prodMk B.continuous),
    he,(boundaryWinding_congr he).trans_ne hw⟩

/-- **一般保势路径由球面绕数同伦得到原方程经典解**　令 $`E=C(X,\mathbb R)`、
$`S=\partial B_1(0)\subset\mathbb C\times E`。设 $`K,G,H\in\mathrm{Test}`，
$`K` 在开盘光滑且非正，$`h=H` 于圆周，$`0<t\le1` 的对应原弱解满足
$`u\le L`，且 $`\operatorname{wind}_Y\nabla\Phi\ne0`。对充分大的 $`R` 与每个
$`0<r\le1`，若 $`V:X\to\mathbb C` 连续且在圆周上等于 $`\nabla\Phi`，存在
$`B:[0,1]\times S\to\mathbb C\times E` 连续、像相对紧，满足
$`B(t,x)\ne x`，$`x-B(0,x)=(V(x_1),x_2)`，
$`B(1,x)=(0,T_r(Rx_2)/R)`，则存在原弱解 $`s=(K,h,u)`，
其中 $`u\in C^\infty(D)` 且 $`-\Delta u=2Ke^u`、$`\partial_\nu u+2=2he^{u/2}`
分别于开盘及圆周逐点成立。 -/
theorem general_winding_reduction (hK : Test K) (hG : Test G) (hH : Test H)
    (hsm : ContDiffOn ℝ ∞ K (ball 0 1)) (hn : ∀ x ∈ ball 0 1, K x ≤ 0)
    (he : EqOn h H Y)
    (hL : ∀ t ∈ Ioc (0:ℝ) 1, ∀ u : Solution, u.K = pathK c a K G t →
      EqOn u.h (pathH c H t) Y → ∀ z ∈ X, u.u z ≤ L)
    (hw : boundaryWinding (∇ (Phi K H)) ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ V : ℂ → ℂ, ContinuousOn V X →
      EqOn V (∇ (Phi K H)) Y → ∀ B : ℝ → ℂ × DiskFunction → ℂ × DiskFunction,
        ContinuousOn (Function.uncurry B) (Icc 0 1 ×ˢ sphere 0 1) →
        IsCompact (closure (Function.uncurry B '' (Icc 0 1 ×ˢ sphere 0 1))) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, B t x ≠ x) →
        (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1, x - B 0 x = (V x.1,x.2)) →
        (∀ x ∈ sphere (0 : ℂ × DiskFunction) 1,
          B 1 x = (0,R⁻¹ • generalOperator c a hK hG hH r (R • x.2))) →
        ∃ s : Solution, s.K = K ∧ s.h = h ∧
          (∀ x ∈ ball 0 1, ContDiffAt ℝ ∞ s.u x ∧ -Δ s.u x = 2 * K x * exp (s.u x)) ∧
          (∀ x ∈ Y, fderiv ℝ s.u x x + 2 = 2 * h x * exp (s.u x / 2)) := by
  obtain ⟨A,hA,hb,_⟩ := general_compact hK hG hH hL
  filter_upwards [eventually_ge_atTop A] with R hR
  intro r hr V hV hve B hg hkg hng h₀ h₁
  let F := generalOperator c a hK hG hH
  have hcomp : ContinuousOn (Function.uncurry F) (Icc r 1 ×ˢ closedBall 0 R) ∧
      IsCompact (closure (Function.uncurry F '' (Icc r 1 ×ˢ closedBall 0 R))) :=
    curvatureOperator_diskPath (restrictTest hK) (restrictTest hG) (restrictTest hH) c a r R
  have hnf (t : ℝ) (ht : t ∈ Icc r 1) (w : DiskFunction) (hu : w ∈ sphere 0 R) :
      F t w ≠ w := fun heq ↦ ((hb t ⟨hr.1.trans_le ht.1,ht.2⟩ w heq).trans_le hR).ne
        (mem_sphere_zero_iff_norm.mp hu)
  obtain ⟨w,_,hfix⟩ := exists_fixedPoint_of_radius_winding hr (hA.trans_le hR) hV
    ((boundaryWinding_congr hve).trans_ne hw) hcomp.1 hcomp.2 hnf hg hkg hng h₀ h₁
  exact general_solution_at_one (c := c) (a := a) (w := w) hK hG hH hsm hn he hfix

end GeometricAnalysis.NegativeLiouville
end


module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Energy
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Sobolev
public import «几何分析».Elliptic.Boundary.NegativeLiouville.Truncation

set_option doc.verso true

/-!
# 外部水平集递推与面积上界
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {p : ℂ} {r M : ℝ}

/-- **外部超水平集的可测性**　对每个圆盘弱解及 $`p\in\mathbb C,r,t\in\mathbb R`，
$`E\cap\{u>t\}` 是 Borel 集。 -/
theorem Solution.measLevel (s : Solution) (p : ℂ) (r t : ℝ) :
    MeasurableSet (E p r ∩ {x | t < s.u x}) := by
  have h := (s.reg.cont.preimage_isClosed_of_isClosed isClosed_closedBall
    (isClosed_Iic (a := t))).measurableSet
  have he : E p r ∩ {x | t < s.u x} = E p r \ (X ∩ s.u ⁻¹' Iic t) := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, fun h' ↦ (not_le.mpr hx.2) h'.2⟩,
      fun hx ↦ ⟨hx.1, lt_of_not_ge fun h' ↦ hx.2 ⟨hx.1.1, h'⟩⟩⟩
  rw [he]
  exact (measE p r).diff h

/-- **从圆盘方程导出外部面积递推**　若 $`p\in Y,r>0,M\ge0`，
则存在 $`C\ge0`，对所有在 $`X` 上 $`|K|\le M`、在 $`Y` 上 $`h\ge0` 的圆盘弱解
及所有满足 $`u<k` 于 $`X\cap\partial B_r(p)` 的 $`k\in\mathbb R`，有
$`m_{k+1}\le C(\delta+F_k)m_k`，其中 $`m_t=|D\cap E\cap\{u>t\}|`，
$`F_k=\int_{D\cap E}e^{\min(u,k)}`，$`\delta=(2\pi-B(U)+A(U))_+`。 -/
theorem exterior_step (hp : p ∈ Y) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Solution, (∀ x ∈ X, |s.K x| ≤ M) → (∀ x ∈ Y, 0 ≤ s.h x) →
      ∀ k : ℝ, (∀ x ∈ X, dist x p = r → s.u x < k) →
        area.real (E p r ∩ {x | k + 1 < s.u x}) ≤
          C * (s.deficit p r + levelArea s.u (E p r) k) *
            area.real (E p r ∩ {x | k < s.u x}) := by
  obtain ⟨P,hP,hSob⟩ := disk_level_measure_le measurableSet_ball (positive_neighborhood hp hr)
  refine ⟨P * 4 * (1 + M * exp 1), by positivity, ?_⟩
  intro s hK hh k hl
  obtain ⟨f,hf,ht⟩ := exists_test s.reg hl
  have henergy := s.test_energy hM hK hh (f := f) hf
    (fun x hx ↦ (ht x hx).1) (fun x hx ↦ (ht x hx).2.1)
    (p := p) (r := r) (k := k) (fun x hx ↦ (ht x hx.1).2.2.1 hx.2)
    (fun x hx ↦ (ht x hx.1).2.2.2.1 (memE.mp hx).2)
    (fun x hx ↦ (ht x hx).2.2.2.2.2)
  have hvol := hSob f _ _ hf (s.measLevel p r k) (s.measLevel p r (k + 1))
    (fun x hx hz ↦ (ht x hx).2.2.1 hz)
    (fun x hx h ↦ (ht x hx).2.2.2.1 (memE.mp h.1).2 (le_of_lt h.2))
    (fun x hx h ↦ (ht x hx).2.2.2.2.1 fun he ↦ h ⟨memE.mpr ⟨hx,he.1⟩,he.2⟩)
  have hd : 0 ≤ s.deficit p r := le_max_right _ _
  have hF : 0 ≤ levelArea s.u (E p r) k := integral_nonneg fun _ ↦ (exp_pos _).le
  have hle : s.deficit p r + M * exp 1 * levelArea s.u (E p r) k ≤
      (1 + M * exp 1) * (s.deficit p r + levelArea s.u (E p r) k) := by
    linarith only [hF, show 0 ≤ M * exp 1 * s.deficit p r by positivity]
  refine hvol.trans ((mul_le_mul_of_nonneg_left
    (henergy.trans (mul_le_mul_of_nonneg_left hle (by norm_num))) (by positivity)).trans_eq ?_)
  ring

/-- **外部指数面积的定量上界**　若 $`p\in Y,r>0,M\ge0`，存在 $`C\ge0`，
对一切 $`|K|\le M,h\ge0` 的圆盘弱解及 $`b\in\mathbb R`，若
$`u<b` 于 $`X\cap\partial B_r(p)` 且 $`C(\delta+(2e-1)|D|e^b)\le1/2`，
则 $`\int_{D\cap E}e^u\le(2e-1)|D|e^b`。 -/
theorem exterior_bound (hp : p ∈ Y) (hr : 0 < r) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Solution, (∀ x ∈ X, |s.K x| ≤ M) → (∀ x ∈ Y, 0 ≤ s.h x) →
      ∀ b : ℝ, (∀ x ∈ X, dist x p = r → s.u x < b) →
        C * (s.deficit p r + (2 * exp 1 - 1) * area.real univ * exp b) ≤ 1 / 2 →
        s.volumeOn (E p r) ≤ (2 * exp 1 - 1) * area.real univ * exp b := by
  obtain ⟨C,hC,hstep⟩ := exterior_step hp hr hM
  refine ⟨exp 1 * C, by positivity, ?_⟩
  intro s hK hh b hb hs
  exact iteration s.reg.cont (measE p r) hC hs fun k hk ↦
    hstep s hK hh k fun x hx he ↦ (hb x hx he).trans_le hk

end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Annular
public import «几何分析».Elliptic.Boundary.NegativeLiouville.AnnularMass
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 超临界去点极限的稳定性与有限质量
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

/-- **有界正 Jacobi 函数与稳定性推出有限面积和有限边长**　设 $`q\in X`，
$`\kappa>0,0\le\rho<H`，$`v` 在 $`X\setminus\{q\}` 上连续，存在上述有界
Jacobi 函数 $`g`，$`1\le g\le L`。若存在 $`R>0`，使所有闭支集避开 $`q` 且与
$`X` 的交集包含于 $`B_R(q)` 的测试函数都满足 $`Q_{\kappa,H,v}\ge0`，
则 $`e^v\in L^1(dA), e^{v/2}\in L^1(ds)`。 -/
theorem Jacobi.finite {q : ℂ} {κ ρ L H : ℝ} {v g : Scalar} (hg : Jacobi q κ ρ L v g)
    (hq : q ∈ X) (hk : 0 < κ) (hr : 0 ≤ ρ) (hh : ρ < H) (hv : ContinuousOn v (X \ {q}))
    (hs : ∃ R : ℝ, 0 < R ∧ ∀ ψ : Scalar, Test ψ → q ∉ tsupport ψ →
      X ∩ tsupport ψ ⊆ ball q R → 0 ≤ frozenQ κ H v ψ) :
    Integrable (fun x ↦ exp (v x)) area ∧ Integrable (fun x ↦ exp (v x/2)) ds := by
  obtain ⟨R,hR,hs'⟩ := hs
  obtain ⟨C,_,hcut⟩ := annular_test
  let B := L^2 * C
  have hds : ∀ᵐ x ∂ds, x ∈ X := ds_mem.mono fun _ h ↦ sphere_subset_closedBall h
  have hmass (t : ℝ) (ht : 0 < t) (ht' : t < R/4) :
      (∫ x in (X ∩ closedBall q (R/4)) \ ball q t, exp (v x) ∂area) ≤
        (ρ * (B / (H-ρ)) + B)/(2*κ) ∧
      (∫ x in (X ∩ closedBall q (R/4)) \ ball q t, exp (v x/2) ∂ds) ≤ B / (H-ρ) := by
    obtain ⟨η,he,hz,hsub,h1,hen⟩ := hcut q R t hq hR ht ht'
    obtain ⟨hf,hfs⟩ := away_mul hg.reg he hz
    have hq' : q ∉ tsupport (g * η) := fun h ↦ hz (hfs h)
    have hst := hs' (g * η) hf hq' (fun _ h ↦ hsub ⟨h.1,hfs h.2⟩)
    obtain ⟨ha,hb⟩ := hg.masses hk hr hh he hz hst
    have h₁ (x : ℂ) (hx : x ∈ X) (hd : t ≤ dist x q) (hd' : dist x q ≤ R/4) :
        1 ≤ (g * η) x := by
      rw [Pi.mul_apply,h1 x hx hd hd',mul_one]
      exact (hg.bound x hx (dist_pos.mp (ht.trans_le hd))).1
    have hle := mul_le_mul_of_nonneg_left hen (sq_nonneg L)
    have hle' := div_le_div_of_nonneg_right hle (sub_nonneg.mpr hh.le)
    exact ⟨(annular_compare area_mem hv.rexp (fun _ ↦ (exp_pos _).le) hf hq' h₁).trans
      (ha.trans (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left hle' hr) hle) (by positivity))),
      (annular_compare hds (hv.div_const 2).rexp (fun _ ↦ (exp_pos _).le) hf hq' h₁).trans
        (hb.trans hle')⟩
  exact ⟨annular_integrable area_mem (by positivity : 0 < R/4) hv.rexp
    (fun _ ↦ (exp_pos _).le) (fun t ht h ↦ (hmass t ht h).1),
    annular_integrable hds (by positivity : 0 < R/4) (hv.div_const 2).rexp
      (fun _ ↦ (exp_pos _).le) (fun t ht h ↦ (hmass t ht h).2)⟩


/-- **超临界峰的放大极限在有界 Jacobi 函数条件下质量有限**　设圆盘弱解列的
系数在闭盘和圆周分别 $`C^1` 收敛到 $`K<0,h>0`，Morse 指数至多为 $`m`，
$`p\in S_1`，$`y_n` 为趋于 $`p` 的边界近似极大点。在 $`X\setminus\{-p\}`
上 $`u_n^{a_n}` 逐点收敛到连续函数 $`v`，其中 $`a_n=-(1-e^{-u_n(y_n)/2})y_n`。
若存在以 $`\kappa=|K(p)|,\rho=\kappa/h(p)` 为系数的上述有界正 Jacobi 函数，
则 $`e^v\in L^1(dA),e^{v/2}\in L^1(ds)`。 -/
theorem BoundaryPeak.finite_of_jacobi {s : ℕ → Solution} {p : ℂ} {m : ℕ}
    {K h v g : Scalar} {L : ℝ} {y : ℕ → ℂ} (hy : BoundaryPeak s p y)
    (cv : Converges s K h) (hi : ∀ n, (s n).IndexLE m) (hp : p ∈ S₁ s K h)
    (hv : ContinuousOn v (X \ {-p}))
    (ht : ∀ x ∈ X, x ≠ -p →
      Tendsto (fun n ↦ pulled (s n) (peakParam s y n) x) atTop (𝓝 (v x)))
    (hg : Jacobi (-p) |K p| (|K p| / h p) L v g) :
    Integrable (fun x ↦ exp (v x)) area ∧ Integrable (fun x ↦ exp (v x/2)) ds := by
  have hk := abs_pos.mpr (cv.neg _ hp.1.1).ne
  have hh := cv.pos _ hp.2.1
  have hq : -p ∈ X :=
    mem_closedBall_zero_iff.mpr (by rw [norm_neg,mem_sphere_zero_iff_norm.mp hp.2.1])
  apply hg.finite hq hk (by positivity) _ hv (hy.stable_near_puncture cv hp.2.1 hi ht)
  have hd : √|K p| < h p := by
    simpa using (lt_div_iff₀ (sqrt_pos.mpr hk)).mp hp.2.2
  rw [div_lt_iff₀ hh]
  nlinarith [sq_sqrt hk.le,sqrt_nonneg |K p|]


end GeometricAnalysis.NegativeLiouville
end

module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.LimitInterior
import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true

/-!
# 圆盘弱解的内部方程及常负曲率比较
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

open TopologicalSpace
open scoped Distributions Laplacian ContDiff

/-- **圆盘弱解的内部经典方程**　若圆盘弱解 $`s=(K,h,u)` 在闭盘上 $`K\ne0`，
则开盘内 $`u\in C^2` 且 $`\Delta u=2|K|e^u`。 -/
theorem Solution.interior (s : Solution) (hk : ∀ x ∈ X, s.K x ≠ 0) :
    ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ 2 s.u z ∧ Δ s.u z = 2 * |s.K z| * exp (s.u z) := by
  let D : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let F : ℂ × ℝ → ℝ := fun t ↦ 2 * |s.K t.1| * exp t.2
  have hfst : ContDiffOn ℝ 1 (fun t : ℂ × ℝ ↦ |s.K t.1|) (D ×ˢ univ) :=
    (s.regK.abs hk).comp contDiffOn_fst (show MapsTo Prod.fst (D ×ˢ (univ : Set ℝ)) X from
      fun _ h ↦ ball_subset_closedBall h.1)
  have hF : ContDiffOn ℝ 1 F (D ×ˢ univ) :=
    (contDiffOn_const.mul hfst).mul contDiffOn_snd.exp
  have hn {x : ℂ} (hx : x ∈ Y) : x ∉ D :=
    fun h ↦ (mem_sphere_zero_iff_norm.mp hx).not_lt (mem_ball_zero_iff.mp h)
  have hv : ContinuousOn s.u D := s.reg.cont.mono ball_subset_closedBall
  have h : ∀ φ : 𝓓(D, ℝ), ∫ x, Δ (φ : Scalar) x * s.u x = ∫ x, φ x * F (x, s.u x) := by
    intro φ
    have ht {x : ℂ} (hx : x ∉ D) : x ∉ tsupport (φ : Scalar) :=
      fun he ↦ hx (φ.tsupport_subset he)
    have hw := s.weak φ (fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt)
    rw [disk_transpose s.reg (fun _ _ ↦ (φ.contDiff.of_le (by simp)).contDiffAt)] at hw
    unfold lineDensity density at hw
    have hν : (∫ x, s.u x * inner ℝ (∇ (φ : Scalar) x) x ∂ds) = 0 := by
      refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [TauCeti.gradient_of_notMem_tsupport (ht (hn hx)), inner_zero_left, mul_zero]
    have hb : (∫ x, (s.h x * exp (s.u x / 2) - 1) * φ x ∂ds) = 0 := by
      refine integral_eq_zero_of_ae (ds_mem.mono fun x hx ↦ ?_)
      dsimp only [Pi.zero_apply]
      rw [image_eq_zero_of_notMem_tsupport (ht (hn hx)), mul_zero]
    rw [hν, hb, area, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (f := Δ (φ : Scalar))
          (fun he ↦ ht hx (TauCeti.tsupport_laplacian_subset _ he)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport (ht hx), mul_zero])] at hw
    calc
      _ = ∫ x, s.u x * Δ (φ : Scalar) x := integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      _ = 2 * ∫ x, |s.K x| * exp (s.u x) * φ x := by linarith
      _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp [F]
        ring
  have hsm : ContDiffOn ℝ 2 s.u D := by
    have h' := TauCeti.contDiffOn_succ_of_forall_integral_laplacian_mul_eq_comp (k := 1) hF hv h
    have he : ((1 : ℕ∞) : ℕ∞ω) + 1 = 2 := by norm_num
    rwa [he] at h'
  have heq := TauCeti.eqOn_laplacian_of_forall_integral_laplacian_mul_eq_comp hF hv h
  exact fun z hz ↦ ⟨hsm.contDiffAt (D.isOpen.mem_nhds hz), heq hz⟩

/-- **同边值的常负曲率上解比较**　设圆盘弱解 $`s=(K,h,u)`，闭盘上
$`K\ne0`。令 $`\phi` 在闭盘连续、开盘 $`C^2` 且调和，$`a>0`，闭盘上
$`a^2 e^\phi\le|K|`。若 $`w` 闭盘连续、开盘 $`C^2`，且 $`w=u+\phi` 于圆周、
$`\Delta w=2a^2 e^w` 于开盘，则 $`u+\phi\le w` 于闭盘。 -/
theorem Solution.compare_metric (s : Solution) (hk : ∀ x ∈ X, s.K x ≠ 0)
    {φ w : Scalar} {a : ℝ} (ha : 0 < a) (hp : ContinuousOn φ X)
    (hh : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ 2 φ z ∧ Δ φ z = 0)
    (hb : ∀ x ∈ X, a^2 * exp (φ x) ≤ |s.K x|)
    (hw : ContinuousOn w X) (he : EqOn w (s.u + φ) Y)
    (hl : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ 2 w z ∧ Δ w z = 2 * a^2 * exp (w z)) :
    ∀ x ∈ X, s.u x + φ x ≤ w x := by
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (show X.Nonempty from ⟨0,mem_closedBall_self zero_le_one⟩) ((s.reg.cont.add hp).sub hw)
  intro x hx
  have hle : s.u x + φ x - w x ≤ s.u z + φ z - w z := hm hx
  by_contra! h
  have hpos : w z < s.u z + φ z := by linarith
  have hd : z ∈ ball (0:ℂ) 1 := mem_ball.mpr ((mem_closedBall.mp hz).lt_of_ne fun h ↦
    hpos.ne (he (mem_sphere.mpr h)))
  obtain ⟨hu,heq⟩ := s.interior hk z hd
  obtain ⟨hc,hΔ⟩ := hh z hd
  obtain ⟨hc',hΔ'⟩ := hl z hd
  have ht := TauCeti.laplacian_nonpos_of_isLocalMax ((hu.add hc).sub hc')
    (hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hd) ball_subset_closedBall))
  change Δ ((fun x ↦ s.u x + φ x) - w) z ≤ 0 at ht
  rw [(hu.add hc).laplacian_sub hc'] at ht
  change Δ (s.u + φ) z - _ ≤ 0 at ht
  rw [hu.laplacian_add hc,heq,hΔ,hΔ'] at ht
  have hlt := mul_lt_mul_of_pos_left (exp_lt_exp.mpr hpos) (show 0 < a^2 by positivity)
  rw [exp_add] at hlt
  linarith only [ht,hlt,mul_le_mul_of_nonneg_right (hb z hz) (exp_pos (s.u z)).le]

end GeometricAnalysis.NegativeLiouville
end

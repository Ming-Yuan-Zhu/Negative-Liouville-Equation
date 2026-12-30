module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
public import TauCeti.Analysis.Complex.Wirtinger.Laplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Wirtinger 导数、多项式与边界切向微分
-/

set_option doc.verso false

public noncomputable section

open Complex TauCeti Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

namespace GeometricAnalysis.ComplexDerivatives

@[expose] def dz (f : ℂ → ℂ) (z : ℂ) := wirtingerDeriv f z 1

@[expose] def dbar (f : ℂ → ℂ) (z : ℂ) := conjWirtingerDeriv f z 1

variable {f g : ℂ → ℂ} {z : ℂ}

theorem dz_congr (h : f =ᶠ[𝓝 z] g) : dz f z = dz g z := by
  rw [dz, dz, h.wirtingerDeriv_eq]

theorem dz_const (c z : ℂ) : dz (fun _ ↦ c) z = 0 := by
  simp [dz]

theorem dz_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w + g w) z = dz f z + dz g z := by
  change wirtingerDeriv (f + g) z 1 = _
  rw [wirtingerDeriv_add hf hg]
  rfl

theorem dz_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w - g w) z = dz f z - dz g z := by
  change wirtingerDeriv (f - g) z 1 = _
  rw [wirtingerDeriv_sub hf hg]
  rfl

theorem dz_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dz (fun w ↦ f w * g w) z = dz f z * g z + f z * dz g z := by
  exact (wirtingerDeriv_smul_apply hf hg 1).trans (add_comm _ _)

theorem dz_smooth (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dz f) z :=
  hf.wirtingerDeriv_apply (by simp) 1

theorem dbar_congr (h : f =ᶠ[𝓝 z] g) : dbar f z = dbar g z := by
  rw [dbar, dbar, h.conjWirtingerDeriv_eq]

theorem dbar_const (c z : ℂ) : dbar (fun _ ↦ c) z = 0 := by
  simp [dbar]

theorem dbar_add (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w + g w) z = dbar f z + dbar g z := by
  change conjWirtingerDeriv (f + g) z 1 = _
  rw [conjWirtingerDeriv_add hf hg]
  rfl

theorem dbar_sub (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w - g w) z = dbar f z - dbar g z := by
  change conjWirtingerDeriv (f - g) z 1 = _
  rw [conjWirtingerDeriv_sub hf hg]
  rfl

theorem dbar_mul (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w ↦ f w * g w) z = dbar f z * g z + f z * dbar g z := by
  exact (conjWirtingerDeriv_smul_apply hf hg 1).trans (add_comm _ _)

theorem dbar_smooth (hf : ContDiffAt ℝ ∞ f z) : ContDiffAt ℝ ∞ (dbar f) z :=
  hf.conjWirtingerDeriv_apply (by simp) 1

theorem dbar_dz (hf : ContDiffAt ℝ 2 f z) : dbar (dz f) z = dz (dbar f) z :=
  (wirtingerDeriv_conjWirtingerDeriv_comm hf 1 1).symm

theorem dbar_dz_real {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u z) :
    dbar (dz (fun w ↦ (u w : ℂ))) z = (↑(Δ u z) : ℂ) / 4 := by
  have he : ContDiffAt ℝ 2 (ofRealCLM ∘ u) z := ofRealCLM.contDiff.contDiffAt.comp z hu
  change conjWirtingerDeriv (fun w ↦ wirtingerDeriv (ofRealCLM ∘ u) w 1) z 1 = _
  rw [conjWirtingerDeriv_wirtingerDeriv_self he, ofRealCLM.iteratedFDeriv_comp_left hu
    (i := 2) (by norm_num), laplacian_eq_iteratedFDeriv_complexPlane]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem holomorphicAt_of_dbar (hf : DifferentiableAt ℝ f z) (h : dbar f z = 0) :
    DifferentiableAt ℂ f z :=
  (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hf).mpr h

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso false

public noncomputable section
open Set Filter
open scoped ContDiff Topology Laplacian

namespace GeometricAnalysis.ComplexDerivatives

/-- 先求 i 阶全纯方向导数，再求 j 阶反全纯方向导数。 -/
@[expose] def jet (f : ℂ → ℂ) (i j : ℕ) := (dbar^[j]) ((dz^[i]) f)

variable {f : ℂ → ℂ} {z : ℂ}

theorem jet_smooth (hf : ContDiffAt ℝ ∞ f z) (i j : ℕ) :
    ContDiffAt ℝ ∞ (jet f i j) z := by
  unfold jet
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction i with
    | zero => exact hf
    | succ i hi =>
      rw [Function.iterate_succ_apply']
      exact dz_smooth hi
  | succ j hj =>
    rw [Function.iterate_succ_apply']
    exact dbar_smooth hj

theorem dbar_jet (f : ℂ → ℂ) (i j : ℕ) :
    dbar (jet f i j) = jet f i (j + 1) := by
  simp [jet, Function.iterate_succ_apply']

theorem dz_jet (hf : ContDiff ℝ ∞ f) (i j : ℕ) :
    dz (jet f i j) = jet f (i + 1) j := by
  induction j with
  | zero => simp [jet, Function.iterate_succ_apply']
  | succ j hj =>
    rw [← dbar_jet, ← dbar_jet, ← hj]
    ext1 z
    exact (dbar_dz ((jet_smooth (hf.contDiffAt (x := z)) i j).of_le (by simp))).symm

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso false

public noncomputable section
open Set Filter
open scoped ContDiff Topology Laplacian

namespace GeometricAnalysis.ComplexDerivatives

open Metric

variable {f g : ℂ → ℂ} {z : ℂ} {Ω : Set ℂ}

private theorem jet_congr_nhds (h : f =ᶠ[𝓝 z] g) (i j : ℕ) :
    jet f i j =ᶠ[𝓝 z] jet g i j := by
  unfold jet
  induction j with
  | zero =>
    simp only [Function.iterate_zero_apply]
    induction i with
    | zero => exact h
    | succ i hi =>
      simp only [Function.iterate_succ_apply' dz]
      exact hi.eventuallyEq_nhds.mono fun _ he ↦ dz_congr he
  | succ j hj =>
    simp only [Function.iterate_succ_apply' dbar]
    exact hj.eventuallyEq_nhds.mono fun _ he ↦ dbar_congr he

private theorem smooth_germ (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hz : z ∈ Ω) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 z] g := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let χ : ContDiffBump z := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun w ↦ χ w • f w, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro w
    by_cases hw : w ∈ closedBall z r
    · exact χ.contDiffAt.smul (hf.contDiffAt (ho.mem_nhds (hsub hw)))
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with x hx
      rw [χ.zero_of_le_dist (le_of_not_ge (show ¬ dist x z ≤ r from hx)), zero_smul]
  · filter_upwards [χ.eventuallyEq_one] with w hw
    rw [hw, Pi.one_apply, one_smul]

theorem dz_jet_on (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hz : z ∈ Ω)
    (i j : ℕ) : dz (jet f i j) z = jet f (i+1) j z := by
  obtain ⟨g, hg, he⟩ := smooth_germ ho hf hz
  rw [dz_congr (jet_congr_nhds he i j), dz_jet hg, (jet_congr_nhds he (i+1) j).eq_of_nhds]

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso false

public noncomputable section

open scoped ComplexConjugate ContDiff

namespace GeometricAnalysis.ComplexDerivatives

@[expose] def biPoly {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) : ℂ :=
  ∑ i, ∑ j, H i j * z ^ i.val * (conj z) ^ j.val

theorem biPoly_smooth {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ) :
    ContDiff ℝ ∞ (biPoly H) := by
  unfold biPoly
  have hc : ContDiff ℝ ∞ (fun z : ℂ ↦ conj z) := Complex.conjCLE.contDiff
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_id.pow _)).mul (hc.pow _)

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso false

public noncomputable section

open TauCeti
open scoped ComplexConjugate ContDiff Matrix

namespace GeometricAnalysis.ComplexDerivatives

private theorem jet_add_aux {f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : ℕ) :
    jet (fun z ↦ f z + g z) i j = fun z ↦ jet f i j z + jet g i j z := by
  induction j with
  | zero =>
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← dz_jet (hf.add hg), ← dz_jet hf, ← dz_jet hg, ih]
      funext z
      exact dz_add ((jet_smooth hf.contDiffAt _ _).differentiableAt (by simp))
        ((jet_smooth hg.contDiffAt _ _).differentiableAt (by simp))
  | succ j ih =>
    rw [← dbar_jet, ← dbar_jet, ← dbar_jet, ih]
    funext z
    exact dbar_add ((jet_smooth hf.contDiffAt _ _).differentiableAt (by simp))
      ((jet_smooth hg.contDiffAt _ _).differentiableAt (by simp))

private theorem jet_zero_aux (i j : ℕ) : jet (fun _ ↦ 0) i j = fun _ ↦ 0 := by
  induction j with
  | zero =>
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← dz_jet contDiff_const, ih]
      exact funext (dz_const _)
  | succ j ih =>
    rw [← dbar_jet, ih]
    exact funext (dbar_const _)

theorem jet_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (i j : ℕ) (z : ℂ) :
    jet (fun w ↦ ∑ a ∈ s, f a w) i j z = ∑ a ∈ s, jet (f a) i j z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [jet_zero_aux]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simp only [jet_add_aux (hf a) (ContDiff.sum fun b _ ↦ hf b), ih]

private theorem pow_diff_aux (i a : ℕ) (z : ℂ) :
    DifferentiableAt ℂ (iteratedDeriv i (fun w : ℂ ↦ w ^ a)) z := by
  have h : iteratedDeriv i (fun w : ℂ ↦ w ^ a) =
      fun w : ℂ ↦ (a.descFactorial i : ℂ) * w ^ (a - i) :=
    funext fun _ ↦ iteratedDeriv_pow _ _
  rw [h]
  exact (differentiableAt_const _).mul (differentiableAt_id.pow _)

private theorem dz_split_aux {f g : ℂ → ℂ} {z : ℂ} (a : ℂ)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    dz (fun w ↦ a * f w * conj (g w)) z = a * deriv f z * conj (g z) := by
  have hcg : DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
    Complex.conjCLE.differentiableAt.comp _ (hg.restrictScalars ℝ)
  have ha : DifferentiableAt ℝ (fun w ↦ a * f w) z :=
    (differentiableAt_const a).mul (hf.restrictScalars ℝ)
  rw [dz_mul ha hcg,
    dz_mul (differentiableAt_const a) (hf.restrictScalars ℝ), dz_const]
  simp [dz, hf.wirtingerDeriv_eq_fderiv, wirtingerDeriv_conj_comp_apply,
    hg.conjWirtingerDeriv_eq_zero]

private theorem dbar_split_aux {f g : ℂ → ℂ} {z : ℂ} (a : ℂ)
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) :
    dbar (fun w ↦ a * f w * conj (g w)) z = a * f z * conj (deriv g z) := by
  have hcg : DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
    Complex.conjCLE.differentiableAt.comp _ (hg.restrictScalars ℝ)
  have ha : DifferentiableAt ℝ (fun w ↦ a * f w) z :=
    (differentiableAt_const a).mul (hf.restrictScalars ℝ)
  rw [dbar_mul ha hcg,
    dbar_mul (differentiableAt_const a) (hf.restrictScalars ℝ), dbar_const]
  simp [dbar, hg.wirtingerDeriv_eq_fderiv, conjWirtingerDeriv_conj_comp_apply,
    hf.conjWirtingerDeriv_eq_zero]

private theorem monomial_smooth_aux (h : ℂ) (a b : ℕ) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ h * z ^ a * (conj z) ^ b) :=
  (contDiff_const.mul (contDiff_id.pow _)).mul (Complex.conjCLE.contDiff.pow _)

theorem jet_monomial (h : ℂ) (a b i j : ℕ) :
    jet (fun w ↦ h * w ^ a * (conj w) ^ b) i j =
      fun w ↦ h * iteratedDeriv i (fun x : ℂ ↦ x ^ a) w *
        conj (iteratedDeriv j (fun x : ℂ ↦ x ^ b) w) := by
  induction j with
  | zero =>
    induction i with
    | zero => simp [jet]
    | succ i ih =>
      rw [← dz_jet (monomial_smooth_aux _ _ _), ih, iteratedDeriv_succ]
      exact funext fun z ↦ dz_split_aux _ (pow_diff_aux _ _ z) (pow_diff_aux _ _ z)
  | succ j ih =>
    rw [← dbar_jet, ih, iteratedDeriv_succ]
    exact funext fun z ↦ dbar_split_aux _ (pow_diff_aux _ _ z) (pow_diff_aux _ _ z)

variable {m : ℕ}

theorem jet_biPoly (H : Matrix (Fin m) (Fin m) ℂ) (i j : ℕ) (z : ℂ) :
    jet (biPoly H) i j z =
      ∑ a, ∑ b, H a b * iteratedDeriv i (fun x : ℂ ↦ x ^ a.val) z *
        conj (iteratedDeriv j (fun x : ℂ ↦ x ^ b.val) z) := by
  unfold biPoly
  rw [jet_finsetSum _ (fun a w ↦ ∑ b, H a b * w ^ a.val * (conj w) ^ b.val)
    (fun a ↦ ContDiff.sum fun b _ ↦ monomial_smooth_aux _ _ _)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [jet_finsetSum _ (fun b w ↦ H a b * w ^ a.val * (conj w) ^ b.val)
    (fun b ↦ monomial_smooth_aux _ _ _)]
  simp only [jet_monomial]

theorem jet_biPoly_zero (H : Matrix (Fin m) (Fin m) ℂ) (i j : Fin m) :
    jet (biPoly H) i.val j.val 0 =
      H i j * (i.val.factorial : ℂ) * (j.val.factorial : ℂ) := by
  rw [jet_biPoly]
  simp only [iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm (mt Fin.ext hb)]
    · simp
  · intro a _ ha
    simp [Ne.symm (mt Fin.ext ha)]
  · simp

theorem jet_biPoly_high (H : Matrix (Fin m) (Fin m) ℂ) {i j : ℕ}
    (h : m ≤ i ∨ m ≤ j) : jet (biPoly H) i j = fun _ ↦ 0 := by
  funext z
  rw [jet_biPoly]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  rcases h with hi | hj
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (a.isLt.trans_le hi)]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (b.isLt.trans_le hj)]

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso false

public noncomputable section

open TauCeti
open scoped ComplexConjugate ContDiff Matrix

namespace GeometricAnalysis.ComplexDerivatives

variable {m : ℕ} {f g : ℂ → ℂ}

@[expose] def biTaylor (m : ℕ) (f : ℂ → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ jet f i.val j.val 0 / (i.val.factorial * j.val.factorial : ℂ)

end GeometricAnalysis.ComplexDerivatives
end

set_option doc.verso true

public noncomputable section
open TauCeti Metric Set Filter
open scoped ComplexConjugate ContDiff Topology

namespace GeometricAnalysis.ConformalCalculus
open ComplexDerivatives

variable {Ω : Set ℂ} {f g : ℂ → ℂ} {m : ℕ}

/-- 开集上实值函数的混合导数对称性。设 $`\Omega\subset\mathbb C` 开，
$`f\in C^\infty(\Omega,\mathbb C)`，$`\bar f=f` 于 $`\Omega`。对任意
$`i,j\in\mathbb N` 及 $`z\in\Omega`，$`J_{ij}f(z)=\overline{J_{ji}f(z)}`，
其中 $`J_{ij}=\partial_{\bar z}^j\partial_z^i`。 -/
theorem jet_real_on (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (hr : ∀ z ∈ Ω, conj (f z) = f z)
    (i j : ℕ) : EqOn (jet f i j) (fun z => conj (jet f j i z)) Ω := by
  induction j with
  | zero =>
    induction i with
    | zero => exact fun z hz => (hr z hz).symm
    | succ i ih =>
      intro z hz
      rw [← dz_jet_on ho hf hz, ← dbar_jet,
        dz_congr (eventually_of_mem (ho.mem_nhds hz) fun _ hw => ih hw)]
      exact wirtingerDeriv_conj_comp_apply _ z 1
  | succ j ih =>
    intro z hz
    change jet f i (j + 1) z = conj (jet f (j + 1) i z)
    rw [← dbar_jet, ← dz_jet_on ho hf hz j i,
      dbar_congr (eventually_of_mem (ho.mem_nhds hz) fun _ hw => ih hw)]
    exact conjWirtingerDeriv_conj_comp_apply _ z 1

/-- 开连通区域上的有限阶混合导数唯一性。设 $`0\in\Omega\subset\mathbb C` 为连通开集，
$`f,g\in C^\infty(\Omega,\mathbb C)`，$`m\in\mathbb N`。若 $`J_{ij}f=J_{ij}g`
对 $`i=m` 或 $`j=m` 在 $`\Omega` 上成立，对 $`i,j<m` 在原点成立，则 $`f=g` 于 $`\Omega`。 -/
theorem eqOn_of_jets (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hzero : (0 : ℂ) ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hz : ∀ j, EqOn (jet f m j) (jet g m j) Ω)
    (hb : ∀ i, EqOn (jet f i m) (jet g i m) Ω)
    (h0 : ∀ i j : Fin m, jet f i.val j.val 0 = jet g i.val j.val 0) :
    EqOn f g Ω := by
  suffices aux : ∀ i ≤ m, ∀ j ≤ m, EqOn (jet f i j) (jet g i j) Ω from
    aux 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact fun j _ => hz j
  | of_succ i hi ihi =>
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact hb i
    | of_succ j hj ihj =>
      refine ho.eqOn_of_fderiv_eq (𝕜 := ℝ) hc
        (fun z h => ((jet_smooth (hf.contDiffAt (ho.mem_nhds h)) i j).differentiableAt
          (by simp)).differentiableWithinAt)
        (fun z h => ((jet_smooth (hg.contDiffAt (ho.mem_nhds h)) i j).differentiableAt
          (by simp)).differentiableWithinAt) ?_ hzero (h0 ⟨i,hi⟩ ⟨j,hj⟩)
      intro z h
      ext v : 1
      rw [fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
        fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
      change v • dz (jet f i j) z + conj v • dbar (jet f i j) z =
        v • dz (jet g i j) z + conj v • dbar (jet g i j) z
      rw [dz_jet_on ho hf h, dz_jet_on ho hg h, dbar_jet, dbar_jet, ihi j hj.le h, ihj h]

/-- 局部双多项式展开。若 $`0\in\Omega\subset\mathbb C` 为连通开集，$`m\in\mathbb N`，
$`f:\mathbb C\to\mathbb C` 在 $`\Omega` 上光滑、实值且 $`\partial_z^m f=0`，
则在 $`\Omega` 上 $`f(z)=\sum_{i,j<m}J_{ij}f(0)z^i\bar z^j/(i!j!)`。 -/
theorem biTaylor_on (ho : IsOpen Ω) (hc : IsPreconnected Ω) (hzero : (0 : ℂ) ∈ Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hr : ∀ z ∈ Ω, conj (f z) = f z)
    (hh : ∀ z ∈ Ω, (dz^[m] f) z = 0) :
    EqOn f (biPoly (biTaylor m f)) Ω := by
  have hz : ∀ j, EqOn (jet f m j) (fun _ => 0) Ω := by
    intro j
    induction j with
    | zero => exact fun z h => hh z h
    | succ j ih =>
      intro z h
      rw [← dbar_jet, dbar_congr (eventually_of_mem (ho.mem_nhds h) fun _ hw => ih hw)]
      exact dbar_const _ _
  refine eqOn_of_jets (m := m) ho hc hzero hf (biPoly_smooth _).contDiffOn ?_ ?_ ?_
  · intro j z h
    rw [jet_biPoly_high _ (Or.inl le_rfl)]
    exact hz j h
  · intro i z h
    rw [jet_biPoly_high _ (Or.inr le_rfl), jet_real_on ho hf hr i m h]
    change conj (jet f m i z) = 0
    simpa using congrArg (conj : ℂ → ℂ) (hz i h)
  · intro i j
    rw [jet_biPoly_zero, biTaylor, Matrix.of_apply, mul_assoc, div_mul_cancel₀]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (by exact_mod_cast Nat.factorial_ne_zero _)

end GeometricAnalysis.ConformalCalculus
end

set_option doc.verso false

public noncomputable section

open Filter Set Metric InnerProductSpace
open scoped Topology ContDiff Laplacian

namespace GeometricAnalysis.DiskTools

@[expose] def orbit (r θ : ℝ) : ℂ := r • Complex.exp (θ * Complex.I)

end GeometricAnalysis.DiskTools
end

set_option doc.verso false

public noncomputable section

open Filter Set Metric InnerProductSpace
open scoped Topology ContDiff Laplacian

namespace GeometricAnalysis.DiskTools

theorem orbit_dθ (r θ : ℝ) : HasDerivAt (orbit r) (orbit r θ * Complex.I) θ := by
  have h := ((((hasDerivAt_id' θ).ofReal_comp).mul_const Complex.I).cexp).const_smul r
  change HasDerivAt (r • (fun x : ℝ ↦ Complex.exp (x * Complex.I))) _ θ
  simpa only [orbit, Complex.ofReal_one, one_mul, smul_mul_assoc] using! h

end GeometricAnalysis.DiskTools
end

set_option doc.verso true

@[expose] public noncomputable section
namespace GeometricAnalysis.ConformalCalculus
open ComplexDerivatives Complex Metric Set
open scoped ContDiff Laplacian ComplexConjugate

def liftReal (p : ℂ → ℝ) (z : ℂ) : ℂ := p z

def rotateFrom (z : ℂ) (θ : ℝ) : ℂ := z * DiskTools.orbit 1 θ

variable {p q : ℂ → ℝ} {z : ℂ} {c d : ℝ}

/-- 实函数的复值嵌入。若 $`p:\mathbb C\to\mathbb R` 在 $`z\in\mathbb C` 光滑，
则作为复值函数在 $`z` 仍实光滑。 -/
theorem liftReal_smooth (hp : ContDiffAt ℝ ∞ p z) : ContDiffAt ℝ ∞ (liftReal p) z :=
  ofRealCLM.contDiff.contDiffAt.comp z hp

/-- 单位圆周的匀速转动。任取 $`z\in\mathbb C`，
$`\gamma_z(\theta)=ze^{i\theta}` 满足 $`\gamma_z(0)=z`。 -/
theorem rotateFrom_zero (z : ℂ) : rotateFrom z 0 = z := by
  simp [rotateFrom, DiskTools.orbit]

/-- 单位圆周上的切向量。对任意 $`z\in\mathbb C`，
$`\gamma_z(\theta)=ze^{i\theta}` 有 $`\gamma_z'(0)=zi`。 -/
theorem rotateFrom_deriv (z : ℂ) : HasDerivAt (rotateFrom z) (z * I) 0 := by
  have h := (DiskTools.orbit_dθ 1 0).const_mul z
  have h0 : DiskTools.orbit 1 0 = 1 := by simp [DiskTools.orbit]
  rw [h0, one_mul] at h
  exact h

/-- 实函数的极坐标一阶公式。若 $`p:\mathbb C\to\mathbb R` 在 $`z` 实可微，
则 $`2\operatorname{Re}(zp_z)=Dp(z)z`，
$`-2\operatorname{Im}(zp_z)=Dp(z)(zi)`。 -/
theorem diskSlope_parts (hp : DifferentiableAt ℝ p z) :
    2 * (z * dz (liftReal p) z).re = fderiv ℝ p z z ∧
    -2 * (z * dz (liftReal p) z).im = fderiv ℝ p z (z*I) := by
  have he : fderiv ℝ (liftReal p) z = ofRealCLM.comp (fderiv ℝ p z) :=
    (ofRealCLM.hasFDerivAt.comp z hp.hasFDerivAt).fderiv
  have hs : z * dz (liftReal p) z =
      (2 : ℂ)⁻¹ * (↑(fderiv ℝ p z z) - I * ↑(fderiv ℝ p z (z*I))) := by
    change z • TauCeti.wirtingerDeriv (liftReal p) z 1 = _
    rw [← TauCeti.wirtingerDeriv_apply_eq_smul_apply_one,
      TauCeti.wirtingerDeriv_apply, he]
    simp [mul_comm I z]
  rw [hs, ← ofReal_ofNat, ← ofReal_inv]
  simp

/-- 实函数沿圆周的导数。若 $`p:\mathbb C\to\mathbb R` 在 $`z` 实可微，
则 $`\frac{d}{d\theta}p(ze^{i\theta})|_0=-2\operatorname{Im}(zp_z)`。 -/
theorem rotateFrom_real_deriv (hp : DifferentiableAt ℝ p z) :
    HasDerivAt (fun θ => p (rotateFrom z θ)) (-2 * (z * dz (liftReal p) z).im) 0 := by
  rw [(diskSlope_parts hp).2]
  have h := hp.hasFDerivAt
  have h' : HasFDerivAt p (fderiv ℝ p z) (rotateFrom z 0) := by rw [rotateFrom_zero]; exact h
  exact h'.comp_hasDerivAt 0 (rotateFrom_deriv z)

/-- 极坐标二阶公式。若 $`p:\mathbb C\to\mathbb R` 在 $`z` 光滑，
记 $`w=ze^{i\theta}`，则
$`\frac{d}{d\theta}\operatorname{Re}(wp_z(w))|_0=-\operatorname{Im}(zp_z+z^2p_{zz})`。 -/
theorem rotateFrom_slope_deriv (hp : ContDiffAt ℝ ∞ p z) :
    HasDerivAt (fun θ => (rotateFrom z θ * dz (liftReal p) (rotateFrom z θ)).re)
      (-(z * dz (liftReal p) z + z^2 * dz (dz (liftReal p)) z).im) 0 := by
  let f := dz (liftReal p)
  have hf : HasFDerivAt f (fderiv ℝ f z) (rotateFrom z 0) := by
    rw [rotateFrom_zero]
    exact ((dz_smooth (liftReal_smooth hp)).differentiableAt (by simp)).hasFDerivAt
  have h := (rotateFrom_deriv z).mul (hf.comp_hasDerivAt 0 (rotateFrom_deriv z))
  have h' := reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  apply h'.congr_deriv
  have hg : dbar f z = (↑(Δ p z) : ℂ) / 4 := dbar_dz_real (hp.of_le (by simp))
  have hv : fderiv ℝ f z (z*I) = (z*I) * dz f z + conj (z*I) * dbar f z :=
    TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv z (z*I)
  rw [hv, hg]
  simp [Function.comp_apply, rotateFrom_zero, f, sq]
  ring

end GeometricAnalysis.ConformalCalculus
end

set_option doc.verso true

@[expose] public noncomputable section
namespace GeometricAnalysis.ConformalCalculus

open ComplexDerivatives Complex Metric Set Filter
open scoped ContDiff Laplacian Topology ComplexConjugate

variable {p q : ℂ → ℝ} {z : ℂ} {c d : ℝ}

/-- 实值函数的共轭导数。任取 $`p:\mathbb C\to\mathbb R` 和 $`z\in\mathbb C`，
有 $`p_{\bar z}=\overline{p_z}`。 -/
theorem dbar_liftReal (p : ℂ → ℝ) (z : ℂ) :
    dbar (liftReal p) z = conj (dz (liftReal p) z) := by
  have hf : (fun w => conj (liftReal p w)) = liftReal p := funext fun w => conj_ofReal _
  rw [dbar, dz, ← TauCeti.conjWirtingerDeriv_conj_comp_apply, hf]

end GeometricAnalysis.ConformalCalculus
end

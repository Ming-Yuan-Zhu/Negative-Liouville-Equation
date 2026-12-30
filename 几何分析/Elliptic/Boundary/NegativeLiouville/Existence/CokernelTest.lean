module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.Green
public import «几何分析».Elliptic.Boundary.NegativeLiouville.ConstantIso
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

set_option doc.verso true

/-!
# 线性化曲率方程的余核测试
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient Laplacian ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {w : DiskFunction} {d : Data} {a c : ℝ} {Z f g L k H : Scalar}

/-- **开盘光滑函数的径向收缩测试**　设 $`Z` 在开盘光滑且 $`0<r<1`。
存在 $`\varphi\in C^2(\mathbb C,\mathbb R)`，使对所有 $`z\in X` 有
$`\varphi(z)=Z(rz)`、$`\Delta\varphi(z)=r^2\Delta Z(rz)` 及
$`D\varphi(z)[z]=DZ(rz)[rz]`。 -/
theorem cokernel_dilate (hZ : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ φ : Scalar, ContDiff ℝ 2 φ ∧ ∀ z ∈ X, φ z = Z (r • z) ∧
      Δ φ z = r^2 * Δ Z (r • z) ∧
      fderiv ℝ φ z z = fderiv ℝ Z (r • z) (r • z) := by
  let χ : ContDiffBump (0:ℂ) := ⟨(3*r+1)/4,(r+1)/2,by positivity,by linarith⟩
  let U := fun y ↦ χ y * Z y
  have hU : ContDiff ℝ 2 U := by
    refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
    by_cases h : y ∈ ball (0:ℂ) 1
    · exact χ.contDiff.contDiffAt.mul ((hZ y h).of_le (by simp))
    have hy : χ.rOut < dist y 0 := by
      change (r+1)/2 < _
      exact (by linarith : (r+1)/2 < 1).trans_le (not_lt.mp (mt mem_ball.mpr h))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hy)] with z hz
    simp only [U,χ.zero_of_le_dist (show χ.rOut ≤ dist z 0 from le_of_lt hz),zero_mul]
  refine ⟨fun z ↦ U (r • z),hU.comp (show ContDiff ℝ 2 (fun z : ℂ ↦ r • z) by fun_prop),?_⟩
  intro z hz
  have hin : r • z ∈ ball (0:ℂ) χ.rIn := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans_lt
      (show r < (3*r+1)/4 by linarith)
  have he : U =ᶠ[𝓝 (r • z)] Z := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hin] with y hy
    simp only [U,hy,Pi.one_apply,one_mul]
  refine ⟨he.eq_of_nhds,?_,?_⟩
  · simp only [TauCeti.laplacian_comp_smul_right,(laplacian_congr_nhds he).eq_of_nhds,smul_eq_mul]
  have hD := (hU.differentiable (by decide) (r • z)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r)
  change fderiv ℝ (U ∘ (r • (id : ℂ → ℂ))) z z = _
  erw [hD.fderiv,he.fderiv_eq]
  rfl

/-- **测试函数径向导数的连续性**　若 $`Z\in\mathrm{Test}`，则
$`z\mapsto DZ(z)[z]` 在闭盘连续。 -/
theorem Test.radial_cont (hZ : Test Z) : ContinuousOn (fun z ↦ fderiv ℝ Z z z) X :=
  (show ContinuousOn (fderiv ℝ Z) X from fun _ hz ↦
    ((hZ _ hz).continuousAt_fderiv (by decide)).continuousWithinAt).clm_apply continuousOn_id

/-- **收缩的转置测试恒等式**　若 $`w=c+Td` 且 $`d` 的总源为零，
$`f,g,L` 在闭盘连续，$`d_1=f` 及 $`d_2(t)=g(e^{it})` 各自几乎处处成立，
$`Z\in\mathrm{Test}`，在开盘光滑且 $`\Delta Z=L` 于开盘，则对 $`0<r<1` 有
$`\int_D f(z)Z(rz)+r^2\int_D w(z)L(rz)+\int_Y g(z)Z(rz)-\int_Y w(z)DZ(rz)[rz]=0`。 -/
theorem cokernel_dilated_test (hd : totalSource d = 0) (hw : w = constantDisk c + TC d)
    (hf : d.1 =ᵐ[area] f) (hg : d.2 =ᵐ[arc] fun t ↦ g (circleMap 0 1 t))
    (hf' : ContinuousOn f X) (hg' : ContinuousOn g X) (hL : ContinuousOn L X)
    (hZ : Test Z) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z ∧ Δ Z z = L z)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ((∫ z, f z * Z (r • z) ∂area) + r^2 * (∫ z, diskExtension w z * L (r • z) ∂area)) +
    ((∫ z, g z * Z (r • z) ∂ds) -
      (∫ z, diskExtension w z * fderiv ℝ Z (r • z) (r • z) ∂ds)) = 0 := by
  obtain ⟨φ,hφ,he⟩ := cokernel_dilate (fun z hz ↦ (hi z hz).1) hr hr'
  have ht := TC_test hw hφ
  rw [(totalSource_zero_iff d).mp hd,mul_zero] at ht
  have hs : ContinuousOn (fun z : ℂ ↦ r • z) X := by fun_prop
  have hm : MapsTo (fun z : ℂ ↦ r • z) X X := fun _ hz ↦
    ball_subset_closedBall (iso_shrink hr hr' hz)
  have hu := continuousOn_diskExtension w
  have hc : ContinuousOn (fun z ↦ Z (r • z)) X := hZ.cont.comp hs hm
  have h₁ : Integrable (fun z ↦ f z * Z (r • z)) area := int_area (hf'.mul hc)
  have h₂ : Integrable (fun z ↦ diskExtension w z * L (r • z)) area :=
    int_area (hu.mul (hL.comp hs hm))
  have h₃ : Integrable (fun z ↦ g z * Z (r • z)) ds :=
    int_ds ((hg'.mul hc).mono sphere_subset_closedBall)
  have hN := hZ.radial_cont
  have h₄ : Integrable (fun z ↦ diskExtension w z * fderiv ℝ Z (r • z) (r • z)) ds :=
    int_ds ((hu.mul (hN.comp hs hm)).mono sphere_subset_closedBall)
  rw [← integral_const_mul,← integral_add h₁ (h₂.const_mul (r^2)),← integral_sub h₃ h₄,ds,
    integral_map (f := fun z ↦ g z * Z (r • z) - diskExtension w z * fderiv ℝ Z (r • z) (r • z))
      (continuous_circleMap 0 1).aemeasurable (h₃.sub h₄).aestronglyMeasurable]
  refine Eq.trans ?_ ht
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [area_mem,hf] with z hz h
    obtain ⟨hz',hl,_⟩ := he z hz
    rw [h,hz',hl,(hi _ (iso_shrink hr hr' hz)).2]
    ring
  · refine integral_congr_ae ?_
    filter_upwards [hg] with t h
    obtain ⟨hz',_,hn⟩ := he _
      (sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) zero_le_one t))
    rw [h,hz',hn]

/-- **仅有一阶边界正则性的转置测试**　若 $`w=c+Td` 且 $`d` 的总源为零，
$`f,g,L` 在闭盘连续，$`d_1=f` 及 $`d_2(t)=g(e^{it})` 各自几乎处处成立，
$`Z\in\mathrm{Test}`，在开盘光滑且 $`\Delta Z=L` 于开盘，则
$`\int_D fZ+\int_D wL+\int_Y gZ-\int_Y w\partial_\nu Z=0`。 -/
theorem cokernel_transpose (hd : totalSource d = 0) (hw : w = constantDisk c + TC d)
    (hf : d.1 =ᵐ[area] f) (hg : d.2 =ᵐ[arc] fun t ↦ g (circleMap 0 1 t))
    (hf' : ContinuousOn f X) (hg' : ContinuousOn g X) (hL : ContinuousOn L X)
    (hZ : Test Z) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z ∧ Δ Z z = L z) :
    ((∫ z, f z * Z z ∂area) + (∫ z, diskExtension w z * L z ∂area)) +
    ((∫ z, g z * Z z ∂ds) - (∫ z, diskExtension w z * fderiv ℝ Z z z ∂ds)) = 0 := by
  have hs : ∀ᵐ z ∂ds, z ∈ X := ds_mem.mono fun _ hz ↦ sphere_subset_closedBall hz
  have hu := continuousOn_diskExtension w
  have hN := hZ.radial_cont
  have ht := ((iso_shrink_limit area_mem hf' hZ.cont).add
    (((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1)).pow 2).mul
        (iso_shrink_limit area_mem hu hL))).add
    ((iso_shrink_limit hs hg' hZ.cont).sub (iso_shrink_limit hs hu hN))
  rw [one_pow,one_mul] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  have hpos : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
  filter_upwards [hpos] with r hr
  exact (cokernel_dilated_test hd hw hf hg hf' hg' hL hZ hi hr.1 hr.2).symm

/-- **非齐次线性化方程的正交条件**　设 $`A,B,F,G` 闭盘连续，
$`w=c+Td` 且 $`d` 的总源为零，$`d_1=-2Aw+2F` 及
$`d_2(t)=(Bw+2G)(e^{it})` 各自几乎处处成立。若 $`Z\in\mathrm{Test}`
在盘内光滑且满足 $`\Delta Z=2AZ` 于盘内、$`\partial_\nu Z=BZ` 于圆周，
则 $`\int_D FZ+\int_Y GZ=0`。 -/
theorem cokernel_pairing {A B F G : Scalar} (hd : totalSource d = 0)
    (hw : w = constantDisk c + TC d)
    (hA : ContinuousOn A X) (hB : ContinuousOn B X)
    (hF : ContinuousOn F X) (hG : ContinuousOn G X)
    (hf : d.1 =ᵐ[area] fun z ↦ -2 * (A z * diskExtension w z) + 2 * F z)
    (hg : d.2 =ᵐ[arc] fun t ↦ let z := circleMap 0 1 t; B z * diskExtension w z + 2 * G z)
    (hZ : Test Z) (hi : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z ∧ Δ Z z = 2 * (A z * Z z))
    (hn : ∀ z ∈ Y, fderiv ℝ Z z z = B z * Z z) :
    (∫ z, F z * Z z ∂area) + (∫ z, G z * Z z ∂ds) = 0 := by
  let u := diskExtension w
  let f := fun z ↦ -2 * (A z * u z) + 2 * F z
  let g := fun z ↦ B z * u z + 2 * G z
  let L := fun z ↦ 2 * (A z * Z z)
  have hu : ContinuousOn u X := continuousOn_diskExtension w
  have hf' : ContinuousOn f X :=
    (continuousOn_const.mul (hA.mul hu)).add (continuousOn_const.mul hF)
  have hg' : ContinuousOn g X := (hB.mul hu).add (continuousOn_const.mul hG)
  have hL : ContinuousOn L X := continuousOn_const.mul (hA.mul hZ.cont)
  have ht := cokernel_transpose (g := g) (f := f) hd hw hf hg hf' hg' hL hZ hi
  have hN := hZ.radial_cont.mono (show Y ⊆ X from sphere_subset_closedBall)
  have he : ((∫ z, f z * Z z ∂area) + ∫ z, u z * L z ∂area) =
      2 * ∫ z, F z * Z z ∂area := by
    rw [← integral_add (f := fun z ↦ f z * Z z) (g := fun z ↦ u z * L z)
      (int_area (hf'.mul hZ.cont)) (int_area (hu.mul hL)),← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    unfold f L
    ring
  have hb : ((∫ z, g z * Z z ∂ds) - ∫ z, u z * fderiv ℝ Z z z ∂ds) =
      2 * ∫ z, G z * Z z ∂ds := by
    rw [← integral_sub (f := fun z ↦ g z * Z z) (g := fun z ↦ u z * fderiv ℝ Z z z)
      (int_ds ((hg'.mono sphere_subset_closedBall).mul hZ.trace))
      (int_ds ((hu.mono sphere_subset_closedBall).mul hN)),← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ds_mem] with z hz
    rw [hn z hz]
    unfold g
    ring
  change ((∫ z, f z * Z z ∂area) + ∫ z, u z * L z ∂area) +
    ((∫ z, g z * Z z ∂ds) - ∫ z, u z * fderiv ℝ Z z z ∂ds) = 0 at ht
  rw [he,hb,← mul_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

/-- **常曲率轨道上曲率扰动的余核约束**　设 $`c<a<2c`，$`t=2ac-a^2`，
$`s` 为内部曲率 $`-t`、边界曲率 $`c` 的原解，$`u=u_s`，
$`k,H\in\mathrm{Test}`。若 $`w\in C(X)` 满足 $`w=Pw+Td`，其中 $`P` 为边界平均，
$`d` 的总源为零且 $`d_1=-2te^u w+2ke^u`、
$`d_2(\theta)=((cw+2H)e^{u/2})(e^{i\theta})` 各自几乎处处成立，则对每个
$`Z\in\mathrm{Test}` 在开盘光滑且满足 $`\Delta Z=2te^u Z` 于开盘、
$`\partial_\nu Z=ce^{u/2}Z` 于圆周者，有
$`\int_D ke^u Z+\int_Y He^{u/2}Z=0`。 -/
theorem cokernel_test (s : Solution) (_hca : c < a) (_hac : a < 2*c)
    (_hk : s.K = fun _ ↦ a^2-2*a*c) (_hh : EqOn s.h (fun _ ↦ c) Y)
    (hd : totalSource d = 0) (hw : w = constantDisk (boundaryMean w) + TC d)
    (hk : Test k) (hH : Test H)
    (hf : d.1 =ᵐ[area] fun z ↦ -2 * (((2*a*c-a^2) * exp (s.u z)) * diskExtension w z) +
      2 * k z * exp (s.u z))
    (hg : d.2 =ᵐ[arc] fun t ↦ let z := circleMap 0 1 t;
      (c * exp (s.u z / 2)) * diskExtension w z + 2 * H z * exp (s.u z / 2)) :
    ∀ Z : Scalar, Test Z →
      (∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ Z z ∧
        Δ Z z = 2 * (((2*a*c-a^2) * exp (s.u z)) * Z z)) →
      (∀ z ∈ Y, fderiv ℝ Z z z = (c * exp (s.u z / 2)) * Z z) →
      (∫ z, k z * exp (s.u z) * Z z ∂area) + (∫ z, H z * exp (s.u z / 2) * Z z ∂ds) = 0 := by
  intro Z hZ hi hn
  have hu := s.reg.cont.rexp
  have hv := (s.reg.cont.div_const 2).rexp
  refine cokernel_pairing (A := fun z ↦ (2*a*c-a^2) * exp (s.u z))
    (B := fun z ↦ c * exp (s.u z / 2)) (F := fun z ↦ k z * exp (s.u z))
    (G := fun z ↦ H z * exp (s.u z / 2)) hd hw (continuousOn_const.mul hu)
    (continuousOn_const.mul hv) (hk.cont.mul hu) (hH.cont.mul hv) ?_ ?_ hZ hi hn
  · filter_upwards [hf] with z hz
    rw [hz,mul_assoc 2 (k z)]
  · filter_upwards [hg] with t ht
    simp only [ht,mul_assoc]

end GeometricAnalysis.NegativeLiouville
end

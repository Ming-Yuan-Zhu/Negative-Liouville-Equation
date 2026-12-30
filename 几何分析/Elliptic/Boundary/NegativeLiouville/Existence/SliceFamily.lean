module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.SliceDerivative

set_option doc.verso true

/-!
# 常数据不动点集的连续收缩
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
open GeometricAnalysis.DiskTools.Neumann
namespace GeometricAnalysis.NegativeLiouville

variable {a c : ℝ} {k b u : DiskFunction} {K H G : Scalar}

/-- **四点坐标对应的复数**　对 $`p=(p_1,p_2)\in\mathbb R^2`，置
$`B(p)=(p_1+ip_2)/2`。 -/
@[expose] def sliceCoeff (p : ℝ × ℝ) : ℂ := ↑(p.1/2) + ↑(p.2/2) * Complex.I

/-- **四点坐标确定的二次逆因子**　对 $`c,a\in\mathbb R,p\in\mathbb R^2`，
令 $`B=B(p),D=\sqrt{(a-c)^2+|B|^2}`，
$`q_p(z)=\tfrac12(D-c)|z|^2+\langle B,z\rangle+\tfrac12(D+c)`。 -/
@[expose] def sliceFactor (c a : ℝ) (p : ℝ × ℝ) (z : ℂ) :=
  let D := √((a-c)^2+‖sliceCoeff p‖^2)
  (D-c)/2 * ‖z‖^2 + inner ℝ (sliceCoeff p) z + (D+c)/2

/-- **四点坐标与圆盘自同构参数**　若 $`c<a<2c`，则对每个 $`p\in\mathbb R^2`，
存在 $`|x|<1` 使每个 $`z\in X` 满足 $`q_p(z)>0` 且
$`-2\log q_p(z)=U_x(z)`。 -/
theorem sliceFactor_profile (hca : c < a) (hac : a < 2*c) (p : ℝ × ℝ) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ ∀ z ∈ X, 0 < sliceFactor c a p z ∧
      -2 * log (sliceFactor c a p z) = orbitProfile c a x z := by
  let D := √((a-c)^2+‖sliceCoeff p‖^2)
  have hh : (D-c)/2 + (D+c)/2 = D := by ring
  have hd : 0 < D := sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hca)) (sq_nonneg _))
  have hsq : D^2 = (a-c)^2+‖sliceCoeff p‖^2 := sq_sqrt (by positivity)
  obtain ⟨x,hx,h⟩ := orbit_parameter (A := (D-c)/2) (C := (D+c)/2) (b := sliceCoeff p)
    hca (by ring) (hh.symm ▸ hd : 0 < (D-c)/2 + (D+c)/2) (by rw [hh,hsq];ring)
  obtain ⟨hc,ht,hk,_,_⟩ := initial_parameters hca hac
  refine ⟨x,hx,?_⟩
  intro z hz
  have he : sliceFactor c a p z = _ := h z hz
  have hj := jac_pos hx hz
  obtain ⟨hm,hm'⟩ := baseFactor_pos ht.le hc hk (mob_X hx hz)
  have hp := hm.trans_le hm'
  rw [he,orbitProfile,log_div hp.ne' hj.ne']
  exact ⟨div_pos hp hj, by ring⟩

/-- **常数据轨道的连续参数化**　设 $`c<a<2c`，则
$`p\mapsto-2\log q_p` 给出 $`\mathbb R^2\to C(X)` 的连续映射。 -/
@[expose] def sliceFamily (hca : c < a) (hac : a < 2*c) : C(ℝ × ℝ,DiskFunction) :=
  (⟨fun t ↦ -2 * log (sliceFactor c a t.1 t.2),by
    apply continuous_const.mul
    apply Continuous.log
    · unfold sliceFactor sliceCoeff
      fun_prop
    · intro t
      obtain ⟨_,_,h⟩ := sliceFactor_profile hca hac t.1
      exact (h _ t.2.property).1.ne'⟩ : C((ℝ × ℝ) × DiskPoint,ℝ)).curry

/-- **常数据轨道的逆因子**　取 $`c<a<2c`。若 $`u` 为参数 $`p\in\mathbb R^2`
对应的轨道函数，则对每个 $`z\in X` 有 $`e^{-u(z)/2}=q_p(z)`。 -/
theorem sliceFamily_factor (hca : c < a) (hac : a < 2*c) (p : ℝ × ℝ) (z : ℂ) (hz : z ∈ X) :
    exp (-diskExtension (sliceFamily hca hac p) z / 2) = sliceFactor c a p z := by
  obtain ⟨_,_,h⟩ := sliceFactor_profile hca hac p
  change exp (-(-2 * log (sliceFactor c a p (diskValue z))) / 2) = _
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hz),show -(-2 * log (sliceFactor c a p z))/2 =
    log (sliceFactor c a p z) by ring,exp_log (h z hz).1]

/-- **四点坐标提取二次逆因子的线性项**　若 $`u\in C(X)` 满足
$`e^{-u(z)/2}=A|z|^2+\langle B,z\rangle+C` 于闭盘，其中 $`A,C\in\mathbb R,B\in\mathbb C`，
则 $`P(u)=(2\Re B,2\Im B)`。 -/
theorem orbitSlice_factor {A C : ℝ} {B : ℂ}
    (h : ∀ z ∈ X, exp (-diskExtension u z / 2) = A * ‖z‖^2 + inner ℝ B z + C) :
    orbitSlice u = (2*B.re,2*B.im) := by
  have he (z : ℂ) (hz : z ∈ X) : sliceValue z u = 2 * inner ℝ B z := by
    have hz' : -z ∈ X := mem_closedBall_zero_iff.mpr (by
      rw [norm_neg]; exact mem_closedBall_zero_iff.mp hz)
    rw [sliceValue,h z hz,h (-z) hz',norm_neg,inner_neg_right]
    ring
  rw [orbitSlice,he 1 (by simp [X]),he Complex.I (by simp [X])]
  simp [real_inner_eq_re_inner ℂ,RCLike.inner_apply]

/-- **轨道参数的恢复**　设 $`c<a<2c`。对每个 $`p\in\mathbb R^2`，
$`P(-2\log q_p)=p`。 -/
theorem orbitSlice_family (hca : c < a) (hac : a < 2*c) (p : ℝ × ℝ) :
    orbitSlice (sliceFamily hca hac p) = p := by
  have h := sliceFamily_factor hca hac p
  unfold sliceFactor at h
  rw [orbitSlice_factor h]
  ext <;> simp [sliceCoeff] <;> ring

/-- **四点坐标族全由常数据不动点组成**　若 $`c<a<2c`，$`K,G,H` 在闭盘各点附近为
$`C^1`，则对所有 $`p\in\mathbb R^2`，$`T_0(-2\log q_p)=-2\log q_p`。 -/
theorem sliceFamily_fixed (hca : c < a) (hac : a < 2*c)
    (hK : Test K) (hG : Test G) (hH : Test H) (p : ℝ × ℝ) :
    generalOperator c a hK hG hH 0 (sliceFamily hca hac p) = sliceFamily hca hac p := by
  obtain ⟨x,hx,h⟩ := sliceFactor_profile hca hac p
  refine (initial_fixed_iff hca hac hK hG hH _).mpr ⟨x,hx,?_⟩
  intro z hz
  change -2 * log (sliceFactor c a p (diskValue z)) = _
  rw [diskValue_eq (mem_closedBall_zero_iff.mp hz)]
  exact (h z hz).2

/-- **常数据解的四点重建**　若 $`c<a<2c`，$`k=a^2-2ac` 在闭盘，
$`b=c` 在圆周，且 $`u\in C(X)` 为 $`\mathcal T(k,b,\cdot)` 的不动点，
则 $`u=-2\log q_{P(u)}`。 -/
theorem sliceFamily_reconstruct (hca : c < a) (hac : a < 2*c)
    (hk : EqOn (diskExtension k) (fun _ ↦ a^2-2*a*c) X)
    (hh : EqOn (diskExtension b) (fun _ ↦ c) Y)
    (hu : curvatureOperator k b u = u) :
    sliceFamily hca hac (orbitSlice u) = u := by
  obtain ⟨s,hk',hh',he⟩ := solution_of_fixed
    (K := fun _ ↦ a^2-2*a*c) (H := fun _ ↦ c) (h := fun _ ↦ c)
    (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ contDiffAt_const)
    (fun _ _ ↦ rfl) hk hh hu
  have hhy : EqOn s.h (fun _ ↦ c) Y := fun z _ ↦ congrFun hh' z
  obtain ⟨ht,hi,hb,hs⟩ := s.orbit_stress hca hac hk' hhy
  have hp : ∀ z ∈ X, 0 < invFactor s.u z := fun _ _ ↦ exp_pos _
  have hz := orbit_stress_zero ht hp hi hb hs
  obtain ⟨A,C,B,hq⟩ := quadratic_of_stress ht.cont
    (fun z h ↦ hp z (ball_subset_closedBall h)) hi hz
  obtain ⟨hCA,hp',hr⟩ := orbit_quadratic_coefficients s hca hac hk' hhy hq
  have hf (z : ℂ) (h : z ∈ X) : exp (-diskExtension u z / 2) =
      A * ‖z‖^2 + inner ℝ B z + C := by rw [← he h];exact hq z h
  have hB : sliceCoeff (orbitSlice u) = B := by
    rw [orbitSlice_factor hf]
    apply Complex.ext <;> simp [sliceCoeff]
  have hD : √((a-c)^2 + ‖B‖^2) = A+C := by
    rw [← hr,sub_add_cancel,sqrt_sq hp'.le]
  ext z
  have h := sliceFamily_factor hca hac (orbitSlice u) z z.property
  simp only [sliceFactor,hB,hD] at h
  rw [show (A+C-c)/2 = A by linarith,show (A+C+c)/2 = C by linarith,← hf z z.property] at h
  have hv : diskValue z = z := Subtype.ext (diskValue_eq (mem_closedBall_zero_iff.mp z.property))
  rw [diskExtension,diskExtension,hv,exp_eq_exp] at h
  linarith only [h]

end GeometricAnalysis.NegativeLiouville
end


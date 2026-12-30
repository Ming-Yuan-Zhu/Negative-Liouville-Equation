module

public import «几何分析».Elliptic.Boundary.NegativeLiouville.Existence.PathPhi

set_option doc.verso true

/-!
# 负曲率路径的代数与边界势保持
-/

public noncomputable section
open Real Filter MeasureTheory Metric Set InnerProductSpace
open scoped Topology Gradient ContDiff
namespace GeometricAnalysis.NegativeLiouville

variable {K H G : Scalar} {c a s : ℝ} {z : ℂ}

/-- **仿射变形**　常数 $`c` 与函数 $`H` 的线段。 -/
@[expose] def pathH (c : ℝ) (H : Scalar) (s : ℝ) (x : ℂ) : ℝ := (1 - s) * c + s * H x

/-- **曲率变形**　$`G` 表示独立于参数 $`s` 的光滑二次修正的系数。 -/
@[expose] def pathK (c a : ℝ) (K G : Scalar) (s : ℝ) (x : ℂ) : ℝ :=
  (1 - s) * (a ^ 2 - 2 * a * c) + s * K x - s * (1 - s) * G x

/-- **势的二次修正**　仅在 $`H^2+K>0` 的区域取用。 -/
@[expose] def pathCorrection (c a : ℝ) (K H : Scalar) (x : ℂ) : ℝ :=
  (Phi K H x - a)^2 - 2 * (Phi K H x - a) * (H x - c)

/-- **路径的两端**　对任意 $`c,a\in\mathbb R` 及实函数 $`K,H,G`，
$`(K_0,H_0)=(a^2-2ac,c),\ (K_1,H_1)=(K,H)`。 -/
theorem path_endpoints (c a : ℝ) (K H G : Scalar) :
    pathK c a K G 0 = (fun _ ↦ a ^ 2 - 2 * a * c) ∧ pathH c H 0 = (fun _ ↦ c) ∧
    pathK c a K G 1 = K ∧ pathH c H 1 = H := by
  refine ⟨?_,?_,?_,?_⟩ <;> funext x <;> simp [pathK,pathH]

/-- **上支势的取值范围**　若 $`K(z)<0` 且 $`H(z)>\sqrt{|K(z)|}`，
则 $`0<H(z)^2+K(z)` 且 $`H(z)<\Phi(z)<2H(z)`。 -/
theorem Phi_bounds (hk : K z < 0) (hh : √|K z| < H z) :
    0 < (H z)^2 + K z ∧ H z < Phi K H z ∧ Phi K H z < 2 * H z := by
  have hp := (sqrt_nonneg _).trans_lt hh
  have hd := (sqrt_lt' hp).mp hh
  rw [abs_of_neg hk] at hd
  have hx : 0 < (H z)^2 + K z := by linarith
  unfold Phi
  exact ⟨hx,lt_add_of_pos_right _ (sqrt_pos.mpr hx),
    by linarith [(sqrt_lt' hp).mpr (show (H z)^2 + K z < (H z)^2 by linarith)]⟩

/-- **仿射变形中的严格正性**　若 $`s\in[0,1]` 且 $`p,q>0`，
则 $`(1-s)p+sq>0`。 -/
theorem path_pos {p q : ℝ} (hs : s ∈ Icc 0 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1-s)*p + s*q := by
  rcases hs.1.eq_or_lt with he|he
  · rw [← he]; simpa using hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hp.le) (mul_pos he hq)

/-- **势给出曲率的二次变形**　给定 $`z`，若 $`K(z)<0`，$`H(z)>\sqrt{|K(z)|}`，
$`c<a<2c` 且 $`0\le s\le1`，记 $`P_s=(1-s)a+s\Phi`，
$`H_s=(1-s)c+sH`，$`G=(\Phi-a)^2-2(\Phi-a)(H-c)`，则在 $`z` 有
$`H_s<P_s<2H_s` 且 $`K_s=P_s^2-2P_sH_s`。 -/
theorem path_quadratic (hca : c < a) (hac : a < 2 * c)
    (hs : s ∈ Icc 0 1) (hk : K z < 0) (hh : √|K z| < H z) :
    pathH c H s z < pathH a (Phi K H) s z ∧
    pathH a (Phi K H) s z < 2 * pathH c H s z ∧
    pathK c a K (pathCorrection c a K H) s z =
      pathH a (Phi K H) s z ^ 2 - 2 * pathH a (Phi K H) s z * pathH c H s z := by
  obtain ⟨hd,hl,hr⟩ := Phi_bounds hk hh
  have hq : (Phi K H z)^2 - 2 * Phi K H z * H z = K z := by
    unfold Phi
    nlinarith [sq_sqrt hd.le]
  refine ⟨?_,?_,?_⟩
  · unfold pathH
    linarith [path_pos hs (sub_pos.mpr hca) (sub_pos.mpr hl)]
  · unfold pathH
    linarith [path_pos hs (sub_pos.mpr hac) (sub_pos.mpr hr)]
  · unfold pathK pathH pathCorrection
    linear_combination -s * hq

/-- **二次关系恢复上支**　设 $`P,Q,L\in\mathbb R` 满足 $`Q<P<2Q`，
$`L=P^2-2PQ`。则 $`L<0`，$`\sqrt{|L|}<Q`，且 $`Q+\sqrt{Q^2+L}=P`。 -/
theorem recover_upper_branch {P Q L : ℝ} (hlo : Q < P) (hhi : P < 2 * Q)
    (he : L = P^2 - 2 * P * Q) : L < 0 ∧ √|L| < Q ∧ Q + √(Q^2+L) = P := by
  have hq : 0 < Q := by linarith
  have hk : L < 0 := by nlinarith [mul_neg_of_pos_of_neg (hq.trans hlo) (sub_neg.mpr hhi)]
  have hd : Q^2 + L = (P-Q)^2 := by rw [he]; ring
  refine ⟨hk,(sqrt_lt' hq).mpr ?_,?_⟩
  · rw [abs_of_neg hk]
    linarith [sq_pos_of_pos (sub_pos.mpr hlo)]
  · rw [hd,sqrt_sq (sub_nonneg.mpr hlo.le)]
    ring

/-- **保势形变的边界等式**　若 $`K(z)<0`，$`H(z)>\sqrt{|K(z)|}`，
$`c<a<2c`，$`0\le s\le1`，$`G(z)=(\Phi(z)-a)^2-2(\Phi(z)-a)(H(z)-c)`，
则 $`K_s(z)<0`，$`H_s(z)>\sqrt{|K_s(z)|}`，$`\Phi_s(z)=(1-s)a+s\Phi(z)`。 -/
theorem path_branch (hca : c < a) (hac : a < 2 * c)
    (hs : s ∈ Icc 0 1) (hk : K z < 0) (hh : √|K z| < H z)
    (he : G z = pathCorrection c a K H z) :
    pathK c a K G s z < 0 ∧ √|pathK c a K G s z| < pathH c H s z ∧
    Phi (pathK c a K G s) (pathH c H s) z = pathH a (Phi K H) s z := by
  obtain ⟨hl,hr,hq⟩ := path_quadratic hca hac hs hk hh
  have h := recover_upper_branch hl hr hq
  simpa only [Phi,pathK,he] using h

/-- **截断修正保持曲率严格负性**　设 $`c<a<2c`，$`0\le s,r\le1`，
$`K(z)<0` 且 $`r\ne0` 时有 $`\sqrt{|K(z)|}<H(z)`。
若 $`G(z)=r((\Phi(z)-a)^2-2(\Phi(z)-a)(H(z)-c))`，则 $`K_s(z)<0`。 -/
theorem path_negative {r : ℝ} (hca : c < a) (hac : a < 2 * c)
    (hs : s ∈ Icc 0 1) (hr : r ∈ Icc 0 1) (hk : K z < 0)
    (hh : r ≠ 0 → √|K z| < H z) (he : G z = r * pathCorrection c a K H z) :
    pathK c a K G s z < 0 := by
  have hl := (recover_upper_branch hca hac rfl).1
  have hlin : (1-s)*(a^2-2*a*c) + s*K z < 0 := by
    linarith [path_pos hs (neg_pos.mpr hl) (neg_pos.mpr hk)]
  by_cases hr0 : r = 0
  · simpa [pathK,he,hr0] using hlin
  have hfull := (path_branch hca hac hs hk (hh hr0) (G := pathCorrection c a K H) rfl).1
  have hmix := path_pos hr (neg_pos.mpr hlin) (neg_pos.mpr hfull)
  unfold pathK at hmix ⊢
  rw [he]
  linarith

end GeometricAnalysis.NegativeLiouville
end


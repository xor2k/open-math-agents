import OMAStatements.S_mo_413074

open OMA.S_mo_413074 Finset
namespace HeisProof
variable {p : ℕ} [Fact p.Prime]

lemma std (x : ZMod p) : addChar x = ZMod.stdAddChar x := by
  simpa [addChar] using (ZMod.stdAddChar_coe (N := p) (x.val : ℤ)).symm

lemma ea (x y : ZMod p) : addChar (x + y) = addChar x * addChar y := by
  simp only [std, AddChar.map_add_eq_mul]

lemma es (x y : ZMod p) : star (addChar x) * addChar y = addChar (y - x) := by
  rw [sub_eq_add_neg, ea, mul_comm]
  simp only [std, AddChar.map_neg_eq_conj]
  rfl

lemma ort (t : ZMod p) : ∑ i, addChar (i * t) = if t = 0 then (p : ℂ) else 0 := by
  simp only [std, mul_comm _ t]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

lemma rep (l : ZMod p) (u v : Heis p) :
    schrod l (hMul u v) = schrod l u * schrod l v := by
  ext i j
  simp only [Matrix.mul_apply, schrod, Matrix.of_apply, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, hMul, add_assoc]
  simp only [mul_ite, mul_zero]
  congr 1
  rw [← ea]
  congr 1
  ring

lemma transform {A : Type} [Ring A] [Algebra ℂ A]
    (f g : Heis p → ℂ) (r : Heis p → A) (hr : ∀ u v, r (hMul u v) = r u * r v) :
    ∑ x, conv f g x • r x = (∑ x, f x • r x) * ∑ x, g x • r x := by
  simp only [conv, sum_smul, ite_smul, zero_smul]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, mul_sum]
  simp [hr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (f u)]

lemma scalar (u v : Heis p) :
    (∑ a, ∑ b, star (char1D a b u) * char1D a b v) =
    (if v.1 - u.1 = 0 then (p : ℂ) else 0) *
    (if v.2.1 - u.2.1 = 0 then (p : ℂ) else 0) := by
  rw [← ort, ← ort, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [char1D, char1D, es, ← ea]
  congr 1
  ring

lemma tr (u v : Heis p) (l : ZMod p) (hl : l ≠ 0) :
    Matrix.trace ((schrod l u).conjTranspose * schrod l v) =
    if v.1 = u.1 ∧ v.2.1 = u.2.1 then (p : ℂ) * addChar (l * (v.2.2 - u.2.2)) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    schrod, Matrix.of_apply]
  rw [sum_comm]
  simp only [apply_ite star, star_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true,
    add_right_inj]
  by_cases hx : v.1 = u.1
  · simp only [hx, if_true, true_and, es]
    have e (i : ZMod p) :
        l * (v.2.2 + i * v.2.1) - l * (u.2.2 + i * u.2.1) =
        i * (l * (v.2.1 - u.2.1)) + l * (v.2.2 - u.2.2) := by ring
    simp only [e, ea, ← sum_mul, ort, mul_eq_zero, hl, false_or, sub_eq_zero]
    split <;> simp
  · simp [hx, Ne.symm hx]

lemma excl (t : ZMod p) :
    ∑ l ∈ univ.filter (· ≠ 0), addChar (l * t) =
      (if t = 0 then (p : ℂ) else 0) - 1 := by
  rw [← ort, eq_sub_iff_add_eq]
  have h := sum_filter_add_sum_filter_not (s := univ) (fun l : ZMod p => l ≠ 0)
    (fun l => addChar (l * t))
  simpa [sum_filter, std] using h

lemma kernel (u v : Heis p) :
    (1 / (p : ℂ)^3) * (∑ a, ∑ b, star (char1D a b u) * char1D a b v) +
    (1 / (p : ℂ)^2) * (∑ l ∈ univ.filter (· ≠ 0),
      Matrix.trace ((schrod l u).conjTranspose * schrod l v)) =
    if v = u then 1 else 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
  rw [scalar, sum_congr rfl (fun l hl => tr u v l (mem_filter.mp hl).2)]
  simp only [sub_eq_zero, Prod.ext_iff]
  by_cases hx : v.1 = u.1
  · by_cases hy : v.2.1 = u.2.1
    · simp only [hx, hy, true_and, if_true, ← mul_sum, excl, sub_eq_zero]
      split <;> field_simp <;> ring
    · simp [hy]
  · simp [hx]

lemma reorder {ι : Type} (s : Finset ι) (c : ℂ) (w : Heis p → Heis p → ℂ)
    (k : ι → Heis p → Heis p → ℂ) :
    c * (∑ i ∈ s, ∑ u, ∑ v, w u v * k i u v) =
    ∑ u, ∑ v, w u v * (c * ∑ i ∈ s, k i u v) := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun v _ => by rw [← mul_sum, mul_left_comm]

lemma expandM (f g : Heis p → ℂ) (l : ZMod p) :
    Matrix.trace ((fourierSchrod f l).conjTranspose * fourierSchrod g l) =
    ∑ u, ∑ v, (star (f u) * g v) *
      Matrix.trace ((schrod l u).conjTranspose * schrod l v) := by
  simp only [fourierSchrod, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    sum_mul, mul_sum, Matrix.trace_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma expandS (f g : Heis p → ℂ) (a b : ZMod p) :
    star (fourier1D f a b) * fourier1D g a b =
    ∑ u, ∑ v, (star (f u) * g v) * (star (char1D a b u) * char1D a b v) := by
  simp only [fourier1D, star_sum, star_mul, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring

lemma delta (u v x : Heis p) :
    conv (fun y => if y = u then 1 else 0) (fun y => if y = v then 1 else 0) x =
    if hMul u v = x then 1 else 0 := by
  unfold conv
  rw [sum_eq_single u]
  · rw [sum_eq_single v]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

end HeisProof
open HeisProof

theorem OMA.solution : type_of% @OMA.S_mo_413074.main := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g a b
    have h (u v : Heis p) : char1D a b (hMul u v) = char1D a b u * char1D a b v := by
      simp only [char1D, hMul, ← ea]
      congr 1
      ring
    simpa only [smul_eq_mul, fourier1D] using transform f g (char1D a b) h
  · intro f g l
    exact transform f g (schrod l) (rep l)
  · intro f g
    have hs := reorder (univ : Finset (ZMod p × ZMod p)) (1 / (p : ℂ)^3)
      (fun u v => star (f u) * g v)
      (fun i u v => star (char1D i.1 i.2 u) * char1D i.1 i.2 v)
    have pair (k : ZMod p × ZMod p → ℂ) :
        ∑ i, k i = ∑ a, ∑ b, k (a, b) := Fintype.sum_prod_type k
    simp only [pair] at hs
    have hm := reorder (univ.filter (fun l : ZMod p => l ≠ 0)) (1 / (p : ℂ)^2)
      (fun u v => star (f u) * g v)
      (fun l u v => Matrix.trace ((schrod l u).conjTranspose * schrod l v))
    simp only [expandS, expandM]
    rw [hs, hm, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    simp only [← mul_add, kernel]
    simp
  · intro R _ Φ hin h
    let u : Heis p := (1, 0, 0)
    let v : Heis p := (0, 1, 0)
    let d (t : Heis p) := fun y => if y = t then (1 : ℂ) else 0
    have e : conv (d u) (d v) = conv (d v) (d u) := hin (by rw [h, h, mul_comm])
    have he := congrFun e (hMul u v)
    unfold d at he
    rw [delta, delta] at he
    simp [hMul, u, v] at he

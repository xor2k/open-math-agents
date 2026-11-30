import OMAStatements.S_mo_270781
import Mathlib

namespace P270781
open OMA.S_mo_270781

variable {K : Type*} [Field K]

lemma conj_eq_neg_iff (x : Octonion K) :
    octonionConj x = octonionNeg x ↔ x.1 1 1 = -x.1 0 0 := by
  constructor
  · intro h
    have := congrFun (congrFun (congrArg Prod.fst h) 0) 0
    simp [octonionConj, octonionNeg, quaternionConj, quaternionNeg] at this
    rw [this]
  · intro h
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [octonionConj, octonionNeg, quaternionConj, quaternionNeg, h]

lemma mul_conj_eq_one_iff (x : Octonion K) :
    octonionMul x (octonionConj x) = octonionOne ↔
      (x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0) + (x.2 0 0 * x.2 1 1 - x.2 0 1 * x.2 1 0) = 1 := by
  constructor
  · intro h
    have := congrFun (congrFun (congrArg Prod.fst h) 0) 0
    simp [octonionMul, octonionConj, quaternionSub, quaternionMul, quaternionConj,
      quaternionNeg, octonionOne, quaternionOne, Fin.sum_univ_two] at this
    linear_combination this
  · intro h
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [octonionMul, octonionConj, quaternionSub, quaternionAdd, quaternionMul,
        quaternionConj, quaternionNeg, octonionOne, quaternionOne, quaternionZero,
        Fin.sum_univ_two] <;> first | linear_combination h | ring

def onorm (x : Octonion K) : K :=
  (x.1 0 0 * x.1 1 1 - x.1 0 1 * x.1 1 0) + (x.2 0 0 * x.2 1 1 - x.2 0 1 * x.2 1 0)

lemma onorm_mul (u v : Octonion K) : onorm (octonionMul u v) = onorm u * onorm v := by
  simp only [onorm, octonionMul, quaternionSub, quaternionAdd, quaternionMul, quaternionConj,
    Fin.sum_univ_two]
  simp
  ring

lemma imag_iff (x : Octonion K) :
    IsImaginary x ↔ x.1 1 1 = -x.1 0 0 ∧ onorm x = 1 ∧ x ≠ octonionOne := by
  unfold IsImaginary
  rw [mul_conj_eq_one_iff, conj_eq_neg_iff]
  unfold onorm
  tauto

lemma oext {x y : Octonion K}
    (h1 : x.1 0 0 = y.1 0 0) (h2 : x.1 0 1 = y.1 0 1) (h3 : x.1 1 0 = y.1 1 0) (h4 : x.1 1 1 = y.1 1 1)
    (h5 : x.2 0 0 = y.2 0 0) (h6 : x.2 0 1 = y.2 0 1) (h7 : x.2 1 0 = y.2 1 0) (h8 : x.2 1 1 = y.2 1 1) :
    x = y := by
  ext i j <;> fin_cases i <;> fin_cases j <;> assumption

/-- left alternative law -/
lemma left_alt (x y : Octonion K) :
    octonionMul x (octonionMul x y) = octonionMul (octonionMul x x) y := by
  apply oext <;>
  simp only [octonionMul, quaternionSub, quaternionAdd, quaternionMul, quaternionConj,
    Fin.sum_univ_two] <;> simp <;> ring

lemma card_mul_eq [Fintype K] [DecidableEq K] (s : K) (hs : s ≠ 0) :
    (Finset.univ.filter (fun p : K × K => p.1 * p.2 = s)).card = Fintype.card K - 1 := by
  have : (Finset.univ.filter (fun p : K × K => p.1 * p.2 = s)) =
      (Finset.univ.filter (fun x : K => x ≠ 0)).image (fun x => (x, s / x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hx : x ≠ 0 := by rintro rfl; simp at h; exact hs h.symm
      exact ⟨x, hx, rfl, by rw [← h]; field_simp⟩
    · rintro ⟨z, hz, rfl, rfl⟩
      field_simp
  rw [this, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma card_mul_eq_zero [Fintype K] [DecidableEq K] :
    (Finset.univ.filter (fun p : K × K => p.1 * p.2 = 0)).card = 2 * Fintype.card K - 1 := by
  have : (Finset.univ.filter (fun p : K × K => p.1 * p.2 = 0)) =
      (Finset.univ.image (fun x : K => (x, (0 : K)))) ∪
        (Finset.univ.image (fun y : K => ((0 : K), y))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
      Prod.mk.injEq, mul_eq_zero]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨y, rfl, rfl⟩
      · exact Or.inl ⟨x, rfl, rfl⟩
    · rintro (⟨z, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
  rw [this]
  have h := Finset.card_union_add_card_inter (Finset.univ.image (fun x : K => (x, (0 : K))))
    (Finset.univ.image (fun y : K => ((0 : K), y)))
  have hi : (Finset.univ.image (fun x : K => (x, (0 : K)))) ∩
      (Finset.univ.image (fun y : K => ((0 : K), y))) = {((0 : K), (0 : K))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, rfl, rfl⟩, ⟨_, h1, rfl⟩⟩; exact ⟨h1.symm, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
  rw [hi, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_univ] at h
  have : 0 < Fintype.card K := Fintype.card_pos
  omega

lemma card_mul_eq' [Fintype K] [DecidableEq K] (s : K) :
    (Finset.univ.filter (fun p : K × K => p.1 * p.2 = s)).card =
      if s = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1 := by
  split_ifs with h
  · subst h; exact card_mul_eq_zero
  · exact card_mul_eq s h

lemma card_det [Fintype K] [DecidableEq K] (t : K) :
    (Finset.univ.filter (fun p : (K × K) × (K × K) => p.1.1 * p.1.2 - p.2.1 * p.2.2 = t)).card =
      ∑ y : K × K, (if t + y.1 * y.2 = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1) := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  rw [← card_mul_eq', Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

lemma card_det_closed [Fintype K] [DecidableEq K] (t : K) :
    ((Finset.univ.filter (fun p : (K × K) × (K × K) =>
      p.1.1 * p.1.2 - p.2.1 * p.2.2 = t)).card : ℤ) =
      if t = 0 then (Fintype.card K : ℤ) ^ 3 + (Fintype.card K : ℤ) ^ 2 - Fintype.card K
      else (Fintype.card K : ℤ) ^ 3 - Fintype.card K := by
  rw [card_det, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (K × K))) (fun y : K × K => t + y.1 * y.2 = 0)
  rw [Finset.card_univ, Fintype.card_prod] at htot
  have hn0 : (Finset.univ.filter (fun y : K × K => t + y.1 * y.2 = 0)).card =
      if t = 0 then 2 * Fintype.card K - 1 else Fintype.card K - 1 := by
    have e : (Finset.univ.filter (fun y : K × K => t + y.1 * y.2 = 0)) =
        Finset.univ.filter (fun y : K × K => y.1 * y.2 = -t) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    rw [e, card_mul_eq']; simp only [neg_eq_zero]
  set n0 := (Finset.univ.filter (fun y : K × K => t + y.1 * y.2 = 0)).card
  set n1 := (Finset.univ.filter (fun y : K × K => ¬ t + y.1 * y.2 = 0)).card
  set q := Fintype.card K
  have hn1 : (n1 : ℤ) = q * q - n0 := by omega
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_sub hq]
  rw [hn1]
  split_ifs at hn0 ⊢ with ht
  · rw [hn0]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * q)]; ring
  · rw [hn0]; push_cast [Nat.cast_sub hq]; ring

lemma card_conic_char2 [Fintype K] [DecidableEq K] (h2 : (2 : K) = 0) :
    (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)).card = Fintype.card K := by
  have e : (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)) =
      Finset.univ.image (fun x : K => (x, 1 - x)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    have hsq : x ^ 2 + y ^ 2 + 1 = (x + y - 1) ^ 2 := by linear_combination (-x * y + x + y) * h2
    constructor
    · intro h
      have h0 : (x + y - 1) ^ 2 = 0 := by rw [← hsq, h]; ring
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      exact ⟨x, rfl, by linear_combination -this⟩
    · rintro ⟨z, rfl, rfl⟩
      have : z ^ 2 + (1 - z) ^ 2 + 1 = 0 := by linear_combination (z ^ 2 - z + 1) * h2
      linear_combination this
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_univ]

lemma card_conic_square [Fintype K] [DecidableEq K] (h2 : (2 : K) ≠ 0) (i : K)
    (hi : i ^ 2 = -1) :
    (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)).card = Fintype.card K - 1 := by
  have hi0 : i ≠ 0 := by rintro rfl; simp at hi
  have h2i : 2 * i ≠ 0 := mul_ne_zero h2 hi0
  let f : K × K → K × K := fun p => (p.1 + i * p.2, p.1 - i * p.2)
  let g : K × K → K × K := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / (2 * i))
  have hfg : ∀ p, g (f p) = p := by
    intro p; apply Prod.ext <;> simp only [f, g] <;> field_simp <;> ring
  have e : (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)) =
      (Finset.univ.filter (fun p : K × K => p.1 * p.2 = -1)).image g := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨f p, ?_, hfg p⟩
      simp only [f]
      linear_combination h - p.2 ^ 2 * hi
    · rintro ⟨r, hr, rfl⟩
      simp only [g]
      field_simp
      linear_combination (4 * i ^ 2) * hr + (r.1 ^ 2 + r.2 ^ 2 - 2 * r.1 * r.2) * hi
  rw [e, Finset.card_image_of_injOn, card_mul_eq _ (by norm_num)]
  intro a _ b _ hab
  have hgf : ∀ p, f (g p) = p := by
    intro p; apply Prod.ext <;> simp only [f, g] <;> field_simp <;> ring
  rw [← hgf a, ← hgf b, hab]

lemma sum_two_sq [Fintype K] (hodd : Fintype.card K % 2 = 1) (x : K) :
    ∃ a b : K, a ^ 2 + b ^ 2 = x := by
  classical
  let f : Polynomial K := Polynomial.X ^ 2
  let g : Polynomial K := Polynomial.X ^ 2 - Polynomial.C x
  obtain ⟨a, b, hab⟩ : ∃ a b, f.eval a + g.eval b = 0 :=
    FiniteField.exists_root_sum_quadratic (Polynomial.degree_X_pow 2)
      (Polynomial.degree_X_pow_sub_C (by norm_num) _) hodd
  refine ⟨a, b, ?_⟩
  simp only [f, g, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C] at hab
  linear_combination hab

lemma conic_fiber_const [Fintype K] [DecidableEq K] (c : K) (hc : c ≠ 0) (z w : K)
    (hzw : z ^ 2 + w ^ 2 = c) :
    (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = c)).card =
      (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 1)).card := by
  let m : K × K → K × K := fun p => (p.1 * z - p.2 * w, p.1 * w + p.2 * z)
  let m' : K × K → K × K := fun p => ((p.1 * z + p.2 * w) / c, (p.2 * z - p.1 * w) / c)
  have hmm : ∀ p, m' (m p) = p := by
    intro p
    apply Prod.ext <;> simp only [m, m'] <;> field_simp <;>
      first | linear_combination p.1 * hzw | linear_combination p.2 * hzw
  have hmm' : ∀ p, m (m' p) = p := by
    intro p
    apply Prod.ext <;> simp only [m, m'] <;> field_simp <;>
      first | linear_combination p.1 * hzw | linear_combination p.2 * hzw
  have e : (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = c)) =
      (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 1)).image m := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      refine ⟨m' r, ?_, hmm' r⟩
      simp only [m']
      field_simp
      linear_combination (r.1 ^ 2 + r.2 ^ 2) * hzw + c * hr
    · rintro ⟨p, hp, rfl⟩
      simp only [m]
      linear_combination (z ^ 2 + w ^ 2) * hp + hzw
  rw [e, Finset.card_image_of_injective _ (fun a b h => by rw [← hmm a, ← hmm b, h])]

lemma card_conic_nonsq [Fintype K] [DecidableEq K] (hodd : Fintype.card K % 2 = 1)
    (hns : ¬ IsSquare (-1 : K)) :
    (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)).card = Fintype.card K + 1 := by
  have N0 : (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 0)) = {((0 : K), (0 : K))} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hy : y = 0
      · subst hy
        refine ⟨?_, rfl⟩
        have : x ^ 2 = 0 := by linear_combination h
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      · exfalso; apply hns
        refine ⟨x / y, ?_⟩
        field_simp
        linear_combination -h
    · rintro ⟨rfl, rfl⟩; ring
  have hc : ∀ c : K, c ≠ 0 → (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = c)).card =
      (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 1)).card := by
    intro c hc0
    obtain ⟨z, w, hzw⟩ := sum_two_sq hodd c
    exact conic_fiber_const c hc0 z w hzw
  have tot := Finset.card_eq_sum_card_fiberwise (f := fun p : K × K => p.1 ^ 2 + p.2 ^ 2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at tot
  have e1 : ∀ c ∈ (Finset.univ : Finset K).erase 0,
      (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = c)).card =
      (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 1)).card :=
    fun c hc' => hc c (Finset.ne_of_mem_erase hc')
  rw [Finset.sum_congr rfl e1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, smul_eq_mul, N0, Finset.card_singleton] at tot
  rw [hc (-1) (by norm_num)]
  set N := (Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = 1)).card
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have : (q - 1) * N = (q - 1) * (q + 1) := by
    have h3 : (q - 1) * (q + 1) = q * q - 1 := by
      cases q with
      | zero => omega
      | succ k => simp; ring_nf; omega
    omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

lemma imag_sq (u : Octonion K) (hu : IsImaginary u) :
    octonionMul u u = octonionNeg octonionOne := by
  rw [imag_iff] at hu
  obtain ⟨h1, h2, -⟩ := hu
  unfold onorm at h2
  rw [h1] at h2
  apply oext <;>
  simp only [octonionMul, octonionNeg, octonionOne, quaternionSub, quaternionAdd, quaternionMul,
    quaternionConj, quaternionNeg, quaternionOne, quaternionZero, Fin.sum_univ_two] <;> simp <;>
  (try simp only [h1]) <;> first | linear_combination -h2 | linear_combination h2 | ring

lemma mul_one' (x : Octonion K) : octonionMul x octonionOne = x := by
  apply oext <;>
  simp [octonionMul, octonionOne, quaternionSub, quaternionAdd, quaternionMul, quaternionConj,
    quaternionOne, quaternionZero, Fin.sum_univ_two]

section Counts
variable [Fintype K]

abbrev Quad (K : Type*) := (K × K) × (K × K)
abbrev Coords (K : Type*) := K × (K × K) × (K × K) × (K × K)

abbrev detQ (p : Quad K) : K := p.1.1 * p.1.2 - p.2.1 * p.2.2

def qform (v : Coords K) : K :=
  -v.1 ^ 2 + v.2.1.1 * v.2.1.2 + v.2.2.1.1 * v.2.2.1.2 +
    v.2.2.2.1 * v.2.2.2.2

def polar (u v : Coords K) : K :=
  -2 * u.1 * v.1 + (u.2.1.1 * v.2.1.2 + u.2.1.2 * v.2.1.1) +
    (u.2.2.1.1 * v.2.2.1.2 + u.2.2.1.2 * v.2.2.1.1) +
    (u.2.2.2.1 * v.2.2.2.2 + u.2.2.2.2 * v.2.2.2.1)

abbrev Raw (u : Coords K) := {v : Coords K // qform v = 1 ∧ polar u v = 0}

noncomputable def cardRaw (u : Coords K) : ℤ := by
  classical
  exact (Fintype.card (Raw u) : ℤ)

/-- Count the determinant fibers over a prescribed function of the other coordinates. -/
lemma card_shift [DecidableEq K] {A : Type*} [Fintype A] (f : A → K) :
    ((Finset.univ.filter (fun p : A × Quad K => detQ p.2 = f p.1)).card : ℤ) =
      (Fintype.card A : ℤ) * ((Fintype.card K : ℤ)^3 - Fintype.card K) +
        ((Finset.univ.filter (fun a => f a = 0)).card : ℤ) * (Fintype.card K : ℤ)^2 := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  simp_rw [← Finset.card_filter]
  change (∑ a : A, ((Finset.univ.filter (fun p : Quad K => detQ p = f a)).card : ℤ)) = _
  simp_rw [detQ, card_det_closed]
  have h (a : A) :
      (if f a = 0 then (Fintype.card K : ℤ)^3 + (Fintype.card K : ℤ)^2 - Fintype.card K
       else (Fintype.card K : ℤ)^3 - Fintype.card K) =
      ((Fintype.card K : ℤ)^3 - Fintype.card K) +
       (if f a = 0 then 1 else 0) * (Fintype.card K : ℤ)^2 := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [Finset.card_filter, Nat.cast_sum]
  norm_cast

abbrev PivotModel (K : Type*) [Field K] :=
    {p : (K × K) × Quad K // detQ p.2 = 1 + p.1.1 ^ 2 + p.1.2 ^ 2}

/-- Eliminate the coordinate paired with the pivot in the polar equation, then complete squares. -/
noncomputable def pivotEquiv (a X Y B C D E : K) (hX : X ≠ 0)
    (hu : -(a^2) + X*Y + B*C + D*E = 1) :
    Raw (a, (X,Y), (B,C), (D,E)) ≃ PivotModel K where
  toFun v := by
    rcases v with ⟨⟨b, ⟨x,y⟩, ⟨z,w⟩, ⟨s,t⟩⟩, hn, hp⟩
    refine ⟨((b-a*(x/X), x/X), ((z-B*(x/X), w-C*(x/X)), (s-D*(x/X), -(t-E*(x/X))))), ?_⟩
    dsimp [qform, polar] at hn hp
    dsimp [detQ]
    field_simp
    linear_combination X^2 * hn - X*x * hp + x^2 * hu
  invFun v := by
    rcases v with ⟨⟨⟨b,r⟩, ⟨z,w⟩, ⟨s,t⟩⟩, hv⟩
    let x := X*r
    let b' := b+a*r
    let z' := z+B*r
    let w' := w+C*r
    let s' := s+D*r
    let t' := -t+E*r
    let y := (2*a*b' - Y*x - (B*w'+C*z') - (D*t'+E*s')) / X
    refine ⟨(b', (x,y), (z',w'), (s',t')), ?_, ?_⟩
    · dsimp [qform, detQ, y, x, b', z', w', s', t'] at *
      field_simp
      linear_combination hv - r^2 * hu
    · dsimp [polar, y, x, b', z', w', s', t']
      field_simp
      ring
  left_inv v := by
    rcases v with ⟨⟨b, ⟨x,y⟩, ⟨z,w⟩, ⟨s,t⟩⟩, hn, hp⟩
    dsimp [polar] at hp
    apply Subtype.ext
    dsimp
    have hx : X * (x / X) = x := by field_simp
    rw [hx]
    have hy : (2*a*b - Y*x - (B*w+C*z) - (D*t+E*s)) / X = y := by
      apply (div_eq_iff hX).2
      linear_combination -hp
    simp [hy]
  right_inv v := by
    rcases v with ⟨⟨⟨b,r⟩, ⟨z,w⟩, ⟨s,t⟩⟩, hv⟩
    apply Subtype.ext
    dsimp
    have hx : X*r / X = r := by field_simp
    rw [hx]
    simp

def rotate (v : Coords K) : Coords K := (v.1, v.2.2.1, v.2.2.2, v.2.1)
def flip (v : Coords K) : Coords K :=
  (v.1, v.2.1.swap, v.2.2.1.swap, v.2.2.2.swap)

lemma qform_rotate (v : Coords K) : qform (rotate v) = qform v := by
  simp only [qform, rotate]
  ring

lemma qform_flip (v : Coords K) : qform (flip v) = qform v := by
  simp only [qform, flip, Prod.fst_swap, Prod.snd_swap]
  ring

lemma polar_rotate (u v : Coords K) : polar (rotate u) (rotate v) = polar u v := by
  simp only [polar, rotate]
  ring

lemma polar_flip (u v : Coords K) : polar (flip u) (flip v) = polar u v := by
  simp only [polar, flip, Prod.fst_swap, Prod.snd_swap]
  ring

lemma rotate_three (v : Coords K) : rotate (rotate (rotate v)) = v := by
  rcases v with ⟨a,b,c,d⟩
  rfl

lemma flip_two (v : Coords K) : flip (flip v) = v := by
  rcases v with ⟨a,⟨b,c⟩,⟨d,e⟩,⟨f,g⟩⟩
  rfl

lemma cardRaw_rotate (u : Coords K) : cardRaw (rotate u) = cardRaw u := by
  classical
  unfold cardRaw
  congr 1
  apply Fintype.card_congr
  exact {
    toFun := fun v => ⟨rotate (rotate v.1), by
      rw [qform_rotate, qform_rotate, ← polar_rotate u (rotate (rotate v.1)), rotate_three]
      exact v.2⟩
    invFun := fun v => ⟨rotate v.1, by simpa only [qform_rotate, polar_rotate] using v.2⟩
    left_inv := fun v => Subtype.ext (rotate_three v.1)
    right_inv := fun v => Subtype.ext (rotate_three v.1) }

lemma cardRaw_flip (u : Coords K) : cardRaw (flip u) = cardRaw u := by
  classical
  unfold cardRaw
  congr 1
  apply Fintype.card_congr
  exact {
    toFun := fun v => ⟨flip v.1, by
      rw [qform_flip, ← polar_flip u (flip v.1), flip_two]
      exact v.2⟩
    invFun := fun v => ⟨flip v.1, by simpa only [qform_flip, polar_flip] using v.2⟩
    left_inv := fun v => Subtype.ext (flip_two v.1)
    right_inv := fun v => Subtype.ext (flip_two v.1) }

noncomputable def conicSize (K : Type*) [Field K] [Fintype K] : ℤ := by
  classical
  exact ((Finset.univ.filter (fun p : K × K => p.1 ^ 2 + p.2 ^ 2 = -1)).card : ℤ)

noncomputable def expectedRaw (K : Type*) [Field K] [Fintype K] : ℤ :=
  (Fintype.card K : ℤ)^2 * ((Fintype.card K : ℤ)^3 - Fintype.card K) +
    conicSize K * (Fintype.card K : ℤ)^2

lemma card_pivot (a X Y B C D E : K) (hX : X ≠ 0)
    (hu : qform (a, (X,Y), (B,C), (D,E)) = 1) :
    cardRaw (a, (X,Y), (B,C), (D,E)) = expectedRaw K := by
  classical
  letI : DecidableEq K := Classical.decEq K
  unfold cardRaw expectedRaw conicSize
  rw [Fintype.card_congr (pivotEquiv a X Y B C D E hX hu), Fintype.card_subtype]
  rw [card_shift (fun p : K × K => 1 + p.1^2 + p.2^2), Fintype.card_prod]
  push_cast
  have he : (Finset.univ.filter (fun p : K × K => 1 + p.1^2 + p.2^2 = 0)) =
      (Finset.univ.filter (fun p : K × K => p.1^2 + p.2^2 = -1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro h <;> linear_combination h
  rw [he]
  ring

/-- With a scalar pivot, the polar condition sets the first coordinate to zero. -/
lemma card_scalar (a : K) (ha : -(a^2) = 1) (h2 : (2 : K) ≠ 0) :
    cardRaw (a, (0,0), (0,0), (0,0)) = expectedRaw K := by
  classical
  letI : DecidableEq K := Classical.decEq K
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have e : Raw (a, (0,0), (0,0), (0,0)) ≃
      {p : (K × K) × Quad K // detQ p.2 = 1 - p.1.1 * p.1.2} := by
    have hz (v : Raw (a, (0,0), (0,0), (0,0))) : v.1.1 = 0 := by
      have hv : (-2 * a) * v.1.1 = 0 := by simpa [polar] using v.2.2
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero (neg_ne_zero.mpr h2) ha0)
    refine {
      toFun := fun v => ⟨(v.1.2.1, v.1.2.2.1, (v.1.2.2.2.1, -v.1.2.2.2.2)), ?_⟩
      invFun := fun v => ⟨(0, v.1.1, v.1.2.1, (v.1.2.2.1, -v.1.2.2.2)), ?_, by simp [polar]⟩
      left_inv := ?_
      right_inv := ?_ }
    · have h := v.2.1
      simp only [qform, hz v, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_add] at h
      dsimp [detQ]
      linear_combination h
    · have h := v.2
      dsimp [qform, detQ] at *
      linear_combination h
    · rintro ⟨⟨b,⟨x,y⟩,⟨z,w⟩,⟨s,t⟩⟩, hb⟩
      have h := hz ⟨(b,(x,y),(z,w),(s,t)), hb⟩
      change b = 0 at h
      subst b
      apply Subtype.ext
      simp
    · rintro ⟨⟨⟨x,y⟩,⟨z,w⟩,⟨s,t⟩⟩, hp⟩
      apply Subtype.ext
      simp
  unfold cardRaw expectedRaw conicSize
  rw [Fintype.card_congr e, Fintype.card_subtype, card_shift (fun p : K × K => 1 - p.1*p.2),
    Fintype.card_prod]
  push_cast
  have he : (Finset.univ.filter (fun p : K × K => 1 - p.1*p.2 = 0)) =
      (Finset.univ.filter (fun p : K × K => p.1*p.2 = 1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (sub_eq_zero.mp h).symm, fun h => sub_eq_zero.mpr h.symm⟩
  have hi : a ^ 2 = -1 := by linear_combination -ha
  rw [he, card_mul_eq (K := K) (1 : K) one_ne_zero, card_conic_square h2 a hi]
  ring

lemma card_raw_general (u : Coords K) (hu : qform u = 1)
    (hscalar : (2 : K) ≠ 0 ∨
       ¬ (u.2.1 = (0,0) ∧ u.2.2.1 = (0,0) ∧ u.2.2.2 = (0,0))) :
    cardRaw u = expectedRaw K := by
  rcases u with ⟨a,⟨x,y⟩,⟨b,c⟩,⟨d,e⟩⟩
  by_cases hx : x = 0
  swap
  · exact card_pivot _ _ _ _ _ _ _ hx hu
  by_cases hy : y = 0
  swap
  · rw [← cardRaw_flip]
    exact card_pivot _ _ _ _ _ _ _ hy ((qform_flip _).trans hu)
  by_cases hb : b = 0
  swap
  · rw [← cardRaw_rotate]
    exact card_pivot _ _ _ _ _ _ _ hb ((qform_rotate _).trans hu)
  by_cases hc : c = 0
  swap
  · rw [← cardRaw_rotate, ← cardRaw_flip]
    exact card_pivot _ _ _ _ _ _ _ hc ((qform_flip _).trans ((qform_rotate _).trans hu))
  by_cases hd : d = 0
  swap
  · rw [← cardRaw_rotate, ← cardRaw_rotate]
    exact card_pivot _ _ _ _ _ _ _ hd ((qform_rotate _).trans ((qform_rotate _).trans hu))
  by_cases he : e = 0
  swap
  · rw [← cardRaw_rotate, ← cardRaw_rotate, ← cardRaw_flip]
    exact card_pivot _ _ _ _ _ _ _ he
      ((qform_flip _).trans ((qform_rotate _).trans ((qform_rotate _).trans hu)))
  subst x y b c d e
  have h2 : (2 : K) ≠ 0 := hscalar.resolve_right (by simp)
  apply card_scalar _ _ h2
  simpa [qform] using hu

lemma raw_formula (K : Type*) [Field K] [Fintype K] :
    expectedRaw K =
      if Even (Fintype.card K) then (Fintype.card K : ℤ)^5
      else (Fintype.card K : ℤ)^5 +
        (-1 : ℤ)^((Fintype.card K + 1)/2) * (Fintype.card K : ℤ)^2 := by
  classical
  unfold expectedRaw conicSize
  split_ifs with he
  · have hc := FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp he)
    have h2 : (2 : K) = 0 := (ringChar.spec K 2).mpr (hc ▸ dvd_rfl)
    rw [card_conic_char2 h2]
    ring
  · have ho : Fintype.card K % 2 = 1 := by
      rw [Nat.even_iff] at he
      omega
    have hc : ringChar K ≠ 2 := by
      intro h
      have := FiniteField.even_card_iff_char_two.mp h
      omega
    have h2 := Ring.two_ne_zero hc
    by_cases hs : IsSquare (-1 : K)
    · obtain ⟨i, hi⟩ := hs
      have hi' : i^2 = -1 := by simpa [pow_two] using hi.symm
      have hm := (FiniteField.isSquare_neg_one_iff (F := K)).mp ⟨i, hi⟩
      have hp : Odd ((Fintype.card K + 1)/2) := by
        rw [Nat.odd_iff]
        omega
      rw [card_conic_square h2 i hi', hp.neg_one_pow]
      push_cast [Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card K)]
      ring
    · have hm : Fintype.card K % 4 = 3 := by
        by_contra h
        exact hs ((FiniteField.isSquare_neg_one_iff (F := K)).mpr h)
      have hp : Even ((Fintype.card K + 1)/2) := by
        rw [Nat.even_iff]
        omega
      rw [card_conic_nonsq ho hs, hp.neg_one_pow]
      push_cast
      ring

def otrace (x : Octonion K) : K := x.1 0 0 + x.1 1 1

def coords (x : Octonion K) : Coords K :=
  (x.1 0 0, (x.1 0 1, -x.1 1 0), (x.2 0 0, x.2 1 1), (x.2 0 1, -x.2 1 0))

def octOf (v : Coords K) : Octonion K :=
  (![![v.1, v.2.1.1], ![-v.2.1.2, -v.1]],
   ![![v.2.2.1.1, v.2.2.2.1], ![-v.2.2.2.2, v.2.2.1.2]])

lemma trace_one : otrace (octonionOne : Octonion K) = 2 := by
  simp [otrace, octonionOne, quaternionOne, one_add_one_eq_two]

lemma trace_iff (v : Octonion K) : otrace v = 0 ↔ v.1 1 1 = -v.1 0 0 := by
  unfold otrace
  constructor <;> intro h <;> linear_combination h

lemma trace_octOf (v : Coords K) : otrace (octOf v) = 0 := by
  simp [otrace, octOf]

lemma coords_octOf (v : Coords K) : coords (octOf v) = v := by
  rcases v with ⟨a,⟨b,c⟩,⟨d,e⟩,⟨f,g⟩⟩
  simp [coords, octOf]

lemma octOf_coords (v : Octonion K) (hv : otrace v = 0) : octOf (coords v) = v := by
  have h := (trace_iff v).mp hv
  apply oext <;> simp [octOf, coords, h]

lemma norm_coords (v : Octonion K) (hv : otrace v = 0) : qform (coords v) = onorm v := by
  have h := (trace_iff v).mp hv
  simp [qform, coords, onorm, h]
  ring

lemma polar_coords (u v : Octonion K) (hu : otrace u = 0) (hv : otrace v = 0) :
    polar (coords u) (coords v) = -otrace (octonionMul u v) := by
  have h := (trace_iff u).mp hu
  have h' := (trace_iff v).mp hv
  simp [polar, coords, otrace, octonionMul, quaternionSub, quaternionMul, quaternionConj,
    Fin.sum_univ_two, h, h']
  ring

abbrev RawOct (u : Octonion K) :=
  {v : Octonion K // otrace v = 0 ∧ onorm v = 1 ∧ otrace (octonionMul u v) = 0}

noncomputable def octEquiv (u : Octonion K) (hu : otrace u = 0) : RawOct u ≃ Raw (coords u) where
  toFun v := ⟨coords v.1, by
    rw [norm_coords _ v.2.1, polar_coords _ _ hu v.2.1, v.2.2.1, v.2.2.2, neg_zero]
    exact ⟨rfl, rfl⟩⟩
  invFun v := ⟨octOf v.1, trace_octOf _, by
    have hn := norm_coords _ (trace_octOf v.1)
    have hp := polar_coords u _ hu (trace_octOf v.1)
    rw [coords_octOf] at hn hp
    rw [← hn, v.2.1]
    exact ⟨rfl, neg_eq_zero.mp (hp.symm.trans v.2.2)⟩⟩
  left_inv v := Subtype.ext (octOf_coords _ v.2.1)
  right_inv v := Subtype.ext (coords_octOf _)

lemma oct_count (u : Octonion K) (hu : IsImaginary u) :
    (Nat.card (RawOct u) : ℤ) = expectedRaw K := by
  classical
  have h := (imag_iff u).mp hu
  have ht := (trace_iff u).mpr h.1
  have hn := (norm_coords u ht).trans h.2.1
  have he : (2 : K) ≠ 0 ∨
      ¬ ((coords u).2.1 = (0,0) ∧ (coords u).2.2.1 = (0,0) ∧ (coords u).2.2.2 = (0,0)) := by
    by_cases h2 : (2 : K) = 0
    · right
      rintro ⟨h1,h2',h3⟩
      have hh : coords u = ((coords u).1, (0,0), (0,0), (0,0)) := by
        rcases hc : coords u with ⟨a,p,q,r⟩
        rw [hc] at h1 h2' h3
        dsimp at h1 h2' h3 ⊢
        rw [h1,h2',h3]
      rw [hh] at hn
      have hn' : -(u.1 0 0)^2 = 1 := by simpa [qform, coords] using hn
      have hsum : (u.1 0 0 - 1)^2 = 0 := by
        linear_combination -hn' - u.1 0 0 * h2
      have ha : u.1 0 0 = 1 := sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by decide)).mp hsum)
      have hneg : -(1 : K) = 1 := by linear_combination -h2
      apply h.2.2
      rw [← octOf_coords u ht, hh]
      apply oext <;> simp [coords, octOf, ha, hneg, octonionOne, quaternionOne, quaternionZero]
    · exact Or.inl h2
  have hc := card_raw_general (coords u) hn he
  rw [← hc]
  unfold cardRaw
  rw [Nat.card_congr (octEquiv u ht), Nat.card_eq_fintype_card]

lemma neg_one_mul (x : Octonion K) : octonionMul (octonionNeg octonionOne) x = octonionNeg x := by
  apply oext <;>
  simp [octonionMul, octonionOne, octonionNeg, quaternionSub, quaternionAdd, quaternionMul,
    quaternionConj, quaternionNeg, quaternionOne, quaternionZero, Fin.sum_univ_two]

lemma eq_neg_of_mul_one (u v : Octonion K) (hu : IsImaginary u)
    (h : octonionMul u v = octonionOne) : v = octonionNeg u := by
  have he : octonionNeg v = u := by
    rw [← neg_one_mul, ← imag_sq u hu, ← left_alt, h, mul_one']
  have hn (x : Octonion K) : octonionNeg (octonionNeg x) = x := by
    apply oext <;> simp [octonionNeg, quaternionNeg]
  rw [← he, hn]

lemma neg_eq_of_two (h2 : (2 : K) = 0) (x : Octonion K) : octonionNeg x = x := by
  have h (a : K) : -a = a := by linear_combination -a * h2
  apply oext <;> simp [octonionNeg, quaternionNeg, h]

lemma one_norm : onorm (octonionOne : Octonion K) = 1 := by
  simp [onorm, octonionOne, quaternionOne, quaternionZero]

lemma good_iff (u v : Octonion K) (hu : IsImaginary u) :
    IsImaginary v ∧ IsPerpendicular u v ↔
      (otrace v = 0 ∧ onorm v = 1 ∧ otrace (octonionMul u v) = 0) ∧
        v ≠ octonionOne ∧ octonionMul u v ≠ octonionOne := by
  have hn := ((imag_iff u).mp hu).2.1
  unfold IsPerpendicular
  rw [imag_iff v, imag_iff (octonionMul u v), ← trace_iff, ← trace_iff, onorm_mul, hn, one_mul]
  tauto

abbrev GoodOct (u : Octonion K) := {v : Octonion K // IsImaginary v ∧ IsPerpendicular u v}

def goodEquiv (u : Octonion K) (hu : IsImaginary u) :
    GoodOct u ≃ {v : RawOct u // v.1 ≠ octonionOne ∧ octonionMul u v.1 ≠ octonionOne} where
  toFun v :=
    let h := (good_iff u v.1 hu).mp v.2
    ⟨⟨v.1, h.1⟩, h.2⟩
  invFun v := ⟨v.1.1, (good_iff u v.1.1 hu).mpr ⟨v.1.2,v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma perp_nat_card (u : Octonion K) :
    perpendicularImaginaryCount u = Nat.card (GoodOct u) := by
  classical
  unfold perpendicularImaginaryCount
  exact Nat.card_eq_fintype_card.symm

lemma count_odd (u : Octonion K) (hu : IsImaginary u) (h2 : (2 : K) ≠ 0) :
    (perpendicularImaginaryCount u : ℤ) = expectedRaw K := by
  have hgood (v : RawOct u) : v.1 ≠ octonionOne ∧ octonionMul u v.1 ≠ octonionOne := by
    constructor
    · intro h
      exact h2 (by simpa only [h, trace_one] using v.2.1)
    · intro h
      exact h2 (by simpa only [h, trace_one] using v.2.2.2)
  let e : GoodOct u ≃ RawOct u :=
    (goodEquiv u hu).trans
      { toFun := Subtype.val
        invFun := fun v => ⟨v, hgood v⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [perp_nat_card, Nat.card_congr e, oct_count u hu]

lemma card_remove_pair {A : Type*} [Finite A] (a b : A) (hab : a ≠ b) :
    (Nat.card {v : A // ¬ (v = a ∨ v = b)} : ℤ) = (Nat.card A : ℤ) - 2 := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let bad (v : A) := v = a ∨ v = b
  letI : DecidablePred bad := Classical.decPred _
  letI : DecidablePred (fun v => ¬ bad v) := Classical.decPred _
  have hc : Fintype.card {v : A // bad v} = 2 := by
    rw [Fintype.card_of_subtype (p := bad) ({a,b} : Finset A) (fun v => by simp [bad])]
    exact Finset.card_pair hab
  have hle : 2 ≤ Fintype.card A := hc ▸ Fintype.card_subtype_le bad
  have hd : Nat.card {v : A // ¬ (v = a ∨ v = b)} = Fintype.card {v : A // ¬ bad v} :=
    Nat.card_eq_fintype_card
  rw [hd, Nat.card_eq_fintype_card, Fintype.card_subtype_compl bad, hc, Nat.cast_sub hle]
  rfl

/-- In characteristic two, the two excluded solutions are the identity and the fixed element. -/
lemma count_even (u : Octonion K) (hu : IsImaginary u) (h2 : (2 : K) = 0) :
    (perpendicularImaginaryCount u : ℤ) = expectedRaw K - 2 := by
  have ht := (trace_iff u).mpr ((imag_iff u).mp hu).1
  have hn := ((imag_iff u).mp hu).2.1
  have hu1 := ((imag_iff u).mp hu).2.2
  have huu : octonionMul u u = octonionOne := (imag_sq u hu).trans (neg_eq_of_two h2 _)
  let a : RawOct u := ⟨octonionOne, trace_one.trans h2, one_norm, by rw [mul_one', ht]⟩
  let b : RawOct u := ⟨u, ht, hn, by rw [huu, trace_one, h2]⟩
  have hab : a ≠ b := fun h => hu1 (congrArg Subtype.val h).symm
  have hgood (v : RawOct u) :
      (v.1 ≠ octonionOne ∧ octonionMul u v.1 ≠ octonionOne) ↔ ¬ (v = a ∨ v = b) := by
    simp only [not_or]
    constructor
    · intro h
      exact ⟨fun e => h.1 (congrArg Subtype.val e), fun e => h.2 (by
        have hv : v.1 = u := congrArg Subtype.val e
        rw [hv, huu])⟩
    · intro h
      exact ⟨fun e => h.1 (Subtype.ext e), fun e => h.2 (Subtype.ext
        ((eq_neg_of_mul_one u v.1 hu e).trans (neg_eq_of_two h2 u)))⟩
  let e : GoodOct u ≃ {v : RawOct u // ¬ (v = a ∨ v = b)} :=
    (goodEquiv u hu).trans (Equiv.subtypeEquivRight hgood)
  rw [perp_nat_card, Nat.card_congr e, card_remove_pair a b hab, oct_count u hu]

end Counts
end P270781

theorem OMA.solution : type_of% @OMA.S_mo_270781.main := by
  intro K _ _ _ u hu
  classical
  by_cases h : Even (Fintype.card K)
  · have hc := FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp h)
    have h2 : (2 : K) = 0 := (ringChar.spec K 2).mpr (hc ▸ dvd_rfl)
    rw [P270781.count_even u hu h2, P270781.raw_formula K, if_pos h, if_pos h]
  · have hc : ringChar K ≠ 2 := fun hh => h
      (Nat.even_iff.mpr (FiniteField.even_card_iff_char_two.mp hh))
    rw [P270781.count_odd u hu (Ring.two_ne_zero hc), P270781.raw_formula K, if_neg h, if_neg h]

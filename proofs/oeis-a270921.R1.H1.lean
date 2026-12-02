import OMAReductions.R_oeis_a270921_R1
import Mathlib

/-!
For a root `r` of `-30` modulo `n`, the lattice defined by `X ≡ rY (mod n)`
has an integral quadratic form `(X² + 30Y²) / n`. Reduction of this form and
the residue of `n` identify its diagonal coefficients as 3 and 10. Its first
basis vector gives a primitive representation. Conversely, a primitive
representation determines the root, and the determinant bound makes this
correspondence unique up to simultaneous change of sign.

The Chinese remainder theorem and lifting modulo prime powers count the roots.
Summing over square factors accounts for the gcd in a general representation.
-/

namespace A270921

open Finset
open scoped BigOperators

private def form (a b c x y : ℤ) : ℤ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2

private def pair (a b c x y z w : ℤ) : ℤ := a * x * z + b * (x * w + y * z) + c * y * w

private theorem form_change (a b c x y z w i j : ℤ) :
    form a b c (i * x + j * z) (i * y + j * w) =
      form a b c x y * i ^ 2 + 2 * pair a b c x y z w * i * j + form a b c z w * j ^ 2 := by
  unfold form pair
  ring

private theorem form_det (a b c x y z w : ℤ) :
    form a b c x y * form a b c z w - pair a b c x y z w ^ 2 =
      (a * c - b ^ 2) * (x * w - y * z) ^ 2 := by
  unfold form pair
  ring

private theorem reduce {n r s : ℤ} (hn : 0 < n) (hrs : n * s = r ^ 2 + 30) :
    ∃ x y z w : ℤ, x * w - y * z = 1 ∧
      0 < form n r s x y ∧
      form n r s x y ≤ form n r s z w ∧
      -(form n r s x y) ≤ 2 * pair n r s x y z w ∧
      2 * pair n r s x y z w ≤ form n r s x y := by
  classical
  have pos (x y z w : ℤ) (hd : x * w - y * z = 1) : 0 < form n r s x y := by
    have hnorm : n * form n r s x y = (n * x + r * y) ^ 2 + 30 * y ^ 2 := by
      unfold form
      linear_combination y ^ 2 * hrs
    have hpos : 0 < (n * x + r * y) ^ 2 + 30 * y ^ 2 := by
      by_cases hy : y = 0
      · have hx : x ≠ 0 := by rintro rfl; simp [hy] at hd
        rw [hy]
        simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact sq_pos_of_ne_zero (mul_ne_zero hn.ne' hx)
      · nlinarith [sq_pos_of_ne_zero hy, sq_nonneg (n * x + r * y)]
    exact pos_of_mul_pos_right (hnorm ▸ hpos) hn.le
  let P (m : ℕ) := ∃ x y z w : ℤ, x * w - y * z = 1 ∧ (form n r s x y).toNat = m
  have hex : ∃ m, P m := ⟨_, 1, 0, 0, 1, by norm_num, rfl⟩
  obtain ⟨x, y, z, w, hd, he⟩ := Nat.find_spec hex
  let a := form n r s x y
  let b := pair n r s x y z w
  have ha : 0 < a := pos x y z w hd
  let k := (2 * b + a) / (2 * a)
  let z' := z - k * x
  let w' := w - k * y
  have hd' : x * w' - y * z' = 1 := by dsimp [w', z']; linear_combination hd
  have hb' : pair n r s x y z' w' = b - k * a := by
    dsimp [z', w', b, a, pair, form]
    ring
  have hk : 0 ≤ 2 * b + a - 2 * a * k ∧ 2 * b + a - 2 * a * k < 2 * a := by
    have hpos : 0 < 2 * a := by omega
    have h₀ := Int.emod_nonneg (2 * b + a) hpos.ne'
    have h₁ := Int.emod_lt_of_pos (2 * b + a) hpos
    have h₂ : (2 * b + a) % (2 * a) = 2 * b + a - 2 * a * k := by
      dsimp [k]
      linarith only [Int.emod_add_mul_ediv (2 * b + a) (2 * a)]
    rw [h₂] at h₀ h₁
    exact ⟨h₀, h₁⟩
  refine ⟨x, y, z', w', hd', ha, ?_, ?_, ?_⟩
  · have hs : P (form n r s z' w').toNat := by
      refine ⟨z', w', -x, -y, ?_, rfl⟩
      linear_combination hd'
    have hm := Nat.find_min' hex hs
    have hp : 0 < form n r s z' w' := by
      apply pos z' w' (-x) (-y)
      linear_combination hd'
    rw [← he] at hm
    have hcast : ((form n r s x y).toNat : ℤ) ≤ ((form n r s z' w').toNat : ℤ) :=
      Int.ofNat_le.mpr hm
    have hax : 0 ≤ form n r s x y := ha.le
    simpa only [Int.toNat_of_nonneg hax, Int.toNat_of_nonneg hp.le] using hcast
  · rw [hb']
    linarith only [hk.1]
  · rw [hb']
    linarith only [hk.2]

private theorem reduced_coefficients {a b c : ℤ} (ha : 0 < a) (hac : a ≤ c)
    (hb₁ : -a ≤ 2 * b) (hb₂ : 2 * b ≤ a) (hdet : a * c - b ^ 2 = 30) :
    b = 0 ∧ ((a = 1 ∧ c = 30) ∨ (a = 2 ∧ c = 15) ∨
      (a = 3 ∧ c = 10) ∨ (a = 5 ∧ c = 6)) := by
  have hsq := mul_nonneg (sub_nonneg.mpr hb₂) (show 0 ≤ a + 2 * b by omega)
  have hle : a * a ≤ a * c := mul_le_mul_of_nonneg_left hac ha.le
  have hbound : 3 * a ^ 2 ≤ 120 := by nlinarith only [hsq, hle, hdet]
  have ha₆ : a ≤ 6 := by
    by_contra! h
    have hh := mul_nonneg (show 0 ≤ a - 7 by omega) (show 0 ≤ a + 7 by omega)
    nlinarith only [hh, hbound]
  have hb₃ : -3 ≤ b := by omega
  have hb₄ : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> omega

private theorem select_form {a c i j : ℤ} {n : ℕ}
    (h8 : n % 8 = 3) (h3 : n % 3 = 1)
    (hac : (a = 1 ∧ c = 30) ∨ (a = 2 ∧ c = 15) ∨
      (a = 3 ∧ c = 10) ∨ (a = 5 ∧ c = 6))
    (h : a * i ^ 2 + c * j ^ 2 = (n : ℤ)) : a = 3 ∧ c = 10 := by
  have e8 : (n : ZMod 8) = 3 := (ZMod.natCast_eq_natCast_iff n 3 8).mpr h8
  have e3 : (n : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff n 1 3).mpr h3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h' | ⟨rfl, rfl⟩
  · have he := congrArg (fun z : ℤ ↦ (z : ZMod 8)) h
    push_cast at he
    rw [e8] at he
    exact False.elim ((by decide : ∀ u v : ZMod 8, 1 * u ^ 2 + 30 * v ^ 2 ≠ 3) _ _ he)
  · have he := congrArg (fun z : ℤ ↦ (z : ZMod 8)) h
    push_cast at he
    rw [e8] at he
    exact False.elim ((by decide : ∀ u v : ZMod 8, 2 * u ^ 2 + 15 * v ^ 2 ≠ 3) _ _ he)
  · exact h'
  · have he := congrArg (fun z : ℤ ↦ (z : ZMod 3)) h
    push_cast at he
    rw [e3] at he
    exact False.elim ((by decide : ∀ u v : ZMod 3, 5 * u ^ 2 + 6 * v ^ 2 ≠ 1) _ _ he)

private abbrev Roots (n : ℕ) := {r : ZMod n // r ^ 2 = (-30 : ZMod n)}

private abbrev Prim (n : ℕ) := {t : ℤ × ℤ //
  0 < t.1 ∧ 3 * t.1 ^ 2 + 10 * t.2 ^ 2 = (n : ℤ) ∧ IsCoprime t.1 t.2}

/-- A root gives the lattice of pairs with first coordinate congruent to
the root times the second coordinate. The reduced norm has coefficients 3 and 10. -/
private theorem root_rep {n : ℕ} (h8 : n % 8 = 3) (h3 : n % 3 = 1) (R : Roots n) :
    ∃ t : Prim n, 3 * (t.1.1 : ZMod n) = R.1 * (t.1.2 : ZMod n) := by
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective R.1
  have hn : (0 : ℤ) < n := by omega
  have hdvd : (n : ℤ) ∣ r ^ 2 + 30 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hr, R.2]
    ring
  obtain ⟨s, hrs⟩ := hdvd
  obtain ⟨x, y, z, w, hd, ha, hac, hb₁, hb₂⟩ := reduce hn hrs.symm
  have hs : (n : ℤ) * s - r ^ 2 = 30 := by linarith only [hrs]
  have hdet := form_det (n : ℤ) r s x y z w
  rw [hs, hd, one_pow, mul_one] at hdet
  obtain ⟨hb, hc⟩ := reduced_coefficients ha hac hb₁ hb₂ hdet
  have he := form_change (n : ℤ) r s x y z w w (-y)
  have he₁ : w * x + (-y) * z = 1 := by linear_combination hd
  have he₂ : w * y + (-y) * w = 0 := by ring
  rw [he₁, he₂, hb] at he
  have he₃ : form (n : ℤ) r s x y * w ^ 2 + form (n : ℤ) r s z w * (-y) ^ 2 =
      (n : ℤ) := by
    simpa [form, mul_assoc] using he.symm
  obtain ⟨hA, _⟩ := select_form h8 h3 hc he₃
  have hnorm : (n : ℤ) * form (n : ℤ) r s x y = ((n : ℤ) * x + r * y) ^ 2 + 30 * y ^ 2 := by
    unfold form
    linear_combination -y ^ 2 * hrs
  let X : ℤ := (n : ℤ) * x + r * y
  let Z : ℤ := (n : ℤ) * z + r * w
  have hX : X ^ 2 + 30 * y ^ 2 = 3 * (n : ℤ) := by
    rw [hA] at hnorm
    dsimp [X]
    linarith only [hnorm]
  have hZ : X * Z + 30 * y * w = 0 := by
    have hh : (n : ℤ) * pair (n : ℤ) r s x y z w = X * Z + 30 * y * w := by
      unfold pair X Z
      linear_combination -y * w * hrs
    rw [hb, mul_zero] at hh
    exact hh.symm
  have hD : X * w - y * Z = (n : ℤ) := by
    dsimp [X, Z]
    linear_combination (n : ℤ) * hd
  have h3X : (3 : ℤ) ∣ X := by
    have hh := congrArg (fun a : ℤ ↦ (a : ZMod 3)) hX
    push_cast at hh
    rw [show (30 : ZMod 3) = 0 by decide, show (3 : ZMod 3) = 0 by decide] at hh
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp (by simpa [pow_two] using hh)
  obtain ⟨u, hu⟩ := h3X
  rw [hu] at hX hZ hD
  have huv : 3 * u ^ 2 + 10 * y ^ 2 = (n : ℤ) := by nlinarith only [hX]
  have hwu : (n : ℤ) * (w - u) = 0 := by
    have hh : 3 * ((n : ℤ) * (w - u)) = 0 := by
      linear_combination 3 * u * hD + y * hZ - 3 * w * huv
    linarith only [hh]
  have hw : w = u := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hwu).resolve_left hn.ne')
  have hcop : IsCoprime u y := ⟨x, -z, by rw [← hw]; linear_combination hd⟩
  have hrel : 3 * (u : ZMod n) = R.1 * (y : ZMod n) := by
    have hh := congrArg (fun a : ℤ ↦ (a : ZMod n)) hu
    change (((n : ℤ) * x + r * y : ℤ) : ZMod n) = ((3 * u : ℤ) : ZMod n) at hh
    push_cast at hh
    simpa [ZMod.natCast_self, hr] using hh.symm
  have hu₀ : u ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at huv
    omega
  by_cases hp : 0 < u
  · exact ⟨⟨(u, y), hp, huv, hcop⟩, hrel⟩
  · refine ⟨⟨(-u, -y), by omega, ?_, ?_⟩, ?_⟩
    · simpa only [neg_sq] using huv
    · exact hcop.neg_left.neg_right
    · change 3 * ((-u : ℤ) : ZMod n) = R.1 * ((-y : ℤ) : ZMod n)
      simpa only [Int.cast_neg, mul_neg, neg_inj] using hrel

private theorem rep_unique {n : ℕ} (hn : 0 < n) {R : ZMod n} {t t' : Prim n}
    (ht : 3 * (t.1.1 : ZMod n) = R * (t.1.2 : ZMod n))
    (ht' : 3 * (t'.1.1 : ZMod n) = R * (t'.1.2 : ZMod n)) : t = t' := by
  obtain ⟨⟨u, v⟩, hu, h, _⟩ := t
  obtain ⟨⟨u', v'⟩, hu', h', _⟩ := t'
  dsimp at hu h hu' h' ht ht'
  have hd : (n : ℤ) ∣ 3 * (u * v'-u'*v) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    linear_combination (v' : ZMod n) * ht - (v : ZMod n) * ht'
  obtain ⟨k, hk⟩ := hd
  have he : (n : ℤ) ^ 2 = (3 * u * u'+10 * v * v') ^ 2 + 30 * (u * v'-u'*v) ^ 2 := by
    linear_combination -(3 * u'^2 + 10 * v'^2) * h - (n : ℤ) * h'
  have hk₀ : k = 0 := by
    by_contra hk₀
    have hs : 1 ≤ k ^ 2 := by have := sq_pos_of_ne_zero hk₀; omega
    have hh := mul_nonneg (sq_nonneg (n : ℤ)) (sub_nonneg.mpr hs)
    have hsq := congrArg (fun a : ℤ ↦ a ^ 2) hk
    have hn' : 0 < (n : ℤ) ^ 2 := by positivity
    nlinarith only [hh, hsq, he, sq_nonneg (3 * u * u'+10 * v * v'), hn']
  rw [hk₀, mul_zero] at hk
  have hcross : u * v' = u'*v := by linarith only [hk]
  have hsq : u ^ 2 * (n : ℤ) = u'^2 * (n : ℤ) := by
    linear_combination u'^2 * h - u ^ 2 * h' + 10 * (u * v'+u'*v) * hcross
  have hu_eq : u = u' := by
    have heq : u ^ 2 = u'^2 := mul_right_cancel₀ (by exact_mod_cast hn.ne') hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with heq | heq <;> omega
  have hv_eq : v = v' := by
    rw [← hu_eq] at hcross
    exact (mul_left_cancel₀ (by omega : u ≠ 0) hcross).symm
  exact Subtype.ext (Prod.ext hu_eq hv_eq)

private theorem rep_unit {n : ℕ} (h3 : n % 3 = 1) (t : Prim n) :
    IsUnit (t.1.2 : ZMod n) := by
  obtain ⟨⟨u, v⟩, _, h, a, b, hab⟩ := t
  dsimp at h hab ⊢
  let U := (u : ZMod n)
  let V := (v : ZMod n)
  let A := (a : ZMod n)
  let B := (b : ZMod n)
  have he : 3 * U ^ 2 + 10 * V ^ 2 = 0 := by
    have hh := congrArg (fun x : ℤ ↦ (x : ZMod n)) h
    simpa [U, V, ZMod.natCast_self] using hh
  have hbez : A * U + B * V = 1 := by
    have hh := congrArg (fun x : ℤ ↦ (x : ZMod n)) hab
    simpa [A, B, U, V] using hh
  have hprod : V * ((3 * B ^ 2 - 10 * A ^ 2) * V + 6 * A * B * U) = 3 := by
    linear_combination 3 * (A * U + B * V + 1) * hbez - A ^ 2 * he
  have hunit : IsUnit (3 : ZMod n) := by
    apply ZMod.isUnit_prime_of_not_dvd Nat.prime_three
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  exact isUnit_of_mul_isUnit_left (hprod.symm ▸ hunit)

private noncomputable def primEquiv {n : ℕ} (h8 : n % 8 = 3) (h3 : n % 3 = 1) :
    Prim n ≃ Roots n := by
  classical
  have hn : 0 < n := by omega
  have hex (t : Prim n) : ∃ R : Roots n, 3 * (t.1.1 : ZMod n) = R.1 * (t.1.2 : ZMod n) := by
    obtain ⟨⟨u, v⟩, _, h, _⟩ := t
    let V := (v : ZMod n)
    let U := (u : ZMod n)
    have hV : V * V⁻¹ = 1 := ZMod.mul_inv_of_unit _ (rep_unit h3 ⟨(u, v), ‹_›, h, ‹_›⟩)
    have hq : 3 * U ^ 2 + 10 * V ^ 2 = 0 := by
      have hh := congrArg (fun x : ℤ ↦ (x : ZMod n)) h
      simpa [U, V, ZMod.natCast_self] using hh
    refine ⟨⟨3 * U * V⁻¹, ?_⟩, ?_⟩
    · linear_combination 3 * V⁻¹ ^ 2 * hq - 30 * (V * V⁻¹ + 1) * hV
    · change 3 * U = (3 * U * V⁻¹) * V
      linear_combination -3 * U * hV
  let f (t : Prim n) : Roots n := (hex t).choose
  have hf (t : Prim n) : 3 * (t.1.1 : ZMod n) = (f t).1 * (t.1.2 : ZMod n) :=
    (hex t).choose_spec
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro t t' he
    apply rep_unique hn (hf t)
    simpa only [he] using hf t'
  · intro R
    obtain ⟨t, ht⟩ := root_rep h8 h3 R
    refine ⟨t, Subtype.ext ((rep_unit h3 t).mul_right_cancel ?_)⟩
    exact (hf t).symm.trans ht

private theorem root_iff_dvd {n : ℕ} (a : ℤ) :
    (a : ZMod n) ^ 2 = -30 ↔ (n : ℤ) ∣ a ^ 2 + 30 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact add_eq_zero_iff_eq_neg.symm

private def restrictRoot {m n : ℕ} (h : m ∣ n) (R : Roots n) : Roots m :=
  ⟨ZMod.castHom h (ZMod m) R.1, by
    simpa only [map_pow, map_neg, map_ofNat] using
      congrArg (ZMod.castHom h (ZMod m)) R.2⟩

private theorem prime_two_ne_zero {p : ℕ} [Fact p.Prime] (hc : p.Coprime 30) :
    (2 : ZMod p) ≠ 0 :=
  isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime 2 p).mpr
    (hc.of_dvd_right (by decide : 2 ∣ 30)).symm)

/-- Each root modulo a positive power of a prime coprime to 30 lifts uniquely
to the next power, by solving a linear congruence with slope twice the root. -/
private theorem restrictRoot_bijective {p k : ℕ} (hp : p.Prime) (hc : p.Coprime 30) (hk : 0 < k) :
    Function.Bijective (restrictRoot (pow_dvd_pow p (Nat.le_succ k)) :
      Roots (p ^ (k + 1)) → Roots (p ^ k)) := by
  let : Fact p.Prime := ⟨hp⟩
  let m := p ^ k
  have hm : m ∣ p ^ (k + 1) := pow_dvd_pow p (Nat.le_succ k)
  have hpm : p ∣ m := dvd_pow_self p hk.ne'
  have hm₀ : (m : ℤ) ≠ 0 := by exact_mod_cast (pow_ne_zero k hp.ne_zero)
  have h₂ := prime_two_ne_zero hc
  have h₃₀ : (30 : ZMod p) ≠ 0 :=
    isUnit_iff_ne_zero.mp ((ZMod.isUnit_iff_coprime 30 p).mpr hc.symm)
  have slope (a : ℤ) (ha : (p : ℤ) ∣ a ^ 2 + 30) : (2 : ZMod p) * (a : ZMod p) ≠ 0 := by
    have hz := (root_iff_dvd a).mpr ha
    intro he
    rcases mul_eq_zero.mp he with he | he
    · exact h₂ he
    · rw [he, zero_pow (by decide : 2 ≠ 0)] at hz
      exact h₃₀ (neg_eq_zero.mp hz.symm)
  change Function.Bijective (restrictRoot hm)
  constructor
  · intro R S hRS
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective R.1
    obtain ⟨b, hb⟩ := ZMod.intCast_surjective S.1
    have ha' := (root_iff_dvd a).mp (ha.symm ▸ R.2)
    have hb' := (root_iff_dvd b).mp (hb.symm ▸ S.2)
    have he := congrArg Subtype.val hRS
    change ZMod.castHom hm (ZMod m) R.1 = ZMod.castHom hm (ZMod m) S.1 at he
    rw [← ha, ← hb, map_intCast, map_intCast] at he
    have hab : (m : ℤ) ∣ a - b := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      exact sub_eq_zero.mpr he
    obtain ⟨t, ht⟩ := hab
    have habp : (a : ZMod p) = (b : ZMod p) := by
      have hh := congrArg (ZMod.castHom hpm (ZMod p)) he
      simpa only [map_intCast] using hh
    have hpd : (p : ℤ) ∣ t * (a + b) := by
      apply Int.dvd_of_mul_dvd_mul_left hm₀
      rw [← Nat.cast_mul, show m * p = p ^ (k + 1) by rfl]
      have heq : (m : ℤ) * (t * (a + b)) = (a ^ 2 + 30) - (b ^ 2 + 30) := by
        linear_combination -(a + b) * ht
      rw [heq]
      exact dvd_sub ha' hb'
    have htz : (t : ZMod p) = 0 := by
      have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpd
      push_cast at he
      have hsum : (a : ZMod p) + (b : ZMod p) = 2 * (a : ZMod p) := by rw [← habp]; ring
      rw [hsum] at he
      have hap : (p : ℤ) ∣ a ^ 2 + 30 :=
        (Int.natCast_dvd_natCast.mpr (hpm.trans hm)).trans ha'
      exact (mul_eq_zero.mp he).resolve_right (slope a hap)
    have htd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp htz
    have hdiff : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a - b := by
      rw [ht, pow_succ, Nat.cast_mul]
      exact Int.mul_dvd_mul_left (m : ℤ) htd
    have he' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdiff
    push_cast at he'
    exact Subtype.ext (ha.symm.trans ((sub_eq_zero.mp he').trans hb))
  · intro R
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective R.1
    have had := (root_iff_dvd a).mp (ha.symm ▸ R.2)
    have hap := (Int.natCast_dvd_natCast.mpr hpm).trans had
    obtain ⟨c, hc'⟩ := had
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective
      (-(c : ZMod p) / (2 * (a : ZMod p)))
    have hd : (p : ℤ) ∣ c + 2 * a * t + (m : ℤ) * t ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat]
      rw [ht, (ZMod.natCast_eq_zero_iff _ _).mpr hpm, zero_mul, add_zero]
      rw [show (2 : ZMod p) * (a : ZMod p) *
          (-(c : ZMod p) / (2 * (a : ZMod p))) = -(c : ZMod p) by
        exact mul_div_cancel₀ _ (slope a hap)]
      exact add_neg_cancel _
    let b : ℤ := a + (m : ℤ) * t
    have hbd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ b ^ 2 + 30 := by
      rw [pow_succ, Nat.cast_mul]
      have heq : b ^ 2 + 30 = (m : ℤ) * (c + 2 * a * t + (m : ℤ) * t ^ 2) := by
        dsimp [b]
        linear_combination hc'
      rw [heq]
      exact Int.mul_dvd_mul_left _ hd
    refine ⟨⟨(b : ZMod (p ^ (k + 1))), (root_iff_dvd b).mpr hbd⟩, Subtype.ext ?_⟩
    change ZMod.castHom hm (ZMod m) (b : ZMod (p ^ (k + 1))) = R.1
    rw [map_intCast, ← ha]
    dsimp [b]
    simp

private theorem root_card_pow {p : ℕ} (hp : p.Prime) (hc : p.Coprime 30)
    (k : ℕ) (hk : 0 < k) :
    Nat.card (Roots (p ^ k)) = Nat.card (Roots p) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      simp
    · exact (Nat.card_congr (Equiv.ofBijective _ (restrictRoot_bijective hp hc (by omega))))
        |>.trans (ih (by omega))

private theorem root_card_prime {p : ℕ} (hp : p.Prime) (hc : p.Coprime 30) :
    (Nat.card (Roots p) : ℤ) = jacobiSym (-120) p + 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp₂ : p ≠ 2 := by rintro rfl; exact (by decide : ¬Nat.Coprime 2 30) hc
  have hcop : (2 : ℤ).gcd p = 1 := by
    simpa [Int.gcd_eq_natAbs] using (hc.of_dvd_right (by decide : 2 ∣ 30)).symm.gcd_eq_one
  have he : jacobiSym (-120) p = jacobiSym (-30) p := by
    rw [show (-120 : ℤ) = 2 ^ 2 * (-30) by norm_num, jacobiSym.mul_left,
      jacobiSym.sq_one' hcop, one_mul]
  rw [he, ← jacobiSym.legendreSym.to_jacobiSym]
  have h := legendreSym.card_sqrts p hp₂ (-30)
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at h
  let e : Roots p ≃ ↥{x : ZMod p | x ^ 2 = ((-30 : ℤ) : ZMod p)} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro x
      change x ^ 2 = (-30 : ZMod p) ↔ x ^ 2 = ((-30 : ℤ) : ZMod p)
      push_cast
      rfl)
  rw [Nat.card_congr e]
  exact h

private theorem root_card_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card (Roots (m * n)) = Nat.card (Roots m) * Nat.card (Roots n) := by
  let e := ZMod.chineseRemainder h
  let e' : Roots (m * n) ≃ {w : ZMod m × ZMod n // w.1 ^ 2 = -30 ∧ w.2 ^ 2 = -30} :=
    e.toEquiv.subtypeEquiv (fun r ↦ by
      change r ^ 2 = -30 ↔ (e r).1 ^ 2 = -30 ∧ (e r).2 ^ 2 = -30
      rw [← e.injective.eq_iff, map_pow, map_neg, map_ofNat, Prod.ext_iff]
      rfl)
  rw [← Nat.card_prod]
  exact Nat.card_congr (e'.trans (@Equiv.subtypeProdEquivProd (ZMod m) (ZMod n)
    (fun r ↦ r ^ 2 = -30) (fun r ↦ r ^ 2 = -30)))

private theorem root_card_one : Nat.card (Roots 1) = 1 := by
  let : Nonempty (Roots 1) := ⟨⟨0, Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private noncomputable def rootCount : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else (Nat.card (Roots n) : ℤ), by simp⟩

private noncomputable def squareIndicator : ArithmeticFunction ℤ := by
  classical
  exact ⟨fun n ↦ if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

private def character : ArithmeticFunction ℤ :=
  ⟨fun n ↦ if n = 0 then 0 else jacobiSym (-120) n, by simp⟩

private theorem rootCount_apply {n : ℕ} (hn : n ≠ 0) :
    rootCount n = (Nat.card (Roots n) : ℤ) := by
  simp [rootCount, hn]

private theorem squareIndicator_apply {n : ℕ} (hn : n ≠ 0) [Decidable (IsSquare n)] :
    squareIndicator n = if IsSquare n then 1 else 0 := by
  simp [squareIndicator, hn]

private theorem character_apply {n : ℕ} (hn : n ≠ 0) :
    character n = jacobiSym (-120) n := by
  simp [character, hn]

private theorem rootCount_one : rootCount 1 = 1 := by
  rw [rootCount_apply one_ne_zero, root_card_one, Nat.cast_one]

private theorem rootCount_multiplicative : rootCount.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨rootCount_one, ?_⟩
  intro m n hm hn h
  rw [rootCount_apply (mul_ne_zero hm hn), rootCount_apply hm, rootCount_apply hn,
    root_card_mul h, Nat.cast_mul]

private theorem squareIndicator_multiplicative : squareIndicator.IsMultiplicative := by
  classical
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [squareIndicator], ?_⟩
  intro m n hm hn h
  rw [squareIndicator_apply (mul_ne_zero hm hn), squareIndicator_apply hm, squareIndicator_apply hn]
  have he : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
    constructor
    · intro hs
      obtain ⟨k, hk⟩ := (isSquare_iff_exists_sq _).mp hs
      have unitGcd {a b : ℕ} (hab : a.Coprime b) : IsUnit (GCDMonoid.gcd a b) := by
        change IsUnit (a.gcd b)
        rw [hab.gcd_eq_one]
        exact isUnit_one
      exact ⟨(isSquare_iff_exists_sq _).mpr (exists_eq_pow_of_mul_eq_pow (unitGcd h) hk),
        (isSquare_iff_exists_sq _).mpr (exists_eq_pow_of_mul_eq_pow (unitGcd h.symm)
          ((mul_comm n m).trans hk))⟩
    · rintro ⟨hm, hn⟩
      exact hm.mul hn
  by_cases hm' : IsSquare m <;> by_cases hn' : IsSquare n <;> simp [he, hm', hn']

private theorem character_multiplicative : character.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [character, jacobiSym.one_right], ?_⟩
  intro m n hm hn _
  rw [character_apply (mul_ne_zero hm hn), character_apply hm, character_apply hn,
    jacobiSym.mul_right' _ hm hn]

private theorem isSquare_prime_pow {p k : ℕ} (hp : p.Prime) :
    IsSquare (p ^ k) ↔ Even k := by
  constructor
  · intro hs
    obtain ⟨d, hd⟩ := (isSquare_iff_exists_sq _).mp hs
    have hdvd : d ∣ p ^ k := ⟨d, by simpa [pow_two] using hd⟩
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    rw [← pow_mul] at hd
    exact ⟨j, by simpa [mul_two] using Nat.pow_right_injective hp.two_le hd⟩
  · rintro ⟨j, rfl⟩
    exact (isSquare_iff_exists_sq _).mpr ⟨p ^ j, by rw [← pow_mul, mul_two]⟩

private theorem parity_sum (c : ℤ) (hc : c ^ 2 = 1) (k : ℕ) :
    (∑ i ∈ range (k + 1), (if Even i then if i = k then 1 else c + 1 else 0)) =
      ∑ i ∈ range (k + 1), c ^ i := by
  have hp (a : ℕ) : c ^ a = if Even a then 1 else c := by
    have ha : a = 2 * (a / 2) + a%2 := by omega
    conv_lhs => rw [ha, pow_add, pow_mul, hc, one_pow, one_mul]
    simp only [Nat.even_iff]
    have hr : a%2 = 0 ∨ a%2 = 1 := by omega
    rcases hr with h | h <;> simp [h]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (n := k + 1) (f := fun i ↦ c ^ i), ← ih,
      Finset.sum_range_succ (n := k + 1)]
    simp only [Finset.sum_range_succ (n := k)]
    have he : (∑ i ∈ range k, (if Even i then if i = k + 1 then 1 else c + 1 else 0)) =
        ∑ i ∈ range k, (if Even i then if i = k then 1 else c + 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      simp [show i ≠ k + 1 by omega, hlt.ne]
    rw [he, hp (k + 1)]
    by_cases h : Even k <;> simp [h, Nat.even_add_one, add_assoc, add_comm, add_left_comm]

private theorem convolution_prime_pow {p : ℕ} (hp : p.Prime) (hc : p.Coprime 30) (k : ℕ) :
    (squareIndicator * rootCount) (p ^ k) = ((ζ : ArithmeticFunction ℤ) * character) (p ^ k) := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ squareIndicator a * rootCount b),
    Nat.sum_divisors_prime_pow hp, ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  let c := jacobiSym (-120) p
  have hcop : (-120 : ℤ).gcd p = 1 := by
    have h₄ : (4 : ℕ).Coprime p := by
      simpa using ((hc.of_dvd_right (by decide : 2 ∣ 30)).symm.pow_left 2)
    simpa [Int.gcd_eq_natAbs] using (h₄.mul_left hc.symm).gcd_eq_one
  have hleft : (∑ i ∈ range (k + 1), squareIndicator (p ^ i) * rootCount (p ^ k / p ^ i)) =
      ∑ i ∈ range (k + 1), (if Even i then if i = k then 1 else c + 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [Nat.pow_div hik hp.pos, squareIndicator_apply (pow_ne_zero _ hp.ne_zero)]
    simp only [isSquare_prime_pow hp]
    by_cases hi' : Even i
    · by_cases he : i = k
      · simp [he, rootCount_one]
      · have hk' : 0 < k - i := by omega
        rw [rootCount_apply (pow_ne_zero _ hp.ne_zero), root_card_pow hp hc _ hk',
          root_card_prime hp hc]
        simp [hi', he, c]
    · simp [hi']
  have hright : (∑ i ∈ range (k + 1), character (p ^ i)) = ∑ i ∈ range (k + 1), c ^ i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [character_apply (pow_ne_zero _ hp.ne_zero), jacobiSym.pow_right]
  rw [hleft, hright]
  exact parity_sum c (jacobiSym.sq_one hcop) k

private theorem convolution {n : ℕ} (hc : n.Coprime 30) :
    (squareIndicator * rootCount) n = ((ζ : ArithmeticFunction ℤ) * character) n := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one =>
    rw [(squareIndicator_multiplicative.mul rootCount_multiplicative).map_one,
      (isMultiplicative_zeta.natCast.mul character_multiplicative).map_one]
  | prime_pow_mul m p k hp hpm hk ih =>
    have hrel : (p ^ k).Coprime m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left k
    have hcp : p.Coprime 30 :=
      hc.of_dvd_left ((dvd_pow_self p hk.ne').trans (dvd_mul_right _ _))
    have hcm : m.Coprime 30 := hc.of_dvd_left (dvd_mul_left _ _)
    rw [(squareIndicator_multiplicative.mul rootCount_multiplicative).map_mul_of_coprime hrel,
      (isMultiplicative_zeta.natCast.mul character_multiplicative).map_mul_of_coprime hrel,
      convolution_prime_pow hp hcp k, ih hcm]

private abbrev Half (n : ℕ) := {t : ℤ × ℤ //
  0 < t.1 ∧ 3 * t.1 ^ 2 + 10 * t.2 ^ 2 = (n : ℤ)}

private abbrev Positive (n : ℕ) := {t : ℤ × ℤ //
  0 < t.1 ∧ 0 < t.2 ∧ 3 * t.1 ^ 2 + 10 * t.2 ^ 2 = (n : ℤ)}

private theorem second_ne_zero {n : ℕ} (h3 : n % 3 = 1) (t : Half n) : t.1.2 ≠ 0 := by
  intro hv
  have he := t.2.2
  rw [hv, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
  omega

private def signEquiv {n : ℕ} (h3 : n % 3 = 1) : Half n ≃ Bool × Positive n where
  toFun t := (decide (t.1.2 < 0), ⟨(t.1.1, |t.1.2|),
    t.2.1, abs_pos.mpr (second_ne_zero h3 t), by simpa only [sq_abs] using t.2.2⟩)
  invFun := fun (b, t) ↦ ⟨(t.1.1, if b then -t.1.2 else t.1.2),
    t.2.1, by cases b <;> simpa using t.2.2.2⟩
  left_inv := by
    rintro ⟨⟨u, v⟩, hu, he⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (if decide (v < 0) then -|v| else |v|) = v
      by_cases h : v < 0
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_nonneg (le_of_not_gt h)]
  right_inv := by
    rintro ⟨b, ⟨⟨u, v⟩, hu, hv, he⟩⟩
    change 0 < v at hv
    have hv' : ¬v < 0 := by omega
    apply Prod.ext
    · change decide ((if b then -v else v) < 0) = b
      cases b <;> simp [hv', hv]
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · change |if b then -v else v| = v
        cases b <;> simp [abs_of_pos hv]

private noncomputable def squarePairs (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact n.divisorsAntidiagonal.filter fun d ↦ IsSquare d.1

private theorem squarePairs_factor {n : ℕ} (d : ↥(squarePairs n)) : d.1.1 * d.1.2 = n :=
  (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_filter.mp d.2).1).1

private theorem squarePairs_sqrt {n : ℕ} (d : ↥(squarePairs n)) : d.1.1.sqrt ^ 2 = d.1.1 := by
  obtain ⟨g, hg⟩ := (isSquare_iff_exists_sq _).mp (Finset.mem_filter.mp d.2).2
  exact (Nat.exists_mul_self' _).mp ⟨g, hg.symm⟩

private theorem squarePairs_pos {n : ℕ} (hn : n ≠ 0) (d : ↥(squarePairs n)) :
    0 < d.1.1 ∧ 0 < d.1.2 := by
  have h := squarePairs_factor d
  exact ⟨Nat.pos_of_ne_zero (left_ne_zero_of_mul (h ▸ hn)),
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (h ▸ hn))⟩

/-- Extracting the positive gcd identifies each representation with a primitive
representation at the quotient by its gcd squared. -/
private noncomputable def scalingEquiv {n : ℕ} (hn : n ≠ 0) :
    (Σ d : ↥(squarePairs n), Prim d.1.2) ≃ Half n := by
  have hg (d : ↥(squarePairs n)) : 0 < (d.1.1.sqrt : ℤ) := by
    exact_mod_cast Nat.sqrt_pos.mpr (squarePairs_pos hn d).1
  let f (a : Σ d : ↥(squarePairs n), Prim d.1.2) : Half n := by
    obtain ⟨d, t⟩ := a
    let g : ℤ := d.1.1.sqrt
    have he : g ^ 2 * (d.1.2 : ℤ) = (n : ℤ) := by
      dsimp [g]
      exact_mod_cast ((squarePairs_sqrt d).symm ▸ squarePairs_factor d :
        d.1.1.sqrt ^ 2 * d.1.2 = n)
    refine ⟨(g * t.1.1, g * t.1.2), mul_pos (hg d) t.2.1, ?_⟩
    change 3 * (g * t.1.1) ^ 2 + 10 * (g * t.1.2) ^ 2 = (n : ℤ)
    linear_combination g ^ 2 * t.2.2.1 + he
  have gcd_f (d : ↥(squarePairs n)) (t : Prim d.1.2) :
      (f ⟨d, t⟩).1.1.gcd (f ⟨d, t⟩).1.2 = d.1.1.sqrt := by
    change ((d.1.1.sqrt : ℤ) * t.1.1).gcd ((d.1.1.sqrt : ℤ) * t.1.2) = d.1.1.sqrt
    rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp t.2.2.2]
    simp
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨d, t⟩ ⟨d', t'⟩ he
    have hgd := congrArg (fun q : Half n ↦ q.1.1.gcd q.1.2) he
    rw [gcd_f, gcd_f] at hgd
    have hd₁ : d.1.1 = d'.1.1 := by rw [← squarePairs_sqrt d, ← squarePairs_sqrt d', hgd]
    have hd₂ : d.1.2 = d'.1.2 := by
      apply Nat.eq_of_mul_eq_mul_left (squarePairs_pos hn d).1
      rw [squarePairs_factor d, hd₁, squarePairs_factor d']
    have hd : d = d' := Subtype.ext (Prod.ext hd₁ hd₂)
    subst d'
    have ht : t = t' := by
      apply Subtype.ext
      apply Prod.ext
      · apply mul_left_cancel₀ (hg d).ne'
        exact congrArg (fun q : Half n ↦ q.1.1) he
      · apply mul_left_cancel₀ (hg d).ne'
        exact congrArg (fun q : Half n ↦ q.1.2) he
    rw [ht]
  · rintro ⟨⟨u, v⟩, hu, he⟩
    let g := u.gcd v
    have hgp : 0 < g := Int.gcd_pos_of_ne_zero_left v (by omega)
    have hgi : 0 < (g : ℤ) := by exact_mod_cast hgp
    let x := u / (g : ℤ)
    let y := v / (g : ℤ)
    have hx : (g : ℤ) * x = u := Int.mul_ediv_cancel' (Int.gcd_dvd_left u v)
    have hy : (g : ℤ) * y = v := Int.mul_ediv_cancel' (Int.gcd_dvd_right u v)
    have hxp : 0 < x := pos_of_mul_pos_right (hx ▸ hu) hgi.le
    let m := (3 * x ^ 2 + 10 * y ^ 2).toNat
    have hm : (m : ℤ) = 3 * x ^ 2 + 10 * y ^ 2 := Int.toNat_of_nonneg (by positivity)
    have hf : g ^ 2 * m = n := by
      have hh : (g : ℤ) ^ 2 * (m : ℤ) = (n : ℤ) := by
        rw [hm, ← he, ← hx, ← hy]
        ring
      exact_mod_cast hh
    let d : ↥(squarePairs n) := ⟨(g ^ 2, m), Finset.mem_filter.mpr
      ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hf, hn⟩, (isSquare_iff_exists_sq _).mpr ⟨g, rfl⟩⟩⟩
    let t : Prim d.1.2 := ⟨(x, y), hxp, hm.symm,
      Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hgp)⟩
    refine ⟨⟨d, t⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (((g ^ 2).sqrt : ℕ) : ℤ) * x = u
      rw [Nat.sqrt_eq', hx]
    · change (((g ^ 2).sqrt : ℕ) : ℤ) * y = v
      rw [Nat.sqrt_eq', hy]

private theorem factor_residues {n g m : ℕ} (h8 : n % 8 = 3) (h3 : n % 3 = 1)
    (h : g ^ 2 * m = n) : m % 8 = 3 ∧ m % 3 = 1 := by
  have h₈ := congrArg (fun x : ℕ ↦ (x : ZMod 8)) h
  have h₃ := congrArg (fun x : ℕ ↦ (x : ZMod 3)) h
  push_cast at h₈ h₃
  rw [(ZMod.natCast_eq_natCast_iff n 3 8).mpr h8] at h₈
  rw [(ZMod.natCast_eq_natCast_iff n 1 3).mpr h3] at h₃
  exact ⟨(ZMod.natCast_eq_natCast_iff m 3 8).mp
      ((by decide : ∀ a b : ZMod 8, a ^ 2 * b = 3 → b = 3) _ _ h₈),
    (ZMod.natCast_eq_natCast_iff m 1 3).mp
      ((by decide : ∀ a b : ZMod 3, a ^ 2 * b = 1 → b = 1) _ _ h₃)⟩

private theorem count_half {n : ℕ} (h8 : n % 8 = 3) (h3 : n % 3 = 1) :
    (Nat.card (Half n) : ℤ) = (squareIndicator * rootCount) n := by
  classical
  have hn : n ≠ 0 := by omega
  have hres (d : ↥(squarePairs n)) : d.1.2 % 8 = 3 ∧ d.1.2 % 3 = 1 := by
    apply factor_residues h8 h3 (g := d.1.1.sqrt)
    rw [squarePairs_sqrt d, squarePairs_factor d]
  let e (d : ↥(squarePairs n)) : Prim d.1.2 ≃ Roots d.1.2 :=
    primEquiv (hres d).1 (hres d).2
  let (d : ↥(squarePairs n)) : Finite (Prim d.1.2) := by
    let : NeZero d.1.2 := ⟨(squarePairs_pos hn d).2.ne'⟩
    exact Finite.of_injective (e d) (e d).injective
  calc
    (Nat.card (Half n) : ℤ) = ∑ d : ↥(squarePairs n), rootCount d.1.2 := by
      rw [Nat.card_congr (scalingEquiv hn).symm, Nat.card_sigma, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [rootCount_apply (squarePairs_pos hn d).2.ne', Nat.card_congr (e d)]
    _ = ∑ d ∈ squarePairs n, rootCount d.2 :=
      Finset.sum_coe_sort (squarePairs n) (fun d : ℕ × ℕ ↦ rootCount d.2)
    _ = (squareIndicator * rootCount) n := by
      rw [ArithmeticFunction.mul_apply, squarePairs, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d hd
      have hd' := (Nat.mem_divisorsAntidiagonal.mp hd).1
      rw [squareIndicator_apply (left_ne_zero_of_mul (hd' ▸ hn))]
      split <;> simp_all

private theorem result {n : ℕ} (hn : n % 120 = 43) :
    (∑ d ∈ n.divisors, jacobiSym (-120) d) =
      2 * (Nat.card (Positive n) : ℤ) := by
  have h8 : n % 8 = 3 := by omega
  have h3 : n % 3 = 1 := by omega
  have h30 : n % 30 = 13 := by omega
  have hc : n.Coprime 30 := by
    change n.gcd 30 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec, h30]
    decide
  calc
    (∑ d ∈ n.divisors, jacobiSym (-120) d) = ((ζ : ArithmeticFunction ℤ) * character) n := by
      rw [ArithmeticFunction.coe_zeta_mul_apply]
      apply Finset.sum_congr rfl
      intro d hd
      rw [character_apply (Nat.pos_of_mem_divisors hd).ne']
    _ = (squareIndicator * rootCount) n := (convolution hc).symm
    _ = (Nat.card (Half n) : ℤ) := (count_half h8 h3).symm
    _ = 2 * (Nat.card (Positive n) : ℤ) := by
      rw [Nat.card_congr (signEquiv h3), Nat.card_prod, Nat.cast_mul]
      simp

end A270921

theorem OMA.solution : OMA.R_oeis_a270921_R1.H1 := by
  intro N hN
  exact A270921.result hN

import OMAStatements.S_mo_158514
import Mathlib

open OMA.S_mo_158514 MvPolynomial

namespace MO158514

variable {R : Type} [CommRing R] {k m n : ℕ}

lemma lift_eval (x : Fin k → R) (y : Fin n → R) (f : Fin m → Fin n)
    (P : MvPolynomial (Fin (k + m)) ℤ) :
    aeval (Fin.append x y)
      (rename (Fin.append (Fin.castAdd n) (fun i => Fin.natAdd k (f i))) P) =
    aeval (Fin.append x (y ∘ f)) P := by
  rw [aeval_rename]
  congr 2
  funext i
  cases i using Fin.addCases <;> simp

omit [CommRing R] in
lemma split_ex (p : (Fin m → R) → (Fin n → R) → Prop) :
    (∃ y : Fin (m + n) → R, p (y ∘ Fin.castAdd n) (y ∘ Fin.natAdd m)) ↔
      ∃ u v, p u v := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨_, _, hy⟩
  · rintro ⟨u, v, h⟩
    refine ⟨Fin.append u v, ?_⟩
    simpa [Function.comp_def] using h

lemma squares [LinearOrder R] [IsStrictOrderedRing R] (a b : R) :
    a^2 + b^2 = 0 ↔ a = 0 ∧ b = 0 := by
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg a) (sq_nonneg b), sq_eq_zero_iff, sq_eq_zero_iff]

lemma closed [LinearOrder R] [IsStrictOrderedRing R] (k : ℕ) (S T : Set (Fin k → R))
    (hs : IsDiophantine S) (ht : IsDiophantine T) :
    IsDiophantine (S ∩ T) ∧ IsDiophantine (S ∪ T) := by
  obtain ⟨a, P, hp⟩ := hs
  obtain ⟨b, Q, hq⟩ := ht
  let A := rename (Fin.append (Fin.castAdd (a+b) : Fin k → _)
    (fun i : Fin a => Fin.natAdd k (Fin.castAdd b i))) P
  let B := rename (Fin.append (Fin.castAdd (a+b) : Fin k → _)
    (fun i : Fin b => Fin.natAdd k (Fin.natAdd a i))) Q
  constructor
  · refine ⟨a+b, A^2 + B^2, fun x => ?_⟩
    simp only [Set.mem_inter_iff, hp, hq, A, B, map_add, map_pow, lift_eval,
      squares]
    rw [split_ex (fun u v => aeval (Fin.append x u) P = 0 ∧ aeval (Fin.append x v) Q = 0)]
    exact ⟨fun ⟨⟨u,h⟩,⟨v,g⟩⟩ => ⟨u,v,h,g⟩, fun ⟨u,v,h,g⟩ => ⟨⟨u,h⟩,⟨v,g⟩⟩⟩
  · refine ⟨a+b, A * B, fun x => ?_⟩
    simp only [Set.mem_union, hp, hq, A, B, map_mul, lift_eval, mul_eq_zero]
    rw [split_ex (fun u v => aeval (Fin.append x u) P = 0 ∨ aeval (Fin.append x v) Q = 0)]
    constructor
    · rintro (⟨u,h⟩ | ⟨v,h⟩)
      · exact ⟨u, 0, .inl h⟩
      · exact ⟨0, v, .inr h⟩
    · rintro ⟨u,v,h|h⟩
      · exact .inl ⟨u,h⟩
      · exact .inr ⟨v,h⟩

lemma nz : IsDiophantine {x : Fin 1 → ℚ | x 0 ≠ 0} := by
  refine ⟨1, X (Fin.castAdd 1 (0 : Fin 1)) * X (Fin.natAdd 1 (0 : Fin 1)) - 1, fun x => ?_⟩
  simp only [Set.mem_ofPred, map_sub, map_mul, aeval_X, Fin.append_left, Fin.append_right,
    map_one, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun _ => (x 0)⁻¹, mul_inv_cancel₀ h⟩
  · rintro ⟨y,h⟩ e
    simp [e] at h

lemma four (q : ℚ) (hq : 0 ≤ q) :
    ∃ a b c d : ℚ, q = a^2 + b^2 + c^2 + d^2 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (q.num.toNat * q.den)
  have he : (a : ℚ)^2 + (b : ℚ)^2 + (c : ℚ)^2 + (d : ℚ)^2 =
      (q.num : ℚ) * q.den := by
    have hh := congrArg (fun t : ℕ => (t : ℚ)) h
    push_cast at hh
    rw [hh, ← Int.cast_natCast (R := ℚ) q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)]
  refine ⟨a / (q.den : ℚ), b / (q.den : ℚ), c / (q.den : ℚ), d / (q.den : ℚ), ?_⟩
  rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div, he]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  calc
    q = (q.num : ℚ) / q.den := q.num_div_den.symm
    _ = _ := by field_simp

lemma nn : IsDiophantine {x : Fin 1 → ℚ | 0 ≤ x 0} := by
  let Y (i : Fin 4) : MvPolynomial (Fin (1+4)) ℤ := X (Fin.natAdd 1 i)
  refine ⟨4, X (Fin.castAdd 4 (0 : Fin 1)) - (Y 0^2 + Y 1^2 + Y 2^2 + Y 3^2), fun x => ?_⟩
  simp only [Set.mem_ofPred, Y, map_sub, map_add, map_pow, aeval_X, Fin.append_left,
    Fin.append_right, sub_eq_zero]
  constructor
  · intro h
    obtain ⟨a,b,c,d,e⟩ := four _ h
    exact ⟨![a,b,c,d], e⟩
  · rintro ⟨y,h⟩
    rw [h]
    positivity

lemma equiv : IsDiophantine IntInRat ↔ IsDiophantine NatInRat := by
  constructor
  · intro h
    have e : NatInRat = IntInRat ∩ {x : Fin 1 → ℚ | 0 ≤ x 0} := by
      ext x
      constructor
      · rintro ⟨n,hn⟩
        exact ⟨⟨n, by simpa using hn⟩, show 0 ≤ x 0 by rw [hn]; positivity⟩
      · rintro ⟨⟨z,hz⟩, hpos⟩
        change 0 ≤ x 0 at hpos
        rw [hz] at hpos
        have hz' : 0 ≤ z := by exact_mod_cast hpos
        exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz']⟩
    rw [e]
    exact (closed _ _ _ h nn).1
  · rintro ⟨a,P,hp⟩
    let f : Fin (1+a) → MvPolynomial (Fin (1+a)) ℤ :=
      Fin.append (fun i : Fin 1 => X (Fin.castAdd a i)^2)
        (fun i : Fin a => X (Fin.natAdd 1 i))
    refine ⟨a, bind₁ f P, fun x => ?_⟩
    have he (y : Fin a → ℚ) : aeval (Fin.append x y) (bind₁ f P) =
        aeval (Fin.append (fun i => x i ^ 2) y) P := by
      rw [aeval_bind₁]
      congr 2
      funext i
      cases i using Fin.addCases <;> simp [f]
    simp only [he, ← hp]
    change (∃ z : ℤ, x 0 = z) ↔ ∃ n : ℕ, x 0 ^ 2 = n
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨(z^2).toNat, ?_⟩
      rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (sq_nonneg z), Int.cast_pow]
    · rintro ⟨n,hn⟩
      have hd : (x 0).den ^ 2 = 1 := by rw [← Rat.den_pow, hn]; simp
      refine ⟨(x 0).num, ((x 0).den_eq_one_iff.mp ?_).symm⟩
      nlinarith [(x 0).den_pos]

lemma impossible : ¬ ∃ P : MvPolynomial (Fin 1) ℤ,
    ∀ x : Fin 1 → ℚ, x ∈ IntInRat ↔ aeval x P = (0 : ℚ) := by
  rintro ⟨P,h⟩
  let Q := MvPolynomial.map (algebraMap ℤ ℚ) P
  have he (x : Fin 1 → ℚ) : aeval x P = eval x Q := by
    unfold Q
    rw [← eval₂_eq_eval_map]
    rfl
  have hz : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun z : ℤ => (z : ℚ)))
      (fun _ => Set.infinite_range_of_injective Int.cast_injective)
    intro x hx
    rw [map_zero, ← he, ← h]
    obtain ⟨z,hz⟩ := hx 0 trivial
    exact ⟨z,hz.symm⟩
  obtain ⟨z,hz'⟩ := (h (fun _ => 1/2)).mpr (by rw [he,hz,map_zero])
  change (1:ℚ)/2 = z at hz'
  have ha : (0:ℚ) < z := by rw [← hz']; norm_num
  have hb : (z:ℚ) < 1 := by rw [← hz']; norm_num
  norm_cast at ha hb
  omega

lemma encode [Nontrivial R] (n : ℕ) (p : Prop) :
    ∃ Q : MvPolynomial (Fin n) ℤ, p ↔ ∃ z : Fin n → R, aeval z Q = (0 : R) := by
  by_cases h : p
  · exact ⟨0, fun _ => ⟨0, map_zero _⟩, fun _ => h⟩
  · refine ⟨1, ?_⟩
    simp [h]

end MO158514

open MO158514

theorem OMA.solution : type_of% @OMA.S_mo_158514.main := by
  refine ⟨closed, closed, nz, nn, ?_, ?_, MO158514.equiv, ?_, impossible⟩
  · have e : {x : Fin 1 → ℚ | 0 < x 0} =
        {x : Fin 1 → ℚ | 0 ≤ x 0} ∩ {x : Fin 1 → ℚ | x 0 ≠ 0} := by
      ext x
      simp only [Set.mem_ofPred, Set.mem_inter_iff, lt_iff_le_and_ne, ne_comm (a := (0 : ℚ))]
    rw [e]
    exact (closed _ _ _ nn nz).1
  · intro n P
    exact encode (R := ℤ) (n+5) _
  · intro _ n P
    exact ⟨0, encode (R := ℚ) 0 _⟩

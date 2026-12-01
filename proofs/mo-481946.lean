import OMAStatements.S_mo_481946

namespace OMA.P_mo_481946

open scoped Pointwise

private def Klein := ℤ ×ₗ ℤ

private instance : LinearOrder Klein :=
  inferInstanceAs (LinearOrder (ℤ ×ₗ ℤ))

private def pair (n b : ℤ) : Klein := toLex (n, b)

private def sign (n : ℤ) : ℤ := if n % 2 = 0 then 1 else -1

private theorem sign_add (n k : ℤ) : sign (n + k) = sign n * sign k := by
  by_cases hn : n % 2 = 0 <;> by_cases hk : k % 2 = 0
  · have h : (n + k) % 2 = 0 := by omega
    simp [sign, hn, hk, h]
  · have h : (n + k) % 2 ≠ 0 := by omega
    simp [sign, hn, hk, h]
  · have h : (n + k) % 2 ≠ 0 := by omega
    simp [sign, hn, hk, h]
  · have h : (n + k) % 2 = 0 := by omega
    simp [sign, hn, hk, h]

/-- The first coordinate acts on the second by the parity sign. -/
private instance : Group Klein where
  one := pair 0 0
  mul x y := pair ((ofLex x).1 + (ofLex y).1)
    ((ofLex x).2 + sign (ofLex x).1 * (ofLex y).2)
  inv x := pair (-(ofLex x).1) (-(sign (-(ofLex x).1) * (ofLex x).2))
  mul_assoc x y z := by
    change pair ((_ + _) + _) ((_ + _) + sign (_ + _) * _) =
      pair (_ + (_ + _)) (_ + sign _ * (_ + _))
    rw [add_assoc, sign_add]
    congr 1
    ring
  one_mul x := by
    change pair (0 + (ofLex x).1) (0 + sign 0 * (ofLex x).2) = x
    have h : sign 0 = 1 := rfl
    simp only [zero_add, h, one_mul]
    rfl
  mul_one x := by
    change pair ((ofLex x).1 + 0) ((ofLex x).2 + sign (ofLex x).1 * 0) = x
    simp only [add_zero, mul_zero]
    rfl
  inv_mul_cancel x := by
    change pair (-(ofLex x).1 + (ofLex x).1)
      (-(sign (-(ofLex x).1) * (ofLex x).2) + sign (-(ofLex x).1) * (ofLex x).2) = pair 0 0
    simp

private theorem right_strictMono (c : Klein) : StrictMono (fun x : Klein => x * c) := by
  intro x y h
  have hxy := (Prod.Lex.lt_iff (x := (x : ℤ ×ₗ ℤ)) (y := y)).mp h
  refine (Prod.Lex.lt_iff (x := (x * c : Klein)) (y := (y * c : Klein))).mpr ?_
  change (ofLex x).1 + (ofLex c).1 < (ofLex y).1 + (ofLex c).1 ∨
    (ofLex x).1 + (ofLex c).1 = (ofLex y).1 + (ofLex c).1 ∧
      (ofLex x).2 + sign (ofLex x).1 * (ofLex c).2 <
        (ofLex y).2 + sign (ofLex y).1 * (ofLex c).2
  rcases hxy with hlt | ⟨hn, hb⟩
  · exact Or.inl (add_lt_add_left hlt _)
  · exact Or.inr ⟨congrArg (· + (ofLex c).1) hn, by rw [hn]; exact add_lt_add_left hb _⟩

private def sample : Finset Klein :=
  {1, pair 1 0, pair 1 1, pair 2 (-1), pair 2 0}

private theorem sample_bounds (x : Klein) (hx : x ∈ sample) :
    1 ≤ x ∧ x ≤ pair 2 0 := by
  simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem sample_square : (sample * sample).card = 13 := by decide

private theorem erased_square :
    (sample.erase (pair 2 0) * sample.erase (pair 2 0)).card = 11 := by decide

end OMA.P_mo_481946

open scoped Pointwise
open OMA.P_mo_481946 in
/-- Removing the lexicographic maximum leaves eleven of the thirteen products. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481946.main) := by
  intro h
  have ha : pair 1 0 ∈ Subgroup.closure (sample : Set Klein) :=
    Subgroup.subset_closure (show pair 1 0 ∈ sample by decide)
  have hb : pair 1 1 ∈ Subgroup.closure (sample : Set Klein) :=
    Subgroup.subset_closure (show pair 1 1 ∈ sample by decide)
  rcases h Klein right_strictMono sample (pair 2 0) (by decide) (by decide)
    (fun x hx => (sample_bounds x hx).1) (by decide)
    (fun x hx => (sample_bounds x hx).2) with hc | hcard
  · exact (show pair 1 0 * pair 1 1 ≠ pair 1 1 * pair 1 0 by decide)
      (hc _ ha _ hb)
  · rw [erased_square, sample_square] at hcard
    omega

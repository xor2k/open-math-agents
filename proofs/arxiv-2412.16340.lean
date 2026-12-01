import OMAStatements.S_arxiv_2412_16340

open OMA.S_arxiv_2412_16340
open GradedMonoid.GMul (mul)

section

variable {R : Type*} [CommRing R] {A : ℕ → AddSubgroup R} [SetLike.GradedMul A]

private theorem periodic_of_factor {i j d : ℕ} (y : A i) (z : A j) (w : A d)
    (hd : i + j = d) (h : (y : R) * z = w) (hw : Periodic w) : Periodic y := by
  subst d
  have cancel {n : ℕ} {a b : A n} (hab : (w : R) * a = (w : R) * b) : a = b :=
    (hw.2 n).injective (Subtype.ext hab)
  refine ⟨?_, fun n => ⟨?_, ?_⟩⟩
  · intro hy
    exact hw.1 (by rw [← h, hy, zero_mul])
  · intro a b hab
    have hab' : (y : R) * a = (y : R) * b := congrArg Subtype.val hab
    apply cancel
    simpa only [← mul_assoc, mul_comm (z : R) (y : R), h] using
      congrArg (fun r : R => (z : R) * r) hab'
  · intro b
    have hz : (z : R) * b ∈ A ((i + j) + n) := by
      rw [add_assoc, add_left_comm i j n]
      exact SetLike.mul_mem_graded z.property b.property
    obtain ⟨a, ha⟩ := (hw.2 n).surjective ⟨_, hz⟩
    have ha' : (w : R) * a = (z : R) * b := congrArg Subtype.val ha
    refine ⟨a, cancel ?_⟩
    change (w : R) * ((y : R) * a) = (w : R) * b
    rw [mul_left_comm, ha', ← mul_assoc, h]

private theorem periodic_square {k : ℕ} (x : A k) (hx : Periodic x) :
    Periodic (mul (A := fun n => A n) x x) := by
  let shift (n : ℕ) : A n → A (k + n) := mul (A := fun m => A m) x
  have shiftBij (n : ℕ) : Function.Bijective (shift n) := hx.2 n
  refine ⟨?_, ?_⟩
  · intro h
    have hz : shift k x = shift k 0 := Subtype.ext (by simpa [shift] using h)
    exact hx.1 (congrArg Subtype.val ((shiftBij k).injective hz))
  · intro n
    let reindex : A (k + (k + n)) ≃ A ((k + k) + n) :=
      Equiv.setCongr (by rw [Nat.add_assoc])
    let squareShift : A n → A ((k + k) + n) :=
      mul (A := fun m => A m) (mul (A := fun m => A m) x x)
    change Function.Bijective squareShift
    have heq : squareShift = reindex ∘ shift (k + n) ∘ shift n := by
      funext a
      exact Subtype.ext (mul_assoc _ _ _)
    rw [heq]
    exact reindex.bijective.comp ((shiftBij (k + n)).comp (shiftBij n))

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340.main := by
  intro R inst A graded k x hx hmin i j y z hi hik h
  apply hmin i hi hik y
  rcases h with ⟨hd, h⟩ | ⟨hd, h⟩
  · exact periodic_of_factor y z x hd h hx
  · exact periodic_of_factor y z (mul (A := fun n => A n) x x) hd
      (by simpa only [SetLike.coe_gMul, pow_two] using h) (periodic_square x hx)

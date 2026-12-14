import OMAStatements.S_mo_401026
import Mathlib.Algebra.Group.Int.Defs

open OMA.S_mo_401026

namespace CompletionProof

theorem stable {M : Type} [CommMonoid M] (x y : M) :
    of M x = of M y ↔ ∃ z : M, x * z = y * z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Quotient.exact (s := grothSetoid M)
      (a := (x, 1)) (b := (y, 1)) h
    exact ⟨z, by simpa using hz⟩
  · rintro ⟨z, hz⟩
    exact Quotient.sound ⟨z, by simpa using hz⟩

def extend {M G : Type} [CommMonoid M] [CommGroup G] (P : M →* G) :
    Groth M →* G where
  toFun := Quotient.lift (fun p : M × M => P p.1 / P p.2)
    (fun p q ⟨c, hc⟩ => by
      apply div_eq_div_iff_mul_eq_mul.mpr
      apply mul_right_cancel (b := P c)
      simpa only [map_mul] using congrArg P hc)
  map_one' := by
    change P 1 / P 1 = 1
    simp
  map_mul' a b := by
    induction a using Quotient.ind with
    | _ p =>
      induction b using Quotient.ind with
      | _ q =>
        change P (p.1 * q.1) / P (p.2 * q.2) = P p.1 / P p.2 * (P q.1 / P q.2)
        rw [map_mul, map_mul, div_mul_div_comm]

end CompletionProof

open CompletionProof

theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ i hi t
    induction t using Quotient.ind with
    | _ p =>
      obtain ⟨x, hx⟩ := hi p.1
      obtain ⟨y, hy⟩ := hi p.2
      refine ⟨Quotient.mk (grothSetoid M) (x, y), ?_⟩
      change Quotient.mk (grothSetoid N) (i x, i y) = Quotient.mk _ p
      rw [hx, hy]
  · intro M _ x y
    refine ⟨stable x y, fun h => ?_⟩
    rw [mul_pow, inv_pow, ← map_pow, ← map_pow, h, mul_inv_cancel]
  · refine ⟨ℤ, inferInstance, -1, 1, by decide, by decide, ?_⟩
    have h := (stable (-1 : ℤ) 1).mpr ⟨0, by decide⟩
    rw [h, mul_inv_cancel]
  · intro M G _ _ P
    refine ⟨extend P, ?_, ?_⟩
    · apply MonoidHom.ext
      intro x
      change P x / P 1 = P x
      simp
    · intro Q hQ
      have h (x : M) : Q (of M x) = P x := DFunLike.congr_fun hQ x
      apply MonoidHom.ext
      intro t
      induction t using Quotient.ind with
      | _ p =>
        have e : (Quotient.mk (grothSetoid M) p : Groth M) =
            of M p.1 * (of M p.2)⁻¹ := by
          exact Quotient.sound ⟨1, by simp⟩
        change Q (Quotient.mk (grothSetoid M) p) = P p.1 / P p.2
        rw [e, map_mul, map_inv, h, h, div_eq_mul_inv]

import OMAStatements.S_mo_376258
import Mathlib

/-!
PARKED reduction of mo-376258 (solution direction; the statement is true).

The arithmetic part is proved here: the candidate coefficient function `aFin` is
defined from the local traces through the prime factorization and the Hecke
recurrence, and the multiplicativity, the values at primes and the recurrence
are proved.  What is left open (marked sorry) is ONLY computability, split into
two independent lemmas:

* `tm2_of_computable` (pure computability theory, no number theory):
  a total `Computable` function `List Bool → List Bool` (Mathlib's `Computable`,
  i.e. partial recursive) is computed by a Mathlib `FinTM2` machine in the sense
  of `Turing.TM2Computable id id`.  Mathlib has the simulation of
  `Turing.ToPartrec.Code` by TM2 (`Turing.PartrecToTM2`, `tr_eval`) but no
  bridge into the `TM2Computable` structure with list encodings.

* `aFin_computable` (number theory): the coefficient function, read through the
  bit encodings of the statement, is `Computable`.  Route: decide `Δ = 0` exactly
  over ℚ; factor `n`; for each prime `p ∣ n` compute a `p`-minimal integral model
  (Tate's algorithm, or a bounded search over integral changes of variables
  `u, r, s, t` with `ord_p u` bounded by `ord_p Δ / 12`), reduce it mod `p`, count
  the affine solutions over `ZMod p` (the residue field of `ℤ_[p]` is `ZMod p`),
  test whether the reduced discriminant vanishes, and run the recurrence.  One
  must show the count does not depend on the chosen minimal model (minimal models
  are related by changes of variables with unit `u`, so the reductions are
  isomorphic and have equally many affine points).  Mathlib lacks Tate's
  algorithm and any computability statement for minimal models.

The composition of the two lemmas into the statement is proved below.
-/

namespace OMA.P_mo_376258

open OMA.S_mo_376258

/-- local trace, zero at non-primes -/
noncomputable def tr (W : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; traceAt W p) else 0

/-- local correction, zero at non-primes -/
noncomputable def cor (W : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  if h : p.Prime then (haveI : Fact p.Prime := ⟨h⟩; localCorrection W p) else 0

/-- coefficient at a prime power, by the Hecke recurrence -/
noncomputable def b (W : WeierstrassCurve ℚ) (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | 1 => tr W p
  | (k + 2) => tr W p * b W p (k + 1) - cor W p * b W p k

/-- coefficient function on all inputs -/
noncomputable def aDef (x : Input) : ℤ :=
  if x.2 = 0 then 0 else x.2.factorization.prod (fun p k => b x.1 p k)

/-- the function handed to the machine: zero on singular equations -/
noncomputable def aFin (x : Input) : ℤ := by
  classical
  exact if x.1.Δ = 0 then 0 else aDef x

lemma aDef_mul (W : WeierstrassCurve ℚ) (m n : ℕ) (h : m.Coprime n) :
    aDef (W, m * n) = aDef (W, m) * aDef (W, n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [aDef]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aDef]
  have hmn : m * n ≠ 0 := by positivity
  simp only [aDef, hmn, hm.ne', hn.ne', if_false]
  rw [Nat.factorization_mul_of_coprime h]
  exact Finsupp.prod_add_index_of_disjoint
    (by simpa [Nat.support_factorization] using h.disjoint_primeFactors) _

lemma aDef_pow (W : WeierstrassCurve ℚ) (p k : ℕ) (hp : p.Prime) :
    aDef (W, p ^ k) = b W p k := by
  have h0 : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  simp only [aDef, h0, if_false]
  rw [hp.factorization_pow, Finsupp.prod_single_index]
  rfl

lemma tr_eq (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime] : tr W p = traceAt W p := by
  simp [tr, hp.out]

lemma cor_eq (W : WeierstrassCurve ℚ) (p : ℕ) [hp : Fact p.Prime] :
    cor W p = localCorrection W p := by
  simp [cor, hp.out]

/-- OPEN (computability theory): total computable list functions are TM2-computable. -/
lemma tm2_of_computable (g : List Bool → List Bool) (hg : Computable g) :
    Nonempty (Turing.TM2Computable (id : List Bool → List Bool) id g) := by
  sorry

/-- OPEN (number theory, Tate's algorithm and point counting): the coefficient
function is computable on the bit encodings. -/
lemma aFin_computable :
    ∃ g : List Bool → List Bool, Computable g ∧
      ∀ x : Input, g (encodeInput x) = encodeInt (aFin x) := by
  sorry

/-- transport a machine along the encodings -/
lemma tm2_transport (f : Input → ℤ) (g : List Bool → List Bool)
    (hfg : ∀ x, g (encodeInput x) = encodeInt (f x))
    (h : Turing.TM2Computable (id : List Bool → List Bool) id g) :
    Nonempty (Turing.TM2Computable encodeInput encodeInt f) := by
  refine ⟨{ toTM2ComputableAux := h.toTM2ComputableAux, outputsFun := fun x => ?_ }⟩
  have := h.outputsFun (encodeInput x)
  rw [hfg x] at this
  exact this

end OMA.P_mo_376258

open OMA.P_mo_376258 in
theorem OMA.solution : type_of% @OMA.S_mo_376258.main := by
  obtain ⟨g, hg, hfg⟩ := aFin_computable
  obtain ⟨h⟩ := tm2_of_computable g hg
  refine ⟨aFin, tm2_transport aFin g hfg h, ?_⟩
  intro W hW
  have hA : ∀ n, aFin (W, n) = aDef (W, n) := fun n => by simp [aFin, hW]
  refine ⟨by simp [hA, aDef], ?_, ?_, ?_⟩
  · rw [hA]
    simp [aDef]
  · intro m n hmn
    rw [hA, hA, hA]
    exact aDef_mul W m n hmn
  · intro p hp
    refine ⟨?_, fun k => ?_⟩
    · have h1 := aDef_pow W p 1 hp.out
      rw [pow_one] at h1
      rw [hA, h1]
      exact tr_eq W p
    · rw [hA, hA, hA, aDef_pow W p _ hp.out, aDef_pow W p _ hp.out, aDef_pow W p _ hp.out,
        ← tr_eq W p, ← cor_eq W p]
      rfl

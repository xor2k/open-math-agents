import OMAStatements.S_mo_369751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_369751.main := by
  intro n U V hU hV
  have hUp : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hU hp)
  have hVp : ∀ p ∈ V, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hV hp)
  have hU' : ∏ p ∈ U, p = (∏ p ∈ U \ V, p) * ∏ p ∈ U ∩ V, p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter U V), Finset.sdiff_union_inter]
  have hV' : ∏ p ∈ V, p = (∏ p ∈ V \ U, p) * ∏ p ∈ U ∩ V, p := by
    have := (Finset.prod_union (f := fun p : ℕ => p) (Finset.disjoint_sdiff_inter V U)).symm
    rw [Finset.sdiff_union_inter, Finset.inter_comm V U] at this
    exact this.symm
  have hdisj : Disjoint (U \ V) (V \ U) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  have hS : ∏ p ∈ symmDiff U V, p = (∏ p ∈ U \ V, p) * ∏ p ∈ V \ U, p := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.prod_union hdisj]
  have hcop : Nat.Coprime (∏ p ∈ U \ V, p) (∏ p ∈ V \ U, p) := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    simp only [Finset.mem_sdiff] at hp hq
    rw [Nat.coprime_primes (hUp p hp.1) (hVp q hq.1)]
    rintro rfl
    exact hp.2 hq.1
  have hC : 0 < ∏ p ∈ U ∩ V, p :=
    Finset.prod_pos fun p hp => (hUp p (Finset.mem_inter.1 hp).1).pos
  have hg : Nat.gcd (∏ p ∈ U, p) (∏ p ∈ V, p) = ∏ p ∈ U ∩ V, p := by
    rw [hU', hV', Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  refine ⟨?_, hg.symm⟩
  rw [hg, hS, hU', hV']
  symm
  apply Nat.div_eq_of_eq_mul_left (pow_pos hC 2)
  ring

import OMAStatements.S_mo_475297

open OMA.S_mo_475297
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_475297.main := by
  classical
  intro S eqv five e he a b ha hb
  let sample := fun (c : S) (i : ℕ) => if i.sqrt ^ 2 = i then e i.sqrt else c
  have sur : ∀ c, Function.Surjective (sample c) := by
    intro c s
    obtain ⟨k, rfl⟩ := he s
    have hk : Nat.sqrt (k^2) = k := by
      have lo := Nat.sqrt_le (k^2)
      have up := Nat.lt_succ_sqrt (k^2)
      rcases lt_trichotomy (Nat.sqrt (k^2)) k with h | h | h
      · nlinarith [Nat.mul_self_le_mul_self h]
      · exact h
      · nlinarith
    exact ⟨k^2, by simp [sample, hk]⟩
  refine ⟨sample a, sample b, sur a, sur b, fun n =>
    ⟨(Finset.range n).image (fun k => k^2), Finset.card_image_le.trans (by simp), ?_⟩⟩
  intro i hi h
  have ne : i.sqrt ^ 2 ≠ i := by
    intro eq
    apply h
    refine Finset.mem_image.mpr ⟨i.sqrt, Finset.mem_range.mpr ?_, eq⟩
    by_contra! hle
    exact (not_le_of_gt hi) ((Nat.pow_le_pow_left hle 2).trans_eq eq)
  simpa [sample, ne] using And.intro ha hb

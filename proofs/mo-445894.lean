import OMAStatements.S_mo_445894
import Mathlib

open OMA.S_mo_445894

namespace OMA_Helpers

variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (F : Tower K A)

lemma step (n : ℕ) (q : ℤ) (x t : A) (hx : x ∈ F.T (n+1) q)
    (ht : t ∈ F.T n (q+1)) (h : F.d x = t) :
    ∃ a y, a ∈ F.T n q ∧ F.d a = t ∧ y ∈ F.T (n+1) (q-1) ∧ x = a + F.d y := by
  obtain ⟨a, m, b, c, ha, hc, rfl⟩ := F.expand n q x hx
  let k := fun r : Fin m => (r.val : K) + 1
  have hd : Coeff (F.T n) (q+1) (fun r => F.d (b r))
      (fun r => k r • b r + -(F.d (c r))) := by
    intro r
    constructor
    · convert F.diff n _ _ (hc r).1 using 2
      ring
    · apply Submodule.add_mem
      · apply Submodule.smul_mem
        convert (hc r).1 using 2
        ring
      · apply Submodule.neg_mem
        convert F.diff n _ _ (hc r).2 using 2
        ring
  have hz : poly (F.u n) (F.v n) (F.d a - t) (fun r => F.d (b r))
      (fun r => k r • b r + -(F.d (c r))) = 0 := by
    simp only [poly, map_add, map_sum, F.de, F.do'] at h
    unfold O at h
    simp only [poly, O, k, mul_add, ← add_assoc]
    rw [sub_add_eq_add_sub, h, sub_self]
  obtain ⟨ha', _, he⟩ := F.free n (q+1) _ _ _
    ((F.T n (q+1)).sub_mem (F.diff n q a ha) ht) hd hz
  let y := fun r : Fin m => E (F.u n) r.val ((k r)⁻¹ • c r)
  refine ⟨a, ∑ r, y r, ha, sub_eq_zero.mp ha', ?_, ?_⟩
  · apply Submodule.sum_mem
    intro r _
    apply F.evenMem
    apply Submodule.smul_mem
    convert (hc r).2 using 2
    ring
  · rw [map_sum]
    apply congrArg (a + ·)
    apply Finset.sum_congr rfl
    intro r _
    have hk : k r ≠ 0 := by
      unfold k
      exact_mod_cast Nat.succ_ne_zero r.val
    have hr : F.d (c r) = k r • b r := by
      symm
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg]
      exact he r
    dsimp only [y]
    rw [F.de, map_smul, hr, inv_smul_smul₀ hk]
    change _ = _ + O _ _ _ (k r • ((k r)⁻¹ • c r))
    rw [smul_inv_smul₀ hk]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_445894.main := by
  intro K A _ _ _ _ F q
  have mono : ∀ n p, F.T 0 p ≤ F.T n p := by
    intro n p
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact ih.trans (F.nested n p)
  have reduce : ∀ (n : ℕ) (p : ℤ) (x t : A), x ∈ F.T n p → t ∈ F.T 0 (p+1) →
      F.d x = t → ∃ a y, a ∈ F.T 0 p ∧ F.d a = t ∧ y ∈ F.T n (p-1) ∧ x = a + F.d y := by
    intro n
    induction n with
    | zero =>
      intro p x t hx _ h
      exact ⟨x, 0, hx, h, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      intro p x t hx ht h
      obtain ⟨b, z, hb, db, hz, rfl⟩ := OMA_Helpers.step F n p x t hx (mono n _ ht) h
      obtain ⟨a, y, ha, da, hy, rfl⟩ := ih p b t hb ht db
      exact ⟨a, y + z, ha, da, Submodule.add_mem _ (F.nested n _ hy) hz,
        by rw [map_add, add_assoc]⟩
  constructor
  · rintro x ⟨n, hx⟩ h
    obtain ⟨a, y, ha, da, hy, e⟩ := reduce n q x 0 hx (Submodule.zero_mem _) h
    exact ⟨a, y, ha, da, ⟨n, hy⟩, e⟩
  · rintro a ha ⟨y, ⟨n, hy⟩, h⟩
    obtain ⟨z, _, hz, dz, _⟩ := reduce n (q-1) y a hy (by simpa using ha) h
    exact ⟨z, hz, dz⟩

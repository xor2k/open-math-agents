import OMAStatements.S_mo_310387
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_310387

lemma key {m n G : Type} [Fintype n] [AddCommGroup G] (M : Matrix m n ℤ)
    (f : (m → ℤ) →+ G) (hs : Function.Surjective f)
    (hk : ∀ v, f v = 0 ↔ ∃ w, M.mulVec w = v) : Nonempty (Cok M ≃+ G) := by
  have h : (LinearMap.range M.mulVecLin).toAddSubgroup = f.ker := by
    ext v
    rw [AddMonoidHom.mem_ker, hk]
    simp [LinearMap.mem_range]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)⟩

lemma mk_zero {m n : Type} [Fintype n] (M : Matrix m n ℤ) (v : m → ℤ) :
    (QuotientAddGroup.mk' (LinearMap.range M.mulVecLin).toAddSubgroup) v = 0 ↔
      ∃ w, M.mulVec w = v := by
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  simp [LinearMap.mem_range]

lemma block (n k : ℕ) (A : Matrix (Fin k) (Fin n) ℤ) (Y : Matrix (Fin n) (Fin k) ℤ) :
    Nonempty (Cok (fromBlocks 0 Aᵀ A (A * Y + Yᵀ * Aᵀ)) ≃+ Cok Aᵀ × Cok A) := by
  let p : ((Fin n ⊕ Fin k) → ℤ) →+ (Fin n → ℤ) :=
    { toFun := fun v => v ∘ Sum.inl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let q : ((Fin n ⊕ Fin k) → ℤ) →+ (Fin k → ℤ) :=
    { toFun := fun v => v ∘ Sum.inr - Yᵀ.mulVec (v ∘ Sum.inl)
      map_zero' := by
        have : ((0 : (Fin n ⊕ Fin k) → ℤ) ∘ Sum.inl) = 0 := rfl
        rw [this, mulVec_zero]; rfl
      map_add' := fun a b => by
        have : ((a + b) ∘ Sum.inl) = a ∘ Sum.inl + b ∘ Sum.inl := rfl
        rw [this, mulVec_add]
        have : ((a + b) ∘ Sum.inr) = a ∘ Sum.inr + b ∘ Sum.inr := rfl
        rw [this]; abel }
  refine key _ (((QuotientAddGroup.mk' _).comp p).prod ((QuotientAddGroup.mk' _).comp q)) ?_ ?_
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    refine ⟨Sum.elim a (b + Yᵀ.mulVec a), ?_⟩
    have h1 : p (Sum.elim a (b + Yᵀ.mulVec a)) = a := rfl
    have h2 : q (Sum.elim a (b + Yᵀ.mulVec a)) = b := by
      change (b + Yᵀ.mulVec a) - Yᵀ.mulVec a = b
      abel
    rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1, h2]
  · intro v
    rw [AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      Prod.mk_eq_zero, mk_zero, mk_zero]
    change ((∃ w, Aᵀ.mulVec w = v ∘ Sum.inl) ∧
      ∃ w, A.mulVec w = v ∘ Sum.inr - Yᵀ.mulVec (v ∘ Sum.inl)) ↔ _
    constructor
    · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
      refine ⟨Sum.elim (x - Y.mulVec y) y, ?_⟩
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add, hy,
        add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hy, mulVec_sub, hx]
      ext (i | i)
      · simp
      · simp only [Sum.elim_inr, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
        ring
    · rintro ⟨w, rfl⟩
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, zero_add]
      refine ⟨⟨_, rfl⟩, ⟨w ∘ Sum.inl + Y.mulVec (w ∘ Sum.inr), ?_⟩⟩
      rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_add]
      abel

/-- The functional `a * v i + b * v j` with values in `ZMod N`. -/
def lin {m : Type} (N : ℕ) (i j : m) (a b : ℤ) : (m → ℤ) →+ ZMod N :=
  { toFun := fun v => ((a * v i + b * v j : ℤ) : ZMod N)
    map_zero' := by simp
    map_add' := fun x y => by simp only [Pi.add_apply]; push_cast; ring }

lemma lin_zero {m : Type} (N : ℕ) (i j : m) (a b : ℤ) (v : m → ℤ) :
    lin N i j a b v = 0 ↔ (N : ℤ) ∣ a * v i + b * v j :=
  ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.trans Iff.rfl

end OMA_Helpers

open Matrix OMA.S_mo_310387 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_310387.main := by
  refine ⟨block, ?_, ?_, ?_, ?_, ?_⟩
  · refine key _ (lin 10 0 1 3 2) ?_ ?_
    · intro z
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨![z, -z], ?_⟩
      change ((3 * z + 2 * (-z) : ℤ) : ZMod 10) = _
      congr 1; ring
    · intro v
      rw [lin_zero]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨![c, (v 1 - v 0) / 5], ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> push_cast at hc <;> omega
      · rintro ⟨w, rfl⟩
        simp [mulVec, dotProduct, Fin.sum_univ_two]
        omega
  · refine key _ (lin 10 0 1 3 (-2)) ?_ ?_
    · intro z
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨![z, z], ?_⟩
      change ((3 * z + (-2) * z : ℤ) : ZMod 10) = _
      congr 1; ring
    · intro v
      rw [lin_zero]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨![c, (v 1 + v 0) / 5], ?_⟩
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> push_cast at hc <;> omega
      · rintro ⟨w, rfl⟩
        simp [mulVec, dotProduct, Fin.sum_univ_two]
        omega
  · refine ⟨fun e => ?_⟩
    have h := Nat.card_congr e.toEquiv
    simp [Nat.card_prod, Nat.card_zmod] at h
  · refine key _ ((lin 2 (Sum.inl 0) (Sum.inl 0) 1 0).prod (lin 2 (Sum.inr 0) (Sum.inr 0) 1 0)) ?_ ?_
    · rintro ⟨a, b⟩
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
      refine ⟨Sum.elim ![a] ![b], ?_⟩
      change (((1 * a + 0 * a : ℤ) : ZMod 2), ((1 * b + 0 * b : ℤ) : ZMod 2)) = _
      simp
    · intro v
      rw [AddMonoidHom.prod_apply, Prod.mk_eq_zero, lin_zero, lin_zero]
      constructor
      · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
        refine ⟨Sum.elim ![d] ![c], ?_⟩
        ext (i | i) <;> fin_cases i <;> simp [mulVec, dotProduct] <;> push_cast at hc hd <;> omega
      · rintro ⟨w, rfl⟩
        simp [mulVec, dotProduct]
  · refine key _ (lin 4 (Sum.inl 0) (Sum.inr 0) 1 2) ?_ ?_
    · intro z
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
      refine ⟨Sum.elim ![z] ![0], ?_⟩
      change ((1 * z + 2 * 0 : ℤ) : ZMod 4) = _
      congr 1; ring
    · intro v
      rw [lin_zero]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨Sum.elim ![v (Sum.inr 0) - c] ![2 * c - v (Sum.inr 0)], ?_⟩
        ext (i | i) <;> fin_cases i <;> simp [mulVec, dotProduct] <;> push_cast at hc <;> omega
      · rintro ⟨w, rfl⟩
        simp [mulVec, dotProduct]
        omega

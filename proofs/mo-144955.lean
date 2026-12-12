import OMAStatements.S_mo_144955

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open OMA.S_mo_144955

namespace OMA.FlagProof

variable {K : Type} [Field K] {n : ℕ}

private noncomputable def cut (q : Pol K n) (i : Fin (n + 2)) :
    Pol K n →ₐ[K] Pol K n :=
  aeval fun
    | none => if i.val = 0 then q else X none
    | some a => if a.val < max 1 i.val then X (some a) else 0

private theorem cut_none (q : Pol K n) (i : Fin (n + 2)) :
    cut q i (X none) = if i.val = 0 then q else X none :=
  MvPolynomial.aeval_X _ _

private theorem cut_some (q : Pol K n) (i : Fin (n + 2)) (b : Fin (n + 1)) :
    cut q i (X (some b)) = if b.val < max 1 i.val then X (some b) else 0 :=
  MvPolynomial.aeval_X _ _

private theorem cut_comp (q : Pol K n) {i j : Fin (n + 2)} (h : i < j) :
    (cut q i).comp (cut q j) = cut q i := by
  apply MvPolynomial.algHom_ext
  intro s
  change i.val < j.val at h
  have hj : j.val ≠ 0 := by omega
  cases s with
  | none => rw [AlgHom.comp_apply, cut_none q j, if_neg hj]
  | some a =>
    by_cases ha : a.val < max 1 j.val
    · rw [AlgHom.comp_apply, cut_some q j, if_pos ha]
    · have ha' : ¬ a.val < max 1 i.val :=
        fun hi => ha (lt_of_lt_of_le hi (max_le_max_left 1 h.le))
      rw [AlgHom.comp_apply, cut_some q j, if_neg ha, map_zero, cut_some, if_neg ha']

private noncomputable def graphFlag (a : ℕ → K) (m : ℕ) : Flag K n := by
  classical
  let q : Pol K n := ∏ k ∈ Finset.range m, (X (some 0) - C (a k))
  let f := cut q
  have hs : ∀ i : Fin (n + 2), f i (X (some 0)) = X (some 0) := by
    intro i
    have hh : 0 < max 1 i.val := by omega
    rw [cut_some, if_pos (show (0 : Fin (n + 1)).val < max 1 i.val from hh)]
  have hq : ∀ i : Fin (n + 2), f i q = q := by
    intro i
    simp [q, map_prod, hs]
  refine ⟨fun i => RingHom.ker (f i), fun i => RingHom.ker_isPrime (f i), ?_, ?_⟩
  · intro i j h
    change i.val < j.val at h
    have hj : j.val ≠ 0 := by omega
    apply lt_of_le_of_ne
    · intro p hp
      change f j p = 0 at hp
      change f i p = 0
      have hh := DFunLike.congr_fun (cut_comp q (show i < j from h)) p
      change f i (f j p) = f i p at hh
      rw [← hh, hp, map_zero]
    · intro he
      change RingHom.ker (f j) = RingHom.ker (f i) at he
      by_cases hi : i.val = 0
      · let p : Pol K n := X none - q
        have hp : p ∈ RingHom.ker (f i) := by
          change f i (X none - q) = 0
          rw [map_sub, hq, cut_none, if_pos hi, sub_self]
        rw [← he] at hp
        change f j (X none - q) = 0 at hp
        rw [map_sub, hq, cut_none, if_neg hj, sub_eq_zero] at hp
        have hp' : X (none : Coord n) = q := hp
        let z : Coord n → K := fun s => if s = none then 1 else 0
        let z' : Coord n → K := fun _ => 0
        have hval : aeval z q = aeval z' q := by
          simp [q, map_prod, z, z']
        have h₁ := congrArg (aeval z) hp'
        have h₂ := congrArg (aeval z') hp'
        rw [← h₁, ← h₂] at hval
        simp [z, z'] at hval
      · let b : Fin (n + 1) := ⟨i.val, by omega⟩
        have hbi : ¬ b.val < max 1 i.val := by dsimp [b]; omega
        have hbj : b.val < max 1 j.val := by dsimp [b]; omega
        have hp : X (some b) ∈ RingHom.ker (f i) := by
          change f i (X (some b)) = 0
          rw [cut_some, if_neg hbi]
        rw [← he] at hp
        change f j (X (some b)) = 0 at hp
        rw [cut_some, if_pos hbj] at hp
        exact X_ne_zero (some b) hp
  · have hh : f (Fin.last (n + 1)) = AlgHom.id K (Pol K n) := by
      apply MvPolynomial.algHom_ext
      intro s
      cases s with
      | none => simp [f, cut, Fin.val_last]
      | some b =>
        have hb : b.val < max 1 (n + 1) := by have := b.isLt; omega
        rw [cut_some, Fin.val_last, if_pos hb, AlgHom.id_apply]
    change RingHom.ker (f (Fin.last (n + 1))) = ⊥
    rw [hh]
    ext p
    simp

private def point (b : K) : Coord n → K
  | none => 0
  | some i => if i = 0 then b else 0

private theorem on_graphFlag (a : ℕ ↪ K) (m k : ℕ) :
    On ((graphFlag (n := n) a m).ideal 0) (point (a k)) ↔ k < m := by
  classical
  let q : Pol K n := ∏ l ∈ Finset.range m, (X (some 0) - C (a l))
  let x : Coord n → K := point (a k)
  change On (RingHom.ker (cut q (0 : Fin (n + 2)))) x ↔ _
  have hev : aeval x q = ∏ l ∈ Finset.range m, (a k - a l) := by
    simp [q, map_prod, x, point]
  have hzero : (0 : Fin (n + 2)).val = 0 := rfl
  constructor
  · intro h
    let p : Pol K n := X none - q
    have hq : cut q (0 : Fin (n + 2)) q = q := by
      simp [q, cut, map_prod]
    have hp : p ∈ RingHom.ker (cut q (0 : Fin (n + 2))) := by
      change cut q (0 : Fin (n + 2)) (X none - q) = 0
      rw [map_sub, hq, cut_none, if_pos hzero, sub_self]
    have hz := h p hp
    change aeval x (X none - q) = 0 at hz
    have hz' : aeval x q = 0 := by simpa [map_sub, x, point] using hz
    rw [hev, Finset.prod_eq_zero_iff] at hz'
    obtain ⟨l, hl, hkl⟩ := hz'
    simpa [a.injective (sub_eq_zero.mp hkl)] using hl
  · intro h
    have hz : aeval x q = 0 := by
      rw [hev]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _)
    have hc : (aeval x).comp (cut q (0 : Fin (n + 2))) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro s
      cases s with
      | none =>
        rw [AlgHom.comp_apply, cut_none, if_pos hzero, hz, MvPolynomial.aeval_X]
        rfl
      | some b =>
        by_cases hb : b = 0
        · subst b
          simp [cut]
        · simp [cut, x, point, hb]
    intro p hp
    change cut q (0 : Fin (n + 2)) p = 0 at hp
    have he := DFunLike.congr_fun hc p
    change aeval x (cut q (0 : Fin (n + 2)) p) = aeval x p at he
    rw [← he, hp, map_zero]

private theorem flag_geometry (F : Flag K n) : Geometry F := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    let := F.prime i
    exact ⟨inferInstance, Algebra.FiniteType.of_surjective
      (Ideal.Quotient.mkₐ K (F.ideal i)) Ideal.Quotient.mk_surjective⟩
  · intro i j h
    exact IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.factor_surjective (F.strict h).le)
  · intro i x
    constructor
    · intro h
      exact ⟨Ideal.Quotient.liftₐ (F.ideal i) (aeval x) h, fun _ => rfl⟩
    · rintro ⟨e, he⟩ p hp
      rw [← he p, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]

end OMA.FlagProof

open OMA.FlagProof

theorem OMA.solution : type_of% @OMA.S_mo_144955.main := by
  intro K _ _ n
  refine ⟨flag_geometry, ?_⟩
  intro P π _ _ Z hZ
  classical
  let : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace π
  let : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let : IsNoetherian P := ⟨⟩
  let : NoetherianSpace P := inferInstance
  by_contra! h
  let a := Infinite.natEmbedding K
  let x : ℕ → Coord n → K := fun k => point (a k)
  let A (m : ℕ) : TopologicalSpace.Closeds P :=
    ⟨⋂ k ∈ Finset.range m, (atPoint π (x k)) ⁻¹' Z,
      isClosed_iInter fun k => isClosed_iInter fun _ =>
        hZ.preimage (atPoint π (x k)).continuous⟩
  apply not_strictAnti_of_wellFoundedLT A
  apply strictAnti_nat_of_succ_lt
  intro m
  have hmem (t : P) (r : ℕ) : t ∈ A r ↔
      ∀ k < r, atPoint π (x k) t ∈ Z := by
    simp [A, Finset.mem_range]
  obtain ⟨t, ht⟩ := h (graphFlag a m)
  apply lt_of_le_of_ne
  · intro s hs
    exact (hmem s m).2 fun k hk => (hmem s (m + 1)).1 hs k (by omega)
  · intro he
    have hin : t ∈ A m := (hmem t m).2 fun k hk =>
      (ht (x k)).2 ((on_graphFlag a m k).2 hk)
    rw [← he] at hin
    exact (Nat.lt_irrefl m) ((on_graphFlag a m m).1
      ((ht (x m)).1 ((hmem t (m + 1)).1 hin m (Nat.lt_succ_self m))))

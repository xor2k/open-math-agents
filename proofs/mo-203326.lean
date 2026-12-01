import OMAStatements.S_mo_203326

open OMA.S_mo_203326

private abbrev generator {n : ℕ} (i : Fin (n - 1)) : BraidGroup n :=
  PresentedGroup.of i

private theorem generator_commute {n : ℕ} (i j : Fin (n - 1))
    (h : 1 < |(i : ℤ) - (j : ℤ)|) : Commute (generator i) (generator j) := by
  have hr : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := Or.inl ⟨i, j, h, rfl⟩
  change generator i * generator j = generator j * generator i
  simpa only [generator, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem hr

private theorem generator_braid {n : ℕ} (i j : Fin (n - 1))
    (h : (j : ℕ) = (i : ℕ) + 1) :
    generator i * generator j * generator i = generator j * generator i * generator j := by
  have hr : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈
      artinRelators n := Or.inr ⟨i, j, h, rfl⟩
  simpa only [generator, PresentedGroup.of, map_mul] using
    PresentedGroup.mk_eq_mk_of_mul_inv_mem hr

private def orderedProduct (n : ℕ) : BraidGroup n :=
  (List.ofFn (generator (n := n))).prod

-- Only the two adjacent factors are involved in the braid relation.
private theorem orderedProduct_mul {n : ℕ} (i j : Fin (n - 1))
    (h : (j : ℕ) = (i : ℕ) + 1) :
    orderedProduct n * generator i = generator j * orderedProduct n := by
  let L := List.ofFn (generator (n := n))
  let P := L.take i.val
  let Q := L.drop (j.val + 1)
  have hlen : L.length = n - 1 := List.length_ofFn
  have hi : i.val < L.length := by simpa only [hlen] using i.isLt
  have hj : j.val < L.length := by simpa only [hlen] using j.isLt
  have hget (k : ℕ) (hk : k < L.length) : L[k] = generator (⟨k, hlen ▸ hk⟩ : Fin (n - 1)) := by
    simp [L]
  have hsplit : L = P ++ generator i :: generator j :: Q := by
    calc
      L = P ++ L.drop i.val := (List.take_append_drop _ _).symm
      _ = P ++ generator i :: L.drop j.val := by rw [List.drop_eq_getElem_cons hi, hget, ← h]
      _ = _ := by rw [List.drop_eq_getElem_cons hj, hget]
  have hP : Commute P.prod (generator j) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hx
    rw [hget]
    apply generator_commute
    apply lt_abs.mpr
    right
    change 1 < -((k : ℤ) - (j.val : ℤ))
    omega
  have hQ : Commute Q.prod (generator i) := by
    apply Commute.list_prod_left
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hx
    rw [hget]
    apply generator_commute
    apply lt_abs.mpr
    left
    change 1 < ((j.val + 1 + k : ℕ) : ℤ) - (i.val : ℤ)
    omega
  have hprod : orderedProduct n = P.prod * (generator i * (generator j * Q.prod)) := by
    change L.prod = _
    rw [hsplit, List.prod_append, List.prod_cons, List.prod_cons]
  calc
    orderedProduct n * generator i = P.prod * (generator i * (generator j * (Q.prod * generator i))) := by
      simp only [hprod, mul_assoc]
    _ = P.prod * (generator i * generator j * generator i) * Q.prod := by
      simp only [hQ.eq, mul_assoc]
    _ = P.prod * (generator j * generator i * generator j) * Q.prod := by
      rw [generator_braid i j h]
    _ = (P.prod * generator j) * (generator i * (generator j * Q.prod)) := by
      simp only [mul_assoc]
    _ = generator j * orderedProduct n := by
      rw [hP.eq, hprod, mul_assoc]

private theorem top_of_generators {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (BraidGroup n))
    (hzero : generator (⟨0, by omega⟩ : Fin (n - 1)) ∈ H)
    (hprod : orderedProduct n ∈ H) : H = ⊤ := by
  have hgen : ∀ k (hk : k < n - 1), generator (⟨k, hk⟩ : Fin (n - 1)) ∈ H := by
    intro k
    induction k with
    | zero => exact fun _ => hzero
    | succ k ih =>
      intro hk
      let i : Fin (n - 1) := ⟨k, by omega⟩
      let j : Fin (n - 1) := ⟨k + 1, hk⟩
      have h := H.mul_mem (H.mul_mem hprod (ih i.isLt)) (H.inv_mem hprod)
      rw [orderedProduct_mul i j rfl, mul_inv_cancel_right] at h
      exact h
  exact top_unique fun g _ => PresentedGroup.generated_by (artinRelators n) H
    (fun i => hgen i.val i.isLt) g

private def leftStrand {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, by
    have := i.isLt
    omega⟩

private def rightStrand {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by
    have := i.isLt
    omega⟩

private def adjacentSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap (leftStrand i) (rightStrand i)

private theorem adjacentSwap_commute {n : ℕ} (i j : Fin (n - 1))
    (h : 1 < |(i : ℤ) - (j : ℤ)|) : Commute (adjacentSwap i) (adjacentSwap j) := by
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_swap_swap
  rw [lt_abs] at h
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true, ← Fin.val_ne_iff, leftStrand, rightStrand]
  omega

private theorem adjacentSwap_braid {n : ℕ} (i j : Fin (n - 1))
    (h : (j : ℕ) = (i : ℕ) + 1) :
    adjacentSwap i * adjacentSwap j * adjacentSwap i =
      adjacentSwap j * adjacentSwap i * adjacentSwap j := by
  let a := leftStrand i
  let b := rightStrand i
  let c := rightStrand j
  have hab : a ≠ b := by
    rw [← Fin.val_ne_iff]
    change i.val ≠ i.val + 1
    omega
  have hac : a ≠ c := by
    rw [← Fin.val_ne_iff]
    change i.val ≠ j.val + 1
    omega
  have hbc : b ≠ c := by
    rw [← Fin.val_ne_iff]
    change i.val + 1 ≠ j.val + 1
    omega
  have hmid : leftStrand j = b := Fin.ext h
  change Equiv.swap a b * Equiv.swap (leftStrand j) c * Equiv.swap a b =
    Equiv.swap (leftStrand j) c * Equiv.swap a b * Equiv.swap (leftStrand j) c
  rw [hmid]
  calc
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
      simpa only [Equiv.swap_comm b a, Equiv.swap_comm c b] using
        Equiv.swap_mul_swap_mul_swap hbc.symm hac.symm
    _ = Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
      rw [Equiv.swap_mul_swap_mul_swap hab hac, Equiv.swap_comm a c]

private def strandPermutation (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := adjacentSwap) (by
    rintro r (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact (adjacentSwap_commute i j h).eq
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      exact adjacentSwap_braid i j h)

private theorem generators_not_commute {n : ℕ} (hn : 3 ≤ n) :
    ¬ Commute (generator (⟨0, by omega⟩ : Fin (n - 1)))
      (generator (⟨1, by omega⟩ : Fin (n - 1))) := by
  let i : Fin (n - 1) := ⟨0, by omega⟩
  let j : Fin (n - 1) := ⟨1, by omega⟩
  let a := leftStrand i
  let b := rightStrand i
  let c := rightStrand j
  have hab : a ≠ b := by
    rw [← Fin.val_ne_iff]
    change (0 : ℕ) ≠ 1
    decide
  have hac : a ≠ c := by
    rw [← Fin.val_ne_iff]
    change (0 : ℕ) ≠ 2
    decide
  intro h
  change Commute (generator i) (generator j) at h
  have hperm := congrArg (strandPermutation n) h.eq
  simp only [strandPermutation, map_mul, PresentedGroup.toGroup.of] at hperm
  change Equiv.swap a b * Equiv.swap b c = Equiv.swap b c * Equiv.swap a b at hperm
  have heval := congrArg (fun p : Equiv.Perm (Fin n) => p a) hperm
  have hbc : b = c := by
    simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac,
      Equiv.swap_apply_left] using heval
  have := congrArg Fin.val hbc
  change 1 = 2 at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_203326.main := by
  classical
  intro n hn
  let zeroGen : BraidGroup n := generator (⟨0, by omega⟩ : Fin (n - 1))
  let oneGen : BraidGroup n := generator (⟨1, by omega⟩ : Fin (n - 1))
  let S : Finset (BraidGroup n) := {zeroGen, orderedProduct n}
  have hS : Subgroup.closure (S : Set (BraidGroup n)) = ⊤ :=
    top_of_generators hn _
      (Subgroup.subset_closure (by simp [S, zeroGen]))
      (Subgroup.subset_closure (by simp [S]))
  let hFG : Group.FG (BraidGroup n) := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  refine ⟨hFG, le_antisymm ((Group.rank_le hS).trans Finset.card_le_two) ?_⟩
  by_contra! hsmall
  obtain ⟨T, hTcard, hT⟩ := Group.rank_spec (BraidGroup n)
  obtain ⟨g, hg⟩ := Finset.card_le_one_iff_subset_singleton.mp (show T.card ≤ 1 by omega)
  have hclosure : (⊤ : Subgroup (BraidGroup n)) ≤ Subgroup.closure {g} := by
    rw [← hT]
    exact Subgroup.closure_mono (by simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr hg)
  obtain ⟨k, hk⟩ := Subgroup.mem_closure_singleton.mp (hclosure (Subgroup.mem_top zeroGen))
  obtain ⟨l, hl⟩ := Subgroup.mem_closure_singleton.mp (hclosure (Subgroup.mem_top oneGen))
  apply generators_not_commute hn
  change Commute zeroGen oneGen
  rw [← hk, ← hl]
  exact (Commute.refl g).zpow_zpow k l

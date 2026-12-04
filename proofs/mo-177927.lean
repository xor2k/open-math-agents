import OMAStatements.S_mo_177927

open OMA.S_mo_177927

namespace SubdivisionProof

variable {n : ℕ}

def pairEdge (i j : Fin n) (h : i ≠ j) : Edge n :=
  ⟨{i, j}, by simp [h]⟩

lemma mem_lift (p : Equiv.Perm (Fin n)) : lift p ∈ automorphisms n := by
  intro x y
  cases x <;> cases y <;>
    simp [lift, subdivision, edgePerm]

def liftHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Vertex n) where
  toFun := lift
  map_one' := by
    apply Equiv.ext
    intro x
    cases x with
    | inl i => rfl
    | inr e =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext i
      simp only [edgePerm, Equiv.coe_fn_mk, Finset.mem_map_equiv]
      rfl
  map_mul' p q := by
    apply Equiv.ext
    intro x
    cases x with
    | inl i => rfl
    | inr e =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext i
      simp only [edgePerm, Equiv.coe_fn_mk, Finset.mem_map_equiv]
      rfl

lemma lift_in_closure (p : Equiv.Perm (Fin n)) :
    lift p ∈ Subgroup.closure (swaps n) := by
  let H := (Subgroup.closure (swaps n)).comap (liftHom n)
  change p ∈ H
  have hh : ∀ i j : Fin n, Equiv.swap i j ∈ H := by
    intro i j
    exact Subgroup.subset_closure ⟨(i, j), rfl⟩
  refine Equiv.Perm.swap_induction_on (motive := fun q => q ∈ H) p H.one_mem ?_
  intro q i j _ hq
  exact H.mul_mem (hh i j) hq

lemma closure_le_aut : Subgroup.closure (swaps n) ≤ automorphisms n := by
  rw [Subgroup.closure_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact mem_lift _

lemma eq_pair {i j : Fin n} {e : Edge n} (hi : i ∈ e.val) (hj : j ∈ e.val)
    (h : i ≠ j) : e = pairEdge i j h := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp [pairEdge] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hj
  · rw [e.prop]
    exact (pairEdge i j h).prop.ge

lemma other_endpoint (e : Edge n) (i : Fin n) (hi : i ∈ e.val) :
    ∃ j : Fin n, j ≠ i ∧ j ∈ e.val := by
  have hc : (e.val.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem hi, e.prop]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (e.val.erase i).card)
  exact ⟨j, (Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp hj).2⟩

noncomputable def leftNeighbors (i : Fin n) :
    ↥(Finset.univ.erase i) ≃ {v : Vertex n // (subdivision n).Adj (Sum.inl i) v} :=
  Equiv.ofBijective
    (fun j => ⟨Sum.inr (pairEdge i j.val (Finset.ne_of_mem_erase j.prop).symm),
      by change i ∈ ({i, j.val} : Finset (Fin n)); simp⟩) (by
    constructor
    · intro j k h
      have hh := Sum.inr.inj (congrArg Subtype.val h)
      have hk : j.val ∈ ({i, k.val} : Finset (Fin n)) := by
        change j.val ∈ (pairEdge i k.val (Finset.ne_of_mem_erase k.prop).symm).val
        rw [← hh]
        change j.val ∈ ({i, j.val} : Finset (Fin n))
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      exact Subtype.ext (hk.resolve_left (Finset.ne_of_mem_erase j.prop))
    · rintro ⟨j | e, h⟩
      · exact False.elim h
      · obtain ⟨j, hj, hje⟩ := other_endpoint e i h
        refine ⟨⟨j, by simp [hj]⟩, Subtype.ext ?_⟩
        exact congrArg Sum.inr (eq_pair h hje hj.symm).symm)

def rightNeighbors (e : Edge n) :
    ↥e.val ≃ {v : Vertex n // (subdivision n).Adj (Sum.inr e) v} where
  toFun i := ⟨Sum.inl i.val, i.prop⟩
  invFun v := match v with
    | ⟨Sum.inl i, h⟩ => ⟨i, h⟩
    | ⟨Sum.inr _, h⟩ => False.elim h
  left_inv i := by rfl
  right_inv := by
    rintro ⟨i | e', h⟩
    · rfl
    · exact False.elim h

def neighborMap (f : Equiv.Perm (Vertex n)) (hf : f ∈ automorphisms n) (v : Vertex n) :
    {w // (subdivision n).Adj v w} ≃ {w // (subdivision n).Adj (f v) w} where
  toFun w := ⟨f w.val, (hf v w.val).2 w.prop⟩
  invFun w := ⟨f.symm w.val, (hf v (f.symm w.val)).1 (by simpa using w.prop)⟩
  left_inv w := Subtype.ext (f.symm_apply_apply w.val)
  right_inv w := Subtype.ext (f.apply_symm_apply w.val)

lemma left_of_ne_three (hn : n ≠ 3) (f : Equiv.Perm (Vertex n))
    (hf : f ∈ automorphisms n) (i : Fin n) :
    ∃ j : Fin n, f (Sum.inl i) = Sum.inl j := by
  cases hv : f (Sum.inl i) with
  | inl j => exact ⟨j, rfl⟩
  | inr e =>
    exfalso
    have H := Nat.card_congr (((leftNeighbors i).trans (neighborMap f hf (Sum.inl i))).trans
      (hv ▸ (rightNeighbors e).symm))
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, e.prop] at H
    exact hn (by omega)

lemma lift_apply_left (p : Equiv.Perm (Fin n)) (i : Fin n) :
    lift p (Sum.inl i) = Sum.inl (p i) := rfl

lemma lift_apply_right (p : Equiv.Perm (Fin n)) (e : Edge n) :
    lift p (Sum.inr e) = Sum.inr (edgePerm p e) := rfl

lemma edge_mem (p : Equiv.Perm (Fin n)) (e : Edge n) (i : Fin n) :
    i ∈ (edgePerm p e).val ↔ p.symm i ∈ e.val := by
  simp [edgePerm, Finset.mem_map_equiv]

lemma lift_injective : Function.Injective (lift (n := n)) := by
  intro p q h
  apply Equiv.ext
  intro i
  exact Sum.inl.inj (congrArg (fun f : Equiv.Perm (Vertex n) => f (Sum.inl i)) h)

lemma is_lift (f : Equiv.Perm (Vertex n)) (hf : f ∈ automorphisms n)
    (hleft : ∀ i : Fin n, ∃ j : Fin n, f (Sum.inl i) = Sum.inl j) :
    ∃ p : Equiv.Perm (Fin n), lift p = f := by
  classical
  choose g hg using hleft
  have hgi : Function.Injective g := by
    intro i j h
    apply Sum.inl.inj (β := Edge n)
    apply f.injective
    rw [hg i, hg j, h]
  let p := Equiv.ofBijective g ⟨hgi, Finite.surjective_of_injective hgi⟩
  have hp (i : Fin n) : f (Sum.inl i) = Sum.inl (p i) := hg i
  refine ⟨p, Equiv.ext ?_⟩
  intro v
  cases v with
  | inl i => exact (hp i).symm
  | inr e =>
    cases he : f (Sum.inr e) with
    | inl j =>
      have hj := hp (p.symm j)
      rw [p.apply_symm_apply] at hj
      have hh := f.injective (he.trans hj.symm)
      cases hh
    | inr e' =>
      rw [lift_apply_right]
      apply congrArg Sum.inr
      apply Subtype.ext
      ext i
      rw [edge_mem]
      have h := hf (Sum.inl (p.symm i)) (Sum.inr e)
      rw [hp, p.apply_symm_apply, he] at h
      exact h.symm

lemma aut_eq_closure (hn : n ≠ 3) :
    automorphisms n = Subgroup.closure (swaps n) := by
  apply le_antisymm _ closure_le_aut
  intro f hf
  obtain ⟨p, rfl⟩ := is_lift f hf (left_of_ne_three hn f hf)
  exact lift_in_closure p

def asAut (p : Equiv.Perm (Fin n)) : automorphisms n := ⟨lift p, mem_lift p⟩

lemma asAut_injective : Function.Injective (asAut (n := n)) := by
  intro p q h
  exact lift_injective (congrArg Subtype.val h)

noncomputable def ordinaryEquiv (hn : n ≠ 3) :
    Equiv.Perm (Fin n) ≃ automorphisms n :=
  Equiv.ofBijective asAut ⟨asAut_injective, by
    rintro ⟨f, hf⟩
    obtain ⟨p, hp⟩ := is_lift f hf (left_of_ne_three hn f hf)
    exact ⟨p, Subtype.ext hp⟩⟩

def opposite (i : Fin 3) : Edge 3 :=
  ⟨Finset.univ.erase i, by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]⟩

lemma mem_opposite (i j : Fin 3) : j ∈ (opposite i).val ↔ j ≠ i := by
  simp [opposite]

noncomputable def oppositeEquiv : Fin 3 ≃ Edge 3 :=
  Equiv.ofBijective opposite (by
    constructor
    · intro i j h
      by_contra hn
      have hi := (mem_opposite j i).2 hn
      rw [← h] at hi
      exact (mem_opposite i i).1 hi rfl
    · intro e
      have hc : ((Finset.univ : Finset (Fin 3)) \ e.val).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), e.prop,
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        (by omega : 0 < ((Finset.univ : Finset (Fin 3)) \ e.val).card)
      refine ⟨i, Subtype.ext ?_⟩
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_sdiff.mp hi).2 (by simpa only [h] using hj), Finset.mem_univ _⟩
      · rw [e.prop]
        exact (opposite i).prop.le)

lemma oppositeEquiv_apply (i : Fin 3) : oppositeEquiv i = opposite i := rfl

noncomputable def flip : Equiv.Perm (Vertex 3) :=
  (Equiv.sumCongr oppositeEquiv oppositeEquiv.symm).trans (Equiv.sumComm _ _)

lemma flip_left (i : Fin 3) : flip (Sum.inl i) = Sum.inr (oppositeEquiv i) := rfl

lemma flip_right (e : Edge 3) : flip (Sum.inr e) = Sum.inl (oppositeEquiv.symm e) := rfl

lemma flip_sq : flip * flip = 1 := by
  apply Equiv.ext
  intro v
  cases v with
  | inl i => simp [Equiv.Perm.mul_apply, flip_left, flip_right]
  | inr e => simp [Equiv.Perm.mul_apply, flip_left, flip_right]

lemma flip_mem : flip ∈ automorphisms 3 := by
  intro v w
  cases v with
  | inl i =>
    cases w with
    | inl j => rfl
    | inr e =>
      obtain ⟨j, rfl⟩ := oppositeEquiv.surjective e
      rw [flip_left, flip_right, Equiv.symm_apply_apply]
      change j ∈ (oppositeEquiv i).val ↔ i ∈ (oppositeEquiv j).val
      simp only [oppositeEquiv_apply, mem_opposite, ne_comm]
  | inr e =>
    cases w with
    | inr a => rfl
    | inl i =>
      obtain ⟨j, rfl⟩ := oppositeEquiv.surjective e
      rw [flip_left, flip_right, Equiv.symm_apply_apply]
      change j ∈ (oppositeEquiv i).val ↔ i ∈ (oppositeEquiv j).val
      simp only [oppositeEquiv_apply, mem_opposite, ne_comm]

lemma left_uniform (f : Equiv.Perm (Vertex n)) (hf : f ∈ automorphisms n)
    (i j : Fin n) (e : Edge n) (hi : f (Sum.inl i) = Sum.inr e) :
    ∃ a : Edge n, f (Sum.inl j) = Sum.inr a := by
  by_cases hij : i = j
  · subst j
    exact ⟨e, hi⟩
  cases hj : f (Sum.inl j) with
  | inr a => exact ⟨a, rfl⟩
  | inl k =>
    exfalso
    let a := pairEdge i j hij
    have ha : (subdivision n).Adj (Sum.inl i) (Sum.inr a) := by
      change i ∈ ({i, j} : Finset (Fin n))
      simp
    have hb : (subdivision n).Adj (Sum.inl j) (Sum.inr a) := by
      change j ∈ ({i, j} : Finset (Fin n))
      simp
    have ha' := (hf _ _).2 ha
    have hb' := (hf _ _).2 hb
    rw [hi] at ha'
    rw [hj] at hb'
    cases hw : f (Sum.inr a) with
    | inl l =>
      rw [hw] at hb'
      exact hb'
    | inr b =>
      rw [hw] at ha'
      exact ha'

lemma exceptional_cases (f : Equiv.Perm (Vertex 3)) (hf : f ∈ automorphisms 3) :
    (∃ p : Equiv.Perm (Fin 3), lift p = f) ∨
      (∃ p : Equiv.Perm (Fin 3), flip * lift p = f) := by
  by_cases h : ∀ i : Fin 3, ∃ j : Fin 3, f (Sum.inl i) = Sum.inl j
  · exact Or.inl (is_lift f hf h)
  · right
    push Not at h
    obtain ⟨i, hi⟩ := h
    cases he : f (Sum.inl i) with
    | inl j => exact (hi j he).elim
    | inr e =>
      have hl (j : Fin 3) : ∃ k : Fin 3, (flip * f) (Sum.inl j) = Sum.inl k := by
        obtain ⟨a, ha⟩ := left_uniform f hf i j e he
        exact ⟨oppositeEquiv.symm a, by rw [Equiv.Perm.mul_apply, ha, flip_right]⟩
      obtain ⟨p, hp⟩ := is_lift (flip * f) ((automorphisms 3).mul_mem flip_mem hf) hl
      exact ⟨p, by rw [hp, ← mul_assoc, flip_sq, one_mul]⟩

lemma exceptional_closure :
    automorphisms 3 = Subgroup.closure (insert flip (swaps 3)) := by
  apply le_antisymm
  · intro f hf
    have hl (p : Equiv.Perm (Fin 3)) : lift p ∈ Subgroup.closure (insert flip (swaps 3)) :=
      (Subgroup.closure_mono (by intro x hx; exact Set.mem_insert_of_mem _ hx)) (lift_in_closure p)
    rcases exceptional_cases f hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact hl p
    · exact (Subgroup.closure _).mul_mem (Subgroup.subset_closure (Set.mem_insert _ _)) (hl p)
  · rw [Subgroup.closure_le]
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | hf
    · exact flip_mem
    · exact closure_le_aut (Subgroup.subset_closure hf)

noncomputable def exceptionalMap :
    Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3) → automorphisms 3 :=
  Sum.elim asAut (fun p => ⟨flip * lift p, (automorphisms 3).mul_mem flip_mem (mem_lift p)⟩)

lemma exceptional_separate (p q : Equiv.Perm (Fin 3)) :
    exceptionalMap (Sum.inl p) ≠ exceptionalMap (Sum.inr q) := by
  intro h
  have hh := congrArg (fun f : automorphisms 3 => f.val (Sum.inl 0)) h
  change lift p (Sum.inl 0) = (flip * lift q) (Sum.inl 0) at hh
  rw [Equiv.Perm.mul_apply, lift_apply_left, lift_apply_left, flip_left] at hh
  cases hh

noncomputable def exceptionalEquiv :
    (Equiv.Perm (Fin 3) ⊕ Equiv.Perm (Fin 3)) ≃ automorphisms 3 :=
  Equiv.ofBijective exceptionalMap (by
    constructor
    · intro p q h
      cases p with
      | inl p =>
        cases q with
        | inl q => exact congrArg Sum.inl (asAut_injective h)
        | inr q => exact (exceptional_separate p q h).elim
      | inr p =>
        cases q with
        | inl q => exact (exceptional_separate q p h.symm).elim
        | inr q =>
          have hh : flip * lift p = flip * lift q := congrArg Subtype.val h
          exact congrArg Sum.inr (lift_injective (mul_left_cancel hh))
    · rintro ⟨f, hf⟩
      rcases exceptional_cases f hf with ⟨p, hp⟩ | ⟨p, hp⟩
      · exact ⟨Sum.inl p, Subtype.ext hp⟩
      · exact ⟨Sum.inr p, Subtype.ext hp⟩)

end SubdivisionProof

open SubdivisionProof

theorem OMA.solution : type_of% @OMA.S_mo_177927.main := by
  refine ⟨fun _ hn => aut_eq_closure hn, ⟨flip, ?_, flip_sq, exceptional_closure⟩, ?_⟩
  · intro i
    exact ⟨(opposite i).prop, flip_left i⟩
  · intro n
    by_cases hn : n = 3
    · subst n
      rw [← Nat.card_congr exceptionalEquiv, Nat.card_eq_fintype_card, Fintype.card_sum,
        Fintype.card_perm, Fintype.card_fin]
      decide
    · rw [if_neg hn, ← Nat.card_congr (ordinaryEquiv hn), Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin]

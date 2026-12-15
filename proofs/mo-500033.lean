import OMAStatements.S_mo_500033
import Mathlib.Data.List.Nodup

namespace OMA.S_mo_500033.Helper

private lemma add_zero (D : PreaddCat) {X Y : D.Obj} (f : D.Hom X Y) :
    D.add f (D.zero X Y) = f := by
  rw [D.add_comm, D.zero_add]

private def finSum (D : PreaddCat) {X Y : D.Obj} :
    ∀ {n : Nat}, (Fin n → D.Hom X Y) → D.Hom X Y
  | 0, _ => D.zero X Y
  | n + 1, f => D.add (finSum D (fun i => f i.castSucc)) (f (Fin.last n))

private lemma comp_finSum (D : PreaddCat) {X Y Z : D.Obj} (g : D.Hom Y Z) :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y),
      D.comp g (finSum D f) = finSum D (fun i => D.comp g (f i))
  | 0, _ => D.comp_zero g
  | n + 1, f => by
      simp only [finSum]
      rw [D.comp_add, comp_finSum D g (fun i => f i.castSucc)]

private lemma finSum_comp (D : PreaddCat) {X Y Z : D.Obj} (g : D.Hom X Y) :
    ∀ {n : Nat} (f : Fin n → D.Hom Y Z),
      D.comp (finSum D f) g = finSum D (fun i => D.comp (f i) g)
  | 0, _ => D.zero_comp g
  | n + 1, f => by
      simp only [finSum]
      rw [D.add_comp, finSum_comp D g (fun i => f i.castSucc)]

private lemma finSum_zero (D : PreaddCat) {X Y : D.Obj} :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y),
      (∀ i, f i = D.zero X Y) → finSum D f = D.zero X Y
  | 0, _, _ => rfl
  | n + 1, f, hf => by
      simp only [finSum]
      rw [finSum_zero D (fun i => f i.castSucc) (fun i => hf i.castSucc),
        hf (Fin.last n), D.zero_add]

private lemma finSum_eq_single (D : PreaddCat) {X Y : D.Obj} :
    ∀ {n : Nat} (f : Fin n → D.Hom X Y) (j : Fin n),
      (∀ i, i ≠ j → f i = D.zero X Y) → finSum D f = f j
  | 0, _, j, _ => Fin.elim0 j
  | n + 1, f, j, hf => by
      simp only [finSum]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hlt | heq
      · let j' : Fin n := ⟨j.val, hlt⟩
        have hj : j = j'.castSucc := Fin.ext rfl
        have hlast : f (Fin.last n) = D.zero X Y := by
          apply hf
          intro h
          have hv : n = j.val := congrArg Fin.val h
          omega
        rw [hj, hlast, add_zero]
        apply finSum_eq_single D (fun i => f i.castSucc) j'
        intro i hi
        apply hf
        intro h
        have hv : i.val = j.val := congrArg Fin.val h
        exact hi (Fin.ext hv)
      · have hj : j = Fin.last n := Fin.ext heq
        have hinit : finSum D (fun i => f i.castSucc) = D.zero X Y := by
          apply finSum_zero
          intro i
          apply hf
          intro h
          have hv : i.val = j.val := congrArg Fin.val h
          omega
        rw [hj, hinit, D.zero_add]

private lemma proj_normMap_inj (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l : List D.Obj) (i j : Fin l.length) :
    D.comp (D.comp (P.proj l j) (normMap D K P l)) (K.inj l i) = kronHom D l i j := by
  unfold normMap
  rw [P.proj_lift, K.desc_inj]

private lemma normMap_iso (D : PreaddCat) (K : FinCoprod D) (P : FinProd D) (l : List D.Obj) :
    ∃ inv : D.Hom (P.prod l) (K.coprod l),
      D.comp (normMap D K P l) inv = D.id (P.prod l) ∧
      D.comp inv (normMap D K P l) = D.id (K.coprod l) := by
  refine ⟨finSum D (fun k : Fin l.length => D.comp (K.inj l k) (P.proj l k)), ?_, ?_⟩
  · apply P.lift_uniq
    intro j
    rw [D.comp_id, D.comp_assoc, comp_finSum, finSum_eq_single D _ j]
    · rw [D.comp_assoc, proj_normMap_inj]
      simp [kronHom, D.id_comp]
    · intro k hkj
      rw [D.comp_assoc, proj_normMap_inj]
      simp only [kronHom, dif_neg hkj, D.zero_comp]
  · apply K.desc_uniq
    intro i
    rw [D.id_comp, ← D.comp_assoc, finSum_comp, finSum_eq_single D _ i]
    · rw [← D.comp_assoc, D.comp_assoc (P.proj l i), proj_normMap_inj]
      simp [kronHom, D.comp_id]
    · intro k hki
      rw [← D.comp_assoc, D.comp_assoc (P.proj l k), proj_normMap_inj]
      simp only [kronHom, dif_neg (Ne.symm hki), D.comp_zero]

private lemma prodMap_comp_normMap (D : PreaddCat) (K : FinCoprod D) (P : FinProd D)
    (l1 l2 : List D.Obj) (hlen : l1.length = l2.length)
    (φ : ∀ i : Fin l1.length, D.Hom (l1.get i) (l2.get ⟨i.val, hlen ▸ i.isLt⟩)) :
    D.comp (prodMap D P l1 l2 hlen φ) (normMap D K P l1) =
      D.comp (normMap D K P l2) (coprodMap D K l1 l2 hlen φ) := by
  apply P.lift_uniq
  intro j
  apply K.desc_uniq
  intro i
  rw [D.comp_assoc (P.proj l2 j), D.comp_assoc (P.proj l2 j)]
  unfold prodMap coprodMap
  rw [P.proj_lift, ← D.comp_assoc (φ _), ← D.comp_assoc (φ _), proj_normMap_inj]
  rw [← D.comp_assoc (D.comp (P.proj l2 j) (normMap D K P l2)),
    K.desc_inj, D.comp_assoc, proj_normMap_inj]
  have hstep : ∀ (a b : Fin l1.length),
      D.comp (φ b) (kronHom D l1 a b) =
        D.comp (kronHom D l2 ⟨a.val, hlen ▸ a.isLt⟩ ⟨b.val, hlen ▸ b.isLt⟩) (φ a) := by
    intro a b
    by_cases h : a = b
    · subst b
      simp [kronHom, D.comp_id, D.id_comp]
    · have h' : (⟨a.val, hlen ▸ a.isLt⟩ : Fin l2.length) ≠ ⟨b.val, hlen ▸ b.isLt⟩ := by
        intro heq
        have hv : a.val = b.val := congrArg (@Fin.val l2.length) heq
        exact h (Fin.ext hv)
      simp only [kronHom, dif_neg h, dif_neg h', D.comp_zero, D.zero_comp]
  exact hstep i ⟨j.val, hlen.symm ▸ j.isLt⟩

private lemma nodup_natAddFib (n : Nat) : (natAddFib n).Nodup := by
  unfold natAddFib
  apply List.Nodup.map _ List.nodup_range
  intro a b h
  exact (Prod.mk.inj h).1

private lemma mem_natAddFib (n : Nat) (p : Nat × Nat) :
    p ∈ natAddFib n ↔ p.1 + p.2 = n := by
  unfold natAddFib
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    dsimp
    omega
  · intro hp
    refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
    apply Prod.ext
    · rfl
    · dsimp
      omega

end OMA.S_mo_500033.Helper

open OMA.S_mo_500033 OMA.S_mo_500033.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_500033.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro M m D K F G H c
    refine ⟨fun u i => D.comp u (K.inj (dayFibObjs m D F G c) i),
      K.desc (dayFibObjs m D F G c) (H c), ?_, ?_⟩
    · intro u
      apply K.desc_uniq
      intro i
      exact K.desc_inj _ _ _ i
    · intro f
      funext i
      exact K.desc_inj _ _ _ i
  · intro M m D P F G H c
    refine ⟨fun u i => D.comp (P.proj (dayFibObjs m D F G c) i) u,
      P.lift (dayFibObjs m D F G c) (H c), ?_, ?_⟩
    · intro u
      apply P.lift_uniq
      intro i
      exact P.proj_lift _ _ _ i
    · intro f
      funext i
      exact P.proj_lift _ _ _ i
  · intro D P
    refine ⟨{
      coprod := P.prod
      inj := P.proj
      desc := P.lift
      desc_inj := P.proj_lift
      desc_uniq := P.lift_uniq
    }, rfl⟩
  · exact normMap_iso
  · intro M m D K P F1 F2 G1 G2 α β c
    exact prodMap_comp_normMap D.toPreaddCat K P _ _ _ _
  · intro D K P l
    exact prodMap_comp_normMap D.toPreaddCat K P _ _ _ _
  · intro M m D K P c
    exact normMap_iso D.toPreaddCat K P (dayUnitList m D c)
  · intro D K P l
    exact prodMap_comp_normMap D.toPreaddCat K P _ _ _ _
  · refine ⟨{
      decEq := inferInstance
      one := 0
      mul := Nat.add
      mul_assoc := Nat.add_assoc
      mul_comm := Nat.add_comm
      one_mul := Nat.zero_add
      fib := natAddFib
      nodup_fib := nodup_natAddFib
      mem_fib := mem_natAddFib
    }, rfl, rfl, rfl⟩

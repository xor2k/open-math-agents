import OMAStatements.S_mo_251385

open Order OMA.S_mo_251385

namespace OMA

variable {A B : Type*} [DistribLattice A] [Coframe B]

@[local simp] private lemma extend_bot (f : SupHom A B) :
    extend f (⊥ : WithBot A) = ⊥ := rfl

@[local simp] private lemma extend_coe (f : SupHom A B) (a : A) :
    extend f (a : WithBot A) = f a := rfl

private lemma extend_le {f g : SupHom A B} (h : f ≤ g) : extend f ≤ extend g := by
  intro x
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a => exact h a

private lemma extend_sup_apply (f g : SupHom A B) (x : WithBot A) :
    extend (f ⊔ g) x = extend f x ⊔ extend g x := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a => rfl

private lemma extend_parts (f : SupHom A B) {a : A} (p : Decomposition a) :
    extend f p.val.1 ⊔ extend f p.val.2 = f a := by
  rw [← map_sup, p.property, extend_coe]

private def decompositionValue (f g : SupHom A B) {a : A} (p : Decomposition a) : B :=
  extend f p.val.1 ⊔ extend g p.val.2

private lemma meetValue_le_part (f g : SupHom A B) {a : A} (p : Decomposition a) :
    meetValue f g a ≤ decompositionValue f g p :=
  iInf_le _ p

private def restrictDecomposition {a b : A} (hab : a ≤ b) (p : Decomposition b) :
    Decomposition a :=
  ⟨(p.val.1 ⊓ (a : WithBot A), p.val.2 ⊓ (a : WithBot A)), by
    change (p.val.1 ⊓ (a : WithBot A)) ⊔ (p.val.2 ⊓ (a : WithBot A)) = ↑a
    rw [← inf_sup_right, p.property, inf_eq_right.mpr (WithBot.coe_le_coe.mpr hab)]⟩

private lemma meetValue_sup (f g : SupHom A B) (a b : A) :
    meetValue f g (a ⊔ b) = meetValue f g a ⊔ meetValue f g b := by
  apply le_antisymm
  · -- Join a decomposition of `a` with one of `b` coordinatewise.
    change meetValue f g (a ⊔ b) ≤
      (⨅ p : Decomposition a, decompositionValue f g p) ⊔
        (⨅ q : Decomposition b, decompositionValue f g q)
    rw [iInf_sup_iInf]
    refine le_iInf fun ⟨p, q⟩ => ?_
    let r : Decomposition (a ⊔ b) :=
      ⟨(p.val.1 ⊔ q.val.1, p.val.2 ⊔ q.val.2), by
        change (p.val.1 ⊔ q.val.1) ⊔ (p.val.2 ⊔ q.val.2) = ↑(a ⊔ b)
        rw [sup_sup_sup_comm, p.property, q.property, WithBot.coe_sup]⟩
    calc
      meetValue f g (a ⊔ b) ≤ decompositionValue f g r := meetValue_le_part f g r
      _ = decompositionValue f g p ⊔ decompositionValue f g q := by
        simp only [decompositionValue, r, map_sup, sup_sup_sup_comm]
  · -- Meet each part with `a` and with `b` to split a decomposition of `a ⊔ b`.
    refine le_iInf fun p => ?_
    let pa := restrictDecomposition (a := a) le_sup_left p
    let pb := restrictDecomposition (a := b) le_sup_right p
    have split (x : WithBot A) (hx : x ≤ ↑(a ⊔ b)) :
        (x ⊓ (a : WithBot A)) ⊔ (x ⊓ (b : WithBot A)) = x := by
      rw [← inf_sup_left, ← WithBot.coe_sup, inf_eq_left.mpr hx]
    have h₁ : p.val.1 ≤ (↑(a ⊔ b) : WithBot A) := le_sup_left.trans p.property.le
    have h₂ : p.val.2 ≤ (↑(a ⊔ b) : WithBot A) := le_sup_right.trans p.property.le
    calc
      meetValue f g a ⊔ meetValue f g b ≤
          decompositionValue f g pa ⊔ decompositionValue f g pb :=
        sup_le_sup (meetValue_le_part f g pa) (meetValue_le_part f g pb)
      _ = decompositionValue f g p := by
        simp only [pa, pb, decompositionValue, restrictDecomposition]
        rw [sup_sup_sup_comm, ← map_sup, ← map_sup, split _ h₁, split _ h₂]

private def meetHom (f g : SupHom A B) : SupHom A B :=
  ⟨meetValue f g, meetValue_sup f g⟩

private lemma meetHom_isGreatest (f g : SupHom A B) :
    IsGreatest (Set.Iic f ∩ Set.Iic g) (meetHom f g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a
    change meetValue f g a ≤ f a
    let p : Decomposition a := ⟨(↑a, ⊥), sup_bot_eq _⟩
    simpa [p, decompositionValue] using meetValue_le_part f g p
  · intro a
    change meetValue f g a ≤ g a
    let p : Decomposition a := ⟨(⊥, ↑a), bot_sup_eq _⟩
    simpa [p, decompositionValue] using meetValue_le_part f g p
  · intro k hk a
    refine le_iInf fun p => ?_
    calc
      k a = extend k p.val.1 ⊔ extend k p.val.2 := (extend_parts k p).symm
      _ ≤ extend f p.val.1 ⊔ extend g p.val.2 :=
        sup_le_sup (extend_le hk.1 p.val.1) (extend_le hk.2 p.val.2)

private lemma sup_meetHom (f g h : SupHom A B) :
    h ⊔ meetHom f g = meetHom (h ⊔ f) (h ⊔ g) := by
  apply SupHom.ext
  intro a
  change h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
  simp only [meetValue, sup_iInf_eq]
  apply iInf_congr
  intro p
  rw [extend_sup_apply, extend_sup_apply, ← extend_parts h p, sup_sup_sup_comm]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  exact ⟨meetHom, fun _ _ _ => rfl, meetHom_isGreatest, sup_meetHom⟩

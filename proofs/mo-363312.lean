import OMAStatements.S_mo_363312
open OMA.S_mo_363312

namespace OMA.Mo363312

lemma push_id {p : ℕ} (t : Delta p) :
    push (OrderHom.id : OrdinalMap p p) t = t := by
  apply Subtype.ext
  funext j
  simp [push]

lemma push_comp {p q r : ℕ} (f : OrdinalMap p q) (g : OrdinalMap q r)
    (t : Delta p) : push g (push f t) = push (g.comp f) t := by
  classical
  apply Subtype.ext
  funext k
  change (∑ j, if g j = k then ∑ i, if f i = j then t.val i else 0 else 0) =
    ∑ i, if g (f i) = k then t.val i else 0
  calc
    _ = ∑ j : Fin (q + 1), ∑ i : Fin (p + 1),
          if g j = k then (if f i = j then t.val i else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : g j = k <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro j hj hji
        simp [Ne.symm hji]
      · simp

lemma continuous_push {p q : ℕ} (f : OrdinalMap p q) : Continuous (push f) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun t : Delta p => ∑ i, if f i = j then t.val i else 0)
  apply continuous_finsetSum
  intro i hi
  by_cases h : f i = j
  · simp only [if_pos h]
    exact (continuous_apply i).comp continuous_subtype_val
  · simp only [if_neg h]
    exact continuous_const

noncomputable def collapse (X : Space) : FreeCarrier X → FatCarrier X
  | ⟨_, q, ⟨b, _⟩, x, t⟩ => ⟨q, x, push b t⟩

def insert (X : Space) : FatCarrier X → FreeCarrier X
  | ⟨q, x, t⟩ => ⟨q, q, ⟨OrderHom.id, Function.surjective_id⟩, x, t⟩

noncomputable def forward (X : Space) : FreeReal X → Fat X :=
  Quot.lift (fun z => Quot.mk _ (collapse X z)) (by
    intro u v huv
    cases huv with
    | simplex g b hb c hc a ha h x t =>
      apply Eq.trans (Quot.sound (FatRel.face a ha x (push c t)))
      change Quot.mk (FatRel X) ⟨_, x, push a (push c t)⟩ =
        Quot.mk (FatRel X) ⟨_, x, push b (push g t)⟩
      rw [push_comp, push_comp, h])

def backward (X : Space) : Fat X → FreeReal X :=
  Quot.lift (fun z => Quot.mk _ (insert X z)) (by
    intro u v huv
    cases huv with
    | face a ha x t =>
      exact Quot.sound (FreeRel.simplex a OrderHom.id Function.surjective_id
        OrderHom.id Function.surjective_id a ha (OrderHom.ext _ _ rfl) x t))

lemma backward_forward (X : Space) (z : FreeReal X) : backward X (forward X z) = z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with ⟨p, q, ⟨b, hb⟩, x, t⟩
    change Quot.mk (FreeRel X) ⟨q, q, ⟨OrderHom.id, Function.surjective_id⟩,
      x, push b t⟩ = Quot.mk (FreeRel X) ⟨p, q, ⟨b, hb⟩, x, t⟩
    symm
    simpa only [X.ident] using
      (Quot.sound (FreeRel.simplex b OrderHom.id Function.surjective_id b hb
        OrderHom.id Function.injective_id (OrderHom.ext _ _ rfl) x t) :
        Quot.mk (FreeRel X) _ = Quot.mk (FreeRel X) _)

lemma forward_backward (X : Space) (z : Fat X) : forward X (backward X z) = z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with ⟨q, x, t⟩
    change Quot.mk (FatRel X) ⟨q, x, push OrderHom.id t⟩ =
      Quot.mk (FatRel X) ⟨q, x, t⟩
    rw [push_id]

lemma continuous_collapse (X : Space) : Continuous (collapse X) := by
  apply continuous_sigma
  intro p
  apply continuous_sigma
  intro q
  apply continuous_sigma
  intro b
  exact continuous_sigmaMk.comp (continuous_fst.prodMk ((continuous_push b.val).comp continuous_snd))

lemma continuous_insert (X : Space) : Continuous (insert X) := by
  apply continuous_sigma
  intro q
  change Continuous (fun z : X.X q × Delta q =>
    (⟨q, q, ⟨OrderHom.id, Function.surjective_id⟩, z⟩ : FreeCarrier X))
  exact continuous_sigmaMk.comp (continuous_sigmaMk.comp continuous_sigmaMk)

end OMA.Mo363312

open OMA.Mo363312

theorem OMA.solution : type_of% @OMA.S_mo_363312.main := by
  intro X
  refine ⟨{
    toFun := forward X
    invFun := backward X
    left_inv := backward_forward X
    right_inv := forward_backward X
    continuous_toFun := ?_
    continuous_invFun := ?_ }, ?_⟩
  · exact continuous_coinduced_dom.mpr (continuous_quot_mk.comp (continuous_collapse X))
  · exact continuous_coinduced_dom.mpr (continuous_quot_mk.comp (continuous_insert X))
  · intros
    rfl

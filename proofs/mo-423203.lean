import OMAStatements.S_mo_423203

open CategoryTheory CategoryTheory.Limits OMA.S_mo_423203
open scoped ZeroObject

namespace OMA_Helpers

variable {C D : Type 1} [Category.{0} C] [Abelian C] [Category.{0} D]
  {X Y Z : C}

lemma changeV {V W : C → Prop} (f : ∀ A, V A → W A) (p : Row C X)
    (h : valid V p) : valid W p := by
  induction p with
  | nil => trivial
  | snoc p d ih =>
    simp only [valid] at h ⊢
    exact ⟨ih h.1, f _ h.2.1, h.2.2⟩

lemma post (p : Row C X) (d : X ⟶ Y) (e : Y ⟶ Z) (h : fits p d) :
    fits p (d ≫ e) := by
  cases p with
  | nil => trivial
  | snoc p a =>
    simp only [fits] at h ⊢
    rw [← Category.assoc, h, zero_comp]

lemma cancel (p : Row C X) (d : X ⟶ Y) (e : Y ⟶ Z) [Mono e]
    (h : fits p (d ≫ e)) : fits p d := by
  cases p with
  | nil => trivial
  | snoc p a =>
    simp only [fits] at h ⊢
    rw [← cancel_mono e, Category.assoc, h, zero_comp]

lemma reduceRow {n : ℕ} (G : Geometry C D n) (m i : ℕ) (hi : i + m = n)
    (X : C) (p : Row C X) (hl : length p = m + 1) (hv : valid (G.V i) p) :
    ∃ K, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
  induction m generalizing i X with
  | zero =>
    simp only [Nat.add_zero] at hi
    subst i
    cases p with
    | nil => simp [length] at hl
    | snoc p d =>
      cases p with
      | snoc => simp [length] at hl
      | nil =>
        simp only [valid] at hv
        rw [show d = 0 from Subsingleton.elim _ _]
        exact ⟨_, hv.2.1, ⟨Iso.refl _⟩⟩
  | succ m ih =>
    cases p with
    | nil => simp [length] at hl
    | snoc p e =>
      cases p with
      | nil => simp [length] at hl
      | snoc p d =>
        have hall : valid (fun _ => True) ((p.snoc d).snoc e) :=
          changeV (fun _ _ => trivial) _ hv
        simp only [valid, fits] at hv
        obtain ⟨T, ht, hd, u, hu⟩ := G.coordinates i (by omega) X hv.2.1
        obtain ⟨a⟩ := G.add p d e u hd hall
        let f := biprod.desc e u
        have : Epi f := epi_of_epi_fac (show biprod.inr ≫ f = u by simp [f])
        let b := d ≫ (biprod.inl : _ ⟶ _ ⊞ T)
        have hb : b ≫ f = 0 := by simp [b, f, hv.2.2]
        let k := kernel.lift f b hb
        have hk : k ≫ kernel.ι f = b := kernel.lift_ι _ _ _
        have hp := changeV (G.next i) p hv.1.1
        have hf : fits p b := post p d _ hv.1.2.2
        have hnew : valid (fun _ => True) ((p.snoc b).snoc f) := by
          simp only [valid, fits]
          exact ⟨⟨changeV (fun _ _ => trivial) _ hp, trivial, hf⟩, trivial, hb⟩
        obtain ⟨c⟩ := G.truncate p b f k inferInstance hnew hk
        have hker := G.ker (i+1) _ _ f
          (G.sum _ _ _ (G.next i _ hv.1.2.1) ht) (G.next i _ hv.2.1) inferInstance
        have hvalid : valid (G.V (i+1)) (p.snoc k) := by
          rw [valid]
          exact ⟨hp, hker, cancel p k (kernel.ι f) (by rw [hk]; exact hf)⟩
        obtain ⟨K, hK, ⟨r⟩⟩ := ih (i+1) (by omega) _ (p.snoc k)
          (by simp only [length] at hl ⊢; omega) hvalid
        exact ⟨K, hK, ⟨a ≪≫ c ≪≫ r⟩⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct line X p hl hv
  obtain ⟨K, hK, ⟨r⟩⟩ := OMA_Helpers.reduceRow G n 0 (Nat.zero_add n) X p hl hv
  obtain ⟨l, ⟨s⟩⟩ := line K hK
  exact ⟨K, l, hK, ⟨r⟩, ⟨r ≪≫ s⟩⟩

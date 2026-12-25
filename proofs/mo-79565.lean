import OMAStatements.S_mo_79565
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_79565

lemma ms {α : Type} (A : SmallSupportSet α) (g h : Equiv.Perm α) (x : A.carrier) :
    A.action.smul (g * h) x = A.action.smul g (A.action.smul h x) := A.action.mul_smul g h x

/-- The orbit of the inclusion of `E`. -/
def orb {α : Type} (E : Set α) (hE : Cardinal.mk E < Cardinal.mk α) : SmallSupportSet α where
  carrier := {f : E → α // ∃ g : Equiv.Perm α, ∀ a, f a = g a}
  action :=
    { smul := fun g f => ⟨fun a => g (f.1 a), by
        obtain ⟨h, hh⟩ := f.2
        exact ⟨g * h, fun a => by simp [hh]⟩⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  supported := fun f => ⟨Set.range f.1, lt_of_le_of_lt Cardinal.mk_range_le hE, fun g hg =>
    Subtype.ext (funext fun a => hg _ ⟨a, rfl⟩)⟩

def orbCover {α : Type} [Nonempty α] (E : Set α) (hE : Cardinal.mk E < Cardinal.mk α) :
    Cover α (unitSet α) where
  domain := orb E hE
  proj := fun _ => PUnit.unit
  equivariant := fun _ _ => rfl
  surjective := fun _ => ⟨⟨fun a => a, 1, fun _ => rfl⟩, rfl⟩

lemma orb_lift {α : Type} (E : Set α) (hE : Cardinal.mk E < Cardinal.mk α)
    (B : SmallSupportSet α) (b : B.carrier)
    (hb : ∀ g : Equiv.Perm α, (∀ a ∈ E, g a = a) → B.action.smul g b = b) :
    ∃ s : (orb E hE).carrier → B.carrier, EquivariantMap (orb E hE) B s := by
  have key : ∀ g h : Equiv.Perm α, (∀ a : E, g a = h a) →
      B.action.smul g b = B.action.smul h b := by
    intro g h hgh
    have h1 := hb (h⁻¹ * g) (fun a ha => by
      have := hgh ⟨a, ha⟩
      simp only at this
      simp [this])
    have h2 := ms B h (h⁻¹ * g) b
    rw [h1, mul_inv_cancel_left] at h2
    exact h2
  refine ⟨fun f => B.action.smul f.2.choose b, fun g f => ?_⟩
  rw [← ms]
  apply key
  intro a
  rw [← ((orb E hE).action.smul g f).2.choose_spec a, Equiv.Perm.mul_apply, ← f.2.choose_spec a]
  rfl

/-- `S` times the embeddings of `X`. -/
def prodSet {α : Type} (hinf : Cardinal.aleph0 ≤ Cardinal.mk α) (S : SmallSupportSet α)
    (X : Type) (hX : Cardinal.mk X < Cardinal.mk α) : SmallSupportSet α where
  carrier := S.carrier × (X ↪ α)
  action :=
    { smul := fun g p => (S.action.smul g p.1, p.2.trans g.toEmbedding)
      one_smul := fun p => Prod.ext (S.action.one_smul p.1) rfl
      mul_smul := fun g h p => Prod.ext (S.action.mul_smul g h p.1) rfl }
  supported := fun p => by
    obtain ⟨E, hE, h⟩ := S.supported p.1
    refine ⟨E ∪ Set.range p.2, lt_of_le_of_lt (Cardinal.mk_union_le _ _)
      (Cardinal.add_lt_of_lt hinf hE (lt_of_le_of_lt Cardinal.mk_range_le hX)), fun g hg => ?_⟩
    exact Prod.ext (h g fun a ha => hg a (Or.inl ha))
      (Function.Embedding.ext fun x => hg _ (Or.inr ⟨x, rfl⟩))

theorem part1 (α : Type) (hα : IsRegularStrongLimit α) (S : SmallSupportSet α)
    (hS : Nonempty S.carrier) (I : Type) (C : I → Cover α S)
    (hI : Cardinal.mk I < Cardinal.mk α) : ¬ IsWISC S C := by
  classical
  obtain ⟨hinf, hreg, hlim⟩ := hα
  have hinf' := Cardinal.aleph0_le_mk α
  obtain ⟨s0⟩ := hS
  choose x hx using fun i => (C i).surjective s0
  choose E hE hEs using fun i => (C i).domain.supported (x i)
  have hU := hreg I E hI hE
  have hX := hlim _ hU
  obtain ⟨f0⟩ := Cardinal.le_def _ _ |>.mp hX.le
  intro hW
  let B : Cover α S :=
    { domain := prodSet hinf' S (Set (⋃ i, E i)) hX
      proj := Prod.fst
      equivariant := fun _ _ => rfl
      surjective := fun y => ⟨(y, f0), rfl⟩ }
  obtain ⟨i, s, hs, -⟩ := hW B
  have hfix : ∀ g : Equiv.Perm α, (∀ a ∈ ⋃ i, E i, g a = a) →
      ∀ t, g ((s (x i)).2 t) = (s (x i)).2 t := by
    intro g hg t
    have h1 := hs g (x i)
    rw [hEs i g fun a ha => hg a (Set.mem_iUnion.2 ⟨i, ha⟩)] at h1
    exact (DFunLike.congr_fun (congrArg Prod.snd h1) t).symm
  have hmem : ∀ t, (s (x i)).2 t ∈ ⋃ i, E i := by
    intro t
    by_contra hn
    have hlt : Cardinal.mk (insert ((s (x i)).2 t) (⋃ i, E i) : Set α) < Cardinal.mk α :=
      lt_of_le_of_lt Cardinal.mk_insert_le
        (Cardinal.add_lt_of_lt hinf' hU (lt_of_lt_of_le Cardinal.one_lt_aleph0 hinf'))
    have hne : ∃ b, b ∉ insert ((s (x i)).2 t) (⋃ i, E i) := by
      by_contra hc
      push Not at hc
      rw [Set.eq_univ_of_forall hc, Cardinal.mk_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨b, hb⟩ := hne
    rw [Set.mem_insert_iff, not_or] at hb
    have := hfix (Equiv.swap ((s (x i)).2 t) b) (fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hn (h ▸ ha)) (fun h => hb.2 (h ▸ ha))) t
    rw [Equiv.swap_apply_left] at this
    exact hb.1 this
  exact Function.cantor_injective (fun t => (⟨(s (x i)).2 t, hmem t⟩ : ↥(⋃ i, E i)))
    (fun a b h => (s (x i)).2.injective (congrArg Subtype.val h))

lemma natReg : IsRegularStrongLimit ℕ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro I E hI hE
    rw [Cardinal.mk_nat] at *
    have := Cardinal.lt_aleph0_iff_finite.1 hI
    simp only [Cardinal.mk_nat, Cardinal.lt_aleph0_iff_set_finite] at hE ⊢
    exact Set.finite_iUnion hE
  · intro S hS
    rw [Cardinal.mk_nat] at *
    have := Cardinal.lt_aleph0_iff_finite.1 hS
    exact Cardinal.lt_aleph0_iff_finite.2 inferInstance

lemma finLt (F : Finset ℕ) : Cardinal.mk (F : Set ℕ) < Cardinal.mk ℕ := by
  rw [Cardinal.mk_nat]
  exact Cardinal.lt_aleph0_iff_set_finite.2 F.finite_toSet

end OMA_Helpers

open OMA.S_mo_79565 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_79565.main := by
  refine ⟨part1, ?_, natReg, ?_⟩
  · intro α _
    refine ⟨fun E => orbCover E.1 E.2, fun B => ?_⟩
    obtain ⟨b, -⟩ := B.surjective PUnit.unit
    obtain ⟨E, hE, hb⟩ := B.domain.supported b
    obtain ⟨s, hs⟩ := orb_lift E hE B.domain b hb
    exact ⟨⟨E, hE⟩, s, hs, fun _ => rfl⟩
  · refine ⟨fun F => orbCover (F : Set ℕ) (finLt F), fun B => ?_⟩
    obtain ⟨b, -⟩ := B.surjective PUnit.unit
    obtain ⟨E, hE, hb⟩ := B.domain.supported b
    have hf : E.Finite := by
      rwa [Cardinal.mk_nat, Cardinal.lt_aleph0_iff_set_finite] at hE
    obtain ⟨s, hs⟩ := orb_lift (hf.toFinset : Set ℕ) (finLt _) B.domain b
      (fun g hg => hb g fun a ha => hg a (by simpa using ha))
    exact ⟨hf.toFinset, s, hs, fun _ => rfl⟩

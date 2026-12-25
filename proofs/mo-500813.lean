import OMAStatements.S_mo_500813
import Mathlib

namespace OMA_H_O
open Cardinal

lemma choice {ι T : Type} (S : ι → Set T) (h : ∀ i, #ι ≤ #(S i)) :
    ∃ g : ι → T, Function.Injective g ∧ ∀ i, g i ∈ S i := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.ord_eq ι
  have hlt : ∀ i, #{j // r j i} < #ι := by
    intro i
    have h1 := Cardinal.card_typein_lt i hr
    exact h1
  have ex : ∀ (i : ι) (ih : ∀ j, r j i → T), ∃ s, s ∈ S i ∧ ∀ j (hj : r j i), s ≠ ih j hj := by
    intro i ih
    by_contra hcon
    push_neg at hcon
    have hsub : S i ⊆ Set.range (fun j : {j // r j i} => ih j.1 j.2) := by
      intro s hs
      obtain ⟨j, hj, e⟩ := hcon s hs
      exact ⟨⟨j, hj⟩, e.symm⟩
    have := ((h i).trans (Cardinal.mk_le_mk_of_subset hsub)).trans Cardinal.mk_range_le
    exact absurd (hlt i) (not_lt.mpr this)
  have wf : WellFounded r := wo.wf
  let g : ι → T := wf.fix (fun i ih => (ex i ih).choose)
  have hg : ∀ i, g i ∈ S i ∧ ∀ j, r j i → g i ≠ g j := by
    intro i
    have e : g i = (ex i (fun j _ => g j)).choose := wf.fix_eq _ i
    rw [e]
    exact (ex i (fun j _ => g j)).choose_spec
  refine ⟨g, ?_, fun i => (hg i).1⟩
  intro i j hij
  rcases trichotomous_of r i j with h1 | h1 | h1
  · exact absurd hij.symm ((hg j).2 i h1)
  · exact h1
  · exact absurd hij ((hg i).2 j h1)

lemma many {α : Type} [Infinite α] (A : Set α) (hA : #A = #α) :
    #(ℕ → α) ≤ #{s : Set α | s ⊆ A ∧ s.Countable ∧ s.Infinite} := by
  have h1 : #(ℕ × α) = #A := by
    rw [hA, Cardinal.mk_prod]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp h1
  have inj : ∀ g : ℕ → α, Function.Injective (fun n => (e (n, g n) : α)) := by
    intro g n m h
    have := e.injective (Subtype.val_injective h)
    exact (Prod.mk.inj this).1
  refine Cardinal.mk_le_of_injective
    (f := fun g : ℕ → α => ⟨Set.range (fun n => (e (n, g n) : α)), ?_, ?_, ?_⟩) ?_
  · rintro _ ⟨n, rfl⟩
    exact (e (n, g n)).2
  · exact Set.countable_range _
  · exact Set.infinite_range_of_injective (inj g)
  · intro g k h
    have h2 : Set.range (fun n => (e (n, g n) : α)) = Set.range (fun n => (e (n, k n) : α)) :=
      congrArg Subtype.val h
    funext n
    have h3 : (e (n, g n) : α) ∈ Set.range (fun n => (e (n, k n) : α)) := h2 ▸ ⟨n, rfl⟩
    obtain ⟨m, hm⟩ := h3
    have h4 := Prod.mk.inj (e.injective (Subtype.val_injective hm))
    obtain ⟨h5, h6⟩ := h4
    subst h5
    exact h6.symm

lemma part1 (α : Type) [Infinite α] (h : #(Set α) ≤ #(ℕ → α)) :
      ∃ f : Set α → α, ∀ A : Set α, #A = #α → ∀ ξ : α,
        ∃ s : Set α, s ⊆ A ∧ s.Countable ∧ s.Infinite ∧ f s = ξ := by
  classical
  have hι : #({A : Set α // #A = #α} × α) ≤ #(ℕ → α) := by
    refine le_trans ?_ h
    have h1 : #({A : Set α // #A = #α} × α) ≤ #(Set α × α) :=
      Cardinal.mk_le_of_injective (f := Prod.map Subtype.val id)
        (Subtype.val_injective.prodMap Function.injective_id)
    refine h1.trans ?_
    have h2 : #α ≤ #(Set α) := Cardinal.mk_le_of_injective (f := fun a => ({a} : Set α))
      Set.singleton_injective
    have h3 : #(Set α × α) = #(Set α) * #α := by simp [Cardinal.mk_prod]
    rw [h3]
    calc #(Set α) * #α ≤ #(Set α) * #(Set α) := mul_le_mul' le_rfl h2
      _ = #(Set α) := Cardinal.mul_eq_self ((Cardinal.aleph0_le_mk α).trans h2)
  obtain ⟨g, gi, hg⟩ := choice
    (fun p : {A : Set α // #A = #α} × α => {s : Set α | s ⊆ p.1.1 ∧ s.Countable ∧ s.Infinite})
    (fun p => hι.trans (many p.1.1 p.1.2))
  refine ⟨Function.extend g Prod.snd (fun _ => Classical.arbitrary α), fun A hA ξ => ?_⟩
  obtain ⟨a, b, c⟩ := hg (⟨A, hA⟩, ξ)
  exact ⟨g (⟨A, hA⟩, ξ), a, b, c, gi.extend_apply _ _ _⟩

lemma part2 (α : Type) (B : ℕ → Set α) (hB : (⋃ n, B n) = Set.univ)
      (h : ∀ n, #(Set (B n)) ≤ #α) : #(Set α) ≤ #(ℕ → α) := by
  have e : ∀ n, Nonempty (Set (B n) ↪ α) := fun n => h n
  replace e := fun n => (e n).some
  refine Cardinal.mk_le_of_injective
    (f := fun (s : Set α) n => e n ((Subtype.val : B n → α) ⁻¹' s)) ?_
  intro s t hst
  ext x
  have hx : x ∈ ⋃ n, B n := hB ▸ Set.mem_univ x
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  have h1 := (e n).injective (congrFun hst n)
  exact Set.ext_iff.mp h1 ⟨x, hn⟩

def T : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (T n)

lemma part3 : ∃ (α : Type) (B : ℕ → Set α), Infinite α ∧ (⋃ n, B n) = Set.univ ∧
      ∀ n, #(Set (B n)) ≤ #α := by
  refine ⟨Σ n, T n, fun n => {x | x.1 = n}, ?_, ?_, ?_⟩
  · exact Infinite.of_injective (fun k : ℕ => (⟨0, k⟩ : Σ n, T n))
      (fun a b h => sigma_mk_injective (β := T) h)
  · ext x
    simp
  · intro n
    have hinj : Function.Injective (fun (s : Set {x : Σ n, T n | x.1 = n}) =>
        (⟨n + 1, ({t : T n | (⟨⟨n, t⟩, rfl⟩ : {x : Σ n, T n | x.1 = n}) ∈ s} : Set (T n))⟩ :
          Σ n, T n)) := by
      intro s t h
      have h1 : ({u : T n | (⟨⟨n, u⟩, rfl⟩ : {x : Σ n, T n | x.1 = n}) ∈ s} : Set (T n)) =
        {u : T n | (⟨⟨n, u⟩, rfl⟩ : {x : Σ n, T n | x.1 = n}) ∈ t} := sigma_mk_injective (β := T) h
      ext ⟨⟨m, u⟩, hm⟩
      have hm' : m = n := hm
      subst hm'
      exact Set.ext_iff.mp h1 u
    exact Cardinal.mk_le_of_injective hinj

end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_500813.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ h
    exact OMA_H_O.part1 α h
  · exact OMA_H_O.part2
  · exact OMA_H_O.part3

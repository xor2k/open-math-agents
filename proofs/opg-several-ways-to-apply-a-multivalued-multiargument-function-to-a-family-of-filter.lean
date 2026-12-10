import OMAStatements.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter
import Mathlib

namespace OMA_Helpers
open OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter
open Filter

lemma app_ne_bot {α : Type} (f : α → Unit → Prop) (F G : Filter α) (hGF : G ≤ F)
    (hG : G.NeBot) (hf : ∀ᶠ x in G, f x ()) : applyFuncoid f F ≠ ⊥ := by
  have h : (⊤ : Filter Unit) ≤ applyFuncoid f F := by
    unfold applyFuncoid
    refine le_iInf₂ fun S hS => ?_
    have hS' : S ∈ G := hGF hS
    have hm : S ∩ {x | f x ()} ∈ G := inter_mem hS' hf
    obtain ⟨x, hx1, hx2⟩ := hG.nonempty_of_mem hm
    have : relImage f S = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨x, hx1, by cases y; exact hx2⟩
    rw [this]
    simp
  exact (Filter.NeBot.mono (inferInstance : (⊤ : Filter Unit).NeBot) h).ne

def fA : (ℕ → Bool) → Unit → Prop := fun x _ => ∃ i, x i = false
def XA : ℕ → Filter Bool := fun _ => principal {true}
def xs : ℕ → (ℕ → Bool) := fun n i => decide (i ≠ n)

def fB : (Bool → ℕ) → Unit → Prop := fun x _ => x true ≤ x false
def XB : Bool → Filter ℕ := fun _ => atTop
def cB : ℕ → (Bool → ℕ) := fun n _ => n
def Fset : Set (Bool → ℕ) := {x | x false < x true}

lemma item2A : item2 fA XA ≠ ⊥ := by
  refine app_ne_bot fA _ (map xs cofinite) ?_ inferInstance ?_
  · refine le_iInf fun m => le_iInf fun A => le_iInf fun hA => le_principal_iff.2 ?_
    rw [Filter.mem_map]
    filter_upwards [m.eventually_cofinite_notMem] with n hn
    show ∀ i ∈ m, xs n i ∈ A i
    intro i hi
    have hA' : ({true} : Set Bool) ⊆ A i := Filter.mem_principal.1 (hA i hi)
    apply hA'
    have : i ≠ n := by
      rintro rfl
      exact hn hi
    simpa [xs] using this
  · exact Filter.eventually_map.2 (Filter.Eventually.of_forall fun n => ⟨n, by simp [xs]⟩)

lemma item1A : item1 fA XA = ⊥ := by
  apply le_bot_iff.1
  unfold item1 applyFuncoid
  have hS : (Set.univ.pi (fun _ : ℕ => ({true} : Set Bool))) ∈ reloidalProd XA := by
    rw [← Filter.le_principal_iff]
    exact iInf₂_le (fun _ : ℕ => ({true} : Set Bool)) (fun i => Filter.mem_principal_self _)
  refine le_trans (iInf₂_le _ hS) ?_
  have : relImage fA (Set.univ.pi fun _ : ℕ => ({true} : Set Bool)) = ∅ := by
    ext y
    simp only [relImage, fA, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, i, hi⟩
    have := hx i (Set.mem_univ i)
    simp_all
  rw [this]
  simp

lemma item1B : item1 fB XB ≠ ⊥ := by
  refine app_ne_bot fB _ (map cB atTop) ?_ inferInstance ?_
  · refine le_iInf fun A => le_iInf fun hA => le_principal_iff.2 ?_
    rw [Filter.mem_map]
    have h : ∀ i, ∀ᶠ n in atTop, n ∈ A i := fun i => (hA i : A i ∈ atTop)
    filter_upwards [Filter.eventually_all.2 h] with n hn
    simpa [cB, Set.mem_pi] using hn
  · exact Filter.eventually_map.2 (Filter.Eventually.of_forall fun n => le_refl n)

lemma item2B : item2 fB XB ≠ ⊥ := by
  refine app_ne_bot fB _ (map cB atTop) ?_ inferInstance ?_
  · refine le_iInf fun m => le_iInf fun A => le_iInf fun hA => le_principal_iff.2 ?_
    rw [Filter.mem_map]
    have h : ∀ i ∈ m, ∀ᶠ n in atTop, n ∈ A i := fun i hi => (hA i hi : A i ∈ atTop)
    filter_upwards [(Filter.eventually_all_finset m).2 h] with n hn
    show ∀ i ∈ m, n ∈ A i
    exact hn
  · exact Filter.eventually_map.2 (Filter.Eventually.of_forall fun n => le_refl n)

lemma item3B : item3 fB XB = ⊥ := by
  have hF : Fset ∈ upFCDStaroidProd XB := by
    intro L hL A hA
    have hfreq : ∀ i N, ∃ n, N ≤ n ∧ n ∈ A i := by
      intro i N
      have hm : Set.Ici N ∩ A i ∈ XB i ⊓ L i :=
        Filter.inter_mem_inf (Filter.mem_atTop N) (hA i)
      obtain ⟨n, hn1, hn2⟩ := (hL i).nonempty_of_mem hm
      exact ⟨n, hn1, hn2⟩
    obtain ⟨n0, -, h0⟩ := hfreq false 0
    obtain ⟨n1, h1, h1'⟩ := hfreq true (n0 + 1)
    refine ⟨fun b => if b then n1 else n0, ?_, ?_⟩
    · refine Set.mem_univ_pi.2 fun i => ?_
      cases i
      · simpa using h0
      · simpa using h1'
    · show n0 < n1
      exact h1
  apply le_bot_iff.1
  unfold item3
  refine le_trans (iInf₂_le Fset hF) ?_
  have : relImage fB Fset = ∅ := by
    ext y
    simp only [relImage, fB, Fset, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, hle⟩
    exact absurd hx (not_lt.2 hle)
  rw [this]
  simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := h ℕ (fun _ => Bool) Unit OMA_Helpers.fA OMA_Helpers.XA
    apply OMA_Helpers.item2A
    rw [← h1]
    exact OMA_Helpers.item1A
  · intro h
    have h1 := h Bool (fun _ => ℕ) Unit OMA_Helpers.fB OMA_Helpers.XB
    apply OMA_Helpers.item1B
    rw [h1]
    exact OMA_Helpers.item3B
  · intro h
    have h1 := h Bool (fun _ => ℕ) Unit OMA_Helpers.fB OMA_Helpers.XB
    apply OMA_Helpers.item2B
    rw [h1]
    exact OMA_Helpers.item3B

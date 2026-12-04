import OMAStatements.S_mo_405000

open OMA.S_mo_405000
open Set

lemma mo405000_closed_p : ClosedInf P := by
  classical
  intro f hf
  have hex : ∃ x : Bool, ∀ n : ℕ, x ∈ (f n).1 := by
    by_cases h : ∀ n : ℕ, true ∈ (f n).1
    · exact ⟨true, h⟩
    · push Not at h
      obtain ⟨m, hm⟩ := h
      refine ⟨false, ?_⟩
      intro n
      obtain ⟨x, hx⟩ := (f (max m n)).2
      have hxm : x ∈ (f m).1 := hf (le_max_left m n) hx
      have hxn : x ∈ (f n).1 := hf (le_max_right m n) hx
      cases x
      · exact hxn
      · exact (hm hxm).elim
  obtain ⟨x, hx⟩ := hex
  refine ⟨⟨{y : Bool | ∀ n : ℕ, y ∈ (f n).1}, ⟨x, hx⟩⟩, ?_⟩
  constructor
  · rintro _ ⟨n, rfl⟩
    intro y hy
    exact hy n
  · intro p hp y hy n
    exact hp (mem_range_self n) hy

lemma mo405000_atoms_closed {X : Type} (s : Set X) : ClosedInf (Atoms s) := by
  intro f hf
  have heq (n : ℕ) : f n = f 0 := by
    have hle : (f n).1 ⊆ (f 0).1 := hf (Nat.zero_le n)
    obtain ⟨x, _, hx⟩ := (f n).2
    obtain ⟨y, _, hy⟩ := (f 0).2
    have hxy : x = y := by
      apply mem_singleton_iff.mp
      rw [← hy]
      exact hle (hx.symm ▸ mem_singleton x)
    exact Subtype.ext (hx.trans (hxy ▸ hy.symm))
  refine ⟨f 0, ?_⟩
  constructor
  · rintro _ ⟨n, rfl⟩
    rw [heq n]
  · intro p hp
    exact hp (mem_range_self 0)

lemma mo405000_pref_surjective (n : ℕ) : Function.Surjective (pref n) := by
  intro a
  refine ⟨⟨fun k => if h : k < n then a ⟨k, h⟩ else false, ?_⟩, ?_⟩
  · exact ⟨n, fun k hk => dif_neg (not_lt_of_ge hk)⟩
  · funext i
    exact dif_pos i.isLt

theorem OMA.solution : type_of% @OMA.S_mo_405000.main := by
  classical
  refine ⟨mo405000_closed_p, mo405000_atoms_closed _, ?_, ?_, ?_, ?_, ?_⟩
  · intro I p
    exact ⟨fun i => Classical.choose (p i).2, fun i => Classical.choose_spec (p i).2⟩
  · intro n s t hst
    ext a
    obtain ⟨x, rfl⟩ := mo405000_pref_surjective n a
    change x ∈ stage n s ↔ x ∈ stage n t
    rw [hst]
  · intro m n h s
    rfl
  · intro n a
    dsimp only
    refine ⟨mo405000_atoms_closed _, ?_⟩
    intro t ht htc
    obtain ⟨x, hx⟩ := ht
    exact ⟨⟨{x}, x, htc hx, rfl⟩, singleton_subset_iff.mpr hx⟩
  · rintro ⟨F, hFinj, hF⟩
    let a : ℕ → Bool := fun _ => true
    have hEmpty : F {a} = (∅ : Set EZ) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨N, hN⟩ := x.2
      let s : Set (Fin (N + 1) → Bool) := {fun _ => true}
      have hsub : {a} ⊆ (fun (y : ℕ → Bool) (i : Fin (N + 1)) => y i) ⁻¹' s := by
        intro y hy
        have hya : y = a := mem_singleton_iff.mp hy
        subst y
        exact mem_singleton _
      have hle : F {a} ⊆ F ((fun (y : ℕ → Bool) (i : Fin (N + 1)) => y i) ⁻¹' s) := by
        exact (inf_eq_left.mp ((map_inf F _ _).symm.trans (congrArg F (inf_eq_left.mpr hsub))))
      have hmem := hle hx
      rw [hF] at hmem
      change pref (N + 1) x ∈ s at hmem
      have heq : pref (N + 1) x = (fun _ => true) := mem_singleton_iff.mp hmem
      have htrue : x.1 N = true := congrFun heq ⟨N, Nat.lt_succ_self N⟩
      rw [hN N le_rfl] at htrue
      cases htrue
    have hbot : F (∅ : Set (ℕ → Bool)) = (∅ : Set EZ) := map_bot F
    have ha := hFinj (hEmpty.trans hbot.symm)
    have hamem : a ∈ (∅ : Set (ℕ → Bool)) := ha ▸ mem_singleton a
    exact hamem

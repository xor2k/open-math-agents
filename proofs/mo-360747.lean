import OMAStatements.S_mo_360747

open OMA.S_mo_360747
open scoped BigOperators

private theorem bounds_iff_product (a c : Bool) (z : ℝ) :
    (0 ≤ z ∧ z ≤ bit a ∧ z ≤ bit c ∧ bit a + bit c - 1 ≤ z) ↔
      z = bit a * bit c := by
  constructor
  · rintro ⟨h0, ha, hc, hlower⟩
    cases a <;> cases c <;> norm_num [bit] at * <;> linarith
  · rintro rfl
    cases a <;> cases c <;> norm_num [bit]

private theorem sum_filter_bit {α : Type*} (s : Finset α) (b : α → Bool) (g : α → ℝ) :
    (∑ e ∈ s.filter (fun e => b e = true), g e) =
      ∑ e ∈ s, g e * bit (b e) := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  cases b e <;> simp [bit]

theorem OMA.solution : type_of% @OMA.S_mo_360747.main := by
  intro L R _ _ E w p b v
  let M := E.filter fun e => b e = true
  have hmatching :
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) ↔
        (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) →
          bit (b e) + bit (b f) ≤ 1) := by
    constructor
    · intro hm e he f hf hne hinc
      by_cases hbe : b e = true <;> by_cases hbf : b f = true
      · have h := hm e (Finset.mem_filter.mpr ⟨he, hbe⟩)
          f (Finset.mem_filter.mpr ⟨hf, hbf⟩) hne
        exact (hinc.elim h.1 h.2).elim
      all_goals norm_num [bit, hbe, hbf]
    · intro hm e he f hf hne
      obtain ⟨heE, hbe⟩ := Finset.mem_filter.mp he
      obtain ⟨hfE, hbf⟩ := Finset.mem_filter.mp hf
      have hnonincident : ¬ (e.1 = f.1 ∨ e.2 = f.2) := by
        intro hinc
        have h := hm e heE f hfE hne hinc
        norm_num [bit, hbe, hbf] at h
      exact ⟨fun h => hnonincident (Or.inl h), fun h => hnonincident (Or.inr h)⟩
  have hobjective (y : (L × R) → (L × R) → ℝ)
      (hy : ∀ e ∈ E, ∀ f ∈ E.erase e, y e f = bit (b e) * bit (b f)) :
      (∑ e ∈ M, w e) + (∑ e ∈ M, ∑ f ∈ M.erase e, p e f) =
        (∑ e ∈ E, w e * bit (b e)) + (∑ e ∈ E, ∑ f ∈ E.erase e, p e f * y e f) := by
    rw [sum_filter_bit E b w]
    congr 1
    calc
      _ = ∑ e ∈ E, (∑ f ∈ M.erase e, p e f) * bit (b e) :=
        sum_filter_bit E b (fun e => ∑ f ∈ M.erase e, p e f)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        rw [show M.erase e = (E.erase e).filter (fun f => b f = true) from
          (Finset.filter_erase _ _ _).symm, sum_filter_bit, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f hf
        rw [hy e he f hf]
        ac_rfl
  constructor
  · rintro ⟨hm, hv⟩
    refine ⟨hmatching.mp hm, (fun e f => bit (b e) * bit (b f)), ?_, ?_⟩
    · intro e he f hf
      exact (bounds_iff_product _ _ _).mpr rfl
    · exact hv.trans (hobjective _ (fun _ _ _ _ => rfl))
  · rintro ⟨hm, y, hy, hv⟩
    refine ⟨hmatching.mpr hm, hv.trans (hobjective y ?_).symm⟩
    intro e he f hf
    exact (bounds_iff_product _ _ _).mp (hy e he f hf)

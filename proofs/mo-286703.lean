import OMAStatements.S_mo_286703

open OMA.S_mo_286703

namespace OMA_Helpers

abbrev H := lp (fun _ : ℕ => ℝ) 2

theorem infH : ¬ FiniteDimensional ℝ H := by
  intro h
  let f : H →ₗ[ℝ] (ℕ → ℝ) := ⟨⟨fun x => x, by intros; rfl⟩, by intros; rfl⟩
  have hi : LinearIndependent ℝ (fun i : ℕ => (lp.single 2 i 1 : H)) := by
    apply LinearIndependent.of_comp f
    exact Pi.linearIndependent_single_one ℕ ℝ
  have := hi.finite_of_isNoetherian
  exact not_finite ℕ

noncomputable def data (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Ioc 1 2)
    (hd : ∀ a ∈ Set.Ioc (1 : ℝ) 2, a ∈ closure (Set.range p)) : LpSumData H where
  p := p
  p_mem := hp
  p_dense := hd
  coord := {
    toFun := fun x n i => if i = 0 then x n else 0
    map_add' := by intros; ext n i; by_cases hi : i = 0 <;> simp [hi]
    map_smul' := by intros; ext n i; by_cases hi : i = 0 <;> simp [hi] }
  coord_injective := by
    intro x y h
    ext n
    exact congrFun (congrFun h n) 0
  norm_formula := by
    intro x
    have e := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    norm_num at e
    rw [e]
    apply tsum_congr
    intro n
    have hn : p n ≠ 0 := ne_of_gt (lt_trans zero_lt_one (hp n).1)
    simp [compNorm, Fin.sum_univ_two, Real.zero_rpow hn,
      Real.rpow_rpow_inv (abs_nonneg (x n)) hn]

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286703.main) := by
  intro h
  have : Nonempty (Set.Ioo (1 : ℝ) 2) := ⟨⟨3/2, by constructor <;> norm_num⟩⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Set.Ioo (1 : ℝ) 2)
  let p : ℕ → ℝ := fun n => u n
  have hp : ∀ n, p n ∈ Set.Ioc 1 2 :=
    fun n => ⟨(u n).property.1, (u n).property.2.le⟩
  have hd : Set.Ioo (1 : ℝ) 2 ⊆ closure (Set.range p) := by
    intro a ha
    have hh := image_closure_subset_closure_image continuous_subtype_val
      (s := Set.range u) (Set.mem_image_of_mem Subtype.val (hu ⟨a, ha⟩))
    rw [← Set.range_comp] at hh
    exact hh
  have hc := closure_minimal hd isClosed_closure
  rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)] at hc
  let q : ℕ → ℝ := fun n => if n < 3 then 2 else p (n - 3)
  have hq : ∀ n, q n ∈ Set.Ioc 1 2 := by
    intro n
    unfold q
    split
    · constructor <;> norm_num
    · apply hp
  have hr : Set.range p ⊆ Set.range q := by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 3, by simp [q]⟩
  apply (h (X := H) (Y := H) ?_).2 ⟨LinearIsometryEquiv.refl ℝ _⟩
  refine ⟨infH, infH, data p hp (fun _ ha => hc ⟨ha.1.le, ha.2⟩),
    data q hq (fun _ ha => closure_mono hr (hc ⟨ha.1.le, ha.2⟩)), 2,
    ⟨by norm_num, le_rfl⟩, ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩, ?_⟩
  intro i j k hi
  exact ((u i).property.2.ne hi).elim

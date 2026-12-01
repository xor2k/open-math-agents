import OMAStatements.S_mo_496333

open scoped BigOperators
open OMA.S_mo_496333 (energy)

theorem OMA.solution : type_of% @OMA.S_mo_496333.main := by
  intro G _ _ _ H _ _
  -- The product vanishes exactly at the nonidentity elements of the subgroup.
  let d (x : G) : ℝ := ∏ h ∈ Finset.univ.erase (1 : H), dist x (h : G)
  have hd_cont : Continuous d :=
    continuous_finsetProd _ fun _ _ => continuous_id.dist continuous_const
  have hd_nonneg (x : G) : 0 ≤ d x :=
    Finset.prod_nonneg fun _ _ => dist_nonneg
  have hd_zero (x : G) : d x = 0 ↔ x ∈ H ∧ x ≠ 1 := by
    change (∏ h ∈ Finset.univ.erase (1 : H), dist x (h : G)) = 0 ↔ _
    rw [Finset.prod_eq_zero_iff]
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, dist_eq_zero]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h.property, fun he => hh (Subtype.ext he)⟩
    · rintro ⟨hx, hx₁⟩
      exact ⟨⟨x, hx⟩, fun he => hx₁ (congrArg Subtype.val he), rfl⟩
  let f (x : G) : ℝ := d x + d x⁻¹
  have hf_nonneg (x : G) : 0 ≤ f x := add_nonneg (hd_nonneg x) (hd_nonneg x⁻¹)
  have hf_zero (x : G) : f x = 0 ↔ x ∈ H ∧ x ≠ 1 := by
    change d x + d x⁻¹ = 0 ↔ _
    constructor
    · intro hx
      exact (hd_zero x).mp (by linarith [hd_nonneg x, hd_nonneg x⁻¹])
    · rintro ⟨hx, hx₁⟩
      rw [(hd_zero x).mpr ⟨hx, hx₁⟩,
        (hd_zero x⁻¹).mpr ⟨H.inv_mem hx, by simpa using hx₁⟩, add_zero]
  refine ⟨f, hd_cont.add (hd_cont.comp continuous_inv), ?_, ?_⟩
  · intro x
    simp [f, add_comm]
  have energy_nonneg (g : H → G) : 0 ≤ energy f g :=
    div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hf_nonneg _) (by norm_num)
  have energy_zero (g : H → G) : energy f g = 0 ↔
      ∀ i j : H, j ≠ i → g i * (g j)⁻¹ ∈ H ∧ g i * (g j)⁻¹ ≠ 1 := by
    simp only [energy, div_eq_zero_iff, two_ne_zero, or_false,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => hf_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hf_nonneg _),
      Finset.mem_univ, Finset.mem_erase, and_true, true_implies, hf_zero]
  have zero_iff_translate (g : H → G) : energy f g = 0 ↔
      ∃ (a : G) (e : H ≃ H), ∀ i, g i = (e i : G) * a := by
    rw [energy_zero]
    constructor
    · intro h
      -- Translate the point indexed by the identity to the identity of the group.
      let a := g 1
      have hmem (i : H) : g i * a⁻¹ ∈ H := by
        by_cases hi : i = 1
        · subst i
          simp [a]
        · exact (h i 1 (fun he => hi he.symm)).1
      let b (i : H) : H := ⟨g i * a⁻¹, hmem i⟩
      have hb : Function.Injective b := by
        intro i j hij
        have hmul : g i * a⁻¹ = g j * a⁻¹ := congrArg Subtype.val hij
        have hg := mul_right_cancel hmul
        by_contra hne
        exact (h i j (fun he => hne he.symm)).2 (mul_inv_eq_one.mpr hg)
      refine ⟨a, Equiv.ofBijective b (Finite.injective_iff_bijective.mp hb), ?_⟩
      intro i
      change g i = (g i * a⁻¹) * a
      simp
    · rintro ⟨a, e, he⟩ i j hji
      have hratio : g i * (g j)⁻¹ = (e i : G) * (e j : G)⁻¹ := by
        rw [he i, he j]
        group
      rw [hratio]
      refine ⟨H.mul_mem (e i).property (H.inv_mem (e j).property), ?_⟩
      intro hone
      exact hji (e.injective (Subtype.ext (mul_inv_eq_one.mp hone))).symm
  have href : energy f (fun i : H => (i : G)) = 0 :=
    (zero_iff_translate _).mpr ⟨1, Equiv.refl H, by simp⟩
  intro g
  rw [← zero_iff_translate]
  constructor
  · intro h
    exact le_antisymm (href ▸ h _) (energy_nonneg g)
  · intro h k
    rw [h]
    exact energy_nonneg k

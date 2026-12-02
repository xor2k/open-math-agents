import OMAStatements.S_mo_371353

open OMA.S_mo_371353

private lemma mem_span_xy (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {x, y} ↔ v 2 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with rfl | rfl <;> decide
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul a u _ hu => simp [hu]
  · intro hv2
    have h : v = v 0 • x + v 1 • y := by
      ext i
      fin_cases i <;> simp [x, y, hv2]
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_xz (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {x, z} ↔ v 1 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with rfl | rfl <;> decide
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul a u _ hu => simp [hu]
  · intro hv1
    have h : v = v 0 • x + v 2 • z := by
      ext i
      fin_cases i <;> simp [x, z, hv1]
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_yz (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {y, z} ↔ v 0 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem u hu =>
      rcases hu with rfl | rfl <;> decide
    | zero => simp
    | add u w _ _ hu hw => simp [hu, hw]
    | smul a u _ hu => simp [hu]
  · intro hv0
    have h : v = v 1 • y + v 2 • z := by
      ext i
      fin_cases i <;> simp [y, z, hv0]
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma mem_span_y_add_z (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {y + z} ↔ v 0 = 0 ∧ v 1 = v 2 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    constructor <;> simp [y, z]
  · rintro ⟨hv0, hv12⟩
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i <;> simp [y, z, hv0, hv12]

private lemma mem_span_xyz (v : Fin 3 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {x + y + z} ↔ v 0 = v 1 ∧ v 1 = v 2 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    constructor <;> simp [x, y, z]
  · rintro ⟨hv01, hv12⟩
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i <;> simp [x, y, z, hv01, hv12]

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a ha; decide

theorem OMA.solution : type_of% @OMA.S_mo_371353.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i <;> intro h
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xy] at ht; revert ht; decide
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xz] at ht; revert ht; decide
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_yz] at ht; revert ht; decide
    · have ht : x ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xyz] at ht; revert ht; decide
  · intro v
    by_cases hv2 : v 2 = 0
    · exact ⟨0, by dsimp; rw [mem_span_xy]; exact hv2⟩
    · by_cases hv1 : v 1 = 0
      · exact ⟨1, by dsimp; rw [mem_span_xz]; exact hv1⟩
      · by_cases hv0 : v 0 = 0
        · exact ⟨2, by dsimp; rw [mem_span_yz]; exact hv0⟩
        · exact ⟨3, by
            dsimp; rw [mem_span_xyz]
            simp [zmod2_eq_one_of_ne_zero hv0, zmod2_eq_one_of_ne_zero hv1,
              zmod2_eq_one_of_ne_zero hv2]⟩
  · intro i
    fin_cases i
    · refine ⟨x + y, by dsimp; rw [mem_span_xy]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xz, mem_span_yz, mem_span_xyz]
    · refine ⟨x + z, by dsimp; rw [mem_span_xz]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_yz, mem_span_xyz]
    · refine ⟨y + z, by dsimp; rw [mem_span_yz]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_xz, mem_span_xyz]
    · refine ⟨x + y + z, by dsimp; rw [mem_span_xyz]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_xz, mem_span_yz]
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_iInf] at hv
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    dsimp at h0 h1 h2
    rw [mem_span_xy] at h0; rw [mem_span_xz] at h1; rw [mem_span_yz] at h2
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [h0, h1, h2]
  · intro i
    fin_cases i <;> intro h
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xy] at ht; revert ht; decide
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xz] at ht; revert ht; decide
    · have ht : x + y + z ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_y_add_z] at ht; revert ht; decide
    · have ht : x ∈ (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) := trivial
      rw [← h] at ht; dsimp at ht; rw [mem_span_xyz] at ht; revert ht; decide
  · intro v
    by_cases hv2 : v 2 = 0
    · exact ⟨0, by dsimp; rw [mem_span_xy]; exact hv2⟩
    · by_cases hv1 : v 1 = 0
      · exact ⟨1, by dsimp; rw [mem_span_xz]; exact hv1⟩
      · by_cases hv0 : v 0 = 0
        · exact ⟨2, by
            dsimp; rw [mem_span_y_add_z]
            exact ⟨hv0, by rw [zmod2_eq_one_of_ne_zero hv1, zmod2_eq_one_of_ne_zero hv2]⟩⟩
        · exact ⟨3, by
            dsimp; rw [mem_span_xyz]
            simp [zmod2_eq_one_of_ne_zero hv0, zmod2_eq_one_of_ne_zero hv1,
              zmod2_eq_one_of_ne_zero hv2]⟩
  · intro i
    fin_cases i
    · refine ⟨x + y, by dsimp; rw [mem_span_xy]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xz, mem_span_y_add_z, mem_span_xyz]
    · refine ⟨x + z, by dsimp; rw [mem_span_xz]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_y_add_z, mem_span_xyz]
    · refine ⟨y + z, by dsimp; rw [mem_span_y_add_z]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_xz, mem_span_xyz]
    · refine ⟨x + y + z, by dsimp; rw [mem_span_xyz]; decide, fun j hj => ?_⟩
      fin_cases j <;> simp_all [mem_span_xy, mem_span_xz, mem_span_y_add_z]
  · rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_iInf] at hv
    have h0 := hv 0; have h1 := hv 1; have h2 := hv 2
    dsimp at h0 h1 h2
    rw [mem_span_xy] at h0; rw [mem_span_xz] at h1; rw [mem_span_y_add_z] at h2
    rw [Submodule.mem_bot]
    ext i; fin_cases i <;> simp [h0, h1, h2.1]

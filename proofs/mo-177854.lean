import OMAStatements.S_mo_177854
import Mathlib

open OMA.S_mo_177854

theorem OMA.solution : type_of% @OMA.S_mo_177854.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) stereoInv lands on S^n \ {N} and is right inverse to stereoFwd
    intro n p
    dsimp only
    set s : ℝ := ∑ i : Fin n, p i ^ 2
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hd_pos : 0 < 1 + s := by linarith
    have hsphere : (∑ i : Fin n, (2 * p i / (1 + s)) ^ 2) + ((s - 1) / (1 + s)) ^ 2 = 1 := by
      have hsum : (∑ i : Fin n, (2 * p i / (1 + s)) ^ 2) = 4 * s / (1 + s) ^ 2 := by
        calc ∑ i : Fin n, (2 * p i / (1 + s)) ^ 2
            = ∑ i : Fin n, (4 / (1 + s) ^ 2) * p i ^ 2 := Finset.sum_congr rfl fun i _ => by
                field_simp [hd_pos.ne']; ring
          _ = (4 / (1 + s) ^ 2) * s := (Finset.mul_sum _ _ _).symm
          _ = 4 * s / (1 + s) ^ 2 := by ring
      rw [hsum]; field_simp [hd_pos.ne']; ring
    have hlt1 : (stereoInv p).2 < 1 := by
      unfold stereoInv; dsimp only
      rw [div_lt_one hd_pos]; linarith
    have hfwd : stereoFwd (stereoInv p).1 (stereoInv p).2 = p := funext fun i => by
      unfold stereoFwd stereoInv; dsimp only
      have h1mz : 1 - (s - 1) / (1 + s) = 2 / (1 + s) := by field_simp [hd_pos.ne']; ring
      rw [h1mz]; dsimp only [s]; field_simp [hd_pos.ne']
    exact ⟨hsphere, hlt1, hfwd⟩
  · -- (2) stereoInv 0 = (0, -1)
    intro n; unfold stereoInv; simp; rfl
  · -- (3) stereoInv is left inverse to stereoFwd on S^n \ {N}
    intro n x z hsph hz1
    have h1mz : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have hsx : ∑ i : Fin n, x i ^ 2 = 1 - z ^ 2 := by linarith
    have hsum : ∑ i : Fin n, (stereoFwd x z i) ^ 2 = (1 + z) / (1 - z) := by
      calc ∑ i : Fin n, (x i / (1 - z)) ^ 2
          = ∑ i : Fin n, (1 / (1 - z) ^ 2) * x i ^ 2 := Finset.sum_congr rfl fun i _ => by
              field_simp [h1mz]
        _ = (1 / (1 - z) ^ 2) * (1 - z ^ 2) := by rw [← Finset.mul_sum, hsx]
        _ = (1 + z) / (1 - z) := by field_simp [h1mz]; ring
    have h1ps : 1 + (1 + z) / (1 - z) = 2 / (1 - z) := by field_simp [h1mz]; ring
    unfold stereoInv; dsimp only
    rw [hsum, h1ps]
    apply Prod.ext
    · funext i; unfold stereoFwd; field_simp [h1mz]
    · field_simp [h1mz]; ring
  · -- (4) Radial Thom-Pontryagin cutoff min 1 (r / eps)
    intro ε r hε
    dsimp only
    refine ⟨fun hr => ⟨le_min zero_le_one (div_nonneg hr hε.le), min_le_left _ _⟩,
      by rw [zero_div, min_eq_right zero_le_one],
      fun hge => min_eq_left ((one_le_div hε).mpr hge),
      fun hlt => lt_of_le_of_lt (min_le_right _ _) ((div_lt_one hε).mpr hlt)⟩
  · -- (5) Normal framing splitting from right inverse L o R = id
    intro V W _ _ _ _ _ _ L R hLR
    have hker : ∀ v : V, v - R (L v) ∈ LinearMap.ker L := fun v => by
      rw [LinearMap.mem_ker, map_sub, hLR, sub_self]
    have hinf : LinearMap.ker L ⊓ LinearMap.range R = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro v ⟨hv1, w, rfl⟩
      have hw0 : L (R w) = 0 := hv1
      rw [hLR] at hw0
      rw [hw0, map_zero]
    have hsurj : Function.Surjective L := fun w => ⟨R w, hLR w⟩
    have hrg : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have hdim : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ W = Module.finrank ℝ V := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      rw [hrg, finrank_top] at hrn
      omega
    exact ⟨hker, hinf, hdim⟩

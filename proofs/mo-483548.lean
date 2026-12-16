import OMAStatements.S_mo_483548

open OMA.S_mo_483548

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  have hunit : IsUnit (companion (ZMod 2)).det := by
    simp [companion, Matrix.det_fin_two]
  rintro (h1 | ⟨P, hP, h2⟩)
  · have hX : (!![1, 1; 0, 1] : Mat₂ (ZMod 2)) ∈ centralizerPoints (ZMod 2) :=
      (h1 (ZMod 2) (RingHom.id _) !![1, 1; 0, 1]).2 (by simp [Matrix.det_fin_two])
    have hcomm := hX.2 (ZMod 2) (RingHom.id _) (companion (ZMod 2)) ⟨hunit, rfl⟩
    have h00 := congr_arg (fun M : Mat₂ (ZMod 2) => M 0 0) hcomm
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · have hcomp : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
      refine ⟨hunit, ?_⟩
      intro B _ f Y hY
      have hmap : (companion (ZMod 2)).map f = companion B := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [companion]
      rw [hmap, hY.2]
    obtain ⟨_, a, b, hdiag⟩ := (h2 (ZMod 2) (RingHom.id _) (companion (ZMod 2))).1 hcomp
    have h00 := congr_arg (fun M : Mat₂ (ZMod 2) => M 0 0) hdiag
    have h10 := congr_arg (fun M : Mat₂ (ZMod 2) => M 1 0) hdiag
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
    have hzero : ∀ x y c : ZMod 2, y = x * c → x + y = y * c → x = 0 ∧ y = 0 := by
      decide
    obtain ⟨hx, hy⟩ := hzero (P 0 0) (P 1 0) a h00 h10
    simp [Matrix.det_fin_two, hx, hy] at hP

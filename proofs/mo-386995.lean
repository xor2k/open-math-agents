import OMAStatements.S_mo_386995

open OMA.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  constructor
  · intro G H _ _ f
    have h_one : f 1 = 1 := by
      apply mul_left_cancel (a := f 1)
      calc
        f 1 * f 1 = f (1 * 1) := (map_mul f 1 1).symm
        _ = f 1 * 1 := by simp only [mul_one]
    refine ⟨h_one, ?_⟩
    intro x
    apply mul_left_cancel (a := f x)
    calc
      f x * f x⁻¹ = f (x * x⁻¹) := (map_mul f x x⁻¹).symm
      _ = 1 := by rw [mul_inv_cancel, h_one]
      _ = f x * (f x)⁻¹ := (mul_inv_cancel (f x)).symm
  · intro S _ hS hL hR
    obtain ⟨a⟩ := hS
    obtain ⟨e, he⟩ := (hR a).2 a
    change e * a = a at he
    have he_left (x : S) : e * x = x := by
      obtain ⟨y, rfl⟩ := (hL a).2 x
      calc
        e * (a * y) = (e * a) * y := (mul_assoc e a y).symm
        _ = a * y := congrArg (fun z => z * y) he
    have he_right (x : S) : x * e = x := by
      apply (hR a).1
      show (x * e) * a = x * a
      rw [mul_assoc, he]
    refine ⟨e, fun x => ⟨he_left x, he_right x⟩, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := (hL x).2 e
    change x * y = e at hy
    refine ⟨y, hy, ?_⟩
    apply (hL x).1
    show x * (y * x) = x * e
    rw [← mul_assoc, hy, he_left, he_right]

import OMAStatements.S_mo_179424

open OMA.S_mo_179424

theorem OMA.solution : type_of% @OMA.S_mo_179424.main := by
  intro p hp
  have mem_points {z : ℕ × ℕ} (hz : z ∈ points p) :
      ∃ x < p, (x, x ^ 2 % p) = z := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold points
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y h
    exact congrArg Prod.fst h
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_points hz
    exact ⟨hx, Nat.mod_lt _ hp.pos⟩
  · intro a ha b hb c hc hab hbc hca hdet
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, hx, rfl⟩ := mem_points ha
    obtain ⟨y, hy, rfl⟩ := mem_points hb
    obtain ⟨z, hz, rfl⟩ := mem_points hc
    have cast_injective {u v : ℕ} (hu : u < p) (hv : v < p)
        (h : (u : ZMod p) = (v : ZMod p)) : u = v := by
      simpa only [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] using
        congrArg ZMod.val h
    have hxy : (x : ZMod p) ≠ y := fun h =>
      hab (congrArg (fun u : ℕ => (u, u ^ 2 % p)) (cast_injective hx hy h))
    have hyz : (y : ZMod p) ≠ z := fun h =>
      hbc (congrArg (fun u : ℕ => (u, u ^ 2 % p)) (cast_injective hy hz h))
    have hzx : (z : ZMod p) ≠ x := fun h =>
      hca (congrArg (fun u : ℕ => (u, u ^ 2 % p)) (cast_injective hz hx h))
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) hdet
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_zero,
      ZMod.natCast_mod, Nat.cast_pow] at hmod
    have hfactor : ((x : ZMod p) - y) * ((y : ZMod p) - z) * ((z : ZMod p) - x) = 0 := by
      calc
        _ = (x : ZMod p) * ((y : ZMod p) ^ 2 - (z : ZMod p) ^ 2) +
            (y : ZMod p) * ((z : ZMod p) ^ 2 - (x : ZMod p) ^ 2) +
            (z : ZMod p) * ((x : ZMod p) ^ 2 - (y : ZMod p) ^ 2) := by ring
        _ = 0 := hmod
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
      (sub_ne_zero.mpr hzx)) hfactor

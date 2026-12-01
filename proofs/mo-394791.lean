import OMAStatements.S_mo_394791

open OMA.S_mo_394791

theorem OMA.solution : type_of% @OMA.S_mo_394791.main := by
  intro V _ _ B L hSym hIntegral hEven a
  have mem_self (b : V) : b ∈ translated L b := by
    change b - b ∈ L
    simpa only [sub_self] using L.zero_mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro ha x hx y hy
      obtain ⟨m, hm⟩ := hIntegral (x - a) hx y hy
      obtain ⟨n, hn⟩ := ha y hy
      refine ⟨m + n, ?_⟩
      calc
        B x y = B (x - a + a) y := by rw [sub_add_cancel]
        _ = B (x - a) y + B a y := by rw [map_add, LinearMap.add_apply]
        _ = ((m + n : ℤ) : ℚ) := by rw [hm, hn, Int.cast_add]
    · intro h
      exact h a (mem_self a)
  · -- The diagonal changes by twice the mixed pairing plus the lattice norm.
    have norm_add (l : V) : B (l + a) (l + a) - B a a = 2 * B a l + B l l := by
      simp only [map_add, LinearMap.add_apply, hSym l a]
      ring
    constructor
    · intro ha x hx
      obtain ⟨m, hm⟩ := ha (x - a) hx
      obtain ⟨n, hn⟩ := hEven (x - a) hx
      have hnorm : B x x - B a a = 2 * B a (x - a) + B (x - a) (x - a) := by
        simpa only [sub_add_cancel] using norm_add (x - a)
      refine ⟨m + n, ?_⟩
      rw [hnorm, hm, hn, Int.cast_add]
      ring
    · intro h y hy
      have hmem : y + a ∈ translated L a := by
        change y + a - a ∈ L
        simpa only [add_sub_cancel_right] using hy
      obtain ⟨m, hm⟩ := h (y + a) hmem
      obtain ⟨n, hn⟩ := hEven y hy
      rw [norm_add, hn] at hm
      refine ⟨m - n, ?_⟩
      rw [Int.cast_sub]
      linarith only [hm]
  · intro b
    -- A translate is the fiber of the quotient map over the class of its shift.
    -- adapted from `mem_coset` in Green19.green_19.R1.H1.lean
    have mem_fiber (x c : V) : x ∈ translated L c ↔ (x : V ⧸ L) = (c : V ⧸ L) :=
      QuotientAddGroup.eq_iff_sub_mem.symm
    constructor
    · intro h
      have hb : b ∈ translated L a := h.symm ▸ mem_self b
      exact hb
    · intro hb
      have hclass := (mem_fiber b a).mp hb
      ext x
      rw [mem_fiber, mem_fiber, hclass]
  · intro T hT
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change T y - T a ∈ L
      rw [← map_sub]
      exact (hT _).mpr hy
    · intro hx
      change x - T a ∈ L at hx
      refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
      change T.symm x - a ∈ L
      apply (hT _).mp
      simpa only [map_sub, T.apply_symm_apply] using hx

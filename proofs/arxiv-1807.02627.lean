import OMAStatements.S_arxiv_1807_02627

open OMA.S_arxiv_1807_02627

variable {A : Type*} [AddCommGroup A]

private def canonical (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

private theorem canonical_composes {G : Globular A} {i : ℕ} {x y z : A} :
    Composes G (canonical G) i x y z ↔
      Matching G i x y ∧ x + y - G.boundary true i x = z := by
  simp only [Composes, canonical, exists_prop]

private theorem boundary_same (G : Globular A) (ε δ : Bool) (i : ℕ) (x : A) :
    G.boundary ε i (G.boundary δ i x) = G.boundary δ i x :=
  G.above ε δ (Nat.le_refl i) x

private theorem canonical_strict (G : Globular A) : Strict G (canonical G) := by
  constructor
  · intro i x
    apply canonical_composes.mpr
    simp [Matching, boundary_same, add_comm]
  · intro i x
    apply canonical_composes.mpr
    simp [Matching, boundary_same]
  · intro i x y z h
    obtain ⟨hxy, rfl⟩ := canonical_composes.mp h
    change G.boundary true i x = G.boundary false i y at hxy
    simp only [map_add, map_sub, boundary_same, ← hxy, add_sub_cancel_right]
  · intro i x y z h
    obtain ⟨_, rfl⟩ := canonical_composes.mp h
    simp only [map_add, map_sub, boundary_same, add_sub_cancel_left]
  · intro ε i j x y z hij h
    obtain ⟨hxy, rfl⟩ := canonical_composes.mp h
    refine canonical_composes.mpr ⟨?_, ?_⟩
    · simpa only [Matching, G.below _ _ hij] using hxy
    · simp only [map_add, map_sub, G.below _ _ hij, G.above _ _ hij.le]
  · intro i x y z u v hyz hxu
    obtain ⟨match_yz, rfl⟩ := canonical_composes.mp hyz
    obtain ⟨match_xu, rfl⟩ := canonical_composes.mp hxu
    change G.boundary true i y = G.boundary false i z at match_yz
    refine ⟨x + y - G.boundary true i x, canonical_composes.mpr ⟨?_, rfl⟩,
      canonical_composes.mpr ⟨?_, ?_⟩⟩
    · simpa only [Matching, map_add, map_sub, boundary_same, ← match_yz,
        add_sub_cancel_right] using match_xu
    · simpa only [Matching, map_add, map_sub, boundary_same, add_sub_cancel_left] using match_yz
    · simp only [map_add, map_sub, boundary_same, add_sub_cancel_left]
      abel
  · intro i j x y z w a b d hij hxy hzw hab
    obtain ⟨match_xy, rfl⟩ := canonical_composes.mp hxy
    obtain ⟨match_zw, rfl⟩ := canonical_composes.mp hzw
    obtain ⟨match_ab, rfl⟩ := canonical_composes.mp hab
    -- Matching at level j forces agreement of both lower boundaries.
    have lower_eq {r s : A} (h : Matching G j r s) (ε : Bool) :
        G.boundary ε i r = G.boundary ε i s := by
      change G.boundary true j r = G.boundary false j s at h
      simpa only [G.below _ _ hij] using congrArg (G.boundary ε i) h
    have hyw : Matching G i y w := by
      simpa only [Matching, map_add, map_sub, G.below _ _ hij,
        add_sub_cancel_left] using match_ab
    have hxz : Matching G i x z := by
      change G.boundary true i x = G.boundary false i z
      rw [lower_eq match_xy true, lower_eq match_zw false]
      exact hyw
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y,
      canonical_composes.mpr ⟨hxz, rfl⟩, canonical_composes.mpr ⟨hyw, rfl⟩,
      canonical_composes.mpr ⟨?_, ?_⟩⟩
    · simp only [Matching, map_add, map_sub, G.above _ _ hij.le]
      change G.boundary true j x = G.boundary false j y at match_xy
      change G.boundary true j z = G.boundary false j w at match_zw
      rw [match_xy, match_zw, lower_eq match_xy true]
    · simp only [map_add, map_sub, G.above _ _ hij.le, G.below _ _ hij]
      abel
  · intro i x y z x' y' z' h h'
    obtain ⟨hxy, rfl⟩ := canonical_composes.mp h
    obtain ⟨hxy', rfl⟩ := canonical_composes.mp h'
    refine canonical_composes.mpr ⟨?_, ?_⟩
    · simp only [Matching, map_add]
      exact congrArg₂ (· + ·) hxy hxy'
    · simp only [map_add]
      abel

private theorem strict_formula {G : Globular A} {c : Composition G} (hc : Strict G c)
    (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}) :
    c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  rcases p with ⟨⟨x, y⟩, hxy⟩
  change G.boundary true i x = G.boundary false i y at hxy
  -- The matching pair splits into a right unit pair and a left unit pair.
  have source_zero : G.boundary false i (y - G.boundary true i x) = 0 := by
    simp only [map_sub, boundary_same, ← hxy, sub_self]
  have left : Composes G c i 0 (y - G.boundary true i x) (y - G.boundary true i x) := by
    simpa only [source_zero] using hc.leftUnit i (y - G.boundary true i x)
  have sum : G.boundary true i x + (y - G.boundary true i x) = y := by abel
  have hcomp : Composes G c i x y (x + (y - G.boundary true i x)) := by
    simpa only [add_zero, sum] using hc.add i _ _ _ _ _ _ (hc.rightUnit i x) left
  obtain ⟨_, heq⟩ := hcomp
  exact heq.trans (by abel)

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨canonical G, canonical_strict G, ?_⟩, fun _ hc => strict_formula hc, ?_⟩
  · intro c hc
    funext i p
    exact strict_formula hc i p
  · intro c d hc hd f hf i x y z h
    obtain ⟨hxy, rfl⟩ := h
    have hm : Matching H i (f x) (f y) := by
      change H.boundary true i (f x) = H.boundary false i (f y)
      rw [← hf true i x, ← hf false i y]
      exact congrArg f hxy
    refine ⟨hm, ?_⟩
    rw [strict_formula hd i ⟨(f x, f y), hm⟩, strict_formula hc i ⟨(x, y), hxy⟩]
    simp only [map_add, map_sub, hf true i x]

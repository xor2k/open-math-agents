import OMAStatements.S_mo_378545

open OMA.S_mo_378545
open scoped BigOperators

private def monochromatic {v e : ℕ} (H : Graph v e) (k : ℕ) (i : Fin e) :
    Finset (Fin v → Fin k) :=
  Finset.univ.filter fun c => c (H.left i) = c (H.right i)

private theorem mem_monochromatic_intersection {v e k : ℕ} (H : Graph v e)
    (s : Finset (Fin e)) (c : Fin v → Fin k) :
    c ∈ s.inf (monochromatic H k) ↔ ∀ i ∈ s, c (H.left i) = c (H.right i) := by
  simp [Finset.mem_inf, monochromatic]

/-- Colorings constant on the chosen edges are functions on the component quotient. -/
private def componentColorings {v e : ℕ} (H : Graph v e) (k : ℕ) (s : Finset (Fin e)) :
    ↥(s.inf (monochromatic H k)) ≃ (Quot (joined H s) → Fin k) where
  toFun c := Quot.lift c.val (by
    rintro a b ⟨i, hi, rfl, rfl⟩
    exact (mem_monochromatic_intersection H s c.val).mp c.property i hi)
  invFun f := ⟨fun a => f (Quot.mk _ a),
    (mem_monochromatic_intersection H s _).mpr fun i hi =>
      congrArg f (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
  left_inv c := Subtype.ext rfl
  right_inv f := by
    funext q
    exact Quot.inductionOn q (fun _ => rfl)

private theorem card_monochromatic_intersection {v e : ℕ} (H : Graph v e) (k : ℕ)
    (s : Finset (Fin e)) :
    (s.inf (monochromatic H k)).card = k ^ components H s := by
  classical
  calc
    (s.inf (monochromatic H k)).card = Nat.card ↥(s.inf (monochromatic H k)) := by
      simp [Nat.card_eq_fintype_card]
    _ = Nat.card (Quot (joined H s) → Fin k) :=
      Nat.card_congr (componentColorings H k s)
    _ = k ^ components H s := by rw [Nat.card_fun, Nat.card_fin, components]

private theorem coloring_sum {v e : ℕ} (H : Graph v e) (k : ℕ) :
    (properCount H k : ℤ) =
      ∑ s : Finset (Fin e), (-1 : ℤ)^s.card * (k : ℤ)^(components H s) := by
  classical
  have hproper : Finset.univ.filter (fun c : Fin v → Fin k =>
      ∀ i, c (H.left i) ≠ c (H.right i)) =
      (Finset.univ : Finset (Fin e)).inf (fun i => (monochromatic H k i)ᶜ) := by
    ext c
    simp [Finset.mem_inf, monochromatic]
  unfold properCount
  rw [hproper, Finset.inclusion_exclusion_card_inf_compl, Finset.powerset_univ]
  simp [card_monochromatic_intersection]

/-- The full rank and connectedness determine the number of vertices of a dual. -/
private theorem dual_coloring_counts {v w u e : ℕ} (G : Graph v e) (H : Graph w e)
    (J : Graph u e) (hH : abstractDual G H) (hJ : abstractDual G J) (k : ℕ) :
    properCount H k = properCount J k := by
  have hrank (s : Finset (Fin e)) : rank H s = rank J s :=
    (hH.2 s).trans (hJ.2 s).symm
  have hfull := hrank Finset.univ
  rw [rank, rank, hH.1, hJ.1] at hfull
  have hcomponents (s : Finset (Fin e)) : components H s = components J s := by
    have hs := hrank s
    unfold rank at hs
    omega
  have heq : (properCount H k : ℤ) = (properCount J k : ℤ) := by
    rw [coloring_sum H, coloring_sum J]
    simp only [hcomponents]
  exact_mod_cast heq

/-- The first face graph has underlying path (1,0,2). -/
private def bipartiteRotation : Fin 8 → Fin 8 := ![1, 2, 4, 5, 6, 7, 3, 0]
private def bipartiteFaces : Fin 8 → Fin 3 := ![0, 1, 0, 2, 2, 0, 0, 2]

/-- The second face graph has an edge between every pair of distinct vertices. -/
private def triangleRotation : Fin 8 → Fin 8 := ![2, 6, 4, 5, 1, 7, 3, 0]
private def triangleFaces : Fin 8 → Fin 3 := ![0, 1, 1, 2, 2, 1, 0, 2]

theorem OMA.solution : type_of% @OMA.S_mo_378545.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w u e G H J hH hJ k
    exact dual_coloring_counts G H J hH hJ k
  · intro w e H k
    exact coloring_sum H k
  · refine ⟨bipartiteRotation, triangleRotation, bipartiteFaces, triangleFaces,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_378545.torusMap Function.Bijective Function.Injective Function.Surjective
      decide +kernel
    · unfold OMA.S_mo_378545.torusMap Function.Bijective Function.Injective Function.Surjective
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

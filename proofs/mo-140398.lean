import OMAStatements.S_mo_140398

open OMA.S_mo_140398

private lemma val_star {d : ℕ} (a : Coeff d) (t : ℂ) :
    val (star a) t = star (val a (star t)) := by
  funext j
  change (∑ i, star (a i j) * t ^ i.val) = star (∑ i, a i j * (star t) ^ i.val)
  simp only [star_sum, star_mul', star_pow, star_star]

private lemma good_star {d : ℕ} {a : Coeff d} (ha : good a) : good (star a) := by
  classical
  obtain ⟨htop, hval, E, hE⟩ := ha
  refine ⟨?_, ?_, E.image star, ?_⟩
  · change star (topv a) ≠ 0
    simpa using htop
  · intro t
    simpa [val_star] using hval (star t)
  · intro t ht u s h
    have ht' : star t ∉ E := by
      intro hm
      exact ht (Finset.mem_image.mpr ⟨star t, hm, star_star t⟩)
    rw [val_star, val_star] at h
    have h' : val a (star t) = star s • val a (star u) := by
      simpa only [star_smul, star_star] using congrArg star h
    have he := hE (star t) ht' (star u) (star s) h'
    exact star_injective he

private lemma star_mem_cone {d : ℕ} {a : Coeff d} {v : V} (hv : v ∈ cone a) :
    star v ∈ cone (star a) := by
  rcases hv with ⟨t, s, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inl ⟨star t, star s, by simp [val_star]⟩
  · exact Or.inr ⟨star s, by rw [star_smul]; rfl⟩

private lemma conjC_cone {d : ℕ} (a : Coeff d) : conjC (cone a) = cone (star a) := by
  ext v
  change star v ∈ cone a ↔ v ∈ cone (star a)
  constructor
  · intro hv
    simpa only [star_star] using star_mem_cone hv
  · intro hv
    simpa only [star_star] using star_mem_cone hv

private lemma conjC_involutive : Function.Involutive conjC := by
  intro C
  ext v
  change star (star v) ∈ C ↔ v ∈ C
  rw [star_star]

private lemma conjC_mem_curves {d : ℕ} {p : Fin (3 * d - 1) → Fin 3 → ℝ}
    {C : Set V} (hC : C ∈ curves d p) : conjC C ∈ curves d p := by
  obtain ⟨⟨a, ha, rfl⟩, hp⟩ := hC
  refine ⟨⟨star a, good_star ha, conjC_cone a⟩, ?_⟩
  intro i
  change (fun j => star (p i j : ℂ)) ∈ cone a
  simpa only [Complex.star_def, Complex.conj_ofReal] using hp i

theorem OMA.solution : type_of% @OMA.S_mo_140398.main := by
  classical
  intro d N _ p _ S hS hN
  have hclosed {C : Set V} (hC : C ∈ S) : conjC C ∈ S := by
    change conjC C ∈ (↑S : Set (Set V))
    rw [hS]
    exact conjC_mem_curves (hS ▸ hC)
  let f : Function.End ↥S := fun C => ⟨conjC C, hclosed C.property⟩
  have hf : f ^ 2 ^ 1 = 1 := by
    funext C
    exact Subtype.ext (conjC_involutive C.val)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hParity := Equiv.Perm.card_fixedPoints_modEq hf
  let fixedEquiv : f.fixedPoints ≃ ↥(S.filter fun C => conjC C = C) :=
    { toFun := fun C =>
        ⟨C.val.val, Finset.mem_filter.mpr ⟨C.val.property, congrArg Subtype.val C.property⟩⟩
      invFun := fun C =>
        let h := Finset.mem_filter.mp C.property
        ⟨⟨C.val, h.1⟩, Subtype.ext h.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  simpa only [Nat.ModEq, Fintype.card_congr fixedEquiv, Fintype.card_coe, hN] using hParity.symm

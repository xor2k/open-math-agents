import OMAStatements.S_arxiv_2211_00438

open OMA.S_arxiv_2211_00438

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  classical
  intro G Q D _ _ _ _ _ π φG φ liftKernel φ_smul ⟨r⟩ decompose
  let assemble (s : Transversal π) (c : Q → D) : D := ∑ q, s.val q • φ (c q)
  let coordinates (x : D) : Q → D := (decompose r x).choose
  have assemble_coordinates (x : D) : assemble r (coordinates x) = x :=
    (decompose r x).choose_spec.1
  have coordinates_unique (x : D) {c : Q → D} (hc : assemble r c = x) :
      c = coordinates x :=
    (decompose r x).choose_spec.2 c hc
  let ψ : D →+ D :=
    { toFun := fun x => coordinates x 1
      map_zero' := by
        have h : (fun _ : Q => (0 : D)) = coordinates 0 :=
          coordinates_unique 0 (by simp [assemble])
        exact (congrFun h 1).symm
      map_add' := fun x y => by
        have h : (fun q => coordinates x q + coordinates y q) = coordinates (x + y) :=
          coordinates_unique (x + y) (by
            simp only [assemble, map_add, smul_add, Finset.sum_add_distrib]
            change assemble r (coordinates x) + assemble r (coordinates y) = x + y
            rw [assemble_coordinates, assemble_coordinates])
        exact (congrFun h 1).symm }
  have on_representative (q : Q) (x : D) :
      ψ (r.val q • φ x) = if (1 : Q) = q then x else 0 := by
    let c (j : Q) : D := if j = q then x else 0
    have hc : assemble r c = r.val q • φ x := by
      dsimp only [assemble]
      rw [Finset.sum_eq_single q]
      · simp [c]
      · intro j _ hj
        simp [c, hj]
      · simp
    exact (congrFun (coordinates_unique _ hc) 1).symm
  have left : Function.LeftInverse ψ φ := fun x => by
    simpa [r.property.2] using on_representative 1 x
  have vanish (g : G) (x : D) (hg : π g ≠ 1) : ψ (g • φ x) = 0 := by
    have hk : π ((r.val (π g))⁻¹ * g) = 1 := by simp [r.property.1]
    obtain ⟨h, hh⟩ := liftKernel _ hk
    have he : r.val (π g) * φG h = g := by
      rw [hh]
      simp
    rw [← he, ← smul_smul, ← φ_smul, on_representative, if_neg (Ne.symm hg)]
  have determined (f : D →+ D) (hf : Function.LeftInverse f φ)
      (hf₀ : ∀ g x, π g ≠ 1 → f (g • φ x) = 0) : f = ψ := by
    ext x
    change f x = coordinates x 1
    calc
      f x = f (assemble r (coordinates x)) := by rw [assemble_coordinates]
      _ = coordinates x 1 := by
        dsimp only [assemble]
        rw [map_sum, Finset.sum_eq_single (1 : Q)]
        · simpa only [r.property.2, one_smul] using hf (coordinates x 1)
        · intro q _ hq
          exact hf₀ _ _ (by simpa only [r.property.1] using hq)
        · simp
  refine ⟨ψ, ⟨left, vanish, ?_, ?_⟩, ?_⟩
  · intro s x
    obtain ⟨c, hc, _⟩ := decompose s x
    change assemble s c = x at hc
    have recover (q : Q) : ψ ((s.val q)⁻¹ • x) = c q := by
      rw [← hc]
      dsimp only [assemble]
      rw [Finset.smul_sum, map_sum, Finset.sum_eq_single q]
      · rw [inv_smul_smul, left]
      · intro j _ hj
        rw [smul_smul]
        apply vanish
        simpa [s.property.1, inv_mul_eq_one] using Ne.symm hj
      · simp
    simpa only [recover, assemble] using hc
  · intro aG a kernel_iff a_smul a_φ x
    let f : D →+ D := a.symm.toAddMonoidHom.comp (ψ.comp a.toAddMonoidHom)
    have hf : f = ψ := by
      apply determined
      · intro y
        change a.symm (ψ (a (φ y))) = y
        rw [a_φ, left, a.symm_apply_apply]
      · intro g y hg
        change a.symm (ψ (a (g • φ y))) = 0
        rw [a_smul, a_φ, vanish _ _ (fun h => hg ((kernel_iff g).mp h)), map_zero]
    have hx : a.symm (ψ (a x)) = ψ x := DFunLike.congr_fun hf x
    simpa only [a.apply_symm_apply] using congrArg a hx
  · rintro f ⟨hf, hf₀, _, _⟩
    exact determined f hf hf₀

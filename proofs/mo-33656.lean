import OMAStatements.S_mo_33656

/-!
Disproof of `OMA.S_mo_33656.main`: the category of pro-pointed sets has no generator.

Given any pro-pointed set `G` indexed by `(I, ≤)`, let `K = ℕ × Option (Σ i, G i)` and `S = K → Prop`.
Taking `J = K → S` ordered by inclusion of ranges, the pro-pointed set
`X_j = Option { s : S // s ∉ range j }` is nonzero by Cantor diagonalization,
yet any pro-morphism `G → X` vanishes at some stage because `range (f_{j₀})` is
bounded by `range j₁` for some `j₁ ∈ J`, and passing to an upper bound `j₂ ≥ j₀, j₁`
forces compatibility to fail unless `f_{j₀}` is killed.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  rintro ⟨I, _, _, _, G, _, trG, _, _, _, H⟩
  classical
  let K := ℕ × Option (Σ i : I, G i)
  let S := K → Prop
  let J := K → S
  let instPre : Preorder J :=
    { le := fun j₁ j₂ => ∀ k₁ : K, ∃ k₂ : K, j₂ k₂ = j₁ k₁
      lt := fun j₁ j₂ =>
        (∀ k₁ : K, ∃ k₂ : K, j₂ k₂ = j₁ k₁) ∧ ¬ (∀ k₁ : K, ∃ k₂ : K, j₁ k₂ = j₂ k₁)
      le_refl := fun j k => ⟨k, rfl⟩
      le_trans := fun _ _ _ h₁ h₂ k₁ =>
        let ⟨k₂, hk₂⟩ := h₁ k₁
        let ⟨k₃, hk₃⟩ := h₂ k₂
        ⟨k₃, hk₃.trans hk₂⟩
      lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  have h_nonempty : Nonempty J := ⟨fun _ _ => False⟩
  have h_dir : ∀ j₁ j₂ : J, ∃ j₃ : J, instPre.le j₁ j₃ ∧ instPre.le j₂ j₃ := by
    intro j₁ j₂
    refine ⟨fun ⟨n, x⟩ => if n % 2 = 0 then j₁ (n / 2, x) else j₂ (n / 2, x), ?_, ?_⟩
    · rintro ⟨m, x⟩
      refine ⟨(2 * m, x), ?_⟩
      simp
    · rintro ⟨m, x⟩
      refine ⟨(2 * m + 1, x), ?_⟩
      have hdiv : (2 * m + 1) / 2 = m := by omega
      simp [Nat.add_mod, hdiv]
  let X : J → Type := fun j => Option { s : S // ¬ ∃ k : K, j k = s }
  let ptX : ∀ j, X j := fun _ => none
  let trX : ∀ {j₁ j₂ : J}, instPre.le j₁ j₂ → X j₂ → X j₁ := fun h =>
    Option.map (fun ⟨s, hs⟩ => ⟨s, fun ⟨k₁, hk₁⟩ =>
      let ⟨k₂, hk₂⟩ := h k₁
      hs ⟨k₂, hk₂.trans hk₁⟩⟩)
  have h_refl : ∀ j x, trX (instPre.le_refl j) x = x := by
    intro j x
    cases x <;> rfl
  have h_trans : ∀ {j₁ j₂ j₃} (h₁ : instPre.le j₁ j₂) (h₂ : instPre.le j₂ j₃) x,
      trX h₁ (trX h₂ x) = trX (instPre.le_trans _ _ _ h₁ h₂) x := by
    intro _ _ _ _ _ x
    cases x <;> rfl
  have h_pt : ∀ {j₁ j₂} (h : instPre.le j₁ j₂), trX h (ptX j₂) = ptX j₁ := fun _ => rfl
  have h_nonzero : ∃ j : J, ∀ j' (h : instPre.le j j'), ∃ x : X j', trX h x ≠ ptX j := by
    refine ⟨fun _ _ => False, fun j' h => ?_⟩
    let s : S := fun k => ¬ j' k k
    have hs : ¬ ∃ k : K, j' k = s := by
      rintro ⟨k, hk⟩
      have hkk : j' k k ↔ ¬ j' k k := by
        change j' k k ↔ s k
        rw [hk]
      by_cases hkk' : j' k k
      · exact hkk.mp hkk' hkk'
      · exact hkk' (hkk.mpr hkk')
    exact ⟨some ⟨s, hs⟩, by simp [trX, ptX]⟩
  obtain ⟨idx, f, _, h_comp, j₀, h_nz⟩ :=
    H J instPre h_nonempty h_dir X ptX trX h_refl h_trans h_pt h_nonzero
  let j₁ : J := fun ⟨_, ok⟩ => match ok with
    | none => fun _ => False
    | some ⟨i, g⟩ =>
      if h : i = idx j₀ then
        match f j₀ (h ▸ g) with
        | none => fun _ => False
        | some ⟨s, _⟩ => s
      else fun _ => False
  obtain ⟨j₂, hj₀, hj₁⟩ := h_dir j₀ j₁
  obtain ⟨i, h₀, h₂, h_compat⟩ := h_comp hj₀
  obtain ⟨z, hz⟩ := h_nz i h₀
  cases h_fj2 : f j₂ (trG h₂ z) with
  | none =>
    have h_eq := h_compat z
    rw [h_fj2] at h_eq
    exact hz h_eq.symm
  | some val =>
    obtain ⟨s, hs⟩ := val
    have h_eq := h_compat z
    rw [h_fj2] at h_eq
    have h_s_in_j1 : j₁ (0, some ⟨idx j₀, trG h₀ z⟩) = s := by
      simp [j₁, ← h_eq, trX]
    obtain ⟨k₂, hk₂⟩ := hj₁ (0, some ⟨idx j₀, trG h₀ z⟩)
    exact hs ⟨k₂, hk₂.trans h_s_in_j1⟩

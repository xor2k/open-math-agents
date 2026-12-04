import OMAStatements.S_mo_75816

open OMA.S_mo_75816

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75816.main) := by
  intro h
  let G := Equiv.Perm (Fin 3)
  let A := (⊤ : Subgroup G)
  let φ : A →* MulAut A := MulAut.conj
  let N := Subgroup.normalClosure (relators A A φ)
  let q := QuotientGroup.mk' N
  let l := q.comp (Monoid.Coprod.inl : G →* Monoid.Coprod G G)
  let r := q.comp (Monoid.Coprod.inr : G →* Monoid.Coprod G G)
  have hl : Function.Injective l := h G G φ
  have hr (a b : A) : (r (b : G))⁻¹ * l (a : G) * r (b : G) =
      l (φ b a : G) := by
    have hm : (Monoid.Coprod.inr (b : G))⁻¹ * Monoid.Coprod.inl (a : G) *
        Monoid.Coprod.inr (b : G) * (Monoid.Coprod.inl (φ b a : G))⁻¹ ∈ N :=
      Subgroup.subset_normalClosure ⟨a, b, rfl⟩
    have he := (QuotientGroup.eq_one_iff _).2 hm
    change q _ = 1 at he
    apply mul_inv_eq_one.mp
    change q (Monoid.Coprod.inr (b : G))⁻¹ * q (Monoid.Coprod.inl (a : G)) *
      q (Monoid.Coprod.inr (b : G)) * (q (Monoid.Coprod.inl (φ b a : G)))⁻¹ = 1
    simpa only [map_mul, map_inv] using he
  have hc (a b c : A) : (φ (b * c) a : G) = (φ c (φ b a) : G) := by
    apply hl
    calc
      l (φ (b * c) a : G) = (r (↑(b * c) : G))⁻¹ * l (a : G) * r (↑(b * c) : G) :=
        (hr a (b * c)).symm
      _ = (r (c : G))⁻¹ * ((r (b : G))⁻¹ * l (a : G) * r (b : G)) * r (c : G) := by
        change (r ((b : G) * (c : G)))⁻¹ * l (a : G) * r ((b : G) * (c : G)) = _
        rw [map_mul]
        group
      _ = l (φ c (φ b a) : G) := by rw [hr a b, hr (φ b a) c]
  let b₀ : G := Equiv.swap (0 : Fin 3) 1
  let c₀ : G := Equiv.swap (1 : Fin 3) 2
  let b : A := ⟨b₀, Subgroup.mem_top _⟩
  let c : A := ⟨c₀, Subgroup.mem_top _⟩
  have he := hc b b c
  change (b₀ * c₀) * b₀ * (b₀ * c₀)⁻¹ = c₀ * (b₀ * b₀ * b₀⁻¹) * c₀⁻¹ at he
  have hv := congrArg (fun p : G => p (0 : Fin 3)) he
  change (0 : Fin 3) = 2 at hv
  exact (by decide : (0 : Fin 3) ≠ 2) hv

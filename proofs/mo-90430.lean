import OMAStatements.S_mo_90430
import Mathlib

open Function

theorem OMA.solution : type_of% @OMA.S_mo_90430.main := by
  intro n L hn h01 hs
  have hex : ∀ i, ∃ j, L i j = 1 ∧ ∀ k, L i k = 1 → k = j := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j, L i j ≠ 0 := by
      by_contra h
      push Not at h
      have := hs i
      simp [h] at this
    have hj1 : L i j = 1 := (h01 i j).resolve_left hj
    refine ⟨j, hj1, fun k hk => ?_⟩
    by_contra hkj
    have h2 : ∑ l ∈ ({j, k} : Finset (Fin n)), L i l ≤ ∑ l, L i l :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (Ne.symm hkj), hj1, hk, hs i] at h2
    omega
  choose f hf1 hf2 using hex
  have hLf : ∀ i j, L i j = if j = f i then 1 else 0 := by
    intro i j
    split_ifs with h
    · rw [h]; exact hf1 i
    · rcases h01 i j with h0 | h0
      · exact h0
      · exact absurd (hf2 i j h0) h
  haveI : NeZero n := ⟨by omega⟩
  classical
  let P : Finset (Fin n) := Finset.univ.filter (· ∈ periodicPts f)
  have hmemP : ∀ x, x ∈ P ↔ x ∈ periodicPts f := by intro x; simp [P]
  have hPne : 0 < P.card := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] 0)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm he.symm (by omega)
    refine Finset.card_pos.mpr ⟨f^[a] 0, (hmemP _).2 ?_⟩
    refine ⟨b - a, by omega, ?_⟩
    show f^[b - a] (f^[a] 0) = f^[a] 0
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact he.symm
  -- P is a perm minor
  have hPmin : OMA.S_mo_90430.IsPermMinor L P := by
    have hb := bijOn_periodicPts (f := f)
    let g : P → P := fun x => ⟨f x, (hmemP _).2 (hb.mapsTo ((hmemP _).1 x.2))⟩
    have hg : Bijective g := by
      constructor
      · intro x y hxy
        apply Subtype.ext
        exact hb.injOn ((hmemP _).1 x.2) ((hmemP _).1 y.2) (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨x, hx, hxy⟩ := hb.surjOn ((hmemP _).1 y.2)
        exact ⟨⟨x, (hmemP _).2 hx⟩, Subtype.ext hxy⟩
    refine ⟨Equiv.ofBijective g hg, fun i j => ?_⟩
    rw [hLf]
    simp [g, Subtype.ext_iff]
  refine ⟨P.card, hPne, Finset.card_le_univ _ |>.trans (by simp), P, ⟨rfl, hPmin⟩, ?_⟩
  rintro S ⟨hcard, σ, hσ⟩
  have hfσ : ∀ i : S, f i = σ i := by
    intro i
    have := hσ i (σ i)
    simp only [if_true] at this
    exact (hf2 i (σ i) this).symm
  have hSP : S ⊆ P := by
    intro x hx
    rw [hmemP]
    have hit : ∀ k : ℕ, ∀ i : S, f^[k] (i : Fin n) = ((σ ^ k) i : S) := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [Function.iterate_succ_apply, hfσ i, ih ⟨_, (σ i).2⟩]
        rw [pow_succ]; rfl
    refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
    show f^[orderOf σ] x = x
    have := hit (orderOf σ) ⟨x, hx⟩
    rw [pow_orderOf_eq_one] at this
    simpa using this
  exact (Finset.eq_of_subset_of_card_le hSP (by omega))

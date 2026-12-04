import OMAStatements.S_mo_422667

open OMA.S_mo_422667
open scoped BigOperators

lemma OMA.mo_422667_common_scale {ι : Type} [Fintype ι]
    (f : ι → ℚ) (hf : ∀ i, 0 < f i) :
    ∃ d : ℕ, ∃ g : ι → ℕ,
      (∀ i, 0 < g i) ∧ (∀ i, (g i : ℚ) = f i * (d : ℚ)) := by
  classical
  let d : ℕ := ∏ i, (f i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (f i).den_pos
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hcoeff (i : ι) : ∃ n : ℕ, 0 < n ∧ (n : ℚ) = f i * (d : ℚ) := by
    have hdiv : (f i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j : ι => (f j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdiv
    have hnonneg : 0 ≤ (f i).num := Rat.num_nonneg.mpr (le_of_lt (hf i))
    have hnum : ((f i).num.toNat : ℚ) = ((f i).num : ℚ) := by
      simpa only [Rat.intCast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.toNat_of_nonneg hnonneg)
    have hden : ((f i).den : ℚ) ≠ 0 := by
      exact_mod_cast (f i).den_nz
    have hfrac : ((f i).num : ℚ) / ((f i).den : ℚ) = f i := by
      rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hmul : f i * ((f i).den : ℚ) = ((f i).num : ℚ) :=
      (eq_div_iff hden).mp hfrac.symm
    have heq : (((f i).num.toNat * k : ℕ) : ℚ) = f i * (d : ℚ) := by
      rw [hk]
      simp only [Nat.cast_mul, hnum, ← mul_assoc, hmul]
    have hpos : (0 : ℚ) < (((f i).num.toNat * k : ℕ) : ℚ) := by
      rw [heq]
      exact mul_pos (hf i) hdq
    refine ⟨(f i).num.toNat * k, ?_, heq⟩
    exact_mod_cast hpos
  choose g hg using hcoeff
  exact ⟨d, g, fun i => (hg i).1, fun i => (hg i).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_422667.main := by
  constructor
  · intro E L R instL instR a b
    constructor
    · rintro ⟨x, y, hx, hy, hbalance⟩
      have hpos : ∀ i : L ⊕ R, 0 < Sum.elim x y i := by
        intro i
        cases i with
        | inl i => exact hx i
        | inr j => exact hy j
      obtain ⟨d, g, hgpos, hg⟩ := OMA.mo_422667_common_scale (Sum.elim x y) hpos
      refine ⟨fun i => g (Sum.inl i), fun j => g (Sum.inr j),
        fun i => hgpos (Sum.inl i), fun j => hgpos (Sum.inr j), ?_⟩
      intro e
      have hleft (i : L) : (g (Sum.inl i) : ℚ) = x i * (d : ℚ) :=
        hg (Sum.inl i)
      have hright (j : R) : (g (Sum.inr j) : ℚ) = y j * (d : ℚ) :=
        hg (Sum.inr j)
      apply Rat.natCast_inj.mp
      simpa only [Nat.cast_sum, Nat.cast_mul, hleft, hright, ← mul_assoc,
        Finset.sum_mul] using
        congrArg (fun t : ℚ => t * (d : ℚ)) (hbalance e)
    · rintro ⟨x, y, hx, hy, hbalance⟩
      refine ⟨fun i => (x i : ℚ), fun j => (y j : ℚ), ?_, ?_, ?_⟩
      · intro i
        change (0 : ℚ) < (x i : ℚ)
        exact_mod_cast hx i
      · intro j
        change (0 : ℚ) < (y j : ℚ)
        exact_mod_cast hy j
      · intro e
        simpa only [Nat.cast_sum, Nat.cast_mul] using
          congrArg (fun n : ℕ => (n : ℚ)) (hbalance e)
  · intro p q r s
    constructor
    · rintro ⟨hp, hq, hr, hs, hpr, hps, hqs⟩
      have hle : 5 * r ≤ q := by omega
      have hk : q - 5 * r + 5 * r = q := Nat.sub_add_cancel hle
      refine ⟨q - 5 * r, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨k, hk, hp, hq, hr, hs⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

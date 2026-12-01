import OMAStatements.S_mo_504200

/-!
Proof of the alternating-polynomial Pieri identity, multiplicity-one criterion,
and iterated exterior-square character identity for type A fundamental
representations.
-/

namespace OMA.S_mo_504200_Proof

open OMA.S_mo_504200

/-! ### Part 3: Iterated exterior-square character formula -/

private lemma two_mul_sum_powersetCard_two {α R : Type*} [DecidableEq α] [CommRing R]
    (S : Finset α) (f : α → R) :
    2 * ∑ p ∈ S.powersetCard 2, (∏ x ∈ p, f x) = (∑ x ∈ S, f x) ^ 2 - ∑ x ∈ S, (f x) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have h2 : (∅ : Finset α).powersetCard 2 = ∅ := by
      ext p
      simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty,
        iff_false, not_and]
      rintro rfl
      simp
    simp [h2]
  | @insert a s ha ih =>
    rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
    · have himg : ∑ p ∈ (s.powersetCard 1).image (insert a), (∏ x ∈ p, f x) =
          f a * ∑ x ∈ s, f x := by
        rw [Finset.sum_image]
        · have h1 : s.powersetCard 1 = s.image singleton := by
            ext q
            simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
            constructor
            · rintro ⟨hq, b, rfl⟩
              exact ⟨b, hq (Finset.mem_singleton_self b), rfl⟩
            · rintro ⟨b, hb, rfl⟩
              exact ⟨Finset.singleton_subset_iff.mpr hb, b, rfl⟩
          rw [h1, Finset.sum_image]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hba : a ∉ ({b} : Finset α) := by
              rw [Finset.mem_singleton]
              rintro rfl
              exact ha hb
            rw [Finset.prod_insert hba, Finset.prod_singleton]
          · intro b₁ _ b₂ _ heq
            exact Finset.singleton_injective heq
        · intro q₁ hq₁ q₂ hq₂ heq
          have ha₁ : a ∉ q₁ := fun h => ha ((Finset.mem_powersetCard.mp hq₁).1 h)
          have ha₂ : a ∉ q₂ := fun h => ha ((Finset.mem_powersetCard.mp hq₂).1 h)
          have h := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using h
      rw [mul_add, ih, himg, Finset.sum_insert ha, Finset.sum_insert ha]
      ring
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨q, _, rfl⟩
      exact ha ((Finset.mem_powersetCard.mp hp1).1 (Finset.mem_insert_self a q))

private lemma part3 (n m : ℕ) :
    8 * doubleWedgeCharacter n m =
      (elementary n m 1 ^ 2 - elementary n m 2) ^ 2 -
        2 * (elementary n m 2 ^ 2 - elementary n m 4) := by
  let basis := (Finset.univ : Finset (Fin n)).powersetCard m
  let w : Finset (Fin n) → Poly n := fun s => ∏ i ∈ s, (MvPolynomial.X i : Poly n)
  let c₁ := ∑ s ∈ basis, w s
  let c₂ := ∑ s ∈ basis, (w s) ^ 2
  let c₄ := ∑ s ∈ basis, (w s) ^ 4
  let u := ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s)
  have he1 : elementary n m 1 = c₁ := by
    simp only [elementary, pow_one, basis, c₁, w]
  have he2 : elementary n m 2 = c₂ := by
    simp only [elementary, basis, c₂, w]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_pow]
  have he4 : elementary n m 4 = c₄ := by
    simp only [elementary, basis, c₄, w]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_pow]
  have hd : doubleWedgeCharacter n m =
      ∑ p ∈ (basis.powersetCard 2).powersetCard 2, ∏ q ∈ p, (∏ s ∈ q, w s) := rfl
  have h1 : 2 * u = c₁ ^ 2 - c₂ := two_mul_sum_powersetCard_two basis w
  have h2 : 2 * ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s) ^ 2 = c₂ ^ 2 - c₄ := by
    have hsq : ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s) ^ 2 =
        ∑ q ∈ basis.powersetCard 2, ∏ s ∈ q, (w s) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Finset.prod_pow]
    have hpow : ∑ s ∈ basis, ((w s) ^ 2) ^ 2 = c₄ := by
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsq, two_mul_sum_powersetCard_two basis (fun s => (w s) ^ 2), hpow]
  have h3 : 2 * doubleWedgeCharacter n m =
      u ^ 2 - ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s) ^ 2 := by
    rw [hd]
    exact two_mul_sum_powersetCard_two (basis.powersetCard 2) (fun q => ∏ s ∈ q, w s)
  rw [he1, he2, he4]
  calc
    8 * doubleWedgeCharacter n m = 4 * (2 * doubleWedgeCharacter n m) := by ring
    _ = 4 * (u ^ 2 - ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s) ^ 2) := by rw [h3]
    _ = (2 * u) ^ 2 - 2 * (2 * ∑ q ∈ basis.powersetCard 2, (∏ s ∈ q, w s) ^ 2) := by ring
    _ = (c₁ ^ 2 - c₂) ^ 2 - 2 * (c₂ ^ 2 - c₄) := by rw [h1, h2]

/-! ### Part 2: Multiplicity-one criterion -/

private lemma part2 (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    ((Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n)).card = 1 ↔ min m (n - m) ≤ 2 := by
  let indices := (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n)
  have h1mem : 1 ∈ indices := by
    simp only [indices, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨0, rfl⟩, by omega⟩
  constructor
  · intro hcard
    change indices.card = 1 at hcard
    by_contra hnot
    rw [min_le_iff] at hnot
    push Not at hnot
    have hm3 : 3 ≤ m := by omega
    have hnm3 : m + 3 ≤ n := by omega
    have h3mem : 3 ∈ indices := by
      simp only [indices, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨1, rfl⟩, hnm3⟩
    have hsub : ({1, 3} : Finset ℕ) ⊆ indices := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ indices.card := by
      have := Finset.card_le_card hsub
      simpa using this
    omega
  · intro hmin
    have hind : indices = {1} := by
      ext r
      simp only [indices, Finset.mem_singleton, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hr1, hr_odd, hr2⟩
        rcases hr_odd with ⟨k, rfl⟩
        omega
      · rintro rfl
        exact ⟨by omega, ⟨0, rfl⟩, by omega⟩
    change indices.card = 1
    rw [hind, Finset.card_singleton]

/-! ### Part 1: Alternant Pieri identity -/

private noncomputable def alt (n : ℕ) (μ : Fin n → ℕ) : Poly n :=
  Matrix.det (fun i j : Fin n => (MvPolynomial.X j : Poly n) ^ μ i)

private def ρ (n : ℕ) (i : Fin n) : ℕ := n - 1 - i.val

private lemma alternant_eq_alt (n : ℕ) (w : Fin n → ℕ) :
    alternant n w = alt n (fun i => w i + ρ n i) := rfl

private lemma alternant_zero_eq_alt (n : ℕ) :
    alternant n (fun _ => 0) = alt n (ρ n) := by
  simp [alternant, alt, ρ]

private lemma alt_eq_zero_of_eq {n : ℕ} {μ : Fin n → ℕ} {i j : Fin n} (hij : i ≠ j)
    (hμ : μ i = μ j) : alt n μ = 0 := by
  let M : Matrix (Fin n) (Fin n) (Poly n) := fun r c => (MvPolynomial.X c : Poly n) ^ μ r
  change M.det = 0
  exact Matrix.det_zero_of_row_eq hij (funext fun k => by simp [M, hμ])

private lemma alt_comp_perm {n : ℕ} (μ : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) :
    alt n (μ ∘ τ) = ((Equiv.Perm.sign τ : ℤ) : Poly n) * alt n μ := by
  let M : Matrix (Fin n) (Fin n) (Poly n) := fun r c => (MvPolynomial.X c : Poly n) ^ μ r
  change (M.submatrix τ id).det = ((Equiv.Perm.sign τ : ℤ) : Poly n) * M.det
  rw [Matrix.det_permute]

private lemma alt_eq_sum_perm (n : ℕ) (ν : Fin n → ℕ) :
    alt n ν = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : Poly n) *
        ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ ν (σ i) := by
  let M : Matrix (Fin n) (Fin n) (Poly n) := fun r c => (MvPolynomial.X c : Poly n) ^ ν r
  change M.det = _
  exact Matrix.det_apply' M

private lemma alt_mul_elementary_term (n step : ℕ) (μ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : Poly n) *
        (∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ μ (σ i)) *
        (∏ j ∈ s, (MvPolynomial.X j : Poly n) ^ step) =
      ((Equiv.Perm.sign σ : ℤ) : Poly n) *
        ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^
          (μ (σ i) + if σ i ∈ s.image σ then step else 0) := by
  have hprod_s : (∏ j ∈ s, (MvPolynomial.X j : Poly n) ^ step) =
      ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ (if σ i ∈ s.image σ then step else 0) := by
    have h1 : (∏ j ∈ s, (MvPolynomial.X j : Poly n) ^ step) =
        ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (· ∈ s),
          (MvPolynomial.X i : Poly n) ^ step := by
      congr 1
      ext i
      simp
    rw [h1, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hmem : σ i ∈ s.image σ ↔ i ∈ s := by
      rw [Finset.mem_image]
      exact ⟨fun ⟨a, ha, hae⟩ => σ.injective hae ▸ ha, fun hi => ⟨i, hi, rfl⟩⟩
    by_cases hi : i ∈ s
    · simp [hmem.mpr hi, hi]
    · simp [mt hmem.mp hi, hi]
  rw [hprod_s, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add]

private lemma alt_mul_elementary_inner (n m step : ℕ) (μ : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : Poly n) *
        (∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ μ (σ i)) *
        elementary n m step =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        ((Equiv.Perm.sign σ : ℤ) : Poly n) *
          ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^
            (μ (σ i) + if σ i ∈ I then step else 0) := by
  rw [elementary, Finset.mul_sum]
  refine Finset.sum_nbij (fun s => s.image σ) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powersetCard] at hs ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective s σ.injective, hs.2]
  · intro s₁ _ s₂ _ heq
    exact Finset.image_injective σ.injective heq
  · intro I hI
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hI
    refine ⟨I.image σ.symm, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ σ.symm.injective, hI.2]⟩), ?_⟩
    ext i
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
    · intro hi
      exact ⟨σ.symm i, ⟨i, hi, rfl⟩, by simp⟩
  · intro s _
    exact alt_mul_elementary_term n step μ σ s

private lemma alt_mul_elementary (n m step : ℕ) (μ : Fin n → ℕ) :
    alt n μ * elementary n m step =
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        alt n (fun i => μ i + if i ∈ I then step else 0) := by
  calc
    alt n μ * elementary n m step
        = (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : Poly n) *
            ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ μ (σ i)) * elementary n m step := by
          rw [alt_eq_sum_perm]
    _ = ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : Poly n) *
            (∏ i : Fin n, (MvPolynomial.X i : Poly n) ^ μ (σ i)) * elementary n m step :=
          Finset.sum_mul _ _ _
    _ = ∑ σ : Equiv.Perm (Fin n),
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ((Equiv.Perm.sign σ : ℤ) : Poly n) *
              ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^
                (μ (σ i) + if σ i ∈ I then step else 0) :=
          Finset.sum_congr rfl fun σ _ => alt_mul_elementary_inner n m step μ σ
    _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : Poly n) *
              ∏ i : Fin n, (MvPolynomial.X i : Poly n) ^
                (μ (σ i) + if σ i ∈ I then step else 0) :=
          Finset.sum_comm
    _ = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          alt n (fun i => μ i + if i ∈ I then step else 0) :=
          Finset.sum_congr rfl fun I _ =>
            (alt_eq_sum_perm n (fun i => μ i + if i ∈ I then step else 0)).symm

private lemma mem_range_prefix_of_closed {n : ℕ} (I : Finset (Fin n)) (lo hi : ℕ)
    (hlh : lo ≤ hi) (hhi : hi ≤ n)
    (hclosed : ∀ (k : ℕ), lo ≤ k → ∀ (hk : k + 1 < hi),
      (⟨k + 1, by omega⟩ : Fin n) ∈ I → (⟨k, by omega⟩ : Fin n) ∈ I) :
    let c := (I.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)).card
    lo + c ≤ hi ∧ ∀ i : Fin n, lo ≤ i.val → i.val < hi → (i ∈ I ↔ i.val < lo + c) := by
  intro c
  let S := I.filter (fun i : Fin n => lo ≤ i.val ∧ i.val < hi)
  have hS_bound : ∀ i ∈ S, i.val < lo + c := by
    intro i hiS
    have hi_lo : lo ≤ i.val := (Finset.mem_filter.mp hiS).2.1
    have hi_hi : i.val < hi := (Finset.mem_filter.mp hiS).2.2
    have hi_I : i ∈ I := (Finset.mem_filter.mp hiS).1
    have hdown : ∀ d : ℕ, d ≤ i.val - lo → (⟨i.val - d, by omega⟩ : Fin n) ∈ S := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa [S, Finset.mem_filter] using ⟨hi_I, hi_lo, hi_hi⟩
      | succ d ih =>
        intro hd
        have hprev := (Finset.mem_filter.mp (ih (by omega))).1
        have hprev' : (⟨(i.val - (d + 1)) + 1, by omega⟩ : Fin n) ∈ I := by
          convert hprev using 1
          ext
          dsimp
          omega
        have hk_lt : (i.val - (d + 1)) + 1 < hi := by omega
        have hk_lo : lo ≤ i.val - (d + 1) := by omega
        have hsub : (⟨i.val - (d + 1), by omega⟩ : Fin n) ∈ I :=
          hclosed (i.val - (d + 1)) hk_lo hk_lt hprev'
        exact Finset.mem_filter.mpr ⟨hsub, by dsimp; omega, by dsimp; omega⟩
    have hinj : (Finset.range (i.val - lo + 1)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun d => (⟨i.val - d, by omega⟩ : Fin n)) ?_ ?_
      · intro d hd
        exact hdown d (by simp only [Finset.mem_coe, Finset.mem_range] at hd; omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
        have hv : i.val - d₁ = i.val - d₂ := Fin.ext_iff.mp heq
        omega
    change (Finset.range (i.val - lo + 1)).card ≤ c at hinj
    rw [Finset.card_range] at hinj
    omega
  have hloc : lo + c ≤ hi := by
    have hsub_le : S.card ≤ (Finset.range (hi - lo)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x.val - lo) ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := (Finset.mem_filter.mp hx₁).2
        have hx₂' := (Finset.mem_filter.mp hx₂).2
        exact Fin.ext (by dsimp at heq; omega)
    change c ≤ (Finset.range (hi - lo)).card at hsub_le
    rw [Finset.card_range] at hsub_le
    omega
  refine ⟨hloc, fun i hlo hhi_i => ?_⟩
  constructor
  · intro hiI
    exact hS_bound i (Finset.mem_filter.mpr ⟨hiI, hlo, hhi_i⟩)
  · intro hilt
    have himg : S.image (fun x : Fin n => x.val - lo) = Finset.range c := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        rw [Finset.mem_image] at ht
        rcases ht with ⟨x, hxS, rfl⟩
        have hx1 := hS_bound x hxS
        have hx2 := (Finset.mem_filter.mp hxS).2.1
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_range, Finset.card_image_of_injOn]
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := (Finset.mem_filter.mp hx₁).2
        have hx₂' := (Finset.mem_filter.mp hx₂).2
        exact Fin.ext (by dsimp at heq; omega)
    have hmem_range : i.val - lo ∈ Finset.range c := by
      rw [Finset.mem_range]
      omega
    rw [← himg, Finset.mem_image] at hmem_range
    rcases hmem_range with ⟨x, hxS, hxeq⟩
    have hx' := (Finset.mem_filter.mp hxS).2
    have hxi : x = i := Fin.ext (by omega)
    subst hxi
    exact (Finset.mem_filter.mp hxS).1

private lemma stepA (n m : ℕ) (hmn : m ≤ n) :
    alt n (ρ n) * elementary n m 1 =
      alt n (fun i => ρ n i + if i.val < m then 1 else 0) := by
  rw [alt_mul_elementary]
  let I₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hI₀ : I₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard m := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    nth_rw 1 [← Finset.card_fin m]
    symm
    refine Finset.card_bij (fun (k : Fin m) _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
    · intro k _; simp [I₀]
    · intro k₁ _ k₂ _ heq
      have hv : k₁.val = k₂.val := congrArg (fun x : Fin n => x.val) heq
      exact Fin.ext hv
    · intro i hi
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [Finset.sum_eq_single I₀]
  · refine congrArg (alt n) (funext fun i => ?_)
    simp [I₀]
  · intro I hI hne
    rw [Finset.mem_powersetCard] at hI
    by_cases hclosed : ∀ (k : ℕ), 0 ≤ k → ∀ (hk1 : k + 1 < n),
        (⟨k + 1, by omega⟩ : Fin n) ∈ I → (⟨k, by omega⟩ : Fin n) ∈ I
    · have hc := mem_range_prefix_of_closed I 0 n (Nat.zero_le n) (le_refl n) hclosed
      have hcard_eq : (I.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < n)).card = m := by
        have : I.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < n) = I := by
          ext i
          simp
        rw [this, hI.2]
      rw [hcard_eq] at hc
      have hII₀ : I = I₀ := by
        ext i
        simpa [I₀] using hc.2 i (Nat.zero_le _) i.isLt
      exact absurd hII₀ hne
    · push Not at hclosed
      rcases hclosed with ⟨k, _, hk1, hk1I, hkI⟩
      let i₀ : Fin n := ⟨k, by omega⟩
      let j₀ : Fin n := ⟨k + 1, hk1⟩
      have hi₀ : i₀ ∉ I := hkI
      have hj₀ : j₀ ∈ I := hk1I
      refine alt_eq_zero_of_eq (i := i₀) (j := j₀) (Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)) ?_
      simp only [ρ, hi₀, hj₀, ↓reduceIte, i₀, j₀]
      omega
  · intro habs
    exact absurd hI₀ habs

private lemma stepB (n m : ℕ) (hmn : m < n) :
    alt n (ρ n) * elementary n m 1 ^ 2 =
      ∑ r ∈ (Finset.range (m + 1)).filter (fun r => m + r ≤ n),
        alternant n (fun i => shape m r i.val) := by
  let μ₁ : Fin n → ℕ := fun i => ρ n i + if i.val < m then 1 else 0
  let valid := (Finset.range (m + 1)).filter (fun r => m + r ≤ n)
  let J_r : ℕ → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun i : Fin n => i.val < m - r ∨ (m ≤ i.val ∧ i.val < m + r))
  have hsq : alt n (ρ n) * elementary n m 1 ^ 2 =
      (alt n (ρ n) * elementary n m 1) * elementary n m 1 := by ring
  rw [hsq, stepA n m hmn.le, alt_mul_elementary]
  have hJ_mem : ∀ r ∈ valid, J_r r ∈ (Finset.univ : Finset (Fin n)).powersetCard m := by
    intro r hr
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsplit : J_r r = (Finset.univ.filter (fun i : Fin n => i.val < m - r)) ∪
        (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ i.val < m + r)) := by
      ext i
      simp only [J_r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < m - r))
        (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ i.val < m + r)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hc1 : (Finset.univ.filter (fun i : Fin n => i.val < m - r)).card = m - r := by
      calc (Finset.univ.filter (fun i : Fin n => i.val < m - r)).card
          = (Finset.univ : Finset (Fin (m - r))).card := by
            symm
            refine Finset.card_bij (fun (k : Fin (m - r)) _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
            · intro k _; simp
            · intro k₁ _ k₂ _ heq
              have hv : k₁.val = k₂.val := congrArg (fun x : Fin n => x.val) heq
              exact Fin.ext hv
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
        _ = m - r := Finset.card_fin _
    have hc2 : (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ i.val < m + r)).card = r := by
      calc (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ i.val < m + r)).card
          = (Finset.univ : Finset (Fin r)).card := by
            symm
            refine Finset.card_bij (fun (k : Fin r) _ => ⟨m + k.val, by omega⟩) ?_ ?_ ?_
            · intro k _; simp [Finset.mem_filter]
            · intro k₁ _ k₂ _ heq
              have hv : m + k₁.val = m + k₂.val := congrArg (fun x : Fin n => x.val) heq
              exact Fin.ext (by omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val - m, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        _ = r := Finset.card_fin _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hJ_inj : ∀ r₁ ∈ valid, ∀ r₂ ∈ valid, J_r r₁ = J_r r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : (⟨m + r₁, by omega⟩ : Fin n) ∈ J_r r₂ := by
        simp only [J_r, Finset.mem_filter, Finset.mem_univ, true_and]; right; omega
      rw [← heq] at hmem
      simp only [J_r, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    · have hmem : (⟨m + r₂, by omega⟩ : Fin n) ∈ J_r r₁ := by
        simp only [J_r, Finset.mem_filter, Finset.mem_univ, true_and]; right; omega
      rw [heq] at hmem
      simp only [J_r, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
  have hJ_alt : ∀ r ∈ valid,
      alt n (fun i => μ₁ i + if i ∈ J_r r then 1 else 0) =
        alternant n (fun i => shape m r i.val) := by
    intro r hr
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr
    rw [alternant_eq_alt]
    refine congrArg (alt n) (funext fun i => ?_)
    simp only [μ₁, J_r, Finset.mem_filter, Finset.mem_univ, true_and, shape]
    by_cases h1 : i.val < m - r
    · have h2 : i.val < m := by omega
      have hnotm : ¬ m ≤ i.val := by omega
      simp [h1, h2, hnotm]; omega
    · by_cases h2 : i.val < m
      · have h3 : i.val < m + r := by omega
        have hnotm : ¬ m ≤ i.val := by omega
        simp [h1, h2, h3, hnotm]; omega
      · by_cases h3 : i.val < m + r
        · have hm_le : m ≤ i.val := by omega
          simp [h1, h2, h3, hm_le]; omega
        · simp [h1, h2, h3]
  have hsub : valid.image J_r ⊆ (Finset.univ : Finset (Fin n)).powersetCard m := by
    intro J hJ
    rw [Finset.mem_image] at hJ
    rcases hJ with ⟨r, hr, rfl⟩
    exact hJ_mem r hr
  have hzero : ∀ J ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      J ∉ valid.image J_r → alt n (fun i => μ₁ i + if i ∈ J then 1 else 0) = 0 := by
    intro J hJ hnot
    rw [Finset.mem_powersetCard] at hJ
    by_cases hclosed_lo : ∀ (k : ℕ), 0 ≤ k → ∀ (hk : k + 1 < m),
        (⟨k + 1, by omega⟩ : Fin n) ∈ J → (⟨k, by omega⟩ : Fin n) ∈ J
    · by_cases hclosed_hi : ∀ (k : ℕ), m ≤ k → ∀ (hk : k + 1 < n),
          (⟨k + 1, by omega⟩ : Fin n) ∈ J → (⟨k, by omega⟩ : Fin n) ∈ J
      · exfalso
        apply hnot
        rw [Finset.mem_image]
        have hlo := mem_range_prefix_of_closed J 0 m (Nat.zero_le m) hmn.le hclosed_lo
        have hhi := mem_range_prefix_of_closed J m n hmn.le (le_refl n) hclosed_hi
        let a := (J.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < m)).card
        let b := (J.filter (fun i : Fin n => m ≤ i.val ∧ i.val < n)).card
        have hab : a + b = m := by
          have hpart : J = J.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < m) ∪
              J.filter (fun i : Fin n => m ≤ i.val ∧ i.val < n) := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Nat.zero_le, true_and]
            have hi := i.isLt
            by_cases hmem : i ∈ J <;> simp [hmem] <;> omega
          have hdisj : Disjoint (J.filter (fun i : Fin n => 0 ≤ i.val ∧ i.val < m))
              (J.filter (fun i : Fin n => m ≤ i.val ∧ i.val < n)) := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter] at hi1 hi2
            omega
          change (J.filter _).card + (J.filter _).card = m
          rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hJ.2]
        have hm_b : m + b ≤ n := by
          change m + (J.filter (fun i : Fin n => m ≤ i.val ∧ i.val < n)).card ≤ n
          exact hhi.1
        refine ⟨b, by simp only [valid, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hm_b⟩, ?_⟩
        ext i
        simp only [J_r, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases him : i.val < m
        · have hi_lo := hlo.2 i (Nat.zero_le _) him
          change i ∈ J ↔ i.val < 0 + a at hi_lo
          rw [hi_lo]
          dsimp only [a, b] at hab ⊢
          omega
        · have hi_hi := hhi.2 i (by omega) i.isLt
          change i ∈ J ↔ i.val < m + b at hi_hi
          rw [hi_hi]
          dsimp only [a, b] at hab ⊢
          omega
      · push Not at hclosed_hi
        rcases hclosed_hi with ⟨k, hkm, hk1, hk1J, hkJ⟩
        let i₀ : Fin n := ⟨k, by omega⟩
        let j₀ : Fin n := ⟨k + 1, hk1⟩
        have hi₀ : i₀ ∉ J := hkJ
        have hj₀ : j₀ ∈ J := hk1J
        refine alt_eq_zero_of_eq (i := i₀) (j := j₀) (Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)) ?_
        have h1 : ¬ i₀.val < m := by dsimp [i₀]; omega
        have h2 : ¬ j₀.val < m := by dsimp [j₀]; omega
        simp only [μ₁, ρ, hi₀, hj₀, h1, h2, ↓reduceIte, i₀, j₀]
        omega
    · push Not at hclosed_lo
      rcases hclosed_lo with ⟨k, _, hk1, hk1J, hkJ⟩
      let i₀ : Fin n := ⟨k, by omega⟩
      let j₀ : Fin n := ⟨k + 1, by omega⟩
      have hi₀ : i₀ ∉ J := hkJ
      have hj₀ : j₀ ∈ J := hk1J
      refine alt_eq_zero_of_eq (i := i₀) (j := j₀) (Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)) ?_
      have h1 : i₀.val < m := by dsimp [i₀]; omega
      have h2 : j₀.val < m := by dsimp [j₀]; omega
      simp only [μ₁, ρ, hi₀, hj₀, h1, h2, ↓reduceIte, i₀, j₀]
      omega
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => hJ_inj r₁ hr₁ r₂ hr₂ heq)]
  exact Finset.sum_congr rfl hJ_alt

private lemma mem_parity_prefix_of_step2_closed {n : ℕ} (I : Finset (Fin n)) (p : ℕ) (hp : p < 2)
    (hclosed2 : ∀ (k : ℕ) (hk2 : k + 2 < n),
      (⟨k + 2, hk2⟩ : Fin n) ∈ I → (⟨k, by omega⟩ : Fin n) ∈ I) :
    let S := I.filter (fun i : Fin n => i.val % 2 = p)
    ∀ i : Fin n, i ∈ S ↔ i.val % 2 = p ∧ i.val < 2 * S.card + p := by
  intro S
  have hS_bound : ∀ i ∈ S, i.val < 2 * S.card + p := by
    intro i hiS
    have hip : i.val % 2 = p := (Finset.mem_filter.mp hiS).2
    have hiI : i ∈ I := (Finset.mem_filter.mp hiS).1
    have hdown : ∀ d : ℕ, 2 * d ≤ i.val → (⟨i.val - 2 * d, by omega⟩ : Fin n) ∈ S := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa [S, Finset.mem_filter] using ⟨hiI, hip⟩
      | succ d ih =>
        intro hd
        have hprev := (Finset.mem_filter.mp (ih (by omega))).1
        have hprev' : (⟨(i.val - 2 * (d + 1)) + 2, by omega⟩ : Fin n) ∈ I := by
          convert hprev using 1
          ext
          dsimp
          omega
        have hk2 : (i.val - 2 * (d + 1)) + 2 < n := by omega
        have hsub : (⟨i.val - 2 * (d + 1), by omega⟩ : Fin n) ∈ I :=
          hclosed2 (i.val - 2 * (d + 1)) hk2 hprev'
        exact Finset.mem_filter.mpr ⟨hsub, by dsimp; omega⟩
    have hinj : (Finset.range (i.val / 2 + 1)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun d => (⟨i.val - 2 * d, by omega⟩ : Fin n)) ?_ ?_
      · intro d hd
        exact hdown d (by simp only [Finset.mem_coe, Finset.mem_range] at hd; omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
        have hv : i.val - 2 * d₁ = i.val - 2 * d₂ := Fin.ext_iff.mp heq
        omega
    rw [Finset.card_range] at hinj
    omega
  intro i
  constructor
  · intro hiS
    exact ⟨(Finset.mem_filter.mp hiS).2, hS_bound i hiS⟩
  · rintro ⟨hip, hilt⟩
    have himg : S.image (fun x : Fin n => x.val / 2) = Finset.range S.card := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro t ht
        rw [Finset.mem_image] at ht
        rcases ht with ⟨x, hxS, rfl⟩
        have hx1 := hS_bound x hxS
        have hx2 := (Finset.mem_filter.mp hxS).2
        rw [Finset.mem_range]
        omega
      · rw [Finset.card_range, Finset.card_image_of_injOn]
        intro x₁ hx₁ x₂ hx₂ heq
        have hx₁' := (Finset.mem_filter.mp hx₁).2
        have hx₂' := (Finset.mem_filter.mp hx₂).2
        exact Fin.ext (by dsimp at heq; omega)
    have hmem_range : i.val / 2 ∈ Finset.range S.card := by
      rw [Finset.mem_range]
      omega
    rw [← himg, Finset.mem_image] at hmem_range
    rcases hmem_range with ⟨x, hxS, hxeq⟩
    have hx' := (Finset.mem_filter.mp hxS).2
    have hxi : x = i := Fin.ext (by omega)
    subst hxi
    exact hxS

private def swapBlocks (n a : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | r + 1 =>
    if h : a + 2 * r + 1 < n then
      Equiv.swap (⟨a + 2 * r, by omega⟩ : Fin n) ⟨a + 2 * r + 1, h⟩ * swapBlocks n a r
    else 1

private lemma sign_swapBlocks (n a r : ℕ) (h : a + 2 * r ≤ n) :
    Equiv.Perm.sign (swapBlocks n a r) = (-1 : ℤˣ) ^ r := by
  induction r with
  | zero => simp [swapBlocks]
  | succ r ih =>
    have h1 : a + 2 * r + 1 < n := by omega
    simp only [swapBlocks, h1, ↓reduceDIte, Equiv.Perm.sign_mul, ih (by omega)]
    rw [Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega)), pow_succ']

private lemma val_swapBlocks (n a r : ℕ) (h : a + 2 * r ≤ n) (i : Fin n) :
    (swapBlocks n a r i).val =
      if a ≤ i.val ∧ i.val < a + 2 * r then
        (if (i.val - a) % 2 = 0 then i.val + 1 else i.val - 1)
      else i.val := by
  induction r with
  | zero => simp [swapBlocks]
  | succ r ih =>
    have h1 : a + 2 * r + 1 < n := by omega
    simp only [swapBlocks, h1, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
    have hih := ih (by omega)
    let u : Fin n := ⟨a + 2 * r, by omega⟩
    let v : Fin n := ⟨a + 2 * r + 1, h1⟩
    by_cases hlt : a ≤ i.val ∧ i.val < a + 2 * r
    · have hp_lt : (swapBlocks n a r i).val < a + 2 * r := by
        rw [hih, if_pos hlt]
        split_ifs <;> omega
      have hne_u : swapBlocks n a r i ≠ u := Fin.ne_of_val_ne (by dsimp [u]; omega)
      have hne_v : swapBlocks n a r i ≠ v := Fin.ne_of_val_ne (by dsimp [v]; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne_u hne_v, hih]
      simp only [hlt.1, hlt.2, and_self, ↓reduceIte, show i.val < a + 2 * (r + 1) by omega]
    · have hfix : swapBlocks n a r i = i := Fin.ext (by rw [hih, if_neg hlt])
      rw [hfix]
      by_cases hi_u : i = u
      · rw [hi_u, Equiv.swap_apply_left]
        dsimp only [u, v]
        split_ifs <;> omega
      · by_cases hi_v : i = v
        · rw [hi_v, Equiv.swap_apply_right]
          dsimp only [u, v]
          split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne hi_u hi_v]
          have hnot : ¬ (a ≤ i.val ∧ i.val < a + 2 * (r + 1)) := by
            have hu' : i.val ≠ a + 2 * r := fun heq => hi_u (Fin.ext heq)
            have hv' : i.val ≠ a + 2 * r + 1 := fun heq => hi_v (Fin.ext heq)
            omega
          simp [hnot]

private lemma stepC (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    alt n (ρ n) * elementary n m 2 =
      ∑ r ∈ (Finset.range (m + 1)).filter (fun r => m + r ≤ n),
        (-1 : ℤ) ^ r * alternant n (fun i => shape m r i.val) := by
  let valid := (Finset.range (m + 1)).filter (fun r => m + r ≤ n)
  let I_r : ℕ → Finset (Fin n) := fun r =>
    Finset.univ.filter (fun i : Fin n =>
      i.val < m - r ∨ (m - r ≤ i.val ∧ i.val < m + r ∧ (i.val - (m - r)) % 2 = 1))
  rw [alt_mul_elementary]
  have hI_mem : ∀ r ∈ valid, I_r r ∈ (Finset.univ : Finset (Fin n)).powersetCard m := by
    intro r hr
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hsplit : I_r r = (Finset.univ.filter (fun i : Fin n => i.val < m - r)) ∪
        (Finset.univ.filter (fun i : Fin n =>
          m - r ≤ i.val ∧ i.val < m + r ∧ (i.val - (m - r)) % 2 = 1)) := by
      ext i
      simp only [I_r, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < m - r))
        (Finset.univ.filter (fun i : Fin n =>
          m - r ≤ i.val ∧ i.val < m + r ∧ (i.val - (m - r)) % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hc1 : (Finset.univ.filter (fun i : Fin n => i.val < m - r)).card = m - r := by
      calc (Finset.univ.filter (fun i : Fin n => i.val < m - r)).card
          = (Finset.univ : Finset (Fin (m - r))).card := by
            symm
            refine Finset.card_bij (fun (k : Fin (m - r)) _ => ⟨k.val, by omega⟩) ?_ ?_ ?_
            · intro k _; simp
            · intro k₁ _ k₂ _ heq
              have hv : k₁.val = k₂.val := congrArg (fun x : Fin n => x.val) heq
              exact Fin.ext hv
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
        _ = m - r := Finset.card_fin _
    have hc2 : (Finset.univ.filter (fun i : Fin n =>
        m - r ≤ i.val ∧ i.val < m + r ∧ (i.val - (m - r)) % 2 = 1)).card = r := by
      calc (Finset.univ.filter (fun i : Fin n =>
            m - r ≤ i.val ∧ i.val < m + r ∧ (i.val - (m - r)) % 2 = 1)).card
          = (Finset.univ : Finset (Fin r)).card := by
            symm
            refine Finset.card_bij (fun (k : Fin r) _ => ⟨(m - r) + 2 * k.val + 1, by omega⟩) ?_ ?_ ?_
            · intro k _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            · intro k₁ _ k₂ _ heq
              have hv : (m - r) + 2 * k₁.val + 1 = (m - r) + 2 * k₂.val + 1 := Fin.ext_iff.mp heq
              exact Fin.ext (by omega)
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact ⟨⟨(i.val - (m - r)) / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        _ = r := Finset.card_fin _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hc1, hc2]
    omega
  have hI_inj : ∀ r₁ ∈ valid, ∀ r₂ ∈ valid, I_r r₁ = I_r r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : (⟨m - r₂, by omega⟩ : Fin n) ∈ I_r r₁ := by
        simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and]; left; omega
      rw [heq] at hmem
      simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
    · have hmem : (⟨m - r₁, by omega⟩ : Fin n) ∈ I_r r₂ := by
        simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and]; left; omega
      rw [← heq] at hmem
      simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      omega
  have hI_alt : ∀ r ∈ valid,
      alt n (fun i => ρ n i + if i ∈ I_r r then 2 else 0) =
        ((-1 : ℤ) ^ r : Poly n) * alternant n (fun i => shape m r i.val) := by
    intro r hr
    simp only [valid, Finset.mem_filter, Finset.mem_range] at hr
    let τ := swapBlocks n (m - r) r
    have hτ_bound : (m - r) + 2 * r ≤ n := by omega
    have hcomp : (fun i : Fin n => shape m r i.val + ρ n i) =
        (fun i => ρ n i + if i ∈ I_r r then 2 else 0) ∘ τ := by
      ext i
      dsimp only [Function.comp_apply]
      have hv := val_swapBlocks n (m - r) r hτ_bound i
      change (τ i).val = _ at hv
      have hi_range : i.val < n := i.isLt
      simp only [shape, ρ, I_r, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.val < m - r
      · have hnot : ¬ (m - r ≤ i.val ∧ i.val < m - r + 2 * r) := by omega
        rw [if_neg hnot] at hv
        rw [hv, if_pos h1, if_pos (Or.inl h1)]
        omega
      · by_cases h2 : i.val < m + r
        · have hcond : m - r ≤ i.val ∧ i.val < m - r + 2 * r := by omega
          rw [if_pos hcond] at hv
          by_cases hpar : (i.val - (m - r)) % 2 = 0
          · rw [if_pos hpar] at hv
            have hmem : (τ i).val < m - r ∨
                (m - r ≤ (τ i).val ∧ (τ i).val < m + r ∧ ((τ i).val - (m - r)) % 2 = 1) := by
              right; omega
            rw [if_neg h1, if_pos h2, if_pos hmem, hv]
            omega
          · rw [if_neg hpar] at hv
            have hnotmem : ¬ ((τ i).val < m - r ∨
                (m - r ≤ (τ i).val ∧ (τ i).val < m + r ∧ ((τ i).val - (m - r)) % 2 = 1)) := by
              omega
            rw [if_neg h1, if_pos h2, if_neg hnotmem, hv]
            omega
        · have hnot : ¬ (m - r ≤ i.val ∧ i.val < m - r + 2 * r) := by omega
          rw [if_neg hnot] at hv
          have hnotmem : ¬ ((τ i).val < m - r ∨
              (m - r ≤ (τ i).val ∧ (τ i).val < m + r ∧ ((τ i).val - (m - r)) % 2 = 1)) := by
            omega
          simp only [hv, h1, h2, false_and, and_false, or_self, ↓reduceIte]
          omega
    have hperm := alt_comp_perm (fun i => ρ n i + if i ∈ I_r r then 2 else 0) τ
    rw [← hcomp, ← alternant_eq_alt] at hperm
    have hsign : ((Equiv.Perm.sign τ : ℤ) : Poly n) = ((-1 : ℤ) ^ r : Poly n) := by
      rw [sign_swapBlocks n (m - r) r hτ_bound]
      push_cast
      rfl
    rw [hsign] at hperm
    have hτ2 : ((-1 : ℤ) ^ r : Poly n) * ((-1 : ℤ) ^ r : Poly n) = 1 := by
      rw [← mul_pow]
      simp
    calc
      alt n (fun i => ρ n i + if i ∈ I_r r then 2 else 0)
          = 1 * alt n (fun i => ρ n i + if i ∈ I_r r then 2 else 0) := (one_mul _).symm
      _ = (((-1 : ℤ) ^ r : Poly n) * ((-1 : ℤ) ^ r : Poly n)) *
            alt n (fun i => ρ n i + if i ∈ I_r r then 2 else 0) := by rw [hτ2]
      _ = ((-1 : ℤ) ^ r : Poly n) *
            (((-1 : ℤ) ^ r : Poly n) * alt n (fun i => ρ n i + if i ∈ I_r r then 2 else 0)) :=
            mul_assoc _ _ _
      _ = ((-1 : ℤ) ^ r : Poly n) * alternant n (fun i => shape m r i.val) := by rw [← hperm]
  have hsub : valid.image I_r ⊆ (Finset.univ : Finset (Fin n)).powersetCard m := by
    intro I hI
    rw [Finset.mem_image] at hI
    rcases hI with ⟨r, hr, rfl⟩
    exact hI_mem r hr
  have hzero : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      I ∉ valid.image I_r → alt n (fun i => ρ n i + if i ∈ I then 2 else 0) = 0 := by
    intro I hI hnot
    rw [Finset.mem_powersetCard] at hI
    by_cases hclosed2 : ∀ (k : ℕ) (hk2 : k + 2 < n),
        (⟨k + 2, hk2⟩ : Fin n) ∈ I → (⟨k, by omega⟩ : Fin n) ∈ I
    · exfalso
      apply hnot
      rw [Finset.mem_image]
      let E := I.filter (fun i : Fin n => i.val % 2 = 0)
      let O := I.filter (fun i : Fin n => i.val % 2 = 1)
      have hEO : E.card + O.card = m := by
        have hpart : I = E ∪ O := by
          ext i
          simp only [E, O, Finset.mem_union, Finset.mem_filter]
          by_cases hi : i ∈ I <;> simp [hi] <;> omega
        have hdisj : Disjoint E O := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [E, O, Finset.mem_filter] at hi1 hi2
          omega
        rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hI.2]
      have hE := mem_parity_prefix_of_step2_closed I 0 (by omega) hclosed2
      have hO := mem_parity_prefix_of_step2_closed I 1 (by omega) hclosed2
      let a := E.card
      let b := O.card
      have hab : a + b = m := hEO
      by_cases hba : b < a
      · let r := a - b - 1
        have h2an : 2 * a - 1 ≤ n := by
          have ha_pos : 0 < a := by omega
          have hlast : a - 1 < a := by omega
          have hex : ∃ x ∈ E, x.val / 2 = a - 1 := by
            have himg : E.image (fun x : Fin n => x.val / 2) = Finset.range a := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro t ht
                rw [Finset.mem_image] at ht
                rcases ht with ⟨x, hxE, rfl⟩
                have := (hE x).mp hxE
                rw [Finset.mem_range]
                dsimp only [E, a] at *
                omega
              · rw [Finset.card_range, Finset.card_image_of_injOn]
                intro x₁ hx₁ x₂ hx₂ heq
                have h1 := (hE x₁).mp hx₁
                have h2 := (hE x₂).mp hx₂
                exact Fin.ext (by dsimp at heq; omega)
            have hmem := Finset.mem_range.mpr hlast
            rw [← himg, Finset.mem_image] at hmem
            exact hmem
          rcases hex with ⟨x, hxE, hxd⟩
          have hx1 := ((hE x).mp hxE).1
          have hx2 := x.isLt
          omega
        have hr_valid : r ∈ valid := by
          simp only [valid, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        refine ⟨r, hr_valid, ?_⟩
        ext i
        simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiE := hE i
        have hiO := hO i
        have hEO_mem : i ∈ I ↔ i ∈ E ∨ i ∈ O := by
          simp only [E, O, Finset.mem_filter]
          by_cases hi : i ∈ I <;> simp [hi] <;> omega
        rw [hEO_mem, hiE, hiO]
        dsimp only [E, O, a, b, r] at hab hba h2an ⊢
        omega
      · let r := b - a
        have h2bn : 2 * b ≤ n := by
          by_cases hb0 : b = 0
          · omega
          · have hlast : b - 1 < b := by omega
            have hex : ∃ x ∈ O, x.val / 2 = b - 1 := by
              have himg : O.image (fun x : Fin n => x.val / 2) = Finset.range b := by
                refine Finset.eq_of_subset_of_card_le ?_ ?_
                · intro t ht
                  rw [Finset.mem_image] at ht
                  rcases ht with ⟨x, hxO, rfl⟩
                  have := (hO x).mp hxO
                  rw [Finset.mem_range]
                  dsimp only [O, b] at *
                  omega
                · rw [Finset.card_range, Finset.card_image_of_injOn]
                  intro x₁ hx₁ x₂ hx₂ heq
                  have h1 := (hO x₁).mp hx₁
                  have h2 := (hO x₂).mp hx₂
                  exact Fin.ext (by dsimp at heq; omega)
              have hmem := Finset.mem_range.mpr hlast
              rw [← himg, Finset.mem_image] at hmem
              exact hmem
            rcases hex with ⟨x, hxO, hxd⟩
            have hx1 := ((hO x).mp hxO).1
            have hx2 := x.isLt
            omega
        have hr_valid : r ∈ valid := by
          simp only [valid, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        refine ⟨r, hr_valid, ?_⟩
        ext i
        simp only [I_r, Finset.mem_filter, Finset.mem_univ, true_and]
        have hiE := hE i
        have hiO := hO i
        have hEO_mem : i ∈ I ↔ i ∈ E ∨ i ∈ O := by
          simp only [E, O, Finset.mem_filter]
          by_cases hi : i ∈ I <;> simp [hi] <;> omega
        rw [hEO_mem, hiE, hiO]
        dsimp only [E, O, a, b, r] at hab hba h2bn ⊢
        omega
    · push Not at hclosed2
      rcases hclosed2 with ⟨k, hk2, hk2I, hkI⟩
      let i₀ : Fin n := ⟨k, by omega⟩
      let j₀ : Fin n := ⟨k + 2, hk2⟩
      have hi₀ : i₀ ∉ I := hkI
      have hj₀ : j₀ ∈ I := hk2I
      refine alt_eq_zero_of_eq (i := i₀) (j := j₀) (Fin.ne_of_val_ne (by dsimp [i₀, j₀]; omega)) ?_
      simp only [ρ, hi₀, hj₀, ↓reduceIte, i₀, j₀]
      omega
  rw [← Finset.sum_subset hsub hzero, Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq => hI_inj r₁ hr₁ r₂ hr₂ heq)]
  refine Finset.sum_congr rfl fun r hr => hI_alt r hr

private lemma part1 (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    alternant n (fun _ => 0) * (elementary n m 1 ^ 2 - elementary n m 2) =
      2 * (∑ r ∈ (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n),
        alternant n (fun i => shape m r i.val)) := by
  let valid := (Finset.range (m + 1)).filter (fun r => m + r ≤ n)
  let indices := (Finset.range (m + 1)).filter (fun r => Odd r ∧ m + r ≤ n)
  rw [alternant_zero_eq_alt, mul_sub, stepB n m hmn, stepC n m hm hmn, ← Finset.sum_sub_distrib]
  have hterm : ∀ r ∈ valid,
      alternant n (fun i => shape m r i.val) -
          (-1 : ℤ) ^ r * alternant n (fun i => shape m r i.val) =
        if Odd r then 2 * alternant n (fun i => shape m r i.val) else 0 := by
    intro r _
    by_cases hr : Odd r
    · rw [if_pos hr]
      simp only [Int.cast_neg, Int.cast_one, Odd.neg_one_pow hr]
      ring
    · rw [if_neg hr]
      simp only [Int.cast_neg, Int.cast_one, Even.neg_one_pow (Nat.not_odd_iff_even.mp hr)]
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  congr 2
  ext r
  simp only [valid, Finset.mem_filter, Finset.mem_range]
  tauto

end OMA.S_mo_504200_Proof

theorem OMA.solution : type_of% @OMA.S_mo_504200.main := by
  intro n m hm hmn
  exact ⟨OMA.S_mo_504200_Proof.part1 n m hm hmn,
    OMA.S_mo_504200_Proof.part2 n m hm hmn,
    OMA.S_mo_504200_Proof.part3 n m⟩
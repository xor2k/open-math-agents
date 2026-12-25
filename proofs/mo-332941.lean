import OMAStatements.S_mo_332941

/-!
Source: https://mathoverflow.net/questions/332941
Credit: @Kay0k1

Exact classification and unique extension of morphisms of the multiplicative
group G_m (coordinate Hopf algebra R[T, T^-1] = AddMonoidAlgebra R Z) over
any integral domain R:
(1) Every unit u in (AddMonoidAlgebra R Z)^x is a single monomial r * T^n for
    r in R^x and n in Z;
(2) Every normalized unit (counit sum = 1, i.e., a group-scheme homomorphism
    G_m -> G_m) equals T^n for a unique n in Z;
(3) Unique extension from any integral domain base change R ->+* S (such as
    localization R ->+* R_s on a dense open D(s) or R ->+* Frac(R)): every
    normalized unit u in S[T, T^-1]^x extends uniquely to a normalized unit
    v in R[T, T^-1]^x mapping to u under the induced ring homomorphism.
Covers the split torus G_m case of extending semiabelian homomorphisms; does
not prove the general abelian-variety Neron mapping property over normal schemes.
-/

open OMA.S_mo_332941
open AddMonoidAlgebra

private lemma unit_eq_single {R : Type*} [CommRing R] [IsDomain R]
    (u : (AddMonoidAlgebra R ℤ)ˣ) :
    ∃ (r : Rˣ) (n : ℤ), (u : AddMonoidAlgebra R ℤ) = single n (r : R) := by
  let p : AddMonoidAlgebra R ℤ := u
  let q : AddMonoidAlgebra R ℤ := ((u⁻¹ : (AddMonoidAlgebra R ℤ)ˣ) : AddMonoidAlgebra R ℤ)
  have hpq : p * q = 1 := u.mul_inv
  have hp_ne : p.coeff.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    have hp0 : p = 0 := by ext k; simpa using congrArg (fun f : ℤ →₀ R => f k) h
    have : (1 : AddMonoidAlgebra R ℤ) = 0 := by rw [← hpq, hp0, zero_mul]
    exact one_ne_zero this
  have hq_ne : q.coeff.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
    have hq0 : q = 0 := by ext k; simpa using congrArg (fun f : ℤ →₀ R => f k) h
    have : (1 : AddMonoidAlgebra R ℤ) = 0 := by rw [← hpq, hq0, mul_zero]
    exact one_ne_zero this
  let a := p.coeff.support.min' hp_ne
  let b := p.coeff.support.max' hp_ne
  let c := q.coeff.support.min' hq_ne
  let d := q.coeff.support.max' hq_ne
  have ha_mem : a ∈ p.coeff.support := Finset.min'_mem _ hp_ne
  have hb_mem : b ∈ p.coeff.support := Finset.max'_mem _ hp_ne
  have hc_mem : c ∈ q.coeff.support := Finset.min'_mem _ hq_ne
  have hd_mem : d ∈ q.coeff.support := Finset.max'_mem _ hq_ne
  have hmin_mul : (p * q).coeff (a + c) = p.coeff a * q.coeff c := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single a]
    · rw [Finsupp.sum_eq_single c]
      · simp
      · intro y hy hne
        have hcy : c < y := lt_of_le_of_ne (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hy)) (Ne.symm hne)
        have : a + y ≠ a + c := by omega
        simp [this]
      · intro _; simp
    · intro x hx hne
      apply Finset.sum_eq_zero
      intro y hy
      have hax : a < x := lt_of_le_of_ne (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr hx)) (Ne.symm hne)
      have hcy : c ≤ y := Finset.min'_le _ _ hy
      have : x + y ≠ a + c := by omega
      simp [this]
    · intro _; simp
  have hmax_mul : (p * q).coeff (b + d) = p.coeff b * q.coeff d := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single b]
    · rw [Finsupp.sum_eq_single d]
      · simp
      · intro y hy hne
        have hyd : y < d := lt_of_le_of_ne (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hy)) hne
        have : b + y ≠ b + d := by omega
        simp [this]
      · intro _; simp
    · intro x hx hne
      apply Finset.sum_eq_zero
      intro y hy
      have hxb : x < b := lt_of_le_of_ne (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hx)) hne
      have hyd : y ≤ d := Finset.le_max' _ _ hy
      have : x + y ≠ b + d := by omega
      simp [this]
    · intro _; simp
  have hmin_ne : (p * q).coeff (a + c) ≠ 0 := by
    rw [hmin_mul]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha_mem) (Finsupp.mem_support_iff.mp hc_mem)
  have hmax_ne : (p * q).coeff (b + d) ≠ 0 := by
    rw [hmax_mul]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hb_mem) (Finsupp.mem_support_iff.mp hd_mem)
  have hac : a + c = 0 := by
    by_contra h
    rw [hpq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne h] at hmin_ne
    exact hmin_ne rfl
  have hbd : b + d = 0 := by
    by_contra h
    rw [hpq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne h] at hmax_ne
    exact hmax_ne rfl
  have hab : a = b := by
    have h1 : a ≤ b := Finset.min'_le _ _ hb_mem
    have h2 : c ≤ d := Finset.min'_le _ _ hd_mem
    omega
  have hp_single : p = single a (p.coeff a) := by
    ext k
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hk : k = a
    · subst hk; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hk]
      by_contra hne
      have hmem : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : a ≤ k := Finset.min'_le _ _ hmem
      have h2 : k ≤ b := Finset.le_max' _ _ hmem
      omega
  have hmul_rs : p.coeff a * q.coeff c = 1 := by
    have h := hmin_mul
    rw [hac, hpq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h
    exact h.symm
  let r : Rˣ := ⟨p.coeff a, q.coeff c, hmul_rs, by rw [mul_comm, hmul_rs]⟩
  exact ⟨r, a, hp_single⟩

private lemma single_sum {R : Type*} [CommRing R] (n : ℤ) (r : R) :
    (single n r : AddMonoidAlgebra R ℤ).coeff.sum (fun _ c => c) = r := by
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index rfl

private lemma single_eq_single_iff {R : Type*} [CommRing R] [Nontrivial R]
    (n m : ℤ) : (single n (1 : R) : AddMonoidAlgebra R ℤ) = single m (1 : R) ↔ n = m := by
  constructor
  · intro h
    by_contra hne
    have := congrArg (fun p : AddMonoidAlgebra R ℤ => p.coeff n) h
    simp at this
    exact hne this.symm
  · intro h; subst h; rfl

theorem OMA.solution : type_of% @OMA.S_mo_332941.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ u
    exact unit_eq_single u
  · intro R _ _ u hsum
    obtain ⟨r, n, hn⟩ := unit_eq_single u
    have hr1 : (r : R) = 1 := by
      rw [hn, single_sum] at hsum
      exact hsum
    refine ⟨n, ?_, ?_⟩
    · rw [hn, hr1]
    · intro m hm
      have heq : (single m (1 : R) : AddMonoidAlgebra R ℤ) = single n (1 : R) := by
        rw [← hm, hn, hr1]
      exact (single_eq_single_iff m n).mp heq
  · intro R S _ _ _ _ ι u hsum
    obtain ⟨r, n, hn⟩ := unit_eq_single u
    have hr1 : (r : S) = 1 := by
      rw [hn, single_sum] at hsum
      exact hsum
    have hu_eq : (u : AddMonoidAlgebra S ℤ) = single n (1 : S) := by
      rw [hn, hr1]
    let φ := AddMonoidAlgebra.liftNCRingHom (AddMonoidAlgebra.singleZeroRingHom.comp ι)
      (AddMonoidAlgebra.of S ℤ) (fun _ _ => Commute.all _ _)
    have hφ_single (m : ℤ) : φ (single m (1 : R)) = single m (1 : S) := by
      dsimp only [φ]
      change AddMonoidAlgebra.liftNC (AddMonoidAlgebra.singleZeroRingHom.comp ι).toAddMonoidHom
        (AddMonoidAlgebra.of S ℤ) (single m (1 : R)) = single m (1 : S)
      rw [AddMonoidAlgebra.liftNC_single]
      simp [AddMonoidAlgebra.of_apply]
    let v : (AddMonoidAlgebra R ℤ)ˣ :=
      { val := single n (1 : R)
        inv := single (-n) (1 : R)
        val_inv := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
        inv_val := by
          rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def] }
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · exact single_sum n (1 : R)
    · rw [hu_eq]
      exact hφ_single n
    · rintro w ⟨hw_sum, hw_map⟩
      obtain ⟨rw_, m, hm⟩ := unit_eq_single w
      have hrw1 : (rw_ : R) = 1 := by
        rw [hm, single_sum] at hw_sum
        exact hw_sum
      have hw_eq : (w : AddMonoidAlgebra R ℤ) = single m (1 : R) := by
        rw [hm, hrw1]
      have hmap_eq : (single m (1 : S) : AddMonoidAlgebra S ℤ) = single n (1 : S) := by
        rw [hw_eq] at hw_map
        rw [hu_eq] at hw_map
        rwa [hφ_single m] at hw_map
      have hmn : m = n := (single_eq_single_iff m n).mp hmap_eq
      apply Units.ext
      rw [hw_eq, hmn]

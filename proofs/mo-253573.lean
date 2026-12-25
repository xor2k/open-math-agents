import OMAStatements.S_mo_253573

/-!
Source: https://mathoverflow.net/questions/253573
Credit: @Student, @Kay0k1

Proof of the Hilbert series identities, exact weighted partition counts, and
standard projective space binomial formula for weighted projective spaces.

Scope caveat: Formalizes the graded Hilbert series and weighted partition
counts. Does not formalize the scheme-theoretic Hilbert scheme moduli functor.
-/

open OMA.S_mo_253573

private lemma geomSeries_mul_one_sub (w : ℕ) (hw : 1 ≤ w) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ w) * geomSeries w = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [geomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ w ≤ 0 := by omega
    simp [hnot]
  · simp only [hd0, ↓reduceIte]
    by_cases hle : w ≤ d
    · simp only [hle, ↓reduceIte]
      have hiff : w ∣ d ↔ w ∣ d - w := by
        constructor
        · intro h
          exact Nat.dvd_sub h (dvd_refl w)
        · intro h
          have : d = d - w + w := (Nat.sub_add_cancel hle).symm
          rw [this]
          exact dvd_add h (dvd_refl w)
      by_cases hdvd : w ∣ d
      · simp [hdvd, hiff.mp hdvd]
      · simp [hdvd, mt hiff.mpr hdvd]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndvd : ¬ w ∣ d := by
        intro h
        exact hle (Nat.le_of_dvd (by omega) h)
      simp [hndvd]

private lemma wpsSeries_mul_denom {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (∏ i : Fin m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ w i)) * wpsSeries w = 1 := by
  unfold wpsSeries
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  exact geomSeries_mul_one_sub (w i) (hw i)

private lemma weightedCount_finite {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    Finite {e : Fin m → ℕ // ∑ i : Fin m, w i * e i = d} := by
  refine Finite.of_injective
    (fun x : {e : Fin m → ℕ // ∑ i : Fin m, w i * e i = d} =>
      fun i : Fin m => (⟨x.val i, by
        have hle : w i * x.val i ≤ ∑ j : Fin m, w j * x.val j :=
          Finset.single_le_sum (f := fun j => w j * x.val j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [x.property] at hle
        have hwi := hw i
        nlinarith⟩ : Fin (d + 1))) ?_
  intro x y hxy
  ext i
  have := congr_arg (fun f : Fin m → Fin (d + 1) => (f i).val) hxy
  simpa using this

private lemma weightedCount_zero (w : Fin 0 → ℕ) (d : ℕ) :
    weightedCount w d = if d = 0 then 1 else 0 := by
  unfold weightedCount
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte]
    haveI : Unique {e : Fin 0 → ℕ // ∑ i : Fin 0, w i * e i = 0} :=
      { default := ⟨Fin.elim0, by simp⟩
        uniq := fun x => by ext i; exact Fin.elim0 i }
    exact Nat.card_unique
  · simp only [hd, ↓reduceIte]
    haveI : IsEmpty {e : Fin 0 → ℕ // ∑ i : Fin 0, w i * e i = d} :=
      ⟨fun x => hd (by simpa using x.property.symm)⟩
    exact Nat.card_of_isEmpty

private lemma weightedCount_succ {m : ℕ} (w : Fin (m + 1) → ℕ) (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    weightedCount w d =
      ∑ k ∈ Finset.range (d + 1),
        (if w 0 ∣ k then 1 else 0) * weightedCount (w ∘ Fin.succ) (d - k) := by
  classical
  haveI : Fintype {e : Fin (m + 1) → ℕ // ∑ i, w i * e i = d} :=
    @Fintype.ofFinite _ (weightedCount_finite w hw d)
  haveI : ∀ b : ℕ, Fintype {e : Fin m → ℕ // ∑ i, w i.succ * e i = b} := fun b =>
    @Fintype.ofFinite _ (weightedCount_finite (w ∘ Fin.succ) (fun i => hw i.succ) b)
  let S := {k : ℕ // k ≤ d ∧ w 0 ∣ k}
  haveI : Fintype S :=
    Fintype.ofInjective (fun s : S => (⟨s.val, Nat.lt_succ_of_le s.property.1⟩ : Fin (d + 1)))
      (fun a b h => Subtype.ext (congr_arg Fin.val h))
  let fiber (s : S) := {e : Fin m → ℕ // ∑ i, w i.succ * e i = d - s.val}
  have eEquiv : {e : Fin (m + 1) → ℕ // ∑ i, w i * e i = d} ≃ Σ s : S, fiber s :=
    { toFun := fun ⟨e, he⟩ =>
        have hsum : w 0 * e 0 + ∑ i : Fin m, w i.succ * e i.succ = d := by
          simpa [Fin.sum_univ_succ] using he
        ⟨⟨w 0 * e 0, ⟨by omega, dvd_mul_right _ _⟩⟩,
         ⟨e ∘ Fin.succ, by change ∑ i : Fin m, w i.succ * e i.succ = d - w 0 * e 0; omega⟩⟩
      invFun := fun ⟨⟨k, ⟨hk, hdvd⟩⟩, ⟨e', he'⟩⟩ =>
        ⟨Fin.cons (k / w 0) e', by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Nat.mul_div_cancel' hdvd, he']
          exact Nat.add_sub_of_le hk⟩
      left_inv := fun ⟨e, he⟩ => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          exact Nat.mul_div_cancel_left (e 0) (hw 0)
        · intro j
          simp
      right_inv := fun ⟨⟨k, ⟨hk, hdvd⟩⟩, ⟨e', he'⟩⟩ => by
        have hpair : ∀ (s₁ s₂ : S) (f₁ : fiber s₁) (f₂ : fiber s₂),
            s₁.val = s₂.val → f₁.val = f₂.val →
            (⟨s₁, f₁⟩ : Σ s : S, fiber s) = ⟨s₂, f₂⟩ := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩ ⟨y, hy⟩ rfl rfl
          rfl
        exact hpair _ _ _ _ (Nat.mul_div_cancel' hdvd) (by funext j; simp) }
  unfold weightedCount
  rw [Nat.card_congr eEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum :
      ∑ s : S, Fintype.card (fiber s) =
      ∑ k ∈ Finset.range (d + 1),
        if w 0 ∣ k then Fintype.card {e : Fin m → ℕ // ∑ i, w i.succ * e i = d - k} else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := s.property.1; omega), s.property.2⟩
    · intro s₁ _ s₂ _ h
      exact Subtype.ext h
    · intro k hk
      have h := Finset.mem_filter.mp hk
      exact ⟨⟨k, ⟨by have := Finset.mem_range.mp h.1; omega, h.2⟩⟩, Finset.mem_univ _, rfl⟩
    · intro s _
      rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : w 0 ∣ k
  · simp [h, Nat.card_eq_fintype_card]
  · simp [h]

private lemma coeff_wpsSeries_eq {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, 1 ≤ w i) (d : ℕ) :
    PowerSeries.coeff d (wpsSeries w) = (weightedCount w d : ℤ) := by
  induction m generalizing d with
  | zero =>
    unfold wpsSeries
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, weightedCount_zero]
    split_ifs <;> rfl
  | succ m ih =>
    unfold wpsSeries
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, weightedCount_succ w hw d]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => PowerSeries.coeff k (geomSeries (w 0)) *
        PowerSeries.coeff l (∏ i : Fin m, geomSeries (w i.succ))) d]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : PowerSeries.coeff k (geomSeries (w 0)) =
        ((if w 0 ∣ k then 1 else 0 : ℕ) : ℤ) := by
      simp only [geomSeries, PowerSeries.coeff_mk]
      split_ifs <;> rfl
    have h2 : PowerSeries.coeff (d - k) (∏ i : Fin m, geomSeries (w i.succ)) =
        (weightedCount (w ∘ Fin.succ) (d - k) : ℤ) := by
      exact ih (w ∘ Fin.succ) (fun i => hw i.succ) (d - k)
    rw [h1, h2]
    split_ifs <;> simp

private lemma weightedCount_ones (m d : ℕ) (hm : 1 ≤ m) :
    weightedCount (fun _ : Fin m => 1) d = (d + m - 1).choose (m - 1) := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [weightedCount_succ (fun _ : Fin 1 => 1) (fun _ => le_refl 1) d]
      simp only [Nat.add_sub_cancel, Nat.choose_zero_right, one_dvd, ↓reduceIte, one_mul,
        Function.comp_def, weightedCount_zero]
      rw [Finset.sum_eq_single d]
      · simp
      · intro k hk hne
        have hk' := Finset.mem_range.mp hk
        have hsub : d - k ≠ 0 := by omega
        simp [hsub]
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    | succ m =>
      rw [weightedCount_succ (fun _ : Fin (m + 2) => 1) (fun _ => le_refl 1) d]
      simp only [one_dvd, ↓reduceIte, one_mul, Function.comp_def]
      have hsum_eq :
          ∑ k ∈ Finset.range (d + 1), weightedCount (fun _ : Fin (m + 1) => 1) (d - k) =
          ∑ k ∈ Finset.range (d + 1), (k + m).choose m := by
        rw [← Finset.sum_range_reflect (fun k => weightedCount (fun _ : Fin (m + 1) => 1) (d - k)) (d + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        have hsub : d - (d + 1 - 1 - k) = k := by omega
        rw [hsub]
        have := ih k (by omega)
        simpa using this
      rw [hsum_eq]
      clear hsum_eq
      rw [show d + (m + 2) - 1 = d + m + 1 by omega]
      rw [show m + 2 - 1 = m + 1 by omega]
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [Finset.sum_range_succ, ihd]
        rw [show d + 1 + m = d + m + 1 by omega]
        rw [add_comm]
        exact (Nat.choose_succ_succ (d + m + 1) m).symm

theorem OMA.solution : type_of% @OMA.S_mo_253573.main := by
  refine ⟨geomSeries_mul_one_sub, @wpsSeries_mul_denom, ?_, ?_, weightedCount_ones⟩
  · intro m r w deg hw
    unfold ciSeries
    rw [mul_left_comm, wpsSeries_mul_denom w hw, mul_one]
  · intro m w d hw
    exact coeff_wpsSeries_eq w hw d

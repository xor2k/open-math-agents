import OMAStatements.S_arxiv_2204_10924

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_10924.main := by
  intro R A _ _ _ _ _ I
  constructor
  · rintro ⟨u, hu⟩
    let J : FractionalIdeal R⁰ A := ↑u⁻¹
    have hIJ : I * J = 1 := by rw [← hu, Units.mul_inv]
    have h1 : (1 : A) ∈ ((I * J : FractionalIdeal R⁰ A) : Submodule R A) := by
      rw [hIJ]
      exact (FractionalIdeal.mem_one_iff R⁰).mpr ⟨1, map_one _⟩
    rw [FractionalIdeal.coe_mul] at h1
    have h_sum : ∀ z ∈ (I : Submodule R A) * (J : Submodule R A),
        ∃ l : List (A × A), (∀ p ∈ l, p.1 ∈ I ∧ p.2 ∈ J) ∧
          z = (l.map fun p ↦ p.1 * p.2).sum := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        exact ⟨[(x, y)], by simpa using ⟨hx, hy⟩, by simp⟩
      · intro x y ⟨l₁, hl₁, hx₁⟩ ⟨l₂, hl₂, hx₂⟩
        refine ⟨l₁ ++ l₂, fun p hp ↦ ?_, by simp [hx₁, hx₂]⟩
        rcases List.mem_append.mp hp with hp | hp
        · exact hl₁ p hp
        · exact hl₂ p hp
    obtain ⟨l, hl, h1_eq⟩ := h_sum 1 h1
    let n := l.length
    let x : Fin n → A := fun i ↦ (l.get i).1
    let y : Fin n → A := fun i ↦ (l.get i).2
    have hx : ∀ i, x i ∈ I := fun i ↦ (hl (l.get i) (List.get_mem l i)).1
    have hy : ∀ i, y i ∈ J := fun i ↦ (hl (l.get i) (List.get_mem l i)).2
    have hxy_sum : ∑ i : Fin n, x i * y i = 1 := by
      rw [h1_eq]
      symm
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_get (by simp [n]) (fun i hi₁ hi₂ ↦ ?_)
      simp [x, y]
    have hxy_mem : ∀ i j, ∃ r : R, algebraMap R A r = x i * y j := by
      intro i j
      have hij : x i * y j ∈ I * J := FractionalIdeal.mul_mem_mul (hx i) (hy j)
      rw [hIJ] at hij
      exact (FractionalIdeal.mem_one_iff R⁰).mp hij
    choose r hr using hxy_mem
    have hr_sum : ∑ i : Fin n, r i i = 1 := by
      apply IsFractionRing.injective R A
      simp only [map_sum, map_one, hr, hxy_sum]
    have h_idx : ∀ m : MaximalSpectrum R, ∃ i : Fin n, r i i ∉ m.asIdeal := by
      intro m
      by_contra h_all
      push Not at h_all
      have h_mem : (1 : R) ∈ m.asIdeal := by
        rw [← hr_sum]
        exact m.asIdeal.sum_mem fun i _ ↦ h_all i
      exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one m.asIdeal).mpr h_mem)
    choose idx hidx using h_idx
    let _ : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
    have hcop : Pairwise (fun m₁ m₂ : MaximalSpectrum R ↦ IsCoprime m₁.asIdeal m₂.asIdeal) := by
      intro m₁ m₂ hne
      exact Ideal.isCoprime_iff_sup_eq.mpr <|
        m₁.isMaximal.coprime_of_ne m₂.isMaximal <| mt MaximalSpectrum.ext hne
    have hc_exists : ∀ i : Fin n, ∃ c : R, ∀ m : MaximalSpectrum R,
        c - (if i = idx m then 1 else 0) ∈ m.asIdeal :=
      fun i ↦ Ideal.exists_forall_sub_mem_ideal hcop (fun m ↦ if i = idx m then 1 else 0)
    choose c hc using hc_exists
    let a : A := ∑ i : Fin n, c i • x i
    let b : A := ∑ j : Fin n, c j • y j
    have ha : a ∈ I := (I : Submodule R A).sum_mem fun i _ ↦ (I : Submodule R A).smul_mem (c i) (hx i)
    have hb : b ∈ J := (J : Submodule R A).sum_mem fun j _ ↦ (J : Submodule R A).smul_mem (c j) (hy j)
    let u_R : R := ∑ i : Fin n, ∑ j : Fin n, c i * c j * r i j
    have hab : a * b = algebraMap R A u_R := by
      simp only [a, b, Finset.sum_mul, Finset.mul_sum, Algebra.smul_def, u_R, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hr i j]
      ring
    have hu_unit : IsUnit u_R := by
      by_contra hnu
      have htop : Ideal.span {u_R} ≠ ⊤ := by
        rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        rintro ⟨v, hv⟩
        exact hnu (isUnit_iff_exists_inv.mpr ⟨v, hv.symm⟩)
      obtain ⟨M, hM, huM⟩ := Ideal.exists_le_maximal (Ideal.span {u_R}) htop
      let m : MaximalSpectrum R := ⟨M, hM⟩
      have hum : u_R ∈ m.asIdeal := huM (Ideal.subset_span rfl)
      let q := Ideal.Quotient.mk m.asIdeal
      have hq_c : ∀ i, q (c i) = if i = idx m then (1 : R ⧸ m.asIdeal) else 0 := by
        intro i
        have h1 : q (c i) = q (if i = idx m then 1 else 0) :=
          Ideal.Quotient.eq.mpr (hc i m)
        rw [h1]
        split_ifs <;> simp
      have hq_u : q u_R = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hum
      have hq_calc : q u_R = q (r (idx m) (idx m)) := by
        simp only [u_R, map_sum, map_mul, hq_c]
        rw [Finset.sum_eq_single (idx m)]
        · rw [Finset.sum_eq_single (idx m)]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hq_u] at hq_calc
      exact hidx m (Ideal.Quotient.eq_zero_iff_mem.mp hq_calc.symm)
    let u_unit := hu_unit.unit
    let u_inv : R := (u_unit⁻¹ : Rˣ)
    let b' : A := u_inv • b
    have hb' : b' ∈ J := (J : Submodule R A).smul_mem u_inv hb
    have hab' : a * b' = 1 := by
      calc a * b' = a * (u_inv • b) := rfl
        _ = u_inv • (a * b) := by rw [Algebra.mul_smul_comm]
        _ = u_inv • algebraMap R A u_R := by rw [hab]
        _ = algebraMap R A (u_inv * u_R) := by rw [Algebra.smul_def, map_mul]
        _ = algebraMap R A 1 := by
          congr 1
          exact u_unit.inv_mul
        _ = 1 := map_one _
    let a_unit : Aˣ := ⟨a, b', hab', by rw [mul_comm, hab']⟩
    refine ⟨a_unit, ?_⟩
    apply le_antisymm
    · intro z hz
      have hzb : z * b' ∈ I * J := FractionalIdeal.mul_mem_mul hz hb'
      rw [hIJ] at hzb
      obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff R⁰).mp hzb
      refine (FractionalIdeal.mem_spanSingleton R⁰).mpr ⟨s, ?_⟩
      change s • a = z
      rw [Algebra.smul_def, hs, mul_assoc, mul_comm b' a, hab', mul_one]
    · intro z hz
      obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_spanSingleton R⁰).mp hz
      exact (I : Submodule R A).smul_mem s ha
  · rintro ⟨a, rfl⟩
    refine ⟨⟨FractionalIdeal.spanSingleton R⁰ (a : A),
      FractionalIdeal.spanSingleton R⁰ ((a⁻¹ : Aˣ) : A), ?_, ?_⟩, rfl⟩
    · rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.mul_inv,
        FractionalIdeal.spanSingleton_one]
    · rw [FractionalIdeal.spanSingleton_mul_spanSingleton, Units.inv_mul,
        FractionalIdeal.spanSingleton_one]

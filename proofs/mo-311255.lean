import OMAStatements.S_mo_311255

open MvPolynomial OMA.S_mo_311255

namespace OMA.P311255

theorem d_h (i j : ℕ) : d (h i j) = dh (i, j) := mkDerivation_X _ _ _

theorem two_zero (x : R) : x + x = 0 := CharTwo.add_self_eq_zero x

theorem dh_eq (i j : ℕ) :
    dh (i, j) = ∑ k ∈ Finset.range i, h (i - 1 - k) (j + k + 1) * h k j := rfl

theorem dd_h (i j : ℕ) : d (dh (i, j)) = 0 := by
  have e : d (dh (i, j)) =
      (∑ x ∈ (Finset.range i).sigma (fun k => Finset.range (i - 1 - k)),
        h (i - 2 - x.1 - x.2) (j + x.1 + x.2 + 2) * h x.2 (j + x.1 + 1) * h x.1 j) +
      ∑ x ∈ (Finset.range i).sigma (fun k => Finset.range k),
        h (i - 1 - x.1) (j + x.1 + 1) * (h (x.1 - 1 - x.2) (j + x.2 + 1) * h x.2 j) := by
    rw [dh_eq, map_sum, Finset.sum_sigma, Finset.sum_sigma, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, d_h, d_h, dh_eq, dh_eq, smul_eq_mul, smul_eq_mul, add_comm,
      Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    have q1 : i - 1 - k - 1 - l = i - 2 - k - l := by omega
    have q2 : j + k + 1 + l + 1 = j + k + l + 2 := by omega
    dsimp only
    rw [q1, q2]
  have e2 : (∑ x ∈ (Finset.range i).sigma (fun k => Finset.range (i - 1 - k)),
        h (i - 2 - x.1 - x.2) (j + x.1 + x.2 + 2) * h x.2 (j + x.1 + 1) * h x.1 j) =
      ∑ x ∈ (Finset.range i).sigma (fun k => Finset.range k),
        h (i - 1 - x.1) (j + x.1 + 1) * (h (x.1 - 1 - x.2) (j + x.2 + 1) * h x.2 j) := by
    refine Finset.sum_bij' (fun x _ => ⟨x.1 + x.2 + 1, x.1⟩) (fun x _ => ⟨x.2, x.1 - 1 - x.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
      omega
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have : a + b + 1 - 1 - a = b := by omega
      simp [this]
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have : b + (a - 1 - b) + 1 = a := by omega
      simp [this]
    · rintro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      dsimp only
      rw [mul_assoc]
      have h1 : i - 2 - a - b = i - 1 - (a + b + 1) := by omega
      have h2 : j + a + b + 2 = j + (a + b + 1) + 1 := by omega
      have h3 : a + b + 1 - 1 - a = b := by omega
      rw [h1, h2, h3]
  rw [e, e2]
  exact two_zero _

theorem dd (f : R) : d (d f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have : d (C a) = 0 := derivation_C _ _
    rw [this, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p n hp =>
    have h1 : d (X n) = dh n := mkDerivation_X _ _ _
    have h2 : d (dh n) = 0 := dd_h n.1 n.2
    rw [Derivation.leibniz, h1, map_add, smul_eq_mul, smul_eq_mul, Derivation.leibniz,
      Derivation.leibniz, h1, h2, hp]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero]
    rw [mul_comm (dh n)]
    exact two_zero _

theorem dh_hom (p : ℕ × ℕ) : (dh p).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)

theorem d_hom {f : R} {n : ℕ} (hf : f.IsHomogeneous n) : (d f).IsHomogeneous (n + 1) := by
  rw [f.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  have hd : s.degree = n := by
    by_contra hc
    exact (mem_support_iff.1 hs) (hf.coeff_eq_zero hc)
  have e : d (monomial s (coeff s f)) =
    coeff s f • s.sum fun i k => monomial (s - Finsupp.single i 1) (k : ZMod 2) • dh i :=
    mkDerivation_monomial _ _ _ _
  rw [e, smul_eq_C_mul]
  have h1 : (s.sum fun i k => monomial (s - Finsupp.single i 1) (k : ZMod 2) • dh i).IsHomogeneous
      (n + 1) := by
    refine IsHomogeneous.sum _ _ _ fun i hi => ?_
    have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    have hdeg : (s - Finsupp.single i 1).degree + 1 = n := by
      rw [← hd]
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single]
    have := (isHomogeneous_monomial (s (i) : ZMod 2) (rfl :
      (s - Finsupp.single i 1).degree = _)).mul (dh_hom i)
    have e3 : (s - Finsupp.single i 1).degree + 2 = n + 1 := by omega
    rw [e3] at this
    exact this
  simpa using (isHomogeneous_C (ℕ × ℕ) (coeff s f)).mul h1

theorem span_X {f : R} (hf : f.IsHomogeneous 1) :
    f ∈ Submodule.span (ZMod 2) (Set.range (X : ℕ × ℕ → R)) := by
  rw [← homogeneousSubmodule_one_eq_span_X]
  exact hf

/-- coefficient of h_a h_b -/
noncomputable def co (a b : ℕ × ℕ) : R →ₗ[ZMod 2] ZMod 2 :=
  lcoeff (ZMod 2) (Finsupp.single a 1 + Finsupp.single b 1)

theorem co_mul (a b c e : ℕ × ℕ) : co a b (X c * X e) =
    if (c = a ∧ e = b) ∨ (c = b ∧ e = a) then 1 else 0 := by
  classical
  have e1 : (X c * X e : R) = monomial (Finsupp.single c 1 + Finsupp.single e 1) 1 := by
    rw [X, X, monomial_mul, one_mul]
  change coeff _ _ = _
  rw [e1, coeff_monomial]
  refine if_congr ?_ rfl rfl
  rw [Finsupp.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
  simp

/-- values of a coefficient on all differentials are determined by the linear part -/
theorem co_d (a b : ℕ × ℕ) (L : R →ₗ[ZMod 2] ZMod 2) (hL : ∀ p, co a b (dh p) = L (X p))
    {f : R} (hf : f.IsHomogeneous 1) : co a b (d f) = L f := by
  have := span_X hf
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [← hL]
    congr 1
    exact mkDerivation_X _ _ _
  | zero => simp
  | add x y hx hy h1 h2 =>
    have hx' : x.IsHomogeneous 1 := by
      change x ∈ homogeneousSubmodule _ _ 1
      rw [homogeneousSubmodule_one_eq_span_X]; exact hx
    have hy' : y.IsHomogeneous 1 := by
      change y ∈ homogeneousSubmodule _ _ 1
      rw [homogeneousSubmodule_one_eq_span_X]; exact hy
    rw [map_add, map_add, map_add, h1 hx', h2 hy']
  | smul c x hx h1 =>
    have hx' : x.IsHomogeneous 1 := by
      change x ∈ homogeneousSubmodule _ _ 1
      rw [homogeneousSubmodule_one_eq_span_X]; exact hx
    rw [Derivation.map_smul, map_smul, map_smul, h1 hx']

theorem co_all (a b : ℕ × ℕ) (hL : ∀ p, co a b (dh p) = 0) (f : R) : co a b (d f) = 0 := by
  rw [← sum_homogeneousComponent f, map_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  have hh := homogeneousComponent_isHomogeneous n f
  by_cases hn : n = 1
  · subst hn
    exact co_d a b 0 (fun p => by rw [hL]; rfl) hh
  · refine (d_hom hh).coeff_eq_zero ?_
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega

theorem co_dh (a b p : ℕ × ℕ) : co a b (dh p) = ∑ k ∈ Finset.range p.1,
    if ((p.1 - 1 - k, p.2 + k + 1) = a ∧ (k, p.2) = b) ∨
      ((p.1 - 1 - k, p.2 + k + 1) = b ∧ (k, p.2) = a) then (1 : ZMod 2) else 0 := by
  rw [dh, map_sum]
  exact Finset.sum_congr rfl fun k _ => co_mul _ _ _ _

theorem low (f : R) (n : ℕ) (hn : n ≤ 1) (hf : (d f).IsHomogeneous n) : d f = 0 := by
  ext m
  rw [coeff_zero]
  by_cases hm : m.degree = n
  · rw [← sum_homogeneousComponent f, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hh := homogeneousComponent_isHomogeneous k f
    by_cases hk : k = 0
    · subst hk
      rw [homogeneousComponent_zero]
      have : d (C (coeff 0 f)) = 0 := derivation_C _ _
      rw [this, coeff_zero]
    · exact (d_hom hh).coeff_eq_zero (by omega)
  · exact hf.coeff_eq_zero hm

theorem d_h0 (j : ℕ) : d (h 0 j) = 0 := by rw [d_h, dh_eq]; simp

theorem lin (f : R) (hf : f.IsHomogeneous 1) :
    d f = 0 ↔ f ∈ Submodule.span (ZMod 2) (Set.range fun j => h 0 j) := by
  classical
  constructor
  · intro h0
    have key : ∀ i j, coeff (Finsupp.single (i + 1, j) 1) f = 0 := by
      intro i j
      have := co_d (i, j + 1) (0, j) (lcoeff (ZMod 2) (Finsupp.single (i + 1, j) 1)) (by
        rintro ⟨a, b⟩
        rw [co_dh]
        change _ = coeff (Finsupp.single (i + 1, j) 1) (X (a, b) : R)
        rw [coeff_X']
        by_cases hab : (a, b) = (i + 1, j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
          rw [if_pos rfl, Finset.sum_eq_single 0]
          · simp
          · intro k _ hk
            rw [if_neg]
            simp only [Prod.mk.injEq]
            omega
          · intro hk; simp at hk
        · rw [if_neg, Finset.sum_eq_zero]
          · intro k hk
            rw [if_neg]
            simp only [Prod.mk.injEq, Finset.mem_range] at hab hk ⊢
            omega
          · intro he
            exact hab ((Finsupp.single_left_injective one_ne_zero) he)) hf
      rw [h0, map_zero] at this
      exact this.symm
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    have hd : s.degree = 1 := by
      by_contra hc
      exact (mem_support_iff.1 hs) (hf.coeff_eq_zero hc)
    obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p, s = Finsupp.single p 1 := by
      have hne : s ≠ 0 := by rintro rfl; simp at hd
      obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 hne
      have hle : Finsupp.single p 1 ≤ s := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
      refine ⟨p, ?_⟩
      have h2 := tsub_add_cancel_of_le hle
      have h3 : (s - Finsupp.single p 1).degree = 0 := by
        have := congrArg Finsupp.degree h2
        rw [map_add, Finsupp.degree_single] at this
        omega
      rw [Finsupp.degree_eq_zero_iff] at h3
      rw [h3, zero_add] at h2
      exact h2.symm
    rcases i with _ | i
    · have : monomial (Finsupp.single (0, j) 1) (coeff (Finsupp.single (0, j) 1) f)
          = coeff (Finsupp.single (0, j) 1) f • h 0 j := by
        rw [h, X, smul_monomial, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · exact absurd (key i j) (mem_support_iff.1 hs)
  · intro hs
    induction hs using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact d_h0 j
    | zero => simp
    | add x y hx hy h1 h2 =>
      have mem : ∀ z ∈ Submodule.span (ZMod 2) (Set.range fun j => h 0 j), z.IsHomogeneous 1 := by
        intro z hz
        change z ∈ homogeneousSubmodule _ _ 1
        rw [homogeneousSubmodule_one_eq_span_X]
        exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨(0, j), rfl⟩) hz
      rw [map_add, h1 (mem x hx), h2 (mem y hy), add_zero]
    | smul c x hx h1 =>
      have mem : ∀ z ∈ Submodule.span (ZMod 2) (Set.range fun j => h 0 j), z.IsHomogeneous 1 := by
        intro z hz
        change z ∈ homogeneousSubmodule _ _ 1
        rw [homogeneousSubmodule_one_eq_span_X]
        exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨(0, j), rfl⟩) hz
      rw [Derivation.map_smul, h1 (mem x hx), smul_zero]

theorem sqs (i j : ℕ) : d (h i j ^ 2) = 0 ∧ ¬ ∃ g, d g = h i j ^ 2 := by
  constructor
  · rw [pow_two, Derivation.leibniz]
    exact two_zero _
  · rintro ⟨g, hg⟩
    have h1 := co_all (i, j) (i, j) (fun p => by
      rw [co_dh]
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      simp only [Prod.mk.injEq]
      omega) g
    rw [hg, pow_two, h, co_mul] at h1
    simp at h1

theorem prods (i j : ℕ) : d (h 0 i * h 0 j) = 0 ∧
        ((∃ g, d g = h 0 i * h 0 j) ↔ (j = i + 1 ∨ i = j + 1)) := by
  constructor
  · rw [Derivation.leibniz, d_h0, d_h0, smul_zero, smul_zero, add_zero]
  constructor
  · rintro ⟨g, hg⟩
    by_contra hc
    have h1 := co_all (0, i) (0, j) (fun p => by
      rw [co_dh]
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      simp only [Prod.mk.injEq]
      omega) g
    rw [hg, h, h, co_mul] at h1
    simp at h1
  · rintro (rfl | rfl)
    · exact ⟨h 1 i, by rw [d_h, dh_eq]; simp [mul_comm]⟩
    · exact ⟨h 1 j, by rw [d_h, dh_eq]; simp⟩

theorem mass (i : ℕ) : d (h 1 i * h 1 (i + 1) + h 0 (i + 1) * h 2 i) = 0 ∧
        ¬ ∃ g, d g = h 1 i * h 1 (i + 1) + h 0 (i + 1) * h 2 i := by
  constructor
  · have e1 : ∀ j, d (h 1 j) = h 0 (j + 1) * h 0 j := fun j => by rw [d_h, dh_eq]; simp
    have e2 : d (h 2 i) = h 1 (i + 1) * h 0 i + h 0 (i + 2) * h 1 i := by
      rw [d_h, dh_eq]; simp [Finset.sum_range_succ]
    rw [map_add, Derivation.leibniz, Derivation.leibniz, e1, e1, e2, d_h0]
    simp only [smul_eq_mul, mul_zero, add_zero]
    have := two_zero (h 1 i * h 0 (i + 2) * h 0 (i + 1))
    have h' := two_zero (h 1 (i + 1) * h 0 (i + 1) * h 0 i)
    linear_combination this + h'
  · rintro ⟨g, hg⟩
    have h1 := co_all (1, i) (1, i + 1) (fun p => by
      rw [co_dh]
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      simp only [Prod.mk.injEq]
      omega) g
    rw [hg, h, h, h, h, map_add, co_mul, co_mul] at h1
    simp at h1

theorem dS0 : dS (X 0) = 0 := mkDerivation_X _ _ _
theorem dS1 : dS (X 1) = 0 := mkDerivation_X _ _ _
theorem dS2 : dS (X 2) = X 0 * X 1 := mkDerivation_X _ _ _

theorem dS_Z {f : S} (hf : f ∈ Z) : dS f = 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact dS0
    · exact dS1
    · rw [pow_two, Derivation.leibniz]
      exact CharTwo.add_self_eq_zero _
  | algebraMap r => exact Derivation.map_algebraMap _ _
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem Z0 : (X 0 : S) ∈ Z := Algebra.subset_adjoin (by simp)
theorem Z1 : (X 1 : S) ∈ Z := Algebra.subset_adjoin (by simp)
theorem Z2 : (X 2 ^ 2 : S) ∈ Z := Algebra.subset_adjoin (by simp)

theorem split (f : S) : ∃ a ∈ Z, ∃ b ∈ Z, f = a + X 2 * b := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨C r, Z.algebraMap_mem r, 0, Z.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    obtain ⟨a', ha', b', hb', rfl⟩ := hq
    exact ⟨a + a', Z.add_mem ha ha', b + b', Z.add_mem hb hb', by ring⟩
  | mul_X p n hp =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hp
    fin_cases n
    · exact ⟨a * X 0, Z.mul_mem ha Z0, b * X 0, Z.mul_mem hb Z0, by simp; ring⟩
    · exact ⟨a * X 1, Z.mul_mem ha Z1, b * X 1, Z.mul_mem hb Z1, by simp; ring⟩
    · exact ⟨X 2 ^ 2 * b, Z.mul_mem Z2 hb, a, ha, by simp; ring⟩

theorem dS_split {a b : S} (ha : a ∈ Z) (hb : b ∈ Z) : dS (a + X 2 * b) = X 0 * X 1 * b := by
  rw [map_add, Derivation.leibniz, dS_Z ha, dS_Z hb, dS2, smul_zero, smul_eq_mul]
  ring

theorem inc_d (f : S) : inc (dS f) = d (inc f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h1 : dS (C a) = 0 := derivation_C _ _
    have h2 : inc (C a) = C a := rename_C _ _
    have h3 : d (C a) = 0 := derivation_C _ _
    rw [h1, h2, h3, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p n hp =>
    have key : inc (dS (X n)) = d (inc (X n)) := by
      have r0 : inc (X 0) = h 0 0 := rename_X _ _
      have r1 : inc (X 1) = h 0 1 := rename_X _ _
      have r2 : inc (X 2) = h 1 0 := rename_X _ _
      fin_cases n
      · change inc (dS (X 0)) = d (inc (X 0))
        rw [dS0, r0, d_h0, map_zero]
      · change inc (dS (X 1)) = d (inc (X 1))
        rw [dS1, r1, d_h0, map_zero]
      · change inc (dS (X 2)) = d (inc (X 2))
        rw [dS2, r2, map_mul, r0, r1, d_h, dh_eq]
        simp [mul_comm]
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, key]

theorem inc_inj : Function.Injective inc := by
  apply rename_injective
  decide

theorem ker (f : S) : dS f = 0 ↔ f ∈ Z := by
  constructor
  · intro h0
    obtain ⟨a, ha, b, hb, rfl⟩ := split f
    rw [dS_split ha hb] at h0
    have : b = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (X_ne_zero _)
        · exact absurd h2 (X_ne_zero _)
      · exact h1
    rw [this, mul_zero, add_zero]
    exact ha
  · exact dS_Z

theorem im (f : S) : (∃ g, dS g = f) ↔ ∃ c ∈ Z, f = X 0 * X 1 * c := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := split g
    exact ⟨b, hb, dS_split ha hb⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨X 2 * c, ?_⟩
    have := dS_split Z.zero_mem hc
    rwa [zero_add] at this

end OMA.P311255

open OMA.P311255 in
theorem OMA.solution : type_of% @OMA.S_mo_311255.main :=
  ⟨dd, ⟨low, lin⟩, ⟨sqs, prods, mass⟩, inc_inj, inc_d, ker, im⟩

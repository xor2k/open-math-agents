import OMAStatements.S_mo_58914

open OMA.S_mo_58914
open Module End


namespace W_mo_58914

open Complex

lemma even_of_quaternionic {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (J : V →ₛₗ[starRingEnd ℂ] V) (hJ : ∀ v, J (J v) = -v) : Even (finrank ℂ V) := by
  classical
  let b := finBasis ℂ V
  set n := finrank ℂ V
  let M : Matrix (Fin n) (Fin n) ℂ := fun i j => b.repr (J (b j)) i
  have key : M * M.map (starRingEnd ℂ) = -1 := by
    ext l j
    have h1 : J (b j) = ∑ i, M i j • b i := (b.sum_repr (J (b j))).symm
    have h2 : J (J (b j)) = ∑ i, (starRingEnd ℂ) (M i j) • J (b i) := by
      conv_lhs => rw [h1]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => J.map_smulₛₗ _ _
    have h3 := congrArg (fun v => b.repr v l) (h2.symm.trans (hJ (b j)))
    simp only [map_sum, map_smul, map_neg, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, Finsupp.neg_apply, smul_eq_mul, b.repr_self] at h3
    rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [Finsupp.single_apply] at h3
    simp only [eq_comm (a := l)]
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hd := congrArg Matrix.det key
  have hm : (M.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.det :=
    ((starRingEnd ℂ).map_det M).symm
  rw [Matrix.det_mul, hm, mul_conj, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin] at hd
  rcases Nat.even_or_odd n with h | h
  · exact h
  · rw [h.neg_one_pow] at hd
    have : normSq M.det = -1 := by exact_mod_cast hd
    linarith [normSq_nonneg M.det]

section
variable {G V : Type} [AddCommGroup G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (H : G → End ℂ V) (Θ : V →ₛₗ[starRingEnd ℂ] V)

lemma maps (hc : ∀ k v, Θ (H k v) = H (-k) (Θ v)) (k : G) (E : ℝ) (v : V)
    (hv : v ∈ eigenspace (H k) E) : Θ v ∈ eigenspace (H (-k)) E := by
  rw [mem_eigenspace_iff] at hv ⊢
  rw [← hc, hv, Θ.map_smulₛₗ, conj_ofReal]

lemma le_neg (hΘ : ∀ v, Θ (Θ v) = -v) (hc : ∀ k v, Θ (H k v) = H (-k) (Θ v)) (k : G) (E : ℝ) :
    finrank ℂ (eigenspace (H k) E) ≤ finrank ℂ (eigenspace (H (-k)) E) := by
  let b := finBasis ℂ (eigenspace (H k) E)
  have hli : LinearIndependent ℂ (fun i => (⟨Θ (b i), maps H Θ hc k E _ (b i).2⟩ :
      eigenspace (H (-k)) E)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ j, g j • Θ (b j : V) = 0 := by
      have := congrArg Subtype.val hg
      simpa using this
    have h1 := congrArg Θ h0
    rw [map_sum, map_zero] at h1
    have h2 : ∑ j, (starRingEnd ℂ) (g j) • b j = 0 := by
      apply Subtype.ext
      have : ∑ j, (starRingEnd ℂ) (g j) • (b j : V) = 0 := by
        rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
        rw [Θ.map_smulₛₗ, hΘ, smul_neg]
      simpa using this
    have := Fintype.linearIndependent_iff.1 b.linearIndependent _ h2 i
    simpa using this
  simpa using hli.fintype_card_le_finrank

lemma even_fix (hΘ : ∀ v, Θ (Θ v) = -v) (hc : ∀ k v, Θ (H k v) = H (-k) (Θ v)) (k : G)
    (hk : -k = k) (E : ℝ) : Even (finrank ℂ (eigenspace (H k) E)) := by
  have hm : ∀ v ∈ eigenspace (H k) E, Θ v ∈ eigenspace (H k) E := by
    intro v hv
    have := maps H Θ hc k E v hv
    rwa [hk] at this
  let J : eigenspace (H k) E →ₛₗ[starRingEnd ℂ] eigenspace (H k) E :=
    { toFun := fun v => ⟨Θ v, hm _ v.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun a v => by ext; exact Θ.map_smulₛₗ _ _ }
  exact even_of_quaternionic J fun v => Subtype.ext (hΘ v)

end

lemma two_tor : {x : UnitAddCircle | -x = x} = {0, ((1 / 2 : ℝ) : UnitAddCircle)} := by
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have key : ∀ y : ℝ, ((y : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = y) := by
      intro y
      rw [AddCircle.coe_eq_zero_iff]
      simp
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add, key, key,
      ← sub_eq_zero (b := ((1 / 2 : ℝ) : UnitAddCircle)), ← AddCircle.coe_sub, key]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd n
      · push_cast at hn
        exact Or.inl ⟨m, by linarith⟩
      · push_cast at hn
        exact Or.inr ⟨m, by linarith⟩
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · exact ⟨2 * m, by push_cast; linarith⟩
      · exact ⟨2 * m + 1, by push_cast; linarith⟩

lemma four : Set.ncard {k : UnitAddCircle × UnitAddCircle | -k = k} = 4 := by
  have e : {k : UnitAddCircle × UnitAddCircle | -k = k}
      = {x : UnitAddCircle | -x = x} ×ˢ {x : UnitAddCircle | -x = x} := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  have h : (0 : UnitAddCircle) ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
    intro h
    have := h.symm
    rw [AddCircle.coe_eq_zero_iff] at this
    obtain ⟨n, hn⟩ := this
    simp at hn
    have : (2 * n : ℤ) = 1 := by
      have : (2 : ℝ) * n = 1 := by linarith
      exact_mod_cast this
    omega
  rw [e, Set.ncard_prod, two_tor, Set.ncard_pair h]

end W_mo_58914

open W_mo_58914 in
theorem OMA.solution : type_of% @OMA.S_mo_58914.main := by
  refine ⟨fun p q c => ⟨?_, ?_, ?_⟩, fun G V _ _ _ _ H Θ hΘ hc => ⟨fun k E => ?_, fun k hk E =>
    even_fix H Θ hΘ hc k hk E⟩, four⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dirac, Matrix.conjTranspose_apply, sub_eq_add_neg]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dirac, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  · intro E
    rw [Matrix.det_fin_two]
    simp [dirac]
    ring_nf
    simp [Complex.I_sq]
    ring
  · refine le_antisymm (le_neg H Θ hΘ hc k E) ?_
    have := le_neg H Θ hΘ hc (-k) E
    rwa [neg_neg] at this

import OMAStatements.S_mo_296365
open OMA.S_mo_296365

lemma oma296365_degree_add {P : Type*} (d : P → ℕ) (D E : P →₀ ℤ) :
    degree d (D + E) = degree d D + degree d E := by
  unfold degree
  rw [Finsupp.sum_add_index'] <;> simp [add_mul]

theorem OMA.solution : type_of% @OMA.S_mo_296365.main := by
  classical
  intro P hP d hd hfinite principal g hRR
  obtain ⟨p₀⟩ := hP
  let T : P →₀ ℤ := Finsupp.single p₀ (g : ℤ)
  let M : ℕ := g * d p₀
  have hT : degree d T = (M : ℤ) := by
    simp [T, degree, M, Finsupp.sum_single_index]
  have hgM : g ≤ M := by
    calc
      g = g * 1 := (Nat.mul_one g).symm
      _ ≤ M := Nat.mul_le_mul_left g (hd p₀)
  let A : Set (P →₀ ℤ) := {E | (∀ p, 0 ≤ E p) ∧ degree d E = (M : ℤ)}
  let Q : Set P := {p | d p ≤ M}
  letI : Fintype Q := (hfinite M).fintype
  have heval (E : A) (p : P) (hp : p ∈ E.val.support) :
      (d p : ℤ) ≤ (M : ℤ) ∧ E.val p ≤ (M : ℤ) := by
    have hpos : 0 < E.val p :=
      lt_of_le_of_ne (E.property.1 p) (Ne.symm (Finsupp.mem_support_iff.mp hp))
    have hdpos : (0 : ℤ) < d p := by exact_mod_cast hd p
    have hbound : E.val p * (d p : ℤ) ≤ (M : ℤ) := by
      rw [← E.property.2]
      exact Finset.single_le_sum (f := fun q => E.val q * (d q : ℤ))
        (fun q _ => mul_nonneg (E.property.1 q) (by positivity)) hp
    constructor
    · calc
        (d p : ℤ) = 1 * (d p : ℤ) := (one_mul _).symm
        _ ≤ E.val p * (d p : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
        _ ≤ (M : ℤ) := hbound
    · calc
        E.val p = E.val p * 1 := (mul_one _).symm
        _ ≤ E.val p * (d p : ℤ) := mul_le_mul_of_nonneg_left (by omega) (E.property.1 p)
        _ ≤ (M : ℤ) := hbound
  let encode : A → Q → Fin (M + 1) := fun E p =>
    ⟨(E.val p.val).toNat, by
      have hh : E.val p.val ≤ (M : ℤ) := by
        by_cases hp : p.val ∈ E.val.support
        · exact (heval E _ hp).2
        · have hz : E.val p.val = 0 := by simpa [Finsupp.mem_support_iff] using hp
          rw [hz]
          positivity
      have hnon := E.property.1 p.val
      omega⟩
  have hinj : Function.Injective encode := by
    intro E F h
    apply Subtype.ext
    ext p
    by_cases hp : d p ≤ M
    · have hval := congrArg (fun f : Q → Fin (M + 1) => (f ⟨p, hp⟩).val) h
      change (E.val p).toNat = (F.val p).toNat at hval
      have hE := E.property.1 p
      have hF := F.property.1 p
      omega
    · have hz (G : A) : G.val p = 0 := by
        by_contra hn
        have hb := (heval G p (Finsupp.mem_support_iff.mpr hn)).1
        exact hp (by exact_mod_cast hb)
      rw [hz E, hz F]
  letI : Finite A := Finite.of_injective encode hinj
  have hA : A.Finite := Set.toFinite A
  refine (hA.image (fun E : P →₀ ℤ => QuotientAddGroup.mk' principal (E - T))).subset ?_
  rintro _ ⟨D, hD, rfl⟩
  have hDT : degree d (D + T) = (M : ℤ) := by
    rw [oma296365_degree_add, show degree d D = 0 from hD, hT, zero_add]
  obtain ⟨E, hEn, hEd, hmem⟩ := hRR (D + T) (by rw [hDT]; exact_mod_cast hgM)
  refine ⟨E, ⟨hEn, hEd.trans hDT⟩, ?_⟩
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hsub : E - T - D = - (D + T - E) := by abel
  rw [hsub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (principal.neg_mem hmem)

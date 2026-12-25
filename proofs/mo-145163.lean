import OMAStatements.S_mo_145163

/-!
# Two-dimensional representations of finite p-groups: proofs

Source: https://mathoverflow.net/questions/145163
-/

open OMA.S_mo_145163

namespace F242W145163

/-- If u and w are both parallel to a nonzero vector v, they are parallel to each other. -/
lemma minor (u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℂ) (hv : ¬ (v1 = 0 ∧ v2 = 0 ∧ v3 = 0))
    (e12 : u1 * v2 = u2 * v1) (e13 : u1 * v3 = u3 * v1) (e23 : u2 * v3 = u3 * v2)
    (f12 : w1 * v2 = w2 * v1) (f13 : w1 * v3 = w3 * v1) (f23 : w2 * v3 = w3 * v2) :
    u1 * w2 = u2 * w1 ∧ u1 * w3 = u3 * w1 ∧ u2 * w3 = u3 * w2 := by
  by_cases h1 : v1 = 0
  · by_cases h2 : v2 = 0
    · have h3 : v3 ≠ 0 := fun h3 => hv ⟨h1, h2, h3⟩
      refine ⟨mul_left_cancel₀ h3 ?_, mul_left_cancel₀ h3 ?_, mul_left_cancel₀ h3 ?_⟩
      · linear_combination w2 * e13 - w1 * e23 - u3 * f12
      · linear_combination w3 * e13 - u3 * f13
      · linear_combination w3 * e23 - u3 * f23
    · refine ⟨mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_, mul_left_cancel₀ h2 ?_⟩
      · linear_combination w2 * e12 - u2 * f12
      · linear_combination w3 * e12 + w1 * e23 - u2 * f13
      · linear_combination w2 * e23 - u2 * f23
  · refine ⟨mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_, mul_left_cancel₀ h1 ?_⟩
    · linear_combination w1 * e12 - u1 * f12
    · linear_combination w1 * e13 - u1 * f13
    · linear_combination (-w3) * e12 + w2 * e13 - u1 * f23

/-- The parallelism relations satisfied by a matrix commuting with z. -/
lemma comm_rel (z a : Matrix (Fin 2) (Fin 2) ℂ) (ha : a * z = z * a) :
    a 0 1 * z 1 0 = a 1 0 * z 0 1 ∧
    a 0 1 * (z 0 0 - z 1 1) = (a 0 0 - a 1 1) * z 0 1 ∧
    a 1 0 * (z 0 0 - z 1 1) = (a 0 0 - a 1 1) * z 1 0 := by
  have h00 := congrFun (congrFun ha 0) 0
  have h01 := congrFun (congrFun ha 0) 1
  have h10 := congrFun (congrFun ha 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h00
  · linear_combination (-1 : ℂ) * h01
  · linear_combination h10

/-- The commutant of a non-scalar 2 by 2 matrix is commutative. -/
lemma comm2 (z a b : Matrix (Fin 2) (Fin 2) ℂ)
    (hz : ¬ (z 0 1 = 0 ∧ z 1 0 = 0 ∧ z 0 0 = z 1 1))
    (ha : a * z = z * a) (hb : b * z = z * b) : a * b = b * a := by
  obtain ⟨e12, e13, e23⟩ := comm_rel z a ha
  obtain ⟨f12, f13, f23⟩ := comm_rel z b hb
  have hv : ¬ (z 0 1 = 0 ∧ z 1 0 = 0 ∧ z 0 0 - z 1 1 = 0) :=
    fun h => hz ⟨h.1, h.2.1, sub_eq_zero.mp h.2.2⟩
  obtain ⟨m12, m13, m23⟩ := minor (a 0 1) (a 1 0) (a 0 0 - a 1 1) (z 0 1) (z 1 0)
    (z 0 0 - z 1 1) (b 0 1) (b 1 0) (b 0 0 - b 1 1) hv e12 e13 e23 f12 f13 f23
  apply Matrix.ext
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linear_combination m12
  · linear_combination (-1 : ℂ) * m13
  · linear_combination m23
  · linear_combination (-1 : ℂ) * m12

/-- A scalar matrix of determinant one and odd order is the identity. -/
lemma scalar_one (z : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : z 0 1 = 0 ∧ z 1 0 = 0 ∧ z 0 0 = z 1 1) (hdet : z.det = 1) (m : ℕ)
    (hm : z ^ (2 * m + 1) = 1) : z = 1 := by
  have hz : z = z 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp
    · simp [hs.1]
    · simp [hs.2.1]
    · simp [hs.2.2]
  have hsq : z 0 0 ^ 2 = 1 := by
    rw [Matrix.det_fin_two, hs.1, hs.2.1, ← hs.2.2] at hdet
    linear_combination hdet
  have hpow : z 0 0 ^ (2 * m + 1) = 1 := by
    have h1 : z ^ (2 * m + 1) = z 0 0 ^ (2 * m + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      conv_lhs => rw [hz]
      rw [smul_pow, one_pow]
    rw [h1] at hm
    have h2 := congrFun (congrFun hm 0) 0
    simpa using h2
  have hmu : z 0 0 = 1 := by
    rw [pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
    exact hpow
  rw [hz, hmu, one_smul]

/-- A finite p-group with p odd has commutative image in every 2-dimensional representation. -/
lemma key (Q : Type) [Group Q] [Finite Q] (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hQ : IsPGroup p Q) (σ : Q →* Matrix (Fin 2) (Fin 2) ℂ) (x y : Q) :
    σ x * σ y = σ y * σ x := by
  by_contra hne
  have hodd : ∀ z : Q, ∃ m : ℕ, z ^ (2 * m + 1) = 1 := by
    intro z
    obtain ⟨k, hk⟩ := hQ z
    have hp : Odd p := ((Fact.out : p.Prime).eq_two_or_odd').resolve_left hp2
    obtain ⟨m, hm⟩ := hp.pow (n := k)
    exact ⟨m, by rw [← hm]; exact hk⟩
  have hdet : ∀ z ∈ commutator Q, (σ z).det = 1 := by
    intro z hz
    have hker := Abelianization.commutator_subset_ker
      ((Matrix.detMonoidHom.comp σ).toHomUnits) hz
    have h1 : ((Matrix.detMonoidHom.comp σ).toHomUnits z : ℂ) = 1 := by
      rw [MonoidHom.mem_ker.mp hker]
      rfl
    rw [MonoidHom.coe_toHomUnits] at h1
    exact h1
  have step : ∀ i : ℕ, 1 ≤ i →
      (∀ z ∈ (⊤ : Subgroup Q).lowerCentralSeries (i + 1), σ z = 1) →
      ∀ z ∈ (⊤ : Subgroup Q).lowerCentralSeries i, σ z = 1 := by
    intro i hi hQi z hz
    have hcomm : ∀ g : Q, σ g * σ z = σ z * σ g := by
      intro g
      have hmem : z * g * z⁻¹ * g⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries (i + 1) :=
        Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
      have h1 := hQi _ hmem
      have h2 : σ (z * g) = σ (g * z) := by
        have h3 : z * g = (z * g * z⁻¹ * g⁻¹) * (g * z) := by group
        rw [h3, map_mul, h1, one_mul]
      rw [map_mul, map_mul] at h2
      exact h2.symm
    by_cases hs : (σ z) 0 1 = 0 ∧ (σ z) 1 0 = 0 ∧ (σ z) 0 0 = (σ z) 1 1
    · obtain ⟨m, hm⟩ := hodd z
      have hz1 : z ∈ commutator Q :=
        (⊤ : Subgroup Q).lowerCentralSeries_antitone hi hz
      exact scalar_one (σ z) hs (hdet z hz1) m (by rw [← map_pow, hm, map_one])
    · exact absurd (comm2 (σ z) (σ x) (σ y) hs (hcomm x) (hcomm y)) hne
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hQ.isNilpotent
  have hQn : ∀ z ∈ (⊤ : Subgroup Q).lowerCentralSeries (n + 1), σ z = 1 := by
    intro z hz
    have h1 : z ∈ (⊤ : Subgroup Q).lowerCentralSeries n :=
      (⊤ : Subgroup Q).lowerCentralSeries_antitone (Nat.le_succ n) hz
    rw [hn, Subgroup.mem_bot] at h1
    rw [h1, map_one]
  have hall : ∀ k : ℕ, (∀ z ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1), σ z = 1) →
      ∀ z ∈ (⊤ : Subgroup Q).lowerCentralSeries 1, σ z = 1 := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih => exact fun h => ih (step (k + 1) (by omega) h)
  have h1 := hall n hQn
  have hc : x * y * x⁻¹ * y⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  have h2 := h1 _ hc
  apply hne
  have h3 : σ (x * y) = σ (y * x) := by
    have h4 : x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    rw [h4, map_mul, h2, one_mul]
  rw [map_mul, map_mul] at h3
  exact h3

lemma qA_sq : qA * qA = !![-1, 0; 0, -1] := by
  unfold qA
  rw [Matrix.mul_fin_two]
  simp

lemma qB_sq : qB * qB = !![-1, 0; 0, -1] := by
  unfold qB
  rw [Matrix.mul_fin_two]
  simp

lemma qAB : qA * qB = !![0, Complex.I; Complex.I, 0] := by
  unfold qA qB
  rw [Matrix.mul_fin_two]
  simp

lemma qBA : qB * qA = !![0, -Complex.I; -Complex.I, 0] := by
  unfold qA qB
  rw [Matrix.mul_fin_two]
  simp

lemma partB : qA ^ 4 = 1 ∧ qB ^ 2 = qA ^ 2 ∧ qB * qA = qA ^ 3 * qB ∧ qA * qB ≠ qB * qA ∧
    ∀ v : Fin 2 → ℂ, v ≠ 0 →
      ¬ ∃ α β : ℂ, qA.mulVec v = α • v ∧ qB.mulVec v = β • v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : qA ^ 4 = (qA * qA) * (qA * qA) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc]
    rw [h, qA_sq, Matrix.mul_fin_two, Matrix.one_fin_two]
    simp
  · rw [pow_two, pow_two, qA_sq, qB_sq]
  · have h : qA ^ 3 * qB = (qA * qA) * (qA * qB) := by
      rw [pow_succ, pow_succ, pow_one, mul_assoc]
    rw [h, qA_sq, qAB, qBA, Matrix.mul_fin_two]
    simp
  · rw [qAB, qBA]
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp at h01
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
    simp at h2
  · rintro v hv ⟨α, β, hA, hB⟩
    have a0 : Complex.I * v 0 = α * v 0 := by
      have h := congrFun hA 0
      simpa [qA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have a1 : -(Complex.I * v 1) = α * v 1 := by
      have h := congrFun hA 1
      simpa [qA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have b0 : v 1 = β * v 0 := by
      have h := congrFun hB 0
      simpa [qB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have b1 : -v 0 = β * v 1 := by
      have h := congrFun hB 1
      simpa [qB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      have h1 : v 1 = 0 := by rw [b0, h0, mul_zero]
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨h0, h1⟩
    have hv1 : v 1 ≠ 0 := by
      intro h1
      apply hv0
      have h2 : -v 0 = 0 := by rw [b1, h1, mul_zero]
      exact neg_eq_zero.mp h2
    have e0 : Complex.I = α := mul_right_cancel₀ hv0 a0
    have e1 : -Complex.I = α := by
      apply mul_right_cancel₀ hv1
      rw [← a1]
      ring
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination e0 - e1
    simp at h2

end F242W145163

open F242W145163 in
theorem OMA.solution : type_of% @OMA.S_mo_145163.main := by
  refine ⟨?_, partB⟩
  intro G _ P _ p _ hp2 hP rho x hx y hy
  exact key P p hp2 hP (rho.comp P.subtype) ⟨x, hx⟩ ⟨y, hy⟩

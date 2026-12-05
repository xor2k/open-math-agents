import OMAStatements.S_mo_455351
open OMA.S_mo_455351
open Matrix BigOperators

namespace CyclicChart

variable {n : ℕ} {R : Type*} [CommRing R]

lemma rotate (X U T : Mat n R) :
    trace (U * bracket T X) = trace (bracket X U * T) := by
  simp only [bracket, mul_sub, sub_mul, trace_sub]
  congr 1
  · rw [← mul_assoc, trace_mul_comm, mul_assoc]
  · rw [← mul_assoc]

def deriv (Z : Mat n R) (k : ℕ) : Mat n R →ₗ[R] Mat n R :=
  match k with
  | 0 => 0
  | k + 1 =>
    { toFun := fun A => deriv Z k A * Z + Z ^ k * A
      map_add' := by intro A B; simp [add_mul, mul_add, add_add_add_comm]
      map_smul' := by intro a A; simp [smul_mul, mul_smul, smul_add] }

lemma deriv_bracket (Z T : Mat n R) (k : ℕ) :
    deriv Z k (bracket T Z) = bracket T (Z ^ k) := by
  induction k with
  | zero => simp [deriv, bracket]
  | succ k ih =>
    change deriv Z k (bracket T Z) * Z + Z ^ k * bracket T Z = _
    rw [ih, pow_succ]
    unfold bracket
    noncomm_ring

lemma expand_matrix (T : Mat n R) :
    (∑ i, ∑ j, T i j • single i j (1 : R)) = T := by
  ext i j
  simp [Matrix.single, Matrix.sum_apply, ite_and]

lemma pairing (L : Mat n R →ₗ[R] R) (T : Mat n R) :
    trace ((Matrix.of fun i j => L (single j i 1)) * T) = L T := by
  conv_rhs => rw [← expand_matrix T]
  simp only [map_sum, map_smul, smul_eq_mul, trace, diag, Matrix.mul_apply, of_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma trace_power (X Y : Mat n R) (t : R) (k : ℕ) :
    trace (bracket X Y * (X + t • Y) ^ k) = 0 := by
  let Z := X + t • Y
  have h : bracket X Y = bracket Z Y := by
    simp [bracket, Z, add_mul, mul_add]
  rw [h, ← rotate]
  change trace (Y * bracket (Z ^ k) Z) = 0
  rw [show bracket (Z ^ k) Z = 0 from sub_eq_zero.mpr ((Commute.refl Z).pow_left k).eq,
    mul_zero, trace_zero]


variable [Algebra ℂ R]

def columnDeriv (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R)
    (j : Fin n) (p : Mat n R × Mat n R) : Fin n → R :=
  let t := algebraMap ℂ R (s j).1
  deriv (X + t • Y) (s j).2 (p.1 + t • p.2) *ᵥ v

noncomputable def correctionMap (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R) :
    (Mat n R × Mat n R) →ₗ[R] Mat n R :=
  { toFun := fun p => (Matrix.of fun i j => columnDeriv s X Y v j p i) * (frame s X Y v)⁻¹
    map_add' := by
      intro A B
      rw [← add_mul]
      congr 1
      ext i j
      simp only [of_apply, Matrix.add_apply, columnDeriv, Prod.fst_add, Prod.snd_add,
        smul_add]
      rw [add_add_add_comm, map_add, add_mulVec]
      rfl
    map_smul' := by
      intro a A
      rw [RingHom.id_apply, ← smul_mul]
      congr 1
      ext i j
      let t := algebraMap ℂ R (s j).1
      change ((deriv (X + t • Y) (s j).2) (a • A.1 + t • (a • A.2)) *ᵥ v) i =
        a • (((deriv (X + t • Y) (s j).2) (A.1 + t • A.2) *ᵥ v) i)
      rw [smul_comm t a A.2, ← smul_add, map_smul, smul_mulVec]
      rfl }

lemma frame_sum (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v w : Fin n → R) :
    (∑ j, w j • (X + algebraMap ℂ R (s j).1 • Y) ^ (s j).2) *ᵥ v =
      frame s X Y v *ᵥ w := by
  ext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, frame,
    of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

lemma square_prod (I : Ideal R) (hI : I ^ 2 = 0) {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
    a * b = 0 := by
  have h := Ideal.mul_mem_mul ha hb
  rwa [← pow_two, hI, Ideal.zero_eq_bot, Ideal.mem_bot] at h

lemma matrix_square_prod (I : Ideal R) (hI : I ^ 2 = 0) (A B : Mat n R)
    (hA : ∀ i j, A i j ∈ I) (hB : ∀ i j, B i j ∈ I) : A * B = 0 := by
  ext i j
  simp only [mul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => square_prod I hI (hA i k) (hB k j)

set_option maxHeartbeats 1500000 in
lemma correct (I : Ideal R) (hI : I ^ 2 = 0) (s : Fin n → ℂ × ℕ)
    (X Y : Mat n R) (v : Fin n → R)
    (hE : ∀ i j, bracket X Y i j ∈ I) (hF : IsUnit (frame s X Y v).det) :
    ∃ U V : Mat n R, (∀ i j, U i j ∈ I) ∧ (∀ i j, V i j ∈ I) ∧
      bracket (X + V) (Y - U) = 0 := by
  classical
  let E := bracket X Y
  let F := frame s X Y v
  let H := correctionMap s X Y v
  let L : (Mat n R × Mat n R) →ₗ[R] R :=
    { toFun := fun p => trace (E * H p)
      map_add' := by intro A B; simp [mul_add, trace_add]
      map_smul' := by intro a A; simp [trace_smul] }
  let L₁ : Mat n R →ₗ[R] R := L.comp (LinearMap.inl R (Mat n R) (Mat n R))
  let L₂ : Mat n R →ₗ[R] R := L.comp (LinearMap.inr R (Mat n R) (Mat n R))
  let U : Mat n R := Matrix.of fun i j => L₁ (single j i 1)
  let V : Mat n R := Matrix.of fun i j => L₂ (single j i 1)
  let q := Ideal.Quotient.mk I
  let m : Mat n R →+* Mat n (R ⧸ I) := q.mapMatrix
  have sm (a : R) (A : Mat n R) : m (a • A) = q a • m A := by
    ext i j
    exact map_mul q _ _
  have cm : Commute (m X) (m Y) := by
    apply sub_eq_zero.mp
    rw [← map_mul, ← map_mul, ← map_sub]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hE i j)
  have hmem (p : Mat n R × Mat n R) : L p ∈ I := by
    change trace (E * H p) ∈ I
    simp only [trace, diag, mul_apply]
    exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ (hE i j)
  have hU : ∀ i j, U i j ∈ I := fun i j => hmem (single j i 1, 0)
  have hV : ∀ i j, V i j ∈ I := fun i j => hmem (0, single j i 1)
  refine ⟨U, V, hU, hV, ?_⟩
  have hrec (T : Mat n R) : trace (E * T) = L (bracket T X, bracket T Y) := by
    let w := F⁻¹ *ᵥ (T *ᵥ v)
    let Q : Mat n R := ∑ j, w j • (X + algebraMap ℂ R (s j).1 • Y) ^ (s j).2
    have hQ : Q *ᵥ v = T *ᵥ v := by
      change Q *ᵥ v = _
      rw [show Q *ᵥ v = F *ᵥ w from frame_sum s X Y v w]
      change F *ᵥ (F⁻¹ *ᵥ (T *ᵥ v)) = _
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv F hF, one_mulVec]
    have cq (t : R) (k : ℕ) : Commute (m Q) (m ((X + t • Y) ^ k)) := by
      simp only [Q, map_sum, map_pow, map_add, sm]
      apply Commute.sum_left
      intro j hj
      apply Commute.smul_left
      apply Commute.pow_pow
      exact ((Commute.refl (m X)).add_right (cm.smul_right _)).add_left
        (((cm.symm).add_right ((Commute.refl (m Y)).smul_right _)).smul_left _)
    have hcol : m (Matrix.of fun i j =>
        columnDeriv s X Y v j (bracket T X, bracket T Y) i) = m ((T - Q) * F) := by
      ext i j
      let t := algebraMap ℂ R (s j).1
      let P := (X + t • Y) ^ (s j).2
      have hb : bracket T X + t • bracket T Y = bracket T (X + t • Y) := by
        simp [bracket, mul_add, add_mul, smul_sub]
        abel
      change q ((deriv (X + t • Y) (s j).2 (bracket T X + t • bracket T Y) *ᵥ v) i) =
        q (((T - Q) *ᵥ (P *ᵥ v)) i)
      rw [hb, deriv_bracket]
      change q ((bracket T P *ᵥ v) i) = _
      simp only [bracket, sub_mulVec, Pi.sub_apply, map_sub, ← mulVec_mulVec]
      rw [show Q *ᵥ (P *ᵥ v) = (Q * P) *ᵥ v by rw [mulVec_mulVec]]
      have hqv : q (((Q * P) *ᵥ v) i) = q (((P * Q) *ᵥ v) i) := by
        have hqp : m (Q * P) = m (P * Q) := by
          simp only [map_mul]
          exact cq t (s j).2
        simp only [mulVec, dotProduct, map_sum, map_mul]
        exact Finset.sum_congr rfl fun k _ => congrArg (· * q (v k))
          (congrArg (fun A : Mat n (R ⧸ I) => A i k) hqp)
      rw [hqv, show (P * Q) *ᵥ v = P *ᵥ (Q *ᵥ v) by rw [mulVec_mulVec], hQ]
    have hH : m (H (bracket T X, bracket T Y)) = m (T - Q) := by
      change m ((Matrix.of _) * F⁻¹) = _
      rw [map_mul, hcol, ← map_mul, mul_assoc, Matrix.mul_nonsing_inv F hF, mul_one]
    have hz : E * (H (bracket T X, bracket T Y) - (T - Q)) = 0 := by
      apply matrix_square_prod I hI _ _ hE
      intro i j
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hh : m (H (bracket T X, bracket T Y) - (T - Q)) = 0 := by
        rw [map_sub, hH, sub_self]
      exact congrArg (fun A : Mat n (R ⧸ I) => A i j) hh
    have ht : trace (E * Q) = 0 := by
      dsimp [Q]
      rw [Finset.mul_sum, trace_sum]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Matrix.mul_smul, trace_smul]
      rw [show trace (E * (X + algebraMap ℂ R (s j).1 • Y) ^ (s j).2) = 0 from
        trace_power X Y (algebraMap ℂ R (s j).1) (s j).2, smul_zero]
    change trace (E * T) = trace (E * H (bracket T X, bracket T Y))
    have hz' : E * H (bracket T X, bracket T Y) = E * (T - Q) := by
      rwa [mul_sub, sub_eq_zero] at hz
    rw [hz', mul_sub, trace_sub, ht, sub_zero]
  have hid (T : Mat n R) :
      trace (E * T) = trace ((bracket X U + bracket Y V) * T) := by
    rw [hrec, add_mul, trace_add, ← rotate, ← rotate]
    rw [pairing L₁, pairing L₂]
    simpa [L₁, L₂] using L.map_add (bracket T X, 0) (0, bracket T Y)
  have heq : E = bracket X U + bracket Y V := by
    ext i j
    simpa [trace, diag, mul_apply, Matrix.single, ite_and] using hid (single j i 1)
  have hz₁ := matrix_square_prod I hI V U hV hU
  have hz₂ := matrix_square_prod I hI U V hU hV
  change bracket X Y = _ at heq
  unfold bracket at heq ⊢
  simp only [add_mul, mul_sub, sub_mul, mul_add, hz₁, hz₂]
  calc
    _ = (X * Y - Y * X) - (X * U - U * X + (Y * V - V * Y)) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr heq

end CyclicChart


namespace CyclicChart

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

lemma map_scale (f : R →ₐ[ℂ] S) (a : R) (A : Mat n R) :
    f.toRingHom.mapMatrix (a • A) = f a • f.toRingHom.mapMatrix A := by
  ext i j
  exact map_mul f _ _

lemma map_frame (f : R →ₐ[ℂ] S) (s : Fin n → ℂ × ℕ) (X Y : Mat n R) (v : Fin n → R) :
    f.toRingHom.mapMatrix (frame s X Y v) =
      frame s (f.toRingHom.mapMatrix X) (f.toRingHom.mapMatrix Y) (f ∘ v) := by
  ext i j
  let t := algebraMap ℂ R (s j).1
  have hp : f.toRingHom.mapMatrix ((X + t • Y) ^ (s j).2) =
      (f.toRingHom.mapMatrix X + algebraMap ℂ S (s j).1 • f.toRingHom.mapMatrix Y) ^ (s j).2 := by
    rw [map_pow, map_add, map_scale, f.commutes]
  change f ((((X + t • Y) ^ (s j).2) *ᵥ v) i) = _
  simp only [frame, of_apply, mulVec, dotProduct, map_sum, map_mul, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (· * f (v k))
    (congrArg (fun A : Mat n S => A i k) hp)

lemma eval_relation (p : Indeterminate n → R) (s : Fin n → ℂ × ℕ) :
    (∀ i j, MvPolynomial.aeval p (relation s (some (i,j))) =
      bracket (firstMatrix p) (secondMatrix p) i j) ∧
    MvPolynomial.aeval p (relation s none) =
      (frame s (firstMatrix p) (secondMatrix p) (vector p)).det * p inverseIndex - 1 := by
  let f : Ambient n →ₐ[ℂ] R := MvPolynomial.aeval p
  have h₁ : f.toRingHom.mapMatrix (firstMatrix MvPolynomial.X) = firstMatrix p := by
    ext i j
    exact MvPolynomial.aeval_X p _
  have h₂ : f.toRingHom.mapMatrix (secondMatrix MvPolynomial.X) = secondMatrix p := by
    ext i j
    exact MvPolynomial.aeval_X p _
  constructor
  · intro i j
    have h : f.toRingHom.mapMatrix (bracket (firstMatrix MvPolynomial.X)
        (secondMatrix MvPolynomial.X)) = bracket (firstMatrix p) (secondMatrix p) := by
      simp only [bracket, map_sub, map_mul, h₁, h₂]
    exact congrArg (fun A : Mat n R => A i j) h
  · change f (_ * MvPolynomial.X inverseIndex - 1) = _
    rw [map_sub, map_mul, map_one]
    change f.toRingHom (Matrix.det _) * f (MvPolynomial.X inverseIndex) - 1 = _
    rw [RingHom.map_det, map_frame, h₁, h₂]
    have hv : f ∘ vector (MvPolynomial.X : Indeterminate n → Ambient n) = vector p :=
      funext fun i => MvPolynomial.aeval_X p (.inr (.inr (.inl i)))
    rw [hv]
    rw [show f (MvPolynomial.X inverseIndex) = p inverseIndex from MvPolynomial.aeval_X p _]

lemma unit_lift (I : Ideal R) (hI : I ^ 2 = 0) (a b : R)
    (h : Ideal.Quotient.mk I (a*b) = 1) : IsUnit a := by
  have he : a*b-1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simp [h])
  have hz := square_prod I hI he he
  apply IsUnit.of_mul_eq_one (b * (1-(a*b-1)))
  linear_combination -hz

set_option maxHeartbeats 1500000 in
lemma formally (s : Fin n → ℂ × ℕ) : Algebra.FormallySmooth ℂ (Ambient n ⧸ chartIdeal s) := by
  classical
  rw [Algebra.FormallySmooth.iff_comp_surjective]
  intro R _ _ I hI g
  let J := chartIdeal s
  let f := Ideal.Quotient.mkₐ ℂ I
  let q := Ideal.Quotient.mkₐ ℂ J
  let p : Indeterminate n → R ⧸ I := fun i => g (q (MvPolynomial.X i))
  have hg : MvPolynomial.aeval p = g.comp q := by
    ext i
    simp [p]
  have hz (o) : MvPolynomial.aeval p (relation s o) = 0 := by
    rw [hg]
    change g (Ideal.Quotient.mk J (relation s o)) = 0
    have ho : relation s o ∈ J := Ideal.subset_span (Set.mem_range_self o)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ho, map_zero]
  have e₁ (i j) : bracket (firstMatrix p) (secondMatrix p) i j = 0 :=
    (eval_relation p s).1 i j ▸ hz (some (i,j))
  have e₂ : (frame s (firstMatrix p) (secondMatrix p) (vector p)).det * p inverseIndex = 1 :=
    sub_eq_zero.mp ((eval_relation p s).2 ▸ hz none)
  choose r hr using fun i => Ideal.Quotient.mk_surjective (I := I) (p i)
  let X := firstMatrix r
  let Y := secondMatrix r
  let v := vector r
  have hx : f.toRingHom.mapMatrix X = firstMatrix p := by ext i j; exact hr _
  have hy : f.toRingHom.mapMatrix Y = secondMatrix p := by ext i j; exact hr _
  have hv : f ∘ v = vector p := funext fun _ => hr _
  have hc : ∀ i j, bracket X Y i j ∈ I := by
    intro i j
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h : f.toRingHom.mapMatrix (bracket X Y) =
        bracket (firstMatrix p) (secondMatrix p) := by
      simp only [bracket, map_sub, map_mul, hx, hy]
    exact (congrArg (fun A : Mat n (R ⧸ I) => A i j) h).trans (e₁ i j)
  have hdet (A B : Mat n R)
      (hA : f.toRingHom.mapMatrix A = firstMatrix p)
      (hB : f.toRingHom.mapMatrix B = secondMatrix p) :
      f (frame s A B v).det = (frame s (firstMatrix p) (secondMatrix p) (vector p)).det := by
    change f.toRingHom _ = _
    rw [RingHom.map_det, map_frame, hA, hB, hv]
  have hu (A B : Mat n R)
      (hA : f.toRingHom.mapMatrix A = firstMatrix p)
      (hB : f.toRingHom.mapMatrix B = secondMatrix p) : IsUnit (frame s A B v).det := by
    apply unit_lift I hI _ (r inverseIndex)
    change f (_ * _) = 1
    rw [map_mul, hdet A B hA hB]
    exact congrArg (_ * ·) (hr inverseIndex) |>.trans e₂
  obtain ⟨U, V, hU, hV, hcomm⟩ := correct I hI s X Y v hc (hu X Y hx hy)
  have hU' : f.toRingHom.mapMatrix U = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hU i j)
  have hV' : f.toRingHom.mapMatrix V = 0 := by
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hV i j)
  have hx' : f.toRingHom.mapMatrix (X + V) = firstMatrix p := by rw [map_add, hx, hV', add_zero]
  have hy' : f.toRingHom.mapMatrix (Y - U) = secondMatrix p := by rw [map_sub, hy, hU', sub_zero]
  obtain ⟨u, hunit⟩ := hu (X + V) (Y - U) hx' hy'
  let r' : Indeterminate n → R
    | .inl (i,j) => (X + V) i j
    | .inr (.inl (i,j)) => (Y - U) i j
    | .inr (.inr (.inl i)) => v i
    | .inr (.inr (.inr _)) => ↑u⁻¹
  have hinv : (frame s (X + V) (Y - U) v).det * (↑u⁻¹ : R) = 1 := by
    rw [← hunit]
    exact u.mul_inv
  have hf' : ∀ i, f (r' i) = p i := by
    intro i
    rcases i with ⟨i,j⟩ | (⟨i,j⟩ | (i | ⟨⟩))
    · exact congrArg (fun A : Mat n (R ⧸ I) => A i j) hx'
    · exact congrArg (fun A : Mat n (R ⧸ I) => A i j) hy'
    · exact hr _
    · change f (↑u⁻¹ : R) = p inverseIndex
      have hh := congrArg f hinv
      rw [map_mul, hdet _ _ hx' hy', map_one] at hh
      calc
        f (↑u⁻¹ : R) = f (↑u⁻¹ : R) * 1 := (mul_one _).symm
        _ = p inverseIndex := by rw [← e₂]; rw [← mul_assoc, mul_comm (f _), hh, one_mul]
  have hk : ∀ a ∈ J, MvPolynomial.aeval r' a = 0 := by
    change J ≤ RingHom.ker (MvPolynomial.aeval r').toRingHom
    apply Ideal.span_le.mpr
    rintro _ ⟨o, rfl⟩
    change MvPolynomial.aeval r' (relation s o) = 0
    rcases o with _ | ⟨i,j⟩
    · rw [(eval_relation r' s).2]
      exact sub_eq_zero.mpr hinv
    · rw [(eval_relation r' s).1]
      exact congrArg (fun A : Mat n R => A i j) hcomm
  refine ⟨Ideal.Quotient.liftₐ J (MvPolynomial.aeval r') hk, ?_⟩
  apply AlgHom.ext
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) a
  change f (MvPolynomial.aeval r' b) = (g.comp q) b
  rw [← hg]
  have he : f.comp (MvPolynomial.aeval r') = MvPolynomial.aeval p := by
    ext i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hf' i
  exact DFunLike.congr_fun he b

end CyclicChart

namespace CyclicChart

open MvPolynomial

lemma vars_power {σ : Type} (p : MvPolynomial σ ℂ) (r k : ℕ) (hr : 0 < r)
    (h : p ^ r ∈ idealOfVars σ ℂ ^ (r*k)) : p ∈ idealOfVars σ ℂ ^ k := by
  apply (mem_pow_idealOfVars_iff' k p).mpr
  intro d hd
  by_contra hn
  have hb : (↑(r*k) : ℕ∞) ≤ (↑(p ^ r) : MvPowerSeries σ ℂ).order := by
    apply MvPowerSeries.nat_le_order
    intro e he
    rw [MvPolynomial.coeff_coe]
    exact (mem_pow_idealOfVars_iff' _ _).mp h e he
  have h₀ : (↑p : MvPowerSeries σ ℂ).order ≤ (↑(Finsupp.degree d) : ℕ∞) :=
    MvPowerSeries.order_le (by simpa only [MvPolynomial.coeff_coe] using hn)
  have h₁ (m : ℕ) :
      ((↑p : MvPowerSeries σ ℂ) ^ m).order ≤ (↑(m * Finsupp.degree d) : ℕ∞) := by
    induction m with
    | zero =>
      simp only [pow_zero, Nat.zero_mul, Nat.cast_zero]
      have h := MvPowerSeries.order_le (f := (1 : MvPowerSeries σ ℂ))
        (d := 0) (by simp)
      simpa using h
    | succ m ih =>
      rw [pow_succ, MvPowerSeries.order_mul, Nat.succ_mul, Nat.cast_add]
      exact add_le_add ih h₀
  rw [MvPolynomial.coe_pow] at hb
  have := ENat.natCast_le_natCast.mp (hb.trans (h₁ r))
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hd hr)) this

lemma point_power {σ : Type} (f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ)
    (p : MvPolynomial σ ℂ) (r k : ℕ) (hr : 0 < r)
    (h : p ^ r ∈ RingHom.ker f.toRingHom ^ (r*k)) :
    p ∈ RingHom.ker f.toRingHom ^ k := by
  let P := MvPolynomial σ ℂ
  let M := RingHom.ker f.toRingHom
  let N := idealOfVars σ ℂ
  let t : P →ₐ[ℂ] P := aeval fun i => X i + C (f (X i))
  let u : P →ₐ[ℂ] P := aeval fun i => X i - C (f (X i))
  let c : P →ₐ[ℂ] ℂ :=
    { __ := (constantCoeff : P →+* ℂ)
      commutes' := by intro a; exact constantCoeff_C σ a }
  have hct : c.comp t = f := by
    ext i
    change c (t (X i)) = f (X i)
    rw [show t (X i) = X i + C (f (X i)) from aeval_X _ _]
    change constantCoeff (X i + C (f (X i))) = _
    simp
  have hut : u.comp t = AlgHom.id ℂ P := by
    apply MvPolynomial.algHom_ext
    intro i
    change u (t (X i)) = X i
    rw [show t (X i) = X i + C (f (X i)) from aeval_X _ _,
      map_add, show u (X i) = X i - C (f (X i)) from aeval_X _ _]
    have hC : u (C (f (X i))) = C (f (X i)) := u.commutes _
    rw [hC, sub_add_cancel]
  have hm : Ideal.map t M ≤ N := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change t a ∈ N
    have hh : c (t a) = 0 := (DFunLike.congr_fun hct a).trans ha
    rw [← pow_one N]
    apply (mem_pow_idealOfVars_iff' 1 _).mpr
    intro d hd
    have hd' : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst d
    exact hh
  have hn : Ideal.map u N ≤ M := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change f (u (X i)) = 0
    rw [show u (X i) = X i - C (f (X i)) from aeval_X _ _, map_sub]
    rw [← MvPolynomial.algebraMap_eq, f.commutes]
    simp
  have ht := Ideal.mem_map_of_mem t h
  rw [Ideal.map_pow, map_pow] at ht
  have ht' : (t p) ^ r ∈ N ^ (r*k) := (pow_le_pow_left' hm _) ht
  have hp := Ideal.mem_map_of_mem u (vars_power (t p) r k hr ht')
  rw [Ideal.map_pow] at hp
  have h' : u (t p) ∈ M ^ k := (pow_le_pow_left' hn _) hp
  have he : u (t p) = p := DFunLike.congr_fun hut p
  rwa [he] at h'

lemma lift_pow {σ : Type} (J : Ideal (MvPolynomial σ ℂ))
    [Algebra.FormallySmooth ℂ (MvPolynomial σ ℂ ⧸ J)] (a : MvPolynomial σ ℂ ⧸ J)
    (k r : ℕ) (hk : k ≠ 0) (ha : a ^ r = 0) :
    ∃ p : MvPolynomial σ ℂ, Ideal.Quotient.mk J p = a ∧ p ^ r ∈ J ^ k := by
  let P := MvPolynomial σ ℂ
  let B := P ⧸ J ^ k
  let q := Ideal.Quotient.mkₐ ℂ (J ^ k)
  let f : B →ₐ[ℂ] P ⧸ J := Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_self hk)
  let K := RingHom.ker f.toRingHom
  have hK : K = Ideal.map (Ideal.Quotient.mk (J ^ k)) J :=
    Ideal.Quotient.factor_ker (Ideal.pow_le_self hk)
  have hn : IsNilpotent K := by
    refine ⟨k, ?_⟩
    rw [hK, ← Ideal.map_pow]
    apply le_antisymm _ bot_le
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := f)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_self hk))
  obtain ⟨l, hl⟩ := Algebra.FormallySmooth.exists_lift K hn e.symm.toAlgHom
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := J ^ k) (l a)
  refine ⟨p, ?_, ?_⟩
  · have hh : Ideal.Quotient.mkₐ ℂ K (l a) = e.symm a := DFunLike.congr_fun hl a
    have hh' := congrArg e hh
    rw [AlgEquiv.apply_symm_apply] at hh'
    change f (l a) = a at hh'
    rw [← hp] at hh'
    exact hh'
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow, hp, ← map_pow, ha, map_zero]

set_option maxHeartbeats 1500000 in
lemma reduced {σ : Type} [Finite σ] (J : Ideal (MvPolynomial σ ℂ))
    [Algebra.FormallySmooth ℂ (MvPolynomial σ ℂ ⧸ J)] :
    IsReduced (MvPolynomial σ ℂ ⧸ J) := by
  classical
  let A := MvPolynomial σ ℂ ⧸ J
  let q := Ideal.Quotient.mkₐ ℂ J
  constructor
  intro a ha
  obtain ⟨r, hr⟩ := ha
  have hr' : 0 < r + 1 := Nat.succ_pos _
  have hr₀ : a ^ (r+1) = 0 := by rw [pow_succ, hr, zero_mul]
  apply eq_zero_of_localization
  intro m hm
  letI : m.IsMaximal := hm
  have hmk : Ideal.comap q m =
      RingHom.ker ((Ideal.Quotient.mk m).comp q.toRingHom) := by
    ext x
    change q x ∈ m ↔ Ideal.Quotient.mk m (q x) = 0
    exact (Ideal.Quotient.eq_zero_iff_mem (I := m)).symm
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  have hm' : (Ideal.comap q m).IsMaximal := by
    rw [hmk]
    apply RingHom.ker_isMaximal_of_surjective
    exact (Ideal.Quotient.mk_surjective (I := m)).comp (Ideal.Quotient.mkₐ_surjective ℂ J)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hm'
  let f : MvPolynomial σ ℂ →ₐ[ℂ] ℂ := aeval x
  have hf : RingHom.ker f.toRingHom = Ideal.comap q m := by
    rw [hx]
    ext p
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).symm
  let L := Localization.AtPrime m
  let mL := IsLocalRing.maximalIdeal L
  have hsep : (⨅ k : ℕ, mL ^ k) = ⊥ := by
    exact @Ideal.iInf_pow_eq_bot_of_isLocalRing L _ mL (by infer_instance)
      (by infer_instance) (Ideal.IsMaximal.ne_top (I := mL) inferInstance)
  apply Ideal.mem_bot.mp
  rw [← hsep]
  apply Ideal.mem_iInf.mpr
  intro k
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (r+1)*k ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) hk
  obtain ⟨p, hp, hpw⟩ := lift_pow J a ((r+1)*k) (r+1) hk' hr₀
  have hJ : J ≤ RingHom.ker f.toRingHom := by
    rw [hf]
    intro x hx
    change q x ∈ m
    change Ideal.Quotient.mk J x ∈ m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact m.zero_mem
  have hh := point_power f p (r+1) k hr' ((pow_le_pow_left' hJ _) hpw)
  rw [hf] at hh
  have hh' := Ideal.mem_map_of_mem q hh
  rw [Ideal.map_pow, Ideal.map_comap_of_surjective q (Ideal.Quotient.mkₐ_surjective ℂ J)] at hh'
  change q p ∈ m ^ k at hh'
  change q p = a at hp
  rw [hp] at hh'
  have hh'' := Ideal.mem_map_of_mem (algebraMap A L) hh'
  rwa [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal] at hh''

end CyclicChart

theorem OMA.solution : type_of% @OMA.S_mo_455351.main := by
  intro n s
  letI := CyclicChart.formally s
  have h := CyclicChart.reduced (chartIdeal s)
  have he : (chartIdeal s).radical = chartIdeal s :=
    Ideal.radical_eq_iff.mpr ((Ideal.isRadical_iff_quotient_reduced _).mpr h)
  rw [he]
  refine Algebra.Smooth.mk (CyclicChart.formally s) (Algebra.FinitePresentation.quotient ?_)
  exact Submodule.fg_span (Set.finite_range (relation s))

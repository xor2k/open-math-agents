import OMAStatements.S_mo_245140
import Mathlib

/-!
# Proof of weighted cyclic displacement generator identities

We establish all six parts of the weighted cyclic shift theorem over `ℂ`:
1. Zero weights yield zero displacement matrices and thus zero commutators.
2. Any adaptive entry-probing algorithm computing `X *ᵥ 1` on zero-displacement
   matrices inspects every entry of the zero matrix, since altering any unprobed
   entry changes `(X *ᵥ 1)` while preserving all queried entries.
3. For weighted cyclic shifts `A` (`m × m`) and `B` (`n × n`), `A^n` satisfies the
   polynomial relation `(A^n)^h = γ • 1` with `h = m / gcd(m, n)` and
   `γ = (∏ i, w i)^(n / gcd(m, n))`. Hence `det(A^n - β • 1)` is a unit iff
   `γ - β^h ≠ 0`, via the explicit resolvent polynomial and an eigenvector
   construction along the `h`-step orbit when `γ = β^h`.
4. Under `γ - β^h ≠ 0`, telescoping `A^n X - X B^n` against `B^n = β • 1` and
   multiplying by the resolvent yields the Krylov formula for `X *ᵥ x`.
5. Columnwise displacement gives the recurrence `columnFrom A z F side k = col X k`
   and the unrolled identity for `arcWeight z 0 k • col X k`.
-/

namespace OMA.Proof_mo_245140

open scoped BigOperators
open Matrix Fin.NatCast

/-! ### Section 1: Core weighted and arcWeight identities -/

private lemma weighted_zero (n : ℕ) [NeZero n] :
    OMA.S_mo_245140.weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by
  ext i j
  simp [OMA.S_mo_245140.weighted]

private lemma arcWeight_zero {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) :
    OMA.S_mo_245140.arcWeight w j 0 = 1 := by
  simp [OMA.S_mo_245140.arcWeight]

private lemma arcWeight_succ {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k : ℕ) :
    OMA.S_mo_245140.arcWeight w j (k + 1) =
      OMA.S_mo_245140.arcWeight w j k * w (j + (k : Fin n)) := by
  simp [OMA.S_mo_245140.arcWeight, Finset.prod_range_succ]

private lemma arcWeight_add {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (k₁ k₂ : ℕ) :
    OMA.S_mo_245140.arcWeight w j (k₁ + k₂) =
      OMA.S_mo_245140.arcWeight w j k₁ * OMA.S_mo_245140.arcWeight w (j + (k₁ : Fin n)) k₂ := by
  induction k₂ with
  | zero => simp [arcWeight_zero]
  | succ k₂ ih =>
    rw [← Nat.add_assoc, arcWeight_succ, ih, arcWeight_succ, Nat.cast_add, add_assoc]
    ring

private lemma arcWeight_full {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) :
    OMA.S_mo_245140.arcWeight w j n = ∏ r : Fin n, w r := by
  rw [OMA.S_mo_245140.arcWeight, ← Fin.prod_univ_eq_prod_range]
  have hrew : (fun t : Fin n => w (j + (t.val : Fin n))) = fun t : Fin n => w (j + t) := by
    ext t
    simp
  rw [hrew]
  exact Equiv.prod_comp (Equiv.addLeft j) w

private lemma arcWeight_mul_full {n : ℕ} [NeZero n] (w : Fin n → ℂ) (j : Fin n) (q : ℕ) :
    OMA.S_mo_245140.arcWeight w j (n * q) = (∏ r : Fin n, w r) ^ q := by
  induction q with
  | zero => simp [arcWeight_zero]
  | succ q ih =>
    rw [Nat.mul_succ, arcWeight_add, ih]
    have hcast : ((n * q : ℕ) : Fin n) = 0 := Fin.natCast_eq_zero.mpr (dvd_mul_right n q)
    rw [hcast, add_zero, arcWeight_full, pow_succ]

private lemma weighted_mul_apply {n : ℕ} [NeZero n] (w : Fin n → ℂ)
    (M : OMA.S_mo_245140.Mat n n) (i j : Fin n) :
    (OMA.S_mo_245140.weighted w * M) i j = w (i - 1) * M (i - 1) j := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · simp [OMA.S_mo_245140.weighted]
  · intro r _ hr
    have hne : i ≠ r + 1 := fun h => hr (eq_sub_of_add_eq h.symm)
    simp [OMA.S_mo_245140.weighted, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma weighted_pow_apply {n : ℕ} [NeZero n] (w : Fin n → ℂ) (k : ℕ) (i j : Fin n) :
    (OMA.S_mo_245140.weighted w ^ k) i j =
      if i = j + (k : Fin n) then OMA.S_mo_245140.arcWeight w j k else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, add_zero, arcWeight_zero, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', weighted_mul_apply, ih]
    have heq : i - 1 = j + (k : Fin n) ↔ i = j + ((k + 1 : ℕ) : Fin n) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact sub_eq_iff_eq_add
    by_cases h : i = j + ((k + 1 : ℕ) : Fin n)
    · have h1 : i - 1 = j + (k : Fin n) := heq.mpr h
      rw [if_pos h1, if_pos h, arcWeight_succ]
      have hidx : i - 1 = j + (k : Fin n) := h1
      rw [hidx, mul_comm]
    · have h1 : i - 1 ≠ j + (k : Fin n) := fun hc => h (heq.mp hc)
      rw [if_neg h1, if_neg h, mul_zero]

private lemma weighted_pow_mulVec_apply {n : ℕ} [NeZero n] (w : Fin n → ℂ) (k : ℕ)
    (v : Fin n → ℂ) (i : Fin n) :
    ((OMA.S_mo_245140.weighted w ^ k) *ᵥ v) i =
      OMA.S_mo_245140.arcWeight w (i - (k : Fin n)) k * v (i - (k : Fin n)) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i - (k : Fin n))]
  · rw [weighted_pow_apply, if_pos (by simp)]
  · intro j _ hj
    have hne : i ≠ j + (k : Fin n) := fun h => hj (eq_sub_of_add_eq h.symm)
    rw [weighted_pow_apply, if_neg hne, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma weighted_pow_self {n : ℕ} [NeZero n] (w : Fin n → ℂ) :
    OMA.S_mo_245140.weighted w ^ n = (∏ r : Fin n, w r) • (1 : OMA.S_mo_245140.Mat n n) := by
  ext i j
  rw [weighted_pow_apply, Matrix.smul_apply, Matrix.one_apply, Fin.natCast_eq_zero.mpr dvd_rfl,
    add_zero, arcWeight_full]
  split_ifs <;> simp

private lemma mul_div_gcd_eq (m n : ℕ) : n * (m / m.gcd n) = m * (n / m.gcd n) := by
  calc
    n * (m / m.gcd n) = (n * m) / m.gcd n := (Nat.mul_div_assoc n (Nat.gcd_dvd_left m n)).symm
    _ = (m * n) / m.gcd n := by rw [mul_comm]
    _ = m * (n / m.gcd n) := Nat.mul_div_assoc m (Nat.gcd_dvd_right m n)

private lemma weighted_pow_nh {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) :
    (OMA.S_mo_245140.weighted w ^ n) ^ (m / m.gcd n) =
      ((∏ i : Fin m, w i) ^ (n / m.gcd n)) • (1 : OMA.S_mo_245140.Mat m m) := by
  rw [← pow_mul, mul_div_gcd_eq, pow_mul, weighted_pow_self, smul_pow, one_pow]

/-! ### Section 2 & 3: Conjuncts 1 and 2 -/

private lemma zero_displacement (m n : ℕ) [NeZero m] [NeZero n] (X : OMA.S_mo_245140.Mat m n) :
    OMA.S_mo_245140.weighted (fun _ : Fin m => (0 : ℂ)) * X -
      X * OMA.S_mo_245140.weighted (fun _ : Fin n => (0 : ℂ)) = 0 := by
  rw [weighted_zero, weighted_zero, Matrix.zero_mul, Matrix.mul_zero, sub_zero]

private lemma access_output_eq_of_eq_on_queries {m n : ℕ} (T : OMA.S_mo_245140.Access m n)
    (X Y : OMA.S_mo_245140.Mat m n) (h : ∀ p ∈ T.queries X, X p.1 p.2 = Y p.1 p.2) :
    T.output X = T.output Y := by
  induction T with
  | stop v => rfl
  | read i j branch ih =>
    dsimp only [OMA.S_mo_245140.Access.output]
    have hij : X i j = Y i j := h (i, j) (List.Mem.head _)
    rw [← hij]
    refine ih (X i j) fun p hp => ?_
    exact h p (List.Mem.tail _ hp)

private lemma queries_lower_bound (m n : ℕ) [NeZero m] [NeZero n] (T : OMA.S_mo_245140.Access m n)
    (hT : ∀ X : OMA.S_mo_245140.Mat m n,
      OMA.S_mo_245140.weighted (fun _ : Fin m => (0 : ℂ)) * X -
        X * OMA.S_mo_245140.weighted (fun _ : Fin n => (0 : ℂ)) = 0 →
      T.output X = X *ᵥ (fun _ => 1)) :
    m * n ≤ (T.queries 0).length := by
  have hall : ∀ p : Fin m × Fin n, p ∈ T.queries 0 := by
    rintro ⟨i₀, j₀⟩
    by_contra hnot
    let E : OMA.S_mo_245140.Mat m n := fun i j => if i = i₀ ∧ j = j₀ then 1 else 0
    have hagree : ∀ p ∈ T.queries 0, (0 : OMA.S_mo_245140.Mat m n) p.1 p.2 = E p.1 p.2 := by
      rintro ⟨i, j⟩ hp
      have hne : (i, j) ≠ (i₀, j₀) := fun h => hnot (h ▸ hp)
      have hne' : ¬ (i = i₀ ∧ j = j₀) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp [E, hne']
    have hout := access_output_eq_of_eq_on_queries T 0 E hagree
    rw [hT 0 (zero_displacement m n 0), hT E (zero_displacement m n E)] at hout
    have heval := congrArg (fun v : Fin m → ℂ => v i₀) hout
    simp only [Matrix.zero_mulVec, Pi.zero_apply] at heval
    have hE_sum : (E *ᵥ (fun _ : Fin n => (1 : ℂ))) i₀ = 1 := by
      rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j₀]
      · simp [E]
      · intro j _ hj
        simp [E, hj]
      · intro hj
        exact absurd (Finset.mem_univ j₀) hj
    rw [hE_sum] at heval
    exact zero_ne_one heval
  have hsub : (Finset.univ : Finset (Fin m × Fin n)) ⊆ (T.queries 0).toFinset := by
    intro p _
    exact List.mem_toFinset.mpr (hall p)
  have hcard : m * n ≤ (T.queries 0).toFinset.card := by
    have h1 := Finset.card_le_card hsub
    simpa [Fintype.card_prod, Fintype.card_fin] using h1
  exact hcard.trans (T.queries 0).toFinset_card_le

/-! ### Section 4: Resolvent identity and determinant iff (Conjunct 3) -/

private lemma resolventPoly_mul {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) (β : ℂ)
    (hγβ : (∏ i : Fin m, w i) ^ (n / m.gcd n) - β ^ (m / m.gcd n) ≠ 0) :
    let A := OMA.S_mo_245140.weighted w
    let C := A ^ n
    let γ := (∏ i : Fin m, w i) ^ (n / m.gcd n)
    let h := m / m.gcd n
    OMA.S_mo_245140.resolventPoly C β γ h * (C - β • 1) = 1 ∧
      (C - β • 1) * OMA.S_mo_245140.resolventPoly C β γ h = 1 := by
  intro A C γ h
  have hgeom : (∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j) * (C - β • 1) =
      C ^ h - (β • (1 : OMA.S_mo_245140.Mat m m)) ^ h := by
    have hcomm : Commute C (β • (1 : OMA.S_mo_245140.Mat m m)) :=
      (Commute.one_right C).smul_right β
    have hsum : ∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j =
        ∑ j ∈ Finset.range h, C ^ j * (β • (1 : OMA.S_mo_245140.Mat m m)) ^ (h - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_pow, one_pow, mul_smul_comm, mul_one]
    rw [hsum]
    exact hcomm.geom_sum₂_mul h
  have hdiff : C ^ h - (β • (1 : OMA.S_mo_245140.Mat m m)) ^ h = (γ - β ^ h) • 1 := by
    have hCh : C ^ h = γ • (1 : OMA.S_mo_245140.Mat m m) := weighted_pow_nh w
    rw [hCh, smul_pow, one_pow, sub_smul]
  have hleft : OMA.S_mo_245140.resolventPoly C β γ h * (C - β • 1) = 1 := by
    rw [OMA.S_mo_245140.resolventPoly, smul_mul_assoc, hgeom, hdiff, smul_smul,
      inv_mul_cancel₀ hγβ, one_smul]
  have hcomm_res : Commute (OMA.S_mo_245140.resolventPoly C β γ h) (C - β • 1) := by
    have hcomm_sum : Commute (∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j) (C - β • 1) := by
      refine Commute.sum_left _ _ _ fun j _ => ?_
      refine Commute.smul_left ?_ _
      exact ((Commute.refl C).pow_left j).sub_right ((Commute.one_right (C ^ j)).smul_right β)
    exact hcomm_sum.smul_left _
  exact ⟨hleft, hcomm_res.eq.symm.trans hleft⟩

private lemma orbit_inj {m n : ℕ} [NeZero m] [NeZero n] (t₁ t₂ : Fin (m / m.gcd n))
    (heq : ((t₁.val * n : ℕ) : Fin m) = ((t₂.val * n : ℕ) : Fin m)) : t₁ = t₂ := by
  let d := m.gcd n
  let h := m / d
  let q := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n (NeZero.pos m)
  have hm_eq : d * h = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * q = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hcop : Nat.Coprime h q := Nat.coprime_div_gcd_div_gcd hd_pos
  have hsub_le : ∀ a b : Fin h, b.val ≤ a.val →
      ((a.val * n : ℕ) : Fin m) = ((b.val * n : ℕ) : Fin m) → a = b := by
    intro a b hle hab
    have hdiff0 : (((a.val - b.val) * n : ℕ) : Fin m) = 0 := by
      have hm1 : (((a.val - b.val) * n : ℕ) : Fin m) = ((a.val * n - b.val * n : ℕ) : Fin m) := by
        rw [Nat.sub_mul]
      rw [hm1]
      apply Fin.ext
      rw [Fin.val_natCast, Fin.val_zero]
      have hmod : (a.val * n) % m = (b.val * n) % m := by
        have := congrArg Fin.val hab
        simpa [Fin.val_natCast] using this
      have hle' : b.val * n ≤ a.val * n := Nat.mul_le_mul_right n hle
      have hdvd : m ∣ a.val * n - b.val * n := (Nat.modEq_iff_dvd' hle').mp hmod.symm
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hdvd_m : m ∣ (a.val - b.val) * n := Fin.natCast_eq_zero.mp hdiff0
    have hdvd_d : d * h ∣ d * ((a.val - b.val) * q) := by
      rw [hm_eq]
      calc
        m ∣ (a.val - b.val) * n := hdvd_m
        _ = (a.val - b.val) * (d * q) := by rw [hn_eq]
        _ = d * ((a.val - b.val) * q) := by ring
    have hdvd_h : h ∣ (a.val - b.val) * q := Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd_d
    have hdvd_ab : h ∣ a.val - b.val := hcop.dvd_of_dvd_mul_right hdvd_h
    have hlt : a.val - b.val < h := by omega
    have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_ab hlt
    exact Fin.ext (by omega)
  rcases le_total t₂.val t₁.val with hle | hle
  · exact hsub_le t₁ t₂ hle heq
  · exact (hsub_le t₂ t₁ hle heq.symm).symm

private lemma arcWeight_mul_eq_prod {m n : ℕ} [NeZero m] (w : Fin m → ℂ) (r : ℕ) :
    OMA.S_mo_245140.arcWeight w 0 (r * n) =
      ∏ t ∈ Finset.range r, OMA.S_mo_245140.arcWeight w ((t * n : ℕ) : Fin m) n := by
  induction r with
  | zero => simp [arcWeight_zero]
  | succ r ih =>
    rw [Nat.succ_mul, arcWeight_add, ih, Finset.prod_range_succ, zero_add]

private lemma det_isUnit_iff {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) (z : Fin n → ℂ) :
    let A := OMA.S_mo_245140.weighted w
    let β := ∏ j, z j
    let γ := (∏ i, w i) ^ (n / m.gcd n)
    let h := m / m.gcd n
    IsUnit (A ^ n - β • 1).det ↔ γ - β ^ h ≠ 0 := by
  intro A β γ h
  let C := A ^ n
  constructor
  · intro hdet hzero
    have hγ : γ = β ^ h := sub_eq_zero.mp hzero
    have hpos : 0 < h := Nat.div_pos (Nat.gcd_le_left n (NeZero.pos m))
      (Nat.gcd_pos_of_pos_left n (NeZero.pos m))
    have hhn_eq : h * n = m * (n / m.gcd n) := by
      rw [mul_comm, mul_div_gcd_eq]
    have hhn_zero : ((h * n : ℕ) : Fin m) = 0 := by
      rw [hhn_eq]
      exact Fin.natCast_eq_zero.mpr (dvd_mul_right m _)
    have hexists_v : ∃ v : Fin m → ℂ, v ≠ 0 ∧ (C - β • 1) *ᵥ v = 0 := by
      by_cases hβ0 : β = 0
      · have hγ0 : γ = 0 := by rw [hγ, hβ0, zero_pow hpos.ne']
        have harc0 : OMA.S_mo_245140.arcWeight w 0 (h * n) = 0 := by
          rw [hhn_eq, arcWeight_mul_full]
          exact hγ0
        rw [arcWeight_mul_eq_prod, Finset.prod_eq_zero_iff] at harc0
        rcases harc0 with ⟨t₀, _, ht₀⟩
        let i₀ : Fin m := ((t₀ * n : ℕ) : Fin m)
        let v : Fin m → ℂ := Pi.single i₀ 1
        refine ⟨v, fun hv0 => ?_, ?_⟩
        · have hv_i₀ := congrArg (fun f : Fin m → ℂ => f i₀) hv0
          simp [v] at hv_i₀
        · ext i
          rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul, hβ0, zero_mul, sub_zero, Pi.zero_apply]
          dsimp only [C, A]
          rw [weighted_pow_mulVec_apply]
          by_cases heq : i - (n : Fin m) = i₀
          · rw [heq, ht₀, zero_mul]
          · simp [v, Pi.single_eq_of_ne heq]
      · have h_m_hn : h * n = (h - 1) * n + n := by
          have : 1 ≤ h := hpos
          calc
            h * n = ((h - 1) + 1) * n := by rw [Nat.sub_add_cancel this]
            _ = (h - 1) * n + n := by ring
        classical
        let v : Fin m → ℂ := fun i =>
          if hm : ∃ t : Fin h, ((t.val * n : ℕ) : Fin m) = i then
            β⁻¹ ^ (Classical.choose hm).val *
              OMA.S_mo_245140.arcWeight w 0 ((Classical.choose hm).val * n)
          else 0
        have hv_orbit : ∀ t : Fin h,
            v ((t.val * n : ℕ) : Fin m) = β⁻¹ ^ t.val * OMA.S_mo_245140.arcWeight w 0 (t.val * n) := by
          intro t
          have hm : ∃ s : Fin h, ((s.val * n : ℕ) : Fin m) = ((t.val * n : ℕ) : Fin m) := ⟨t, rfl⟩
          dsimp only [v]
          rw [dif_pos hm]
          have hch : Classical.choose hm = t := orbit_inj (Classical.choose hm) t (Classical.choose_spec hm)
          rw [hch]
        refine ⟨v, fun hv0 => ?_, ?_⟩
        · have hv_zero := congrArg (fun f : Fin m → ℂ => f 0) hv0
          have h0_eq := hv_orbit ⟨0, hpos⟩
          simp only [Nat.zero_mul, Nat.cast_zero, pow_zero, arcWeight_zero, mul_one] at h0_eq
          rw [h0_eq] at hv_zero
          exact one_ne_zero hv_zero
        · ext i
          rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
          dsimp only [C, A]
          rw [weighted_pow_mulVec_apply]
          by_cases hm : ∃ t : Fin h, ((t.val * n : ℕ) : Fin m) = i
          · rcases hm with ⟨t, rfl⟩
            rw [hv_orbit t]
            by_cases ht0 : t.val = 0
            · have hi_eq : ((t.val * n : ℕ) : Fin m) = 0 := by simp [ht0]
              have hsub_eq : (0 : Fin m) - (n : Fin m) = (((h - 1) * n : ℕ) : Fin m) := by
                rw [sub_eq_iff_eq_add, ← Nat.cast_add, ← h_m_hn, hhn_zero]
              let t' : Fin h := ⟨h - 1, Nat.sub_lt hpos (by decide)⟩
              have ht'_eq : (((h - 1) * n : ℕ) : Fin m) = ((t'.val * n : ℕ) : Fin m) := rfl
              rw [hi_eq, hsub_eq, ht'_eq, hv_orbit t']
              dsimp only [t']
              have harc_join : OMA.S_mo_245140.arcWeight w (((h - 1) * n : ℕ) : Fin m) n *
                  OMA.S_mo_245140.arcWeight w 0 ((h - 1) * n) = β ^ h := by
                rw [mul_comm]
                have hadd := arcWeight_add w 0 ((h - 1) * n) n
                rw [zero_add] at hadd
                rw [← hadd, ← h_m_hn, hhn_eq, arcWeight_mul_full]
                exact hγ
              calc
                OMA.S_mo_245140.arcWeight w (((h - 1) * n : ℕ) : Fin m) n *
                    (β⁻¹ ^ (h - 1) * OMA.S_mo_245140.arcWeight w 0 ((h - 1) * n))
                  = β⁻¹ ^ (h - 1) *
                      (OMA.S_mo_245140.arcWeight w (((h - 1) * n : ℕ) : Fin m) n *
                        OMA.S_mo_245140.arcWeight w 0 ((h - 1) * n)) := by ring
                _ = β⁻¹ ^ (h - 1) * β ^ h := by rw [harc_join]
                _ = β⁻¹ ^ (h - 1) * (β * β ^ (h - 1)) := by
                    have : h = (h - 1) + 1 := (Nat.sub_add_cancel hpos).symm
                    conv_rhs => rw [← pow_succ' β (h - 1), ← this]
                _ = β * (β⁻¹ * β) ^ (h - 1) := by rw [mul_pow]; ring
                _ = β * (β⁻¹ ^ 0 * OMA.S_mo_245140.arcWeight w 0 (0 * n)) := by
                    simp [inv_mul_cancel₀ hβ0, arcWeight_zero]
                _ = β * (β⁻¹ ^ t.val * OMA.S_mo_245140.arcWeight w 0 (t.val * n)) := by rw [ht0]
            · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero ht0
              have hs_lt : s < h := by omega
              let t' : Fin h := ⟨s, hs_lt⟩
              have hsub_eq : ((t.val * n : ℕ) : Fin m) - (n : Fin m) = ((t'.val * n : ℕ) : Fin m) := by
                dsimp only [t']
                rw [hs, Nat.succ_mul, Nat.cast_add, add_sub_cancel_right]
              rw [hsub_eq, hv_orbit t']
              dsimp only [t']
              have harc_join : OMA.S_mo_245140.arcWeight w ((s * n : ℕ) : Fin m) n *
                  OMA.S_mo_245140.arcWeight w 0 (s * n) =
                  OMA.S_mo_245140.arcWeight w 0 (t.val * n) := by
                rw [mul_comm, ← zero_add ((s * n : ℕ) : Fin m), ← arcWeight_add, hs, Nat.succ_mul]
              calc
                OMA.S_mo_245140.arcWeight w ((s * n : ℕ) : Fin m) n *
                    (β⁻¹ ^ s * OMA.S_mo_245140.arcWeight w 0 (s * n))
                  = β⁻¹ ^ s * (OMA.S_mo_245140.arcWeight w ((s * n : ℕ) : Fin m) n *
                      OMA.S_mo_245140.arcWeight w 0 (s * n)) := by ring
                _ = β⁻¹ ^ s * OMA.S_mo_245140.arcWeight w 0 (t.val * n) := by rw [harc_join]
                _ = β * (β⁻¹ ^ t.val * OMA.S_mo_245140.arcWeight w 0 (t.val * n)) := by
                    have hinv : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
                    have hβ : β⁻¹ ^ s = β * (β⁻¹ * β⁻¹ ^ s) := by
                      calc
                        β⁻¹ ^ s = 1 * β⁻¹ ^ s := (one_mul _).symm
                        _ = (β * β⁻¹) * β⁻¹ ^ s := by rw [hinv]
                        _ = β * (β⁻¹ * β⁻¹ ^ s) := by ring
                    rw [hs, pow_succ', ← mul_assoc, ← hβ]
          · have hnot_sub : ¬ ∃ t : Fin h, ((t.val * n : ℕ) : Fin m) = i - (n : Fin m) := by
              rintro ⟨t, ht⟩
              apply hm
              have hi_eq : i = (((t.val + 1) * n : ℕ) : Fin m) := by
                rw [Nat.succ_mul, Nat.cast_add, ht, sub_add_cancel]
              by_cases hlt : t.val + 1 < h
              · exact ⟨⟨t.val + 1, hlt⟩, hi_eq.symm⟩
              · have heqh : t.val + 1 = h := by omega
                refine ⟨⟨0, hpos⟩, ?_⟩
                rw [hi_eq, heqh, hhn_zero]
                simp
            have hv_i : v i = 0 := dif_neg hm
            have hv_sub : v (i - (n : Fin m)) = 0 := dif_neg hnot_sub
            rw [hv_i, hv_sub, mul_zero, mul_zero]
    rcases hexists_v with ⟨v, hv_ne, hv_eq⟩
    apply hv_ne
    have hinv := Matrix.nonsing_inv_mul (C - β • 1) hdet
    calc
      v = (1 : OMA.S_mo_245140.Mat m m) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = ((C - β • 1)⁻¹ * (C - β • 1)) *ᵥ v := by rw [hinv]
      _ = (C - β • 1)⁻¹ *ᵥ ((C - β • 1) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (C - β • 1)⁻¹ *ᵥ 0 := by rw [hv_eq]
      _ = 0 := Matrix.mulVec_zero _
  · intro hγβ
    have hmul := (resolventPoly_mul w β hγβ).2
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨(OMA.S_mo_245140.resolventPoly C β γ h).det, hdet⟩

/-! ### Section 5: Resolvent formula (Conjunct 4) -/

private lemma pow_mul_sub_mul_pow {m n : ℕ} (k : ℕ)
    (A : OMA.S_mo_245140.Mat m m) (B : OMA.S_mo_245140.Mat n n) (X : OMA.S_mo_245140.Mat m n) :
    A ^ k * X - X * B ^ k =
      ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A * X - X * B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    have hshift : ∑ j ∈ Finset.range k, A ^ (k - j) * (A * X - X * B) * B ^ j =
        A * ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A * X - X * B) * B ^ j := by
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hshift, ← ih]
    rw [pow_succ', pow_succ', Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel

private lemma vecMulVec_mulVec_eq {m n : ℕ} (u : Fin m → ℂ) (v y : Fin n → ℂ) :
    Matrix.vecMulVec u v *ᵥ y = (v ⬝ᵥ y) • u := by
  simpa using Matrix.vecMulVec_mulVec u v y

private lemma resolvent_formula {m n : ℕ} [NeZero m] [NeZero n] (w : Fin m → ℂ) (z : Fin n → ℂ)
    (r : ℕ) (g : Fin r → Fin m → ℂ) (f : Fin r → Fin n → ℂ)
    (X : OMA.S_mo_245140.Mat m n) (x : Fin n → ℂ)
    (hAX : OMA.S_mo_245140.weighted w * X - X * OMA.S_mo_245140.weighted z =
      ∑ l, Matrix.vecMulVec (g l) (f l))
    (hγβ : (∏ i, w i) ^ (n / m.gcd n) - (∏ j, z j) ^ (m / m.gcd n) ≠ 0) :
    let A := OMA.S_mo_245140.weighted w
    let B := OMA.S_mo_245140.weighted z
    let β := ∏ j, z j
    let γ := (∏ i, w i) ^ (n / m.gcd n)
    let h := m / m.gcd n
    X *ᵥ x = OMA.S_mo_245140.resolventPoly (A ^ n) β γ h *ᵥ
      (∑ j ∈ Finset.range n, ∑ l, ((f l) ⬝ᵥ ((B ^ j) *ᵥ x)) • ((A ^ (n - 1 - j)) *ᵥ g l)) := by
  intro A B β γ h
  have htel := pow_mul_sub_mul_pow n A B X
  have hBn : B ^ n = β • (1 : OMA.S_mo_245140.Mat n n) := weighted_pow_self z
  have hlhs : A ^ n * X - X * B ^ n = (A ^ n - β • (1 : OMA.S_mo_245140.Mat m m)) * X := by
    rw [hBn, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [hlhs, hAX] at htel
  have hvec := congrArg (fun M : OMA.S_mo_245140.Mat m n => M *ᵥ x) htel
  rw [Matrix.sum_mulVec] at hvec
  have hterm : ∑ j ∈ Finset.range n, (A ^ (n - 1 - j) * (∑ l, Matrix.vecMulVec (g l) (f l)) * B ^ j) *ᵥ x =
      ∑ j ∈ Finset.range n, ∑ l, ((f l) ⬝ᵥ ((B ^ j) *ᵥ x)) • ((A ^ (n - 1 - j)) *ᵥ g l) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec_eq,
      Matrix.mulVec_smul]
  rw [hterm] at hvec
  have hmul_res := congrArg (fun v => OMA.S_mo_245140.resolventPoly (A ^ n) β γ h *ᵥ v) hvec
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (resolventPoly_mul w β hγβ).1, Matrix.one_mul] at hmul_res
  exact hmul_res

/-! ### Section 6 & 7: Column recurrence and unrolled identity (Conjuncts 5 and 6) -/

private lemma col_mul_weighted {m n : ℕ} [NeZero n] (X : OMA.S_mo_245140.Mat m n)
    (z : Fin n → ℂ) (j : Fin n) :
    OMA.S_mo_245140.col (X * OMA.S_mo_245140.weighted z) j = z j • OMA.S_mo_245140.col X (j + 1) := by
  ext i
  rw [OMA.S_mo_245140.col, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, OMA.S_mo_245140.col]
  rw [Finset.sum_eq_single (j + 1)]
  · simp [OMA.S_mo_245140.weighted, mul_comm]
  · intro r _ hr
    simp [OMA.S_mo_245140.weighted, hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma col_mul_left {m n : ℕ} [NeZero n] (A : OMA.S_mo_245140.Mat m m)
    (X : OMA.S_mo_245140.Mat m n) (j : Fin n) :
    OMA.S_mo_245140.col (A * X) j = A *ᵥ OMA.S_mo_245140.col X j := by
  ext i
  rfl

private lemma col_displacement {m n : ℕ} [NeZero n] (A : OMA.S_mo_245140.Mat m m)
    (z : Fin n → ℂ) (X F : OMA.S_mo_245140.Mat m n)
    (hF : A * X - X * OMA.S_mo_245140.weighted z = F) (j : Fin n) :
    z j • OMA.S_mo_245140.col X (j + 1) = A *ᵥ OMA.S_mo_245140.col X j - OMA.S_mo_245140.col F j := by
  have hcol : OMA.S_mo_245140.col (A * X) j - OMA.S_mo_245140.col (X * OMA.S_mo_245140.weighted z) j =
      OMA.S_mo_245140.col F j := by
    rw [← hF]
    ext i
    rfl
  rw [col_mul_left, col_mul_weighted] at hcol
  rw [← hcol]
  abel

private lemma columnFrom_eq {m n : ℕ} [NeZero n] (A : OMA.S_mo_245140.Mat m m)
    (z : Fin n → ℂ) (X F : OMA.S_mo_245140.Mat m n) (side : Fin n → Fin m → ℂ)
    (hF : A * X - X * OMA.S_mo_245140.weighted z = F)
    (hside0 : side 0 = OMA.S_mo_245140.col X 0)
    (hside_broken : ∀ j : Fin n, z j = 0 → side (j + 1) = OMA.S_mo_245140.col X (j + 1)) :
    ∀ k : ℕ, OMA.S_mo_245140.columnFrom A z F side k = OMA.S_mo_245140.col X (k : Fin n) := by
  intro k
  induction k with
  | zero => simpa [OMA.S_mo_245140.columnFrom] using hside0
  | succ k ih =>
    rw [OMA.S_mo_245140.columnFrom, ih]
    have hcast : ((k + 1 : ℕ) : Fin n) = (k : Fin n) + 1 := by simp
    rw [hcast]
    by_cases hz : z (k : Fin n) = 0
    · rw [if_pos hz]
      exact hside_broken (k : Fin n) hz
    · rw [if_neg hz, ← col_displacement A z X F hF (k : Fin n), inv_smul_smul₀ hz]

private lemma unrolled_identity {m n : ℕ} [NeZero n] (A : OMA.S_mo_245140.Mat m m)
    (z : Fin n → ℂ) (X F : OMA.S_mo_245140.Mat m n)
    (hF : A * X - X * OMA.S_mo_245140.weighted z = F) :
    ∀ k : ℕ,
      OMA.S_mo_245140.arcWeight z 0 k • OMA.S_mo_245140.col X (k : Fin n) =
        (A ^ k) *ᵥ OMA.S_mo_245140.col X 0 -
          ∑ j ∈ Finset.range k,
            OMA.S_mo_245140.arcWeight z 0 j • ((A ^ (k - 1 - j)) *ᵥ OMA.S_mo_245140.col F (j : Fin n)) := by
  intro k
  induction k with
  | zero =>
    simp [arcWeight_zero]
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : Fin n) = (k : Fin n) + 1 := by simp
    rw [arcWeight_succ, zero_add, hcast, mul_smul, col_displacement A z X F hF (k : Fin n),
      smul_sub, ← Matrix.mulVec_smul, ih, Matrix.mulVec_sub, Matrix.mulVec_sum,
      Matrix.mulVec_mulVec, ← pow_succ']
    have hsum : ∑ j ∈ Finset.range k,
        A *ᵥ (OMA.S_mo_245140.arcWeight z 0 j • ((A ^ (k - 1 - j)) *ᵥ OMA.S_mo_245140.col F (j : Fin n))) =
        ∑ j ∈ Finset.range k,
          OMA.S_mo_245140.arcWeight z 0 j • ((A ^ (k + 1 - 1 - j)) *ᵥ OMA.S_mo_245140.col F (j : Fin n)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', ← hexp]
    rw [hsum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel

end OMA.Proof_mo_245140

theorem OMA.solution : type_of% @OMA.S_mo_245140.main := by
  intro m n _ _
  refine ⟨?_, ?_, ?_⟩
  · exact OMA.Proof_mo_245140.zero_displacement m n
  · exact OMA.Proof_mo_245140.queries_lower_bound m n
  · intro w z
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact OMA.Proof_mo_245140.det_isUnit_iff w z
    · exact OMA.Proof_mo_245140.resolvent_formula w z
    · intro X F side hF hside0 hside_broken
      exact OMA.Proof_mo_245140.columnFrom_eq (OMA.S_mo_245140.weighted w) z X F side hF hside0 hside_broken
    · intro X F hF
      exact OMA.Proof_mo_245140.unrolled_identity (OMA.S_mo_245140.weighted w) z X F hF

import OMAStatements.S_mo_200525
import Mathlib

open MvPolynomial ExteriorAlgebra OMA.S_mo_200525

namespace S200
variable {K : Type} [Field K] {r : ℕ}

lemma dθ (a : Fin r) : d K r (θ K r a) = algebraMap (P K r) (W K r) (X a) := by
  unfold d θ
  change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι _ (Pi.single a 1)) = _
  rw [CliffordAlgebra.contractLeft_ι]
  congr 1
  simp [Pi.single_apply]

lemma dleib (a : Fin r) (x : W K r) :
    d K r (θ K r a * x) = algebraMap (P K r) (W K r) (X a) * x - θ K r a * d K r x := by
  unfold d θ
  change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι _ (Pi.single a 1) * x) = _
  rw [CliffordAlgebra.contractLeft_ι_mul, ← Algebra.smul_def]
  congr 2
  simp [Pi.single_apply]

lemma dalg (p : P K r) : d K r (algebraMap (P K r) (W K r) p) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap _ _ p

lemma θsq (a : Fin r) : θ K r a * θ K r a = 0 := ι_sq_zero _

lemma anti (a b : Fin r) : θ K r a * θ K r b = -(θ K r b * θ K r a) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

lemma dpair (a b : Fin r) : d K r (θ K r a * θ K r b) =
    algebraMap (P K r) (W K r) (X a) * θ K r b - algebraMap (P K r) (W K r) (X b) * θ K r a := by
  rw [dleib, dθ]
  congr 1
  exact (Algebra.commutes _ _).symm

lemma sqθ (a : Fin r) (x : W K r) : θ K r a * (θ K r a * x) = 0 := by rw [← mul_assoc, θsq, zero_mul]

lemma comm2 (a b c : Fin r) : θ K r a * (θ K r b * θ K r c) = θ K r b * θ K r c * θ K r a := by
  rw [← mul_assoc, anti a b, neg_mul, mul_assoc, anti a c, mul_neg, neg_neg, mul_assoc]

end S200
open S200

theorem OMA.solution : type_of% @OMA.S_mo_200525.main := by
  intro K _
  refine ⟨fun r x => ?_, fun a => ?_, ?_, ?_, ?_⟩
  · exact CliffordAlgebra.contractLeft_contractLeft _ _
  · rw [dθ, Ω, add_sub_cancel_right]
  · have z4 : ∀ a b c : Fin 3, (θ K 3 b * θ K 3 c) * (θ K 3 b * θ K 3 c) = 0 := by
      intro _ b c
      rw [mul_assoc, comm2 c b c, mul_assoc (θ K 3 b), θsq, mul_zero, mul_zero]
    let t : Fin 3 → W K 3 := fun a => algebraMap (P K 3) (W K 3) (X a)
    let q : Fin 3 → W K 3 := fun a => θ K 3 (a + 1) * θ K 3 (a + 2)
    have tc : ∀ (a : Fin 3) (x : W K 3), t a * x = x * t a := fun a x => Algebra.commutes _ _
    have hΩ : ∀ a, Ω K a = t a + q a := fun a => rfl
    have dq : ∀ a, d K 3 (q a) = t (a + 1) * θ K 3 (a + 2) - t (a + 2) * θ K 3 (a + 1) := fun a => dpair _ _
    have e1 : ∀ a, d K 3 (θ K 3 a * Ω K a) = t a * (t a + q a) - θ K 3 a * d K 3 (q a) := by
      intro a
      rw [dleib, hΩ, map_add (d K 3), show d K 3 (t a) = 0 from dalg _, zero_add]
    have e2 : d K 3 (θ K 3 0 * θ K 3 1 * θ K 3 2) = t 0 * q 0 + t 1 * q 1 + t 2 * q 2 := by
      rw [mul_assoc, dleib, dpair]
      have h1 : θ K 3 0 * (t 1 * θ K 3 2 - t 2 * θ K 3 1) = t 1 * (θ K 3 0 * θ K 3 2) - t 2 * (θ K 3 0 * θ K 3 1) := by
        rw [mul_sub, ← mul_assoc, ← tc, mul_assoc, ← mul_assoc (θ K 3 0) (t 2), ← tc, mul_assoc]
      change t 0 * (θ K 3 1 * θ K 3 2) - θ K 3 0 * (t 1 * θ K 3 2 - t 2 * θ K 3 1) = _
      rw [h1, anti 0 2, mul_neg]
      have q0 : q 0 = θ K 3 1 * θ K 3 2 := rfl
      have q1 : q 1 = θ K 3 2 * θ K 3 0 := rfl
      have q2 : q 2 = θ K 3 0 * θ K 3 1 := rfl
      rw [q0, q1, q2]
      abel
    have e3 : ∀ a, θ K 3 a * d K 3 (q a) =
        t (a + 1) * (θ K 3 a * θ K 3 (a + 2)) - t (a + 2) * (θ K 3 a * θ K 3 (a + 1)) := by
      intro a
      rw [dq, mul_sub, ← mul_assoc, ← tc, mul_assoc, ← mul_assoc (θ K 3 a) (t (a + 2)), ← tc, mul_assoc]
    have sum3 : ∑ a, θ K 3 a * d K 3 (q a) = -(t 0 * q 0 + t 1 * q 1 + t 2 * q 2) - (t 0 * q 0 + t 1 * q 1 + t 2 * q 2) := by
      simp only [e3, Fin.sum_univ_three]
      have q0 : q 0 = θ K 3 1 * θ K 3 2 := rfl
      have q1 : q 1 = θ K 3 2 * θ K 3 0 := rfl
      have q2 : q 2 = θ K 3 0 * θ K 3 1 := rfl
      rw [q0, q1, q2]
      simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
      rw [anti 0 2, anti 1 0, anti 2 1]
      simp only [mul_neg]
      abel
    have sq' : ∑ a, Ω K a * Ω K a = (∑ a, t a * (t a + q a)) + (t 0 * q 0 + t 1 * q 1 + t 2 * q 2) := by
      have : ∀ a, Ω K a * Ω K a = t a * (t a + q a) + t a * q a := by
        intro a
        have hz : q a * q a = 0 := z4 a (a + 1) (a + 2)
        rw [hΩ, add_mul, mul_add (q a), ← tc a (q a), hz, add_zero]
      simp only [this, Finset.sum_add_distrib, Fin.sum_univ_three]
    rw [map_sub, map_sum, e2, sq']
    simp only [e1, Finset.sum_sub_distrib]
    rw [sum3]
    abel
  · intro h
    have := congrArg (algebraMapInv (R := P K 3) (M := Fin 3 → P K 3)) h
    have hθ : ∀ a, algebraMapInv (θ K 3 a) = 0 := by
      intro a
      unfold algebraMapInv θ
      rw [lift_ι_apply]; rfl
    simp only [map_sum, map_mul, map_zero, Ω, map_add, hθ, mul_zero, add_zero, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply] at this
    have h1 := congrArg (MvPolynomial.eval (Pi.single 0 1 : Fin 3 → K)) this
    simp [Fin.sum_univ_three] at h1
  · intro v b c h
    have hθ : ∀ a, algebraMapInv (θ K 2 a) = 0 := by
      intro a
      unfold algebraMapInv θ
      rw [lift_ι_apply]; rfl
    have dv : d K 2 (ι (P K 2) v) = algebraMap (P K 2) (W K 2) (X 0 * v 0 + X 1 * v 1) := by
      unfold d
      change CliffordAlgebra.contractLeft _ (CliffordAlgebra.ι _ v) = _
      rw [CliffordAlgebra.contractLeft_ι]
      congr 1
      simp [Fin.sum_univ_two]
    rw [map_add, map_add, dpair, dv, dalg, add_zero] at h
    have h1 : ι (P K 2) ((Pi.single (1 : Fin 2) (X (0 : Fin 2) : P K 2) : Fin 2 → P K 2) - Pi.single (0 : Fin 2) (X (1 : Fin 2) : P K 2)) =
        algebraMap (P K 2) (W K 2) (c - (X 0 * v 0 + X 1 * v 1)) := by
      rw [map_sub (algebraMap (P K 2) (W K 2)), ← h, add_sub_cancel_right]
      have : ∀ (a b : Fin 2), ι (P K 2) (Pi.single a (X b) : Fin 2 → P K 2) =
          algebraMap (P K 2) (W K 2) (X b) * θ K 2 a := by
        intro a b
        rw [← Algebra.smul_def]
        unfold θ
        rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
      rw [map_sub, this, this]
    have h2 := (ι_eq_algebraMap_iff _ _).1 h1
    have h3 := congrArg (MvPolynomial.eval (fun _ => (1 : K))) (congrFun h2.1 1)
    simp at h3

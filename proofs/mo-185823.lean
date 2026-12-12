import OMAStatements.S_mo_185823
import Mathlib

namespace OMA.H

theorem comm_inv {𝒜 : Type} [Ring 𝒜] {X Y R : 𝒜} (h1 : X*R = 1) (h2 : R*X = 1) (h : X*Y = Y*X) :
    R*Y = Y*R := by
  calc R*Y = R*(Y*(X*R)) := by rw [h1, mul_one]
    _ = R*((X*Y)*R) := by rw [h, mul_assoc]
    _ = (R*X)*Y*R := by simp only [mul_assoc]
    _ = Y*R := by rw [h2, one_mul]

theorem cay {𝒜 : Type} [Ring 𝒜] {M P Q N : 𝒜} (hMP : M*P = P*M) (hPQ : P*Q = 1) (hQP : Q*P = 1)
    (hMN : M*N = 1) (hNM : N*M = 1) : M*Q*(N*P) = 1 ∧ N*P*(M*Q) = 1 := by
  have hQM : Q*M = M*Q := comm_inv hPQ hQP hMP.symm
  have hNQ : N*Q = Q*N := comm_inv hMN hNM hQM.symm
  constructor
  · calc M*Q*(N*P) = M*(Q*N)*P := by simp only [mul_assoc]
      _ = M*(N*Q)*P := by rw [hNQ]
      _ = 1 := by rw [← mul_assoc, hMN, one_mul, hQP]
  · calc N*P*(M*Q) = N*(P*M)*Q := by simp only [mul_assoc]
      _ = N*(M*P)*Q := by rw [hMP]
      _ = 1 := by rw [← mul_assoc, hNM, one_mul, hPQ]

end OMA.H

open OMA.S_mo_185823 OMA.H in
theorem OMA.solution : type_of% @OMA.S_mo_185823.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro F 𝒜 _ _ ι hsub hc s t A Rs Rt ⟨h1, h2⟩ ⟨h3, h4⟩
    have hX : (ι s - A) * (ι t - A) = (ι t - A) * (ι s - A) := by
      simp only [sub_mul, mul_sub]
      rw [hc s A, hc t A, hc s (ι t)]; abel
    refine ⟨?_, ?_⟩
    · calc Rs - Rt = Rs*((ι t - A)*Rt) - (Rs*(ι s - A))*Rt := by rw [h3, h2, mul_one, one_mul]
        _ = Rs*((ι t - A) - (ι s - A))*Rt := by noncomm_ring
        _ = ι (t-s) * (Rs*Rt) := by rw [sub_sub_sub_cancel_right, ← hsub, ← mul_assoc, hc]
    · have e1 : Rs * (ι t - A) = (ι t - A) * Rs := comm_inv h1 h2 hX
      exact (comm_inv h3 h4 e1.symm).symm
  · rintro F 𝒜 _ _ ι s A B RA RB ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor
    · calc RA - RB = RA*((ι s - B)*RB) - (RA*(ι s - A))*RB := by rw [h3, h2, mul_one, one_mul]
        _ = RA*(A-B)*RB := by noncomm_ring
    · calc RA - RB = (RB*(ι s - B))*RA - RB*((ι s - A)*RA) := by rw [h1, h4, mul_one, one_mul]
        _ = RB*(A-B)*RA := by noncomm_ring
  · rintro F 𝒜 _ _ ι hsub hc R s₀ B hR hcomm hB1 hB2 s
    have e : ι s - (ι s₀ - B) = ι (s - s₀) + B := by rw [hsub]; abel
    unfold isResolvent
    rw [e]
    constructor
    · have h' : ι (s - s₀) * R s = 1 - B * R s := by
        calc ι (s - s₀) * R s = B * (ι (s - s₀) * (R s₀ * R s)) := by
              rw [← mul_assoc B (ι (s-s₀)), ← hc (s-s₀) B, mul_assoc, ← mul_assoc B (R s₀), hB2, one_mul]
          _ = B * (R s₀ - R s) := by rw [hR]
          _ = 1 - B * R s := by rw [mul_sub, hB2]
      rw [add_mul, h']; abel
    · have h'' : R s * ι (s - s₀) = 1 - R s * B := by
        calc R s * ι (s - s₀) = ι (s - s₀) * (R s * R s₀) * B := by
              rw [mul_assoc (ι (s - s₀)), mul_assoc (R s), hB1, mul_one, hc]
          _ = (R s₀ - R s) * B := by rw [hR, hcomm]
          _ = 1 - R s * B := by rw [sub_mul, hB1]
      rw [mul_add, h'']; abel
  · rintro F 𝒜 _ _ ι R hc hR hRc
    have key : ∀ s t x, R t * x = R s * x - ι (t - s) * (R t * (R s * x)) := by
      intro s t x
      have := hR s t
      rw [hRc s t] at this
      calc R t * x = (R s - (R s - R t)) * x := by rw [sub_sub_cancel]
        _ = _ := by rw [this]; simp only [sub_mul, mul_assoc]
    have img : ∀ s t x, R s * x = R t * (x + ι (t - s) * (R s * x)) := by
      intro s t x
      calc R s * x = R t * x + (R s - R t)*x := by rw [sub_mul]; abel
        _ = R t * x + ι (t-s) * (R t * R s) * x := by rw [hR s t, hRc s t]
        _ = R t * (x + ι (t-s) * (R s * x)) := by
          rw [mul_add, ← mul_assoc (R t) (ι (t-s)), ← hc (t-s) (R t)]; simp only [mul_assoc]
    refine ⟨fun s t x => ⟨fun h => by rw [key s t, h]; simp, fun h => by rw [key t s, h]; simp⟩,
      fun s t y => ⟨fun ⟨x, hx⟩ => ⟨_, (img s t x).symm.trans hx⟩,
        fun ⟨x, hx⟩ => ⟨_, (img t s x).symm.trans hx⟩⟩⟩
  · rintro F 𝒜 _ _ ι hone hsub hmul hc s lam mu A Rs v g ⟨h1, h2⟩
    have cR : ∀ c y, Rs * (ι c * y) = ι c * (Rs * y) := fun c y =>
      (mul_assoc Rs (ι c) y).symm.trans (by rw [← hc, mul_assoc])
    refine ⟨fun hAv hne => ?_, fun hRv hmu => ?_, fun hgA hgc => ?_⟩
    · have e1 : (ι s - A) * v = ι (s - lam) * v := by rw [sub_mul, hAv, hsub, sub_mul]
      have hne' : s - lam ≠ 0 := sub_ne_zero.mpr hne
      calc Rs * v = Rs * (ι ((s - lam)⁻¹ * (s - lam)) * v) := by
            rw [inv_mul_cancel₀ hne', hone, one_mul]
        _ = ι (s - lam)⁻¹ * (Rs * ((ι s - A) * v)) := by rw [e1, hmul, mul_assoc, cR]
        _ = ι (s - lam)⁻¹ * v := by rw [← mul_assoc Rs, h2, one_mul]
    · have e1 : v = ι mu * ((ι s - A) * v) := by
        calc v = (ι s - A) * (Rs * v) := by rw [← mul_assoc, h1, one_mul]
          _ = ι mu * ((ι s - A) * v) := by rw [hRv, ← mul_assoc (ι s - A), ← hc mu, mul_assoc]
      have e2 : (ι s - A) * v = ι mu⁻¹ * v := by
        calc (ι s - A)*v = ι (mu⁻¹ * mu) * ((ι s - A) * v) := by rw [inv_mul_cancel₀ hmu, hone, one_mul]
          _ = ι mu⁻¹ * v := by rw [hmul, mul_assoc, ← e1]
      rw [hsub, sub_mul, ← e2, sub_mul, sub_sub_cancel]
    · have : (ι s - A) * g = g * (ι s - A) := by rw [sub_mul, mul_sub, hgA, hc s g]
      exact (comm_inv h1 h2 this).symm
  · rintro F 𝒜 _ _ ι hone hmul hc s A Rs n hs ⟨h1, h2⟩
    have first : ∀ n, (ι s - A) * neumannSum ι s A n = 1 - ι (s⁻¹ ^ n) * A ^ n := by
      intro n
      induction n with
      | zero => simp [neumannSum, hone]
      | succ n ih =>
        have hf : s * s⁻¹ ^ (n+1) = s⁻¹ ^ n := by
          rw [pow_succ, ← mul_assoc, mul_comm s, mul_assoc, mul_inv_cancel₀ hs, mul_one]
        have e1 : ι s * (ι (s⁻¹ ^ (n+1)) * A^n) = ι (s⁻¹ ^ n) * A^n := by
          rw [← mul_assoc, ← hmul, hf]
        have e2 : A * (ι (s⁻¹ ^ (n+1)) * A^n) = ι (s⁻¹ ^ (n+1)) * A^(n+1) := by
          rw [← mul_assoc, ← hc, mul_assoc, ← pow_succ']
        rw [neumannSum, mul_add, ih, sub_mul, e1, e2]; abel
    refine ⟨first n, ?_⟩
    have hcomm : Rs * A^n = A^n * Rs :=
      comm_inv h1 h2 (by rw [sub_mul, mul_sub, hc s (A^n), (Commute.self_pow A n).eq])
    have hN : neumannSum ι s A n = Rs - ι (s⁻¹^n) * (A^n * Rs) := by
      calc neumannSum ι s A n = Rs * ((ι s - A) * neumannSum ι s A n) := by
            rw [← mul_assoc, h2, one_mul]
        _ = Rs - ι (s⁻¹^n) * (A^n * Rs) := by
          rw [first n, mul_sub, mul_one, ← mul_assoc Rs, ← hc, mul_assoc, hcomm]
    rw [hN, sub_add_cancel]
  · rintro F 𝒜 _ _ ι conj star hneg hc hs1 hsmul hssub hsneg hsι i A Rm hconj hA ⟨h1, h2⟩
    have eP : ι (-i) - A = -(A + ι i) := by rw [hneg]; abel
    have hX : star (ι (-i) - A) = ι i - A := by
      rw [hssub, hneg, hsneg, hsι, hconj, hneg, neg_neg, hA]
    have hS1 : (ι i - A) * star Rm = 1 := by rw [← hX, ← hsmul, h2, hs1]
    have hS2 : star Rm * (ι i - A) = 1 := by rw [← hX, ← hsmul, h1, hs1]
    have hMN : (A - ι i) * (-star Rm) = 1 := by rw [mul_neg, ← neg_mul, neg_sub, hS1]
    have hNM : (-star Rm) * (A - ι i) = 1 := by rw [neg_mul, ← mul_neg, neg_sub, hS2]
    have hPQ : (A + ι i) * (-Rm) = 1 := by rw [mul_neg, ← neg_mul, ← eP, h1]
    have hQP : (-Rm) * (A + ι i) = 1 := by rw [neg_mul, ← mul_neg, ← eP, h2]
    have hMP : (A - ι i) * (A + ι i) = (A + ι i) * (A - ι i) := by
      simp only [sub_mul, mul_add, add_mul, mul_sub, hc i A]; abel
    have hsi : star (ι i) = -ι i := by rw [hsι, hconj, hneg]
    have hU : star (cayleyTransform ι i A Rm) = (-star Rm) * (A + ι i) := by
      unfold cayleyTransform
      rw [hsmul, hsneg, hssub, hA, hsi, sub_neg_eq_add]
    rw [hU]
    unfold cayleyTransform
    exact cay hMP hPQ hQP hMN hNM

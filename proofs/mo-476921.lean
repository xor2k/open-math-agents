import OMAStatements.S_mo_476921
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Equiv

open OMA.S_mo_476921

namespace SurrealProof

variable {F G : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field G] [LinearOrder G] [IsStrictOrderedRing G]

private lemma omega_zero (S : SurrealLikeField F) : S.omega 0 = 1 := by
  apply mul_left_cancel₀ (S.omega_pos 0).ne'
  simpa using (S.omega_add 0 0).symm

private lemma omega_neg (S : SurrealLikeField F) (x : F) :
    S.omega (-x) = (S.omega x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← S.omega_add, neg_add_cancel, omega_zero]

private lemma omega_mono (S : SurrealLikeField F) : StrictMono S.omega := by
  intro x y h
  simpa using S.omega_dom x y h 1

private lemma unique_fixed (S : SurrealLikeField F) {c : F} (hc : 0 < c)
    {x y : F} (hx : x = S.omega (-c * x)) (hy : y = S.omega (-c * y)) :
    x = y := by
  have rev : StrictAnti (fun z => S.omega (-c * z)) :=
    fun _ _ h => omega_mono S (mul_lt_mul_of_neg_left h (neg_lt_zero.mpr hc))
  rcases lt_trichotomy x y with h | h | h
  · exact (h.asymm (hy.trans_lt ((rev h).trans_eq hx.symm))).elim
  · exact h
  · exact (h.asymm (hx.trans_lt ((rev h).trans_eq hy.symm))).elim

private lemma exponent_le (S : SurrealLikeField F) {p q : ℚ} (hp : 0 < p)
    {x y : F} (hx : x = S.omega (-(p : F) * x)) (hy : y = S.omega (-(q : F) * y)) :
    (q : F) * y ≤ (p : F) * x := by
  apply le_of_not_gt
  intro h
  obtain ⟨n, hn⟩ := exists_nat_gt (q / p)
  have bound : (q : F) < (n : F) * (p : F) := by
    simpa only [Rat.cast_mul, Rat.cast_natCast] using
      (Rat.cast_lt (K := F)).mpr ((div_lt_iff₀ hp).mp hn)
  have hypos : 0 < y := by rw [hy]; exact S.omega_pos _
  have hneg : -(q : F) * y < -(p : F) * x := by
    rw [neg_mul, neg_mul]
    exact neg_lt_neg h
  have dom := S.omega_dom _ _ hneg n
  rw [← hy, ← hx] at dom
  apply h.asymm
  calc
    (q : F) * y < ((n : F) * (p : F)) * y := mul_lt_mul_of_pos_right bound hypos
    _ = (p : F) * ((n : F) * y) := by rw [mul_comm (n : F), mul_assoc]
    _ < (p : F) * x := mul_lt_mul_of_pos_left dom (Rat.cast_pos.mpr hp)

private lemma spec_unique (S : SurrealLikeField F) {p q : ℚ}
    (hp : InFixedPointSpec S p) (hq : InFixedPointSpec S q) : p = q := by
  obtain ⟨hp, x, hx⟩ := hp
  obtain ⟨hq, y, hy⟩ := hq
  have he := le_antisymm (exponent_le S hq hy hx) (exponent_le S hp hx hy)
  have hxy : x = y := by rw [hx, hy, neg_mul, neg_mul, he]
  rw [hxy] at he
  have hypos : 0 < y := by rw [hy]; exact S.omega_pos _
  exact Rat.cast_injective (mul_right_cancel₀ hypos.ne' he)

variable {S : SurrealLikeField F} {T : SurrealLikeField G}

private def asRingEquiv (e : SurrealLikeIso S T) : F ≃+* G where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_mul' := e.map_mul

private lemma fixed_iff (e : SurrealLikeIso S T) (q : ℚ) (x : F) :
    x = S.omega (-(q : F) * x) ↔
      e.toEquiv x = T.omega (-(q : G) * e.toEquiv x) := by
  have h : e.toEquiv (-(q : F) * x) = -(q : G) * e.toEquiv x := by
    change asRingEquiv e (-(q : F) * x) = -(q : G) * asRingEquiv e x
    rw [map_mul, map_neg, map_ratCast]
  rw [← h, ← e.map_omega, e.toEquiv.injective.eq_iff]

private lemma iso_spec (e : SurrealLikeIso S T) (q : ℚ) :
    InFixedPointSpec S q ↔ InFixedPointSpec T q :=
  and_congr_right fun _ => e.toEquiv.exists_congr (fixed_iff e q)

private lemma rescaled (h : InFixedPointSpec S 1) (r : ℚ) (hr : 0 < r) (q : ℚ) :
    InFixedPointSpec (S.rescale r hr) q ↔ q = r⁻¹ := by
  have hinv : InFixedPointSpec (S.rescale r hr) r⁻¹ := by
    obtain ⟨_, x, hx⟩ := h
    refine ⟨inv_pos.mpr hr, x, ?_⟩
    change x = S.omega ((r : F) * (-((r⁻¹ : ℚ) : F) * x))
    have hrF : (r : F) ≠ 0 := (Rat.cast_pos.mpr hr).ne'
    rw [← mul_assoc, mul_neg, Rat.cast_inv, mul_inv_cancel₀ hrF]
    simpa only [Rat.cast_one] using hx
  exact ⟨fun hq => spec_unique _ hq hinv, fun hq => hq.symm ▸ hinv⟩

end SurrealProof

open SurrealProof

theorem OMA.solution : type_of% @OMA.S_mo_476921.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ _ S
    exact ⟨omega_zero S, omega_neg S, omega_mono S, (omega_mono S).injective⟩
  · intro F _ _ _ S c hc
    refine ⟨fun _ _ h₁ h₂ => unique_fixed S hc h₁ h₂, ?_⟩
    intro x hx
    have hp : 0 < x := by rw [hx]; exact S.omega_pos _
    refine ⟨hp, fun n => ?_⟩
    have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hc) hp
    simpa only [← hx, omega_zero] using S.omega_dom _ _ hneg n
  · intro F _ _ _ S p q
    exact spec_unique S
  · intro F G _ _ _ _ _ _ S T e q
    exact iso_spec e q
  · intro F _ _ _ S e
    constructor
    · intro q x hq hx
      exact unique_fixed S (Rat.cast_pos.mpr hq) ((fixed_iff e q x).mp hx) hx
    · intro n
      induction n with
      | zero => exact map_zero (asRingEquiv e)
      | succ n ih => simp only [iterOmega, e.map_omega, ih]
  · intro F _ _ _ S h
    refine ⟨rescaled h, ?_⟩
    intro r₁ r₂ hr₁ hr₂ hne
    refine ⟨fun e => hne (inv_injective ?_)⟩
    exact (rescaled h r₂ hr₂ r₁⁻¹).mp
      ((iso_spec e r₁⁻¹).mp ((rescaled h r₁ hr₁ r₁⁻¹).mpr rfl))

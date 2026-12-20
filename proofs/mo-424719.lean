import OMAStatements.S_mo_424719
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_424719

variable {A : Type*} [CommRing A]

lemma quot_zero (s x : A) :
    Ideal.Quotient.mk (Ideal.span ({s} : Set A)) x = 0 ↔ s ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma reg_iff (s q : A) :
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({q} : Set A)) s) ↔
      ∀ g : A, q ∣ s * g → q ∣ g := by
  constructor
  · intro h g hg
    have := h (Ideal.Quotient.mk _ g) (by rw [← map_mul, quot_zero]; exact hg)
    rwa [quot_zero] at this
  · intro h g hg
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    rw [← map_mul, quot_zero] at hg
    rw [quot_zero]; exact h g hg

lemma swap (s q : A) (hs : RegularEquation s)
    (H : ∀ h : A, s ∣ q * h → s ∣ h) : ∀ g : A, q ∣ s * g → q ∣ g := by
  rintro g ⟨h, hh⟩
  obtain ⟨k, rfl⟩ := H h ⟨g, hh.symm⟩
  exact ⟨k, sub_eq_zero.mp (hs (g - q * k) (by rw [mul_sub, hh]; ring))⟩

lemma smul_mk (s h : A) (n : ℕ) :
    ((n : ℤ) • (Ideal.Quotient.mk (Ideal.span ({s} : Set A)) h : Cut s))
      = Ideal.Quotient.mk (Ideal.span ({s} : Set A)) ((n : A) * h) := by
  rw [map_mul, map_natCast, natCast_zsmul, nsmul_eq_mul]

lemma flat_iff (s : A) : Module.Flat ℤ (Cut s) ↔
    ∀ q : ℕ, q.Prime → ∀ h : A, s ∣ (q : A) * h → s ∣ h := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  constructor
  · intro H q hq h hd
    rw [← quot_zero]
    have hz : (q : ℤ) • (Ideal.Quotient.mk (Ideal.span ({s} : Set A)) h : Cut s) = 0 := by
      rw [smul_mk, quot_zero]; exact hd
    have hb := @H (Ideal.Quotient.mk _ h) ((Submodule.mem_torsion_iff _).2
      ⟨⟨(q : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hq.ne_zero)⟩, hz⟩)
    simpa using hb
  · intro xH x hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨⟨n, hn⟩, hnx⟩ := hx
    have hn0 : n ≠ 0 := nonZeroDivisors.ne_zero hn
    have key : ∀ m : ℕ, m ≠ 0 → ∀ y : Cut s, ((m : ℤ)) • y = 0 → y = 0 := by
      intro m
      induction m using Nat.recOnMul with
      | zero => intro h; exact absurd rfl h
      | one => intro _ y hy; simpa using hy
      | prime q hq =>
        intro _ y hy
        obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [smul_mk, quot_zero] at hy
        rw [quot_zero]; exact xH q hq h hy
      | mul a b iha ihb =>
        intro hab y hy
        apply ihb (right_ne_zero_of_mul hab)
        apply iha (left_ne_zero_of_mul hab)
        rw [← mul_smul]; exact hy
    simp only [Submodule.mem_bot]
    apply key n.natAbs (by simpa using hn0)
    rcases Int.natAbs_eq n with h | h
    · rw [← h]; exact hnx
    · have : n • x = 0 := hnx
      rw [h, neg_smul, neg_eq_zero] at this; exact this

lemma G (hA : ∀ q : ℕ, q.Prime → RegularEquation (q : A))
    (s : A) (hs : RegularEquation s) :
    Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s := by
  rw [flat_iff]; unfold RegularOnClosedFibers
  refine forall_congr' fun q => forall_congr' fun hq => ?_
  rw [reg_iff]; exact ⟨swap s _ hs, swap _ s (hA q hq)⟩

lemma reg_dom {R : Type*} [CommRing R] [IsDomain R] (s : R) (hs : s ≠ 0) : RegularEquation s :=
  fun _ hg => (mul_eq_zero.mp hg).resolve_left hs

lemma P {R : Type*} [CommRing R] [IsDomain R] (π m : R) (hπ : Prime π) (hm : ¬ π ∣ m) :
    RegularEquation (Ideal.Quotient.mk (Ideal.span ({m} : Set R)) π) :=
  (reg_iff _ _).2 (swap π m (reg_dom _ hπ.ne_zero)
    fun _ h => (hπ.dvd_or_dvd h).resolve_left hm)

lemma line_tf : ∀ q : ℕ, q.Prime → RegularEquation (q : Line) :=
  fun q hq => reg_dom _ (by exact_mod_cast hq.ne_zero)

lemma node_tf (p : ℕ) : ∀ q : ℕ, q.Prime → RegularEquation (q : NodeChart p) := by
  intro q hq
  have e : (q : NodeChart p) = Ideal.Quotient.mk _ ((q : Plane)) :=
    (map_natCast (Ideal.Quotient.mk _) q).symm
  rw [e]
  refine P _ _ ?_ ?_
  · have : (q : Plane) = C (C (q : ℤ)) := by simp
    rw [this, Polynomial.prime_C_iff, Polynomial.prime_C_iff]
    exact Nat.prime_iff_prime_int.mp hq
  · rintro ⟨f, hf⟩
    have := congrArg (fun F : Plane => (F.coeff 1).coeff 1) hf
    have h2 : (q : Plane) = C (C (q : ℤ)) := by simp
    simp only [h2, coeff_C_mul, coeff_sub, coeff_C] at this
    simp at this
    have h3 := Int.eq_one_of_mul_eq_one_right (by positivity) this.symm
    have := hq.one_lt; omega

lemma nf (p : ℕ) (hp : p.Prime) (s : Line) (hs : s = C (p : ℤ) * X ^ 2) :
    ¬ Module.Flat ℤ (Cut s) := by
  subst s
  rw [flat_iff]
  intro h
  obtain ⟨f, hf⟩ := h p hp (X ^ 2) (by simp)
  have h1 : (X ^ 2 : Line) * 1 = X ^ 2 * (C (p : ℤ) * f) := by
    rw [mul_one]; exact hf.trans (by ring)
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 X_ne_zero) h1
  have h3 := congrArg (fun F : Line => F.coeff 0) h2
  simp only [coeff_one_zero, coeff_C_mul] at h3
  have := Int.eq_one_of_mul_eq_one_right (by positivity) h3.symm
  have := hp.one_lt; omega

lemma u_reg (p : ℕ) (hp : p.Prime) : RegularEquation (eqOnTwo p 1 0 0) := by
  have e : eqOnTwo p 1 0 0 = Ideal.Quotient.mk _ (C X : Plane) := by simp [eqOnTwo]
  rw [e]
  refine P _ _ (Polynomial.prime_C_iff.mpr prime_X) ?_
  rintro ⟨f, hf⟩
  have := congrArg (fun F : Plane => (F.coeff 0).coeff 0) hf
  simp at this
  exact hp.ne_zero this

lemma v_reg (p : ℕ) (hp : p.Prime) : RegularEquation (eqOnTwo p 0 1 0) := by
  have e : eqOnTwo p 0 1 0 = Ideal.Quotient.mk _ (X : Plane) := by simp [eqOnTwo]
  rw [e]
  refine P _ _ prime_X ?_
  rw [X_dvd_iff]
  simp
  exact hp.ne_zero

lemma flatX : Module.Flat ℤ (Cut (X : Line)) := by
  refine (G line_tf X (reg_dom _ X_ne_zero)).2 fun q hq => P X (q : Line) prime_X ?_
  rw [X_dvd_iff]; simpa using hq.ne_zero

end OMA_Helpers

open OMA_Helpers OMA.S_mo_424719 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_424719.main := by
  intro p hp
  have hne : (C (p : ℤ) * X ^ 2 : Line) ≠ 0 := by
    apply mul_ne_zero
    · simpa using hp.ne_zero
    · exact pow_ne_zero 2 X_ne_zero
  have eA : eqOnOne p 1 0 0 = C (p : ℤ) * X ^ 2 := by simp [eqOnOne, eqOnZero]
  have eB : eqOnZero p 0 1 0 = C (p : ℤ) * X ^ 2 := by simp [eqOnZero]
  have e0 : eqOnZero p 0 0 1 = X := by simp [eqOnZero]
  have e1 : eqOnOne p 0 0 1 = X := by simp [eqOnOne, eqOnZero]
  have e2 : eqOnTwo p 0 0 1 = 1 := by simp [eqOnTwo]
  refine ⟨⟨⟨?_, ?_, u_reg p hp⟩, ?_⟩, ⟨⟨?_, ?_, v_reg p hp⟩, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro g hg; simpa [eqOnZero] using hg
  · rw [eA]; exact reg_dom _ hne
  · rintro ⟨_, h, _⟩; exact nf p hp _ eA h
  · rw [eB]; exact reg_dom _ hne
  · intro g hg; simpa [eqOnOne, eqOnZero] using hg
  · rintro ⟨h, _, _⟩; exact nf p hp _ eB h
  · rw [e0]; exact reg_dom _ X_ne_zero
  · rw [e1]; exact reg_dom _ X_ne_zero
  · rw [e2]; intro g hg; exact (one_mul g).symm.trans hg
  · refine ⟨by rw [e0]; exact flatX, by rw [e1]; exact flatX, ?_⟩
    rw [e2]
    refine (G (node_tf p) _ (by intro g hg; exact (one_mul g).symm.trans hg)).2 ?_
    intro q hq g hg
    rwa [map_one, one_mul] at hg
  · rintro a b c ⟨h0, h1, h2⟩
    unfold FlatOverBase
    rw [G line_tf _ h0, G line_tf _ h1, G (node_tf p) _ h2]

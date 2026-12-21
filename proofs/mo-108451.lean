import OMAStatements.S_mo_108451
import Mathlib
open OMA.S_mo_108451

namespace OMA_Helpers
variable {G k K Γ : Type} [Group G] [Field k] [Field K] [Algebra k K]
  [LinearOrderedCommGroupWithZero Γ]

set_option maxRecDepth 4096 in
lemma normalPower [Finite G] (hc : Nat.card G = 1092)
    (S : Subgroup G) (hs : Nat.card S = 7)
    (x y : G) (hx : orderOf x = 2) (hy : y ^ 3 = 1) (hm : x*y ∈ S)
    (h : G) (hn : h ∈ Subgroup.normalizer (S : Set G)) : h ^ 14 = 1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := Sylow.ofCard S (by
    rw [hc, hs, show 1092 = 7 * 156 by decide,
    Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.Prime.factorization_self (by decide), Nat.factorization_eq_zero_of_not_dvd (by decide)]
    rfl)
  have ne : Nat.card (Sylow 7 G) ≠ 1 := by
    intro he
    let := (Nat.card_eq_one_iff_unique.mp he).1
    let : S.Normal := P.normal_of_subsingleton
    let f := QuotientGroup.mk' S
    have e : f x * f y = 1 := by
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr hm
    have ex : f x ^ 3 = 1 := by
      rw [eq_inv_of_mul_eq_one_left e, inv_pow, ← map_pow, hy, map_one, inv_one]
    have ex2 : f x ^ 2 = 1 := by rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    rw [pow_succ, ex2, one_mul] at ex
    have xm : x ∈ S := (QuotientGroup.eq_one_iff _).mp ex
    have xx : x ^ Nat.card S = 1 := congrArg Subtype.val
      (pow_card_eq_one' (x := (⟨x, xm⟩ : S)))
    have d := orderOf_dvd_of_pow_eq_one xx
    rw [hx, hs] at d
    contradiction
  let N := Subgroup.normalizer (S : Set G)
  have eq : Nat.card (Sylow 7 G) * Nat.card N = 1092 := by
    rw [P.card_eq_index_normalizer]
    exact N.index_mul_card.trans hc
  have d : 7 ∣ Nat.card N := hs ▸ Subgroup.card_dvd_of_le (H := S) Subgroup.le_normalizer
  have dn : Nat.card (Sylow 7 G) ∣ 156 := by
    obtain ⟨m, em⟩ := d
    refine ⟨m, ?_⟩
    rw [em, mul_left_comm] at eq
    omega
  have em := card_sylow_modEq_one 7 G
  have test : ∀ i : Fin 157, i.val ∣ 156 → i.val % 7 = 1 → i.val ≠ 1 → i.val = 78 := by decide
  have hi := test ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dn)⟩ dn em ne
  change Nat.card (Sylow 7 G) = 78 at hi
  rw [hi] at eq
  have en : Nat.card N = 14 := by omega
  rw [← en]
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨h, hn⟩ : N)))

lemma eigen (ρ : G →* (K ≃ₐ[k] K)) (inj : Function.Injective ρ)
    (g : G) (hg : orderOf g = 7) (r : k) (hr : r ^ 7 = 1) :
    ∃ a : K, a ≠ 0 ∧ algebraMap k K r * ρ g a = a := by
  let f : Fin 7 → K →* K := fun i => (ρ (g ^ i.val)).toAlgHom.toRingHom.toMonoidHom
  have fi : Function.Injective f := by
    intro i j e
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := g) (by simp [hg])
      (by simp [hg])
    apply inj
    ext a
    exact DFunLike.congr_fun e a
  let b := algebraMap k K r
  let F (t : K) (i : ℕ) := b ^ i * ρ (g ^ i) t
  have ex : ∃ t, ∑ i ∈ Finset.range 7, F t i ≠ 0 := by
    by_contra! h
    have hh : ∑ i : Fin 7, b ^ i.val • (⇑(f i) : K → K) = 0 := by
      funext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (Fin.sum_univ_eq_sum_range (F t) 7).trans (h t)
    have he := Fintype.linearIndependent_iff.mp
      ((linearIndependent_monoidHom K K).comp f fi) (fun i => b ^ i.val) hh 0
    simp at he
  obtain ⟨t, ht⟩ := ex
  refine ⟨_, ht, ?_⟩
  rw [map_sum, Finset.mul_sum]
  have step (i : ℕ) : algebraMap k K r * ρ g (F t i) = F t (i+1) := by
    simp only [F, b, map_mul, map_pow, AlgEquiv.commutes, pow_succ', mul_assoc,
      AlgEquiv.mul_apply]
  simp_rw [step]
  have last : F t 7 = F t 0 := by
    have eg : g ^ 7 = 1 := hg ▸ pow_orderOf_eq_one g
    simp [F, b, ← map_pow, hr, eg]
  exact add_right_cancel ((Finset.sum_range_succ' (F t) 7).symm.trans
    ((Finset.sum_range_succ (F t) 7).trans (by rw [last])))

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_108451.main := by
  intro G k K Γ _ _ _ _ _ _ _ _ ρ inj hc x y hx hy hg v hv hs hm orbit ζ hz
  have ir := Polynomial.cyclotomic.irreducible_rat (n := 91) (by decide)
  have conj : IsConjRoot ℚ ζ (ζ ^ 79) :=
    (hz.minpoly_eq_cyclotomic_of_irreducible ir).symm.trans
      ((hz.pow_of_coprime 79 (by decide)).minpoly_eq_cyclotomic_of_irreducible ir)
  obtain ⟨τ, ht⟩ := conj.symm.exists_algEquiv
  refine ⟨τ, ?_, ?_⟩
  · rw [map_pow, ht, ← pow_mul, show 79 * 7 = 91 * 6 + 7 by decide,
      pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  rintro ⟨σ, sc, sg⟩
  let w := Valuation.comap σ.toRingHom v
  have wp : point k w := by
    refine ⟨hv.1.comp σ.surjective, ?_, ?_⟩
    · intro c hn
      change v (σ _) = 1
      rw [sc]
      exact hv.2.1 _ ((map_ne_zero_iff τ τ.injective).mpr hn)
    · intro a ha
      obtain ⟨c, he⟩ := hv.2.2 (σ a) ha
      refine ⟨τ.symm c, ?_⟩
      change v (σ _) < 1
      rw [map_sub, sc, AlgEquiv.apply_symm_apply]
      exact he
  have ws : stab ρ w = stab ρ v := by
    ext g
    change (∀ a, v (σ (ρ g a)) = v (σ a)) ↔ ∀ a, v (ρ g a) = v a
    simp_rw [sg]
    exact (σ.surjective.forall (p := fun a => v (ρ g a) = v a)).symm
  obtain ⟨h, eh⟩ := orbit w wp (ws ▸ hs)
  have hn : h ∈ Subgroup.normalizer (stab ρ v : Set G) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro g
    conv => lhs; rw [← ws]
    change (∀ a, w (ρ g a) = w a) ↔ ∀ a, v (ρ (h * g * h⁻¹) a) = v a
    rw [(ρ h).surjective.forall (p := fun a => v (ρ (h * g * h⁻¹) a) = v a)]
    simp_rw [eh, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel_right]
  have hp := normalPower hc _ hs x y hx hy hm h hn
  let r := ζ ^ 13
  have hr : IsPrimitiveRoot r 7 := hz.pow (by decide) (by decide)
  have tr : τ r = r ^ 2 := by
    unfold r
    rw [map_pow, ht, ← pow_mul, ← pow_mul, show 79 * 13 = 91 * 11 + 13 * 2 by decide,
      pow_add, pow_mul, hz.pow_eq_one, one_pow, one_mul]
  let g := x*y
  obtain ⟨a, ha, ea⟩ := eigen ρ inj g hg r hr.pow_eq_one
  have it (n : ℕ) (t : K) : v (σ^[n] t) = v (ρ (h ^ n) t) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, ← sg, pow_succ', map_mul, AlgEquiv.mul_apply]
      exact eh _
  have eig (n : ℕ) : algebraMap k K (r ^ (2 ^ n : ℕ)) * ρ g (σ^[n] a) = σ^[n] a := by
    induction n with
    | zero => simpa using ea
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', pow_mul]
      simpa only [map_mul, sc, map_pow, tr, sg] using congrArg σ ih
  have vb := it 14 a
  rw [hp, map_one, AlgEquiv.one_apply] at vb
  let u := σ^[14] a / a
  have vu : v u = 1 := by unfold u; rw [map_div₀, vb, div_self (by simpa using ha)]
  obtain ⟨c, he⟩ := hv.2.2 u vu
  have he' := he
  change ∀ t, v (ρ g t) = v t at hm
  rw [← hm, map_sub, AlgEquiv.commutes] at he'
  have small := v.map_sub_lt he' he
  rw [sub_sub_sub_cancel_right] at small
  let s := r ^ (2 ^ 14 : ℕ)
  have es : algebraMap k K s * ρ g u = algebraMap k K r * u := by
    unfold u
    rw [map_div₀, ← mul_div_assoc, show algebraMap k K s * _ = _ from eig 14,
      ← mul_div_assoc, div_eq_div_iff (by simpa using ha) ha, mul_right_comm]
    rw [ea, mul_comm]
  have ne : r - s ≠ 0 := by
    intro e
    have e' : r ^ (2 ^ 14 : ℕ) = r := (sub_eq_zero.mp e).symm
    rw [show (2 ^ 14 : ℕ) = 16383 + 1 by decide, pow_succ] at e'
    have d := hr.dvd_of_pow_eq_one 16383
      (mul_right_cancel₀ (hr.ne_zero (by decide)) (e'.trans (one_mul r).symm))
    contradiction
  have eq : algebraMap k K s * (ρ g u - u) = algebraMap k K (r - s) * u := by
    rw [mul_sub, es, map_sub, sub_mul]
  have sn : s ≠ 0 := pow_ne_zero _ (hr.ne_zero (by decide))
  apply_fun v at eq
  rw [map_mul v, map_mul v, hv.2.1 s sn, hv.2.1 _ ne, one_mul, one_mul, vu] at eq
  exact small.ne eq

import OMAStatements.S_mo_373181

open scoped BigOperators Cyclotomic

namespace OMA.RootReduction

private theorem eq_of_reduction {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] (f : R →+* F) {n : ℕ} (hn : IsUnit (n : F))
    {a b : R} (ha : a ^ n = 1) (hb : b ^ n = 1) (h : f a = f b) :
    a = b := by
  let c := ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)
  have hc : f c ≠ 0 := by
    have hfb : (f b) ^ n = 1 := by rw [← map_pow, hb, map_one]
    have hb0 : f b ≠ 0 := by
      intro hz
      cases n with
      | zero => simp at hn
      | succ k => simp [hz] at hfb
    dsimp [c]
    rw [RingHom.map_geom_sum₂, h, geom_sum₂_self]
    exact mul_ne_zero hn.ne_zero (pow_ne_zero _ hb0)
  have hmul : c * (a - b) = 0 := by
    have he := geom_sum₂_mul_add (a - b) b n
    rw [sub_add_cancel] at he
    change c * (a - b) + b ^ n = a ^ n at he
    rw [ha, hb, add_eq_right] at he
    exact he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (fun hz => hc (by simp [hz])))

end OMA.RootReduction

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ
    hζ hιζ hnP hnQ hσ hτ hι hp hq hpq
  have hpow (k : ℕ) : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  have hp' : zp = ζ ^ p := by
    apply OMA.RootReduction.eq_of_reduction redP hnP _ (hpow p) (by simpa only [map_pow] using hp)
    apply hι
    rw [map_pow, hσ, ← map_pow, hιζ.pow_eq_one, map_one, map_one]
  have hq' : zq = ζ ^ q := by
    apply OMA.RootReduction.eq_of_reduction redQ hnQ _ (hpow q) (by simpa only [map_pow] using hq)
    apply hι
    rw [map_pow, hτ, ← map_pow, hιζ.pow_eq_one, map_one, map_one]
  have he : σ (ι ζ) = τ (ι ζ) := by
    rw [← hσ, ← hτ, hp', hq', map_pow, map_pow]
    rw [hιζ.eq_orderOf] at hpq
    rw [← pow_mod_orderOf (ι ζ) p, ← pow_mod_orderOf (ι ζ) q]
    exact congrArg (fun k : ℕ => (ι ζ) ^ k) hpq
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top hιζ)
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact he

import OMAStatements.S_mo_236372
import Mathlib

-- helper lemmas...

theorem OMA.solution : type_of% @OMA.S_mo_236372.main := by
  intro G _ _ a b k hk ha hb hgen
  have hk_ne : k ≠ 0 := by
    intro h0
    subst h0
    norm_num at hk
  have ha2 : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
  have hb2k : b ^ (2 ^ k) = 1 := hb ▸ pow_orderOf_eq_one b
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 hk_ne
  have ha2k : a ^ (2 ^ k) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ha]
    exact h2dvd
  set x : Abelianization G := Abelianization.of a
  set y : Abelianization G := Abelianization.of b
  have hx2 : x ^ 2 = 1 := by
    dsimp [x]
    rw [← map_pow, ha2, map_one]
  have hy2k : y ^ (2 ^ k) = 1 := by
    dsimp [y]
    rw [← map_pow, hb2k, map_one]
  have hx2k : x ^ (2 ^ k) = 1 := by
    dsimp [x]
    rw [← map_pow, ha2k, map_one]
  have hsurj : Function.Surjective (Abelianization.of : G → Abelianization G) :=
    QuotientGroup.mk_surjective
  have hexp : ∀ q : Abelianization G, q ^ (2 ^ k) = 1 := by
    let φ : G →* Abelianization G := (powMonoidHom (2 ^ k)).comp Abelianization.of
    have htop : ⊤ ≤ φ.ker := by
      rw [← hgen, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hx2k
      · exact hy2k
    intro q
    obtain ⟨g, rfl⟩ := hsurj q
    exact htop (Subgroup.mem_top g)
  refine ⟨?_, hexp⟩
  have pow_mod : ∀ {M : Type} [Monoid M] (z : M) (n : ℕ), z ^ n = 1 → ∀ m : ℕ, z ^ (m % n) = z ^ m := by
    intro M _ z n hzn m
    conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hzn, one_pow, one_mul]
  let f : Multiplicative (ZMod 2 × ZMod (2 ^ k)) →* Abelianization G :=
    { toFun := fun p => x ^ p.toAdd.1.val * y ^ p.toAdd.2.val
      map_one' := by simp
      map_mul' := fun p q => by
        change x ^ (p.toAdd.1 + q.toAdd.1).val * y ^ (p.toAdd.2 + q.toAdd.2).val =
          (x ^ p.toAdd.1.val * y ^ p.toAdd.2.val) * (x ^ q.toAdd.1.val * y ^ q.toAdd.2.val)
        rw [ZMod.val_add, ZMod.val_add, pow_mod x 2 hx2, pow_mod y (2 ^ k) hy2k, pow_add, pow_add]
        ac_rfl }
  have hf_surj : Function.Surjective f := by
    have hx_mem : x ∈ f.range := by
      refine ⟨Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod (2 ^ k))), ?_⟩
      change x ^ (1 : ZMod 2).val * y ^ (0 : ZMod (2 ^ k)).val = x
      rw [ZMod.val_zero, pow_zero, mul_one]
      have h12 : (1 : ZMod 2).val = 1 := ZMod.val_one 2
      rw [h12, pow_one]
    have hy_mem : y ∈ f.range := by
      refine ⟨Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod (2 ^ k))), ?_⟩
      change x ^ (0 : ZMod 2).val * y ^ (1 : ZMod (2 ^ k)).val = y
      rw [ZMod.val_zero, pow_zero, one_mul]
      have : Fact (1 < 2 ^ k) := ⟨by omega⟩
      rw [ZMod.val_one, pow_one]
    have htop : ⊤ ≤ f.range.comap Abelianization.of := by
      rw [← hgen, Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hx_mem
      · exact hy_mem
    intro q
    obtain ⟨g, rfl⟩ := hsurj q
    exact htop (Subgroup.mem_top g)
  have hdvd : Nat.card (Abelianization G) ∣ Nat.card (Multiplicative (ZMod 2 × ZMod (2 ^ k))) := by
    have e := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
    rw [← Nat.card_congr e.toEquiv]
    exact Subgroup.index_dvd_card f.ker
  have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod (2 ^ k))) = 2 ^ (k + 1) := by
    have : NeZero (2 ^ k) := ⟨by positivity⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    ring
  rwa [hcard] at hdvd

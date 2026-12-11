import OMAStatements.S_mo_444229
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace OMA.Helpers

open OMA.S_mo_444229

private lemma upperTri_ext {m : ℕ} {g₁ g₂ : UpperTri m}
    (h1 : g₁.diag = g₂.diag) (h2 : g₁.entry = g₂.entry) : g₁ = g₂ := by
  cases g₁; cases g₂; cases h1; cases h2; rfl

private lemma unip_add (m : ℕ) (b₁ b₂ : ZMod m) :
    unip m b₁ * unip m b₂ = unip m (b₁ + b₂) := by
  apply upperTri_ext (one_mul 1)
  change (1 : ZMod m) * b₂ + b₁ = b₁ + b₂
  ring

private lemma unip_inv (m : ℕ) (b : ZMod m) : (unip m b)⁻¹ = unip m (-b) := by
  apply upperTri_ext inv_one
  change -(((1⁻¹ : (ZMod m)ˣ) : ZMod m) * b) = -b
  simp

private lemma unip_conj_unip (m : ℕ) (u b : ZMod m) :
    unip m u * unip m b * (unip m u)⁻¹ = unip m b := by
  rw [unip_add, unip_inv, unip_add]
  congr 1
  ring

private lemma conj_diag (m : ℕ) (c g : UpperTri m) : (c * g * c⁻¹).diag = g.diag := by
  change c.diag * g.diag * c.diag⁻¹ = g.diag
  rw [mul_comm c.diag, mul_assoc, mul_inv_cancel, mul_one]

private lemma conj_entry (m : ℕ) (c g : UpperTri m) : (c * g * c⁻¹).entry =
    (c.diag : ZMod m) * g.entry + (1 - (g.diag : ZMod m)) * c.entry := by
  change ((c.diag * g.diag : (ZMod m)ˣ) : ZMod m) * (-(((c.diag⁻¹ : (ZMod m)ˣ) : ZMod m) * c.entry))
    + ((c.diag : ZMod m) * g.entry + c.entry) = _
  rw [Units.val_mul]
  linear_combination (-(g.diag : ZMod m) * c.entry) * (Units.mul_inv c.diag)

private lemma conj_unip (m : ℕ) (u : ZMod m) (g : UpperTri m) :
    unip m u * g * (unip m u)⁻¹ =
      ⟨g.diag, g.entry - ((g.diag : ZMod m) - 1) * u⟩ := by
  apply upperTri_ext
  · exact conj_diag m _ g
  · rw [conj_entry]
    change ((1 : (ZMod m)ˣ) : ZMod m) * g.entry + (1 - (g.diag : ZMod m)) * u = _
    simp only [Units.val_one]
    ring

private lemma comm_diag_entry (m : ℕ) (a : (ZMod m)ˣ) (g : UpperTri m) :
    (⟨a, 0⟩ : UpperTri m) * g * (g * ⟨a, 0⟩)⁻¹ =
      unip m (((a : ZMod m) - 1) * g.entry) := by
  apply upperTri_ext
  · change a * g.diag * (g.diag * a)⁻¹ = 1
    rw [mul_comm g.diag a, mul_inv_cancel]
  · change ((a * g.diag : (ZMod m)ˣ) : ZMod m) *
      (-((((g.diag * a : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) : ZMod m) * ((g.diag : ZMod m) * 0 + g.entry))) +
      ((a : ZMod m) * g.entry + 0) = ((a : ZMod m) - 1) * g.entry
    rw [mul_comm g.diag a]
    linear_combination (-g.entry) * (Units.mul_inv (a * g.diag))

private lemma dvd_zmod_pow_iff {p n k : ℕ} (hp : 0 < p) (hk : k ≤ n) (b : ZMod (p ^ n)) :
    ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b ↔ p ^ k ∣ b.val := by
  have hpn : 0 < p ^ n := Nat.pow_pos hp
  haveI : NeZero (p ^ n) := ⟨hpn.ne'⟩
  constructor
  · rintro ⟨c, hc⟩
    have hc' : b = ((p ^ k * c.val : ℕ) : ZMod (p ^ n)) := by
      rw [hc, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hval : b.val = (p ^ k * c.val) % (p ^ n) := by
      rw [hc', ZMod.val_natCast]
    rw [hval]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hk)).mpr (dvd_mul_right _ _)
  · rintro ⟨q, hq⟩
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    rw [← ZMod.natCast_zmod_val b, hq, Nat.cast_mul]

private lemma exists_unip_dvd {p n : ℕ} (hp : Nat.Prime p)
    (H : Subgroup (UpperTri (p ^ n))) :
    ∃ k ≤ n, ∀ b : ZMod (p ^ n),
      unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := by
  have hpn : 0 < p ^ n := Nat.pow_pos hp.pos
  haveI : NeZero (p ^ n) := ⟨hpn.ne'⟩
  let S : AddSubgroup (ZMod (p ^ n)) :=
    { carrier := { b | unip (p ^ n) b ∈ H }
      zero_mem' := H.one_mem
      add_mem' := fun {a b} ha hb => by
        change unip (p ^ n) (a + b) ∈ H
        rw [← unip_add]
        exact H.mul_mem ha hb
      neg_mem' := fun {a} ha => by
        change unip (p ^ n) (-a) ∈ H
        rw [← unip_inv]
        exact H.inv_mem ha }
  have hex : ∃ d : ℕ, 0 < d ∧ ((d : ℕ) : ZMod (p ^ n)) ∈ S :=
    ⟨p ^ n, hpn, by simp [S, unip]⟩
  classical
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ((d : ℕ) : ZMod (p ^ n)) ∈ S := Nat.find_spec hex
  have hd_pos : 0 < d := hd_spec.1
  have hd_mem : ((d : ℕ) : ZMod (p ^ n)) ∈ S := hd_spec.2
  have hd_dvd_of_mem : ∀ m : ℕ, ((m : ℕ) : ZMod (p ^ n)) ∈ S → d ∣ m := by
    intro m hm
    by_contra hndvd
    have hrem_pos : 0 < m % d := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    have hrem_lt : m % d < d := Nat.mod_lt m hd_pos
    have hrem_mem : ((m % d : ℕ) : ZMod (p ^ n)) ∈ S := by
      have hdiv : m % d + d * (m / d) = m := Nat.mod_add_div m d
      have h' : ((m : ℕ) : ZMod (p ^ n)) =
          ((m % d : ℕ) : ZMod (p ^ n)) + (m / d) • ((d : ℕ) : ZMod (p ^ n)) := by
        rw [nsmul_eq_mul]
        conv_lhs => rw [← hdiv]
        push_cast
        ring
      have hcast : ((m % d : ℕ) : ZMod (p ^ n)) =
          ((m : ℕ) : ZMod (p ^ n)) - (m / d) • ((d : ℕ) : ZMod (p ^ n)) :=
        eq_sub_of_add_eq h'.symm
      rw [hcast]
      exact S.sub_mem hm (S.nsmul_mem hd_mem _)
    exact Nat.find_min hex hrem_lt ⟨hrem_pos, hrem_mem⟩
  have hd_dvd_pn : d ∣ p ^ n := by
    apply hd_dvd_of_mem
    simp [S, unip]
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd_pn
  rw [hk] at hd_mem hd_dvd_of_mem
  refine ⟨k, hk_le, fun b => ?_⟩
  rw [dvd_zmod_pow_iff hp.pos hk_le]
  constructor
  · intro hb
    apply hd_dvd_of_mem
    change b ∈ S at hb
    rwa [ZMod.natCast_zmod_val]
  · rintro ⟨q, hq⟩
    change b ∈ S
    rw [← ZMod.natCast_zmod_val b, hq, Nat.cast_mul, mul_comm, ← nsmul_eq_mul]
    exact S.nsmul_mem hd_mem q

private lemma unique_unip_dvd {p n k₁ k₂ : ℕ} (hp : Nat.Prime p)
    (hk₁ : k₁ ≤ n) (hk₂ : k₂ ≤ n)
    (h : ∀ b : ZMod (p ^ n),
      ((p ^ k₁ : ℕ) : ZMod (p ^ n)) ∣ b ↔ ((p ^ k₂ : ℕ) : ZMod (p ^ n)) ∣ b) :
    k₁ = k₂ := by
  have hle : ∀ a b : ℕ, a ≤ n → b ≤ n →
      (((p ^ a : ℕ) : ZMod (p ^ n)) ∣ ((p ^ b : ℕ) : ZMod (p ^ n))) → a ≤ b := by
    intro a b ha hb hdvd
    by_cases hbn : b = n
    · omega
    · have hblt : b < n := lt_of_le_of_ne hb hbn
      have hpn : 0 < p ^ n := Nat.pow_pos hp.pos
      haveI : NeZero (p ^ n) := ⟨hpn.ne'⟩
      have hval : (((p ^ b : ℕ) : ZMod (p ^ n))).val = p ^ b :=
        ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right hp.one_lt hblt)
      rw [dvd_zmod_pow_iff hp.pos ha, hval] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have h12 : ((p ^ k₁ : ℕ) : ZMod (p ^ n)) ∣ ((p ^ k₂ : ℕ) : ZMod (p ^ n)) :=
    (h _).mpr dvd_rfl
  have h21 : ((p ^ k₂ : ℕ) : ZMod (p ^ n)) ∣ ((p ^ k₁ : ℕ) : ZMod (p ^ n)) :=
    (h _).mp dvd_rfl
  exact le_antisymm (hle k₁ k₂ hk₁ hk₂ h12) (hle k₂ k₁ hk₂ hk₁ h21)

private lemma card_of_surj {p n k : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (H : Subgroup (UpperTri (p ^ n)))
    (hsurj : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a)
    (hk : k ≤ n)
    (hunip : ∀ b : ZMod (p ^ n),
      unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) :
    Nat.card H = p ^ (2 * n - k - 1) * (p - 1) := by
  have hpn : 0 < p ^ n := Nat.pow_pos hp.pos
  haveI : NeZero (p ^ n) := ⟨hpn.ne'⟩
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  let φ : H →* (ZMod (p ^ n))ˣ := (diagProj (p ^ n)).comp H.subtype
  have hφ_surj : Function.Surjective φ := fun a => by
    obtain ⟨g, hg, hga⟩ := hsurj a
    exact ⟨⟨g, hg⟩, hga⟩
  have hcard_H := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have hquot : Nat.card (H ⧸ φ.ker) = p ^ (n - 1) * (p - 1) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hp (by omega)]
  have hker_eqv : φ.ker ≃ Fin (p ^ (n - k)) :=
    { toFun := fun x =>
        ⟨x.1.1.entry.val / p ^ k, by
          rw [Nat.div_lt_iff_lt_mul hpk_pos, ← pow_add, show n - k + k = n by omega]
          exact ZMod.val_lt x.1.1.entry⟩
      invFun := fun i =>
        ⟨⟨unip (p ^ n) ((i.1 * p ^ k : ℕ) : ZMod (p ^ n)), by
          rw [hunip, dvd_zmod_pow_iff hp.pos hk]
          have hlt : i.1 * p ^ k < p ^ n := by
            calc i.1 * p ^ k < p ^ (n - k) * p ^ k := Nat.mul_lt_mul_of_pos_right i.2 hpk_pos
              _ = p ^ (n - k + k) := (pow_add p (n - k) k).symm
              _ = p ^ n := by rw [Nat.sub_add_cancel hk]
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left _ _⟩, rfl⟩
      left_inv := fun x => by
        ext1
        ext1
        have hdiag : x.1.1.diag = 1 := x.2
        have hx_unip : unip (p ^ n) x.1.1.entry ∈ H := by
          have : unip (p ^ n) x.1.1.entry = x.1.1 :=
            upperTri_ext hdiag.symm rfl
          rw [this]
          exact x.1.2
        have hdvd : p ^ k ∣ x.1.1.entry.val :=
          (dvd_zmod_pow_iff hp.pos hk _).mp ((hunip _).mp hx_unip)
        apply upperTri_ext
        · exact hdiag.symm
        · change ((x.1.1.entry.val / p ^ k * p ^ k : ℕ) : ZMod (p ^ n)) = x.1.1.entry
          rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
      right_inv := fun i => by
        ext1
        have hlt : i.1 * p ^ k < p ^ n := by
          calc i.1 * p ^ k < p ^ (n - k) * p ^ k := Nat.mul_lt_mul_of_pos_right i.2 hpk_pos
            _ = p ^ (n - k + k) := (pow_add p (n - k) k).symm
            _ = p ^ n := by rw [Nat.sub_add_cancel hk]
        change ((i.1 * p ^ k : ℕ) : ZMod (p ^ n)).val / p ^ k = i.1
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hpk_pos] }
  have hker : Nat.card φ.ker = p ^ (n - k) := by
    rw [Nat.card_congr hker_eqv, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hcard_H, hquot, hker]
  calc p ^ (n - 1) * (p - 1) * p ^ (n - k)
      = p ^ (n - 1) * p ^ (n - k) * (p - 1) := by ring
    _ = p ^ ((n - 1) + (n - k)) * (p - 1) := by rw [pow_add]
    _ = p ^ (2 * n - k - 1) * (p - 1) := by
      congr 2
      omega

private lemma part1 {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n)
    (H : Subgroup (UpperTri (p ^ n)))
    (hsurj : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) :
    (∃! k : ℕ, k ≤ n ∧
      ∀ b : ZMod (p ^ n),
        unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) ∧
    (∀ k : ℕ, k ≤ n →
      (∀ b : ZMod (p ^ n),
        unip (p ^ n) b ∈ H ↔ ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b) →
      Nat.card H = p ^ (2 * n - k - 1) * (p - 1)) ∧
    ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ H) →
      p ^ n * (p - 1) ≤ Nat.card H) ∧
    (n = 1 → Nat.card H = p - 1 ∨ Nat.card H = p * (p - 1)) := by
  obtain ⟨k, hk_le, hk_spec⟩ := exists_unip_dvd hp H
  have hcard : Nat.card H = p ^ (2 * n - k - 1) * (p - 1) :=
    card_of_surj hp hn H hsurj hk_le hk_spec
  refine ⟨⟨k, ⟨hk_le, hk_spec⟩, fun k' ⟨hk'_le, hk'_spec⟩ => ?_⟩, ?_, ?_, ?_⟩
  · exact unique_unip_dvd hp hk'_le hk_le (fun b => (hk'_spec b).symm.trans (hk_spec b))
  · exact fun k' hk' hk'_spec => card_of_surj hp hn H hsurj hk' hk'_spec
  · rintro ⟨b, hb_ne, hb_mem⟩
    have hkn : k ≠ n := by
      intro hkn
      have hdvd : ((p ^ k : ℕ) : ZMod (p ^ n)) ∣ b := (hk_spec b).mp hb_mem
      rw [hkn, ZMod.natCast_self, zero_dvd_iff] at hdvd
      exact hb_ne hdvd
    have hpow_le : p ^ n ≤ p ^ (2 * n - k - 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    rw [hcard]
    exact Nat.mul_le_mul_right _ hpow_le
  · intro hn1
    rw [hcard]
    have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl
    · right; rw [hn1]; norm_num
    · left; rw [hn1]; norm_num

private lemma part2 {p n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (H : Subgroup (UpperTri (p ^ n)))
    (hsurj : ∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ H, diagProj (p ^ n) g = a) :
    ∃! k : ℕ, k ≤ n ∧
      ∃ u : ZMod (p ^ n), ∀ g : UpperTri (p ^ n),
        unip (p ^ n) u * g * (unip (p ^ n) u)⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H := by
  obtain ⟨k, hk_le, hk_spec⟩ := exists_unip_dvd hp H
  have hcop : Nat.Coprime 2 (p ^ n) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)).pow_right n
  let u2 : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime 2 hcop
  have hu2_val : (u2 : ZMod (p ^ n)) = 2 := ZMod.coe_unitOfCoprime 2 hcop
  obtain ⟨g₀, hg₀_mem, hg₀_diag⟩ := hsurj u2
  obtain ⟨u, hu⟩ : ∃ u : ZMod (p ^ n), u = g₀.entry := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : UpperTri (p ^ n), c = unip (p ^ n) u := ⟨_, rfl⟩
  have hconj_g₀ : c * g₀ * c⁻¹ = ⟨u2, 0⟩ := by
    rw [hc, conj_unip]
    apply upperTri_ext hg₀_diag
    change g₀.entry - ((g₀.diag : ZMod (p ^ n)) - 1) * u = 0
    have hdiag : (g₀.diag : ZMod (p ^ n)) = 2 := by
      change ((diagProj (p ^ n) g₀ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 2
      rw [hg₀_diag, hu2_val]
    rw [hdiag, hu]
    ring
  have hcunip : ∀ b, c * unip (p ^ n) b * c⁻¹ = unip (p ^ n) b := fun b => by
    rw [hc]; exact unip_conj_unip _ _ _
  have hmem_iff : ∀ g : UpperTri (p ^ n),
      c * g * c⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H := by
    have hfwd : ∀ g ∈ H, c * g * c⁻¹ ∈ canonicalSubgroup p n k := by
      intro g hg
      have hcomm_eq : unip (p ^ n) (c * g * c⁻¹).entry =
          c * (g₀ * g * (g * g₀)⁻¹) * c⁻¹ := by
        have h1 : (⟨u2, 0⟩ : UpperTri (p ^ n)) * (c * g * c⁻¹) * ((c * g * c⁻¹) * ⟨u2, 0⟩)⁻¹ =
            unip (p ^ n) (c * g * c⁻¹).entry := by
          rw [comm_diag_entry, hu2_val]
          congr 1
          ring
        rw [← h1, ← hconj_g₀]
        group
      have hunip_mem : unip (p ^ n) (c * g * c⁻¹).entry ∈ H := by
        have hconj_comm : c⁻¹ * unip (p ^ n) (c * g * c⁻¹).entry * c =
            unip (p ^ n) (c * g * c⁻¹).entry := by
          calc c⁻¹ * unip (p ^ n) (c * g * c⁻¹).entry * c
              = c⁻¹ * (c * unip (p ^ n) (c * g * c⁻¹).entry * c⁻¹) * c := by rw [hcunip]
            _ = _ := by group
        rw [← hconj_comm, hcomm_eq]
        have : c⁻¹ * (c * (g₀ * g * (g * g₀)⁻¹) * c⁻¹) * c = g₀ * g * (g * g₀)⁻¹ := by group
        rw [this]
        exact H.mul_mem (H.mul_mem hg₀_mem hg) (H.inv_mem (H.mul_mem hg hg₀_mem))
      exact (hk_spec _).mp hunip_mem
    intro g
    constructor
    · intro hcg
      obtain ⟨g', hg'_mem, hg'_diag⟩ := hsurj g.diag
      have hcg' : c * g' * c⁻¹ ∈ canonicalSubgroup p n k := hfwd g' hg'_mem
      have hdiff_dvd : ((p ^ k : ℕ) : ZMod (p ^ n)) ∣
          ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) :=
        dvd_sub hcg hcg'
      have hdiff_mem : unip (p ^ n) ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) ∈ H :=
        (hk_spec _).mpr hdiff_dvd
      have hdiag_eq : (c * g * c⁻¹).diag = (c * g' * c⁻¹).diag := by
        rw [conj_diag, conj_diag]
        exact hg'_diag.symm
      have hprod_conj : unip (p ^ n) ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) *
          (c * g' * c⁻¹) = c * g * c⁻¹ := by
        apply upperTri_ext
        · change 1 * (c * g' * c⁻¹).diag = (c * g * c⁻¹).diag
          rw [one_mul, hdiag_eq]
        · change ((1 : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (c * g' * c⁻¹).entry +
            ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) = (c * g * c⁻¹).entry
          simp only [Units.val_one]
          ring
      have hprod : unip (p ^ n) ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) * g' = g := by
        set w := unip (p ^ n) ((c * g * c⁻¹).entry - (c * g' * c⁻¹).entry) with hw
        have h1 : c * (w * g') * c⁻¹ = c * g * c⁻¹ := by
          calc c * (w * g') * c⁻¹ = (c * w * c⁻¹) * (c * g' * c⁻¹) := by group
            _ = w * (c * g' * c⁻¹) := by rw [hw, hcunip]
            _ = c * g * c⁻¹ := hprod_conj
        have h2 : c⁻¹ * (c * (w * g') * c⁻¹) * c = c⁻¹ * (c * g * c⁻¹) * c := by rw [h1]
        simpa [mul_assoc] using h2
      rw [← hprod]
      exact H.mul_mem hdiff_mem hg'_mem
    · exact hfwd g
  refine ⟨k, ⟨hk_le, u, ?_⟩, ?_⟩
  · rw [← hc]; exact hmem_iff
  rintro k' ⟨hk'_le, u', hu'⟩
  refine unique_unip_dvd hp hk'_le hk_le (fun b => ?_)
  have h1 := hu' (unip (p ^ n) b)
  rw [unip_conj_unip] at h1
  exact h1.trans (hk_spec b)

private lemma part3 {p n : ℕ} (hp : Nat.Prime p) (hn : 1 ≤ n) :
    (∀ k : ℕ, k ≤ n →
      (∀ a : (ZMod (p ^ n))ˣ, ⟨a, 0⟩ ∈ canonicalSubgroup p n k) ∧
      (∀ a : (ZMod (p ^ n))ˣ, ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a) ∧
      Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1)) ∧
    ((∃ b : ZMod (p ^ n), b ≠ 0 ∧ unip (p ^ n) b ∈ canonicalSubgroup p n (n - 1)) ∧
      Nat.card (canonicalSubgroup p n (n - 1)) = p ^ n * (p - 1)) := by
  have hdiag : ∀ k : ℕ, ∀ a : (ZMod (p ^ n))ˣ,
      (⟨a, 0⟩ : UpperTri (p ^ n)) ∈ canonicalSubgroup p n k := fun _ _ => dvd_zero _
  have hsurj : ∀ k : ℕ, ∀ a : (ZMod (p ^ n))ˣ,
      ∃ g ∈ canonicalSubgroup p n k, diagProj (p ^ n) g = a :=
    fun k a => ⟨⟨a, 0⟩, hdiag k a, rfl⟩
  have hcard : ∀ k : ℕ, k ≤ n →
      Nat.card (canonicalSubgroup p n k) = p ^ (2 * n - k - 1) * (p - 1) :=
    fun k hk => card_of_surj hp hn (canonicalSubgroup p n k) (hsurj k) hk (fun _ => Iff.rfl)
  refine ⟨fun k hk => ⟨hdiag k, hsurj k, hcard k hk⟩, ?_, ?_⟩
  · refine ⟨((p ^ (n - 1) : ℕ) : ZMod (p ^ n)), ?_, dvd_rfl⟩
    have hpn : 0 < p ^ n := Nat.pow_pos hp.pos
    have : NeZero (p ^ n) := ⟨hpn.ne'⟩
    intro h0
    have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hval : (((p ^ (n - 1) : ℕ) : ZMod (p ^ n))).val = p ^ (n - 1) :=
      ZMod.val_natCast_of_lt hlt
    rw [h0, ZMod.val_zero] at hval
    exact (Nat.pow_pos hp.pos).ne' hval.symm
  · rw [hcard (n - 1) (Nat.sub_le n 1)]
    congr 2
    omega

private lemma part4 :
    (∀ a : (ZMod (2 ^ 2))ˣ, ∃ g ∈ twistedSubgroup2, diagProj (2 ^ 2) g = a) ∧
    Nat.card twistedSubgroup2 = 2 ∧
    ∀ (k : ℕ), k ≤ 2 → ∀ (c : UpperTri (2 ^ 2)),
      ¬ (∀ g : UpperTri (2 ^ 2),
        c * g * c⁻¹ ∈ canonicalSubgroup 2 2 k ↔ g ∈ twistedSubgroup2) := by
  have hunits : ∀ a : (ZMod (2 ^ 2))ˣ, a = 1 ∨ a = -1 := by decide
  have hne : (-1 : (ZMod (2 ^ 2))ˣ) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro a
    rcases hunits a with rfl | rfl
    · exact ⟨⟨1, 0⟩, Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨⟨-1, 1⟩, Or.inr ⟨rfl, rfl⟩, rfl⟩
  · let e : twistedSubgroup2 ≃ Bool :=
      { toFun := fun g => if g.1.diag = 1 then false else true
        invFun := fun b => if b then ⟨⟨-1, 1⟩, Or.inr ⟨rfl, rfl⟩⟩ else ⟨⟨1, 0⟩, Or.inl ⟨rfl, rfl⟩⟩
        left_inv := fun x => by
          obtain ⟨⟨a, b⟩, h⟩ := x
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change a = 1 at h1
            change b = 0 at h2
            subst h1 h2
            simp
          · change a = -1 at h1
            change b = 1 at h2
            subst h1 h2
            simp [hne]
        right_inv := fun b => by
          cases b
          · simp
          · simp [hne] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  · intro k hk c hiff
    have hle : k ≤ 1 ∨ k = 2 := by omega
    rcases hle with hk1 | rfl
    · have hcan : c * unip (2 ^ 2) 2 * c⁻¹ ∈ canonicalSubgroup 2 2 k := by
        change ((2 ^ k : ℕ) : ZMod (2 ^ 2)) ∣ (c * unip (2 ^ 2) 2 * c⁻¹).entry
        rw [conj_entry]
        change ((2 ^ k : ℕ) : ZMod (2 ^ 2)) ∣ (c.diag : ZMod (2 ^ 2)) * 2 +
          (1 - ((1 : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2))) * c.entry
        simp only [Units.val_one, sub_self, zero_mul, add_zero]
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl
        · simp
        · exact ⟨c.diag, by push_cast; ring⟩
      rw [hiff] at hcan
      have h1 : ¬ ((unip (2 ^ 2) 2).entry = 0) := by decide
      have h2 : ¬ ((unip (2 ^ 2) 2).entry = 1) := by decide
      rcases hcan with ⟨_, h⟩ | ⟨_, h⟩
      · exact h1 h
      · exact h2 h
    · have hmem : (⟨-1, 1⟩ : UpperTri (2 ^ 2)) ∈ twistedSubgroup2 := Or.inr ⟨rfl, rfl⟩
      have hcan : c * ⟨-1, 1⟩ * c⁻¹ ∈ canonicalSubgroup 2 2 2 := (hiff _).mpr hmem
      have hzero : (c * ⟨-1, 1⟩ * c⁻¹).entry = 0 := by
        obtain ⟨q, hq⟩ := hcan
        have hcast : ((2 ^ 2 : ℕ) : ZMod (2 ^ 2)) = 0 := by decide
        rw [hcast, zero_mul] at hq
        exact hq
      rw [conj_entry] at hzero
      change (c.diag : ZMod (2 ^ 2)) * 1 + (1 - ((-1 : (ZMod (2 ^ 2))ˣ) : ZMod (2 ^ 2))) * c.entry
        = 0 at hzero
      rcases hunits c.diag with h | h
      · rw [h] at hzero
        simp only [Units.val_one, Units.val_neg] at hzero
        have hbad : ∀ x : ZMod (2 ^ 2), (1 : ZMod (2 ^ 2)) * 1 + (1 - -1) * x ≠ 0 := by decide
        exact hbad _ hzero
      · rw [h] at hzero
        simp only [Units.val_one, Units.val_neg] at hzero
        have hbad : ∀ x : ZMod (2 ^ 2), (-1 : ZMod (2 ^ 2)) * 1 + (1 - -1) * x ≠ 0 := by decide
        exact hbad _ hzero

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_444229.main :=
  ⟨fun _ _ hp hn H hsurj => OMA.Helpers.part1 hp hn H hsurj,
   fun _ _ hp hp2 _ H hsurj => OMA.Helpers.part2 hp hp2 H hsurj,
   fun _ _ hp hn => OMA.Helpers.part3 hp hn,
   OMA.Helpers.part4⟩

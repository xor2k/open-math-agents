import OMAStatements.S_mo_123357
import Mathlib

open OMA.S_mo_123357

open OreLocalization

theorem OMA.solution : type_of% @OMA.S_mo_123357.main := by
  intro A _ S _ d e hdd hleib heS hdS
  have hdsm : ∀ (t : A), t ∈ S → ∀ a, d (t * a) = t * d a := by
    intro t ht a
    rw [hleib, hdS t ht, heS t ht, zero_mul, zero_add]
  have hDwd : ∀ (r : A) (t : A) (s : S) (ht : t * (s : A) ∈ S),
      d r /ₒ s = d (t • r) /ₒ ⟨t * s, ht⟩ := by
    intro r t s ht
    have h1 : d t * (s : A) = 0 * (s : A) := by
      have h := hdS _ ht
      rw [hleib, hdS s s.2, mul_zero, add_zero] at h
      rw [h, zero_mul]
    obtain ⟨s', hs'⟩ := ore_right_cancel (S := S) _ _ s h1
    rw [mul_zero] at hs'
    have het : e t * (s : A) = t * s := by
      have h := heS _ ht
      rwa [map_mul, heS s s.2] at h
    have hm : ((s' : A) * e t) * (s : A) ∈ S := by
      rw [mul_assoc, het]
      exact S.mul_mem s'.2 ht
    have hm2 : (s' : A) * ((⟨t * s, ht⟩ : S) : A) ∈ S := S.mul_mem s'.2 ht
    rw [OreLocalization.expand (d r) s _ hm,
      OreLocalization.expand (d (t • r)) ⟨t * s, ht⟩ _ hm2]
    congr 1
    · simp only [smul_eq_mul]
      rw [hleib t r, mul_add, ← mul_assoc (s' : A) (d t), hs', zero_mul, zero_add, mul_assoc]
    · apply Subtype.ext
      simp only
      rw [mul_assoc, het]
  have hEwd : ∀ (r : A) (t : A) (s : S) (ht : t * (s : A) ∈ S),
      e r /ₒ s = e (t • r) /ₒ ⟨t * s, ht⟩ := by
    intro r t s ht
    have het : e t * (s : A) = t * s := by
      have h := heS _ ht
      rwa [map_mul, heS s s.2] at h
    have hm : e t * (s : A) ∈ S := by rw [het]; exact ht
    rw [OreLocalization.expand (e r) s _ hm]
    congr 1
    · simp only [smul_eq_mul, map_mul]
    · exact Subtype.ext het
  set D0 : OreLocalization S A → OreLocalization S A :=
    liftExpand (fun a s => d a /ₒ s) hDwd with hD0
  set E0 : OreLocalization S A → OreLocalization S A :=
    liftExpand (fun a s => e a /ₒ s) hEwd with hE0
  have hD : ∀ (a : A) (s : S), D0 (a /ₒ s) = d a /ₒ s := fun a s => rfl
  have hE : ∀ (a : A) (s : S), E0 (a /ₒ s) = e a /ₒ s := fun a s => rfl
  have ind : ∀ x : OreLocalization S A, ∃ (a : A) (s : S), x = a /ₒ s := by
    intro x
    induction x using OreLocalization.ind with
    | _ r s => exact ⟨r, s, rfl⟩
  have hDadd : ∀ x y, D0 (x + y) = D0 x + D0 y := by
    intro x y
    obtain ⟨r, s, rfl⟩ := ind x
    obtain ⟨r', s', rfl⟩ := ind y
    obtain ⟨sb, rb, hsb, hsbm⟩ : ∃ (sb : S) (rb : A), (sb : A) * s = rb * s' ∧ (sb : A) * s ∈ S :=
      ⟨oreDenom (s : A) s', oreNum (s : A) s', ore_eq _ _, S.mul_mem (oreDenom _ _).2 s.2⟩
    have h1 : d rb * (s' : A) = 0 * (s' : A) := by
      have h := hdS _ hsbm
      rw [hsb, hleib, hdS s' s'.2, mul_zero, add_zero] at h
      rw [h, zero_mul]
    obtain ⟨u, hu⟩ := ore_right_cancel (S := S) _ _ s' h1
    rw [mul_zero] at hu
    have herb : e rb * (s' : A) = sb * s := by
      have h := heS _ hsbm
      rw [hsb, map_mul, heS s' s'.2] at h
      rw [h, hsb]
    have k1 : ((u * sb : S) : A) * (s : A) = ((u : A) * e rb) * (s' : A) := by
      rw [Submonoid.coe_mul, mul_assoc, mul_assoc, herb]
    have k0 : (sb : A) * (s : A) = rb * (s' : A) := hsb
    rw [OreLocalization.oreDiv_add_char s s' rb sb k0, hD, hD, hD,
      OreLocalization.oreDiv_add_char s s' ((u : A) * e rb) (u * sb) k1]
    have hm : (u : A) * ((sb * ⟨(s : A), s.2⟩ : S) : A) ∈ S := S.mul_mem u.2 (sb * _).2
    rw [OreLocalization.expand (d (sb • r + rb • r')) _ _ hm]
    congr 1
    · simp only [Submonoid.smul_def, smul_eq_mul, Submonoid.coe_mul]
      rw [map_add, hdsm sb sb.2, hleib rb r', mul_add, mul_add,
        ← mul_assoc (u : A) (d rb), hu, zero_mul, zero_add]
      simp only [mul_assoc]
    · apply Subtype.ext
      simp only [Submonoid.coe_mul]
      rw [mul_assoc]
  have hDmul : ∀ x y, D0 (x * y) = D0 x * y + E0 x * D0 y := by
    intro x y
    obtain ⟨r₁, s₁, rfl⟩ := ind x
    obtain ⟨r₂, s₂, rfl⟩ := ind y
    obtain ⟨u, v, huv⟩ : ∃ (u : S) (v : A), (u : A) * r₁ = v * s₂ :=
      ⟨oreDenom r₁ s₂, oreNum r₁ s₂, ore_eq _ _⟩
    have k1 : (u : A) * d r₁ = d v * s₂ := by
      have h := congrArg d huv
      rwa [hdsm u u.2, hleib, hdS s₂ s₂.2, mul_zero, add_zero] at h
    have k2 : (u : A) * e r₁ = e v * s₂ := by
      have h := congrArg e huv
      rwa [map_mul, map_mul, heS u u.2, heS s₂ s₂.2] at h
    rw [OreLocalization.oreDiv_mul_char r₁ r₂ s₁ s₂ v u huv, hD, hD, hD, hE,
      OreLocalization.oreDiv_mul_char (d r₁) r₂ s₁ s₂ (d v) u k1,
      OreLocalization.oreDiv_mul_char (e r₁) (d r₂) s₁ s₂ (e v) u k2,
      hleib, OreLocalization.add_oreDiv]
  have hEadd : ∀ x y, E0 (x + y) = E0 x + E0 y := by
    intro x y
    obtain ⟨r, s, rfl⟩ := ind x
    obtain ⟨r', s', rfl⟩ := ind y
    obtain ⟨sb, rb, hsb, hsbm⟩ : ∃ (sb : S) (rb : A), (sb : A) * s = rb * s' ∧ (sb : A) * s ∈ S :=
      ⟨oreDenom (s : A) s', oreNum (s : A) s', ore_eq _ _, S.mul_mem (oreDenom _ _).2 s.2⟩
    have k0 : (sb : A) * (s : A) = rb * (s' : A) := hsb
    have k1 : (sb : A) * (s : A) = e rb * (s' : A) := by
      have h := heS _ hsbm
      rw [hsb, map_mul, heS s' s'.2] at h
      rw [h, hsb]
    rw [OreLocalization.oreDiv_add_char s s' rb sb k0, hE, hE, hE,
      OreLocalization.oreDiv_add_char s s' (e rb) sb k1]
    congr 1
    simp only [Submonoid.smul_def, smul_eq_mul, map_add, map_mul, heS sb sb.2]
  have hEmul : ∀ x y, E0 (x * y) = E0 x * E0 y := by
    intro x y
    obtain ⟨r₁, s₁, rfl⟩ := ind x
    obtain ⟨r₂, s₂, rfl⟩ := ind y
    obtain ⟨u, v, huv⟩ : ∃ (u : S) (v : A), (u : A) * r₁ = v * s₂ :=
      ⟨oreDenom r₁ s₂, oreNum r₁ s₂, ore_eq _ _⟩
    have k2 : (u : A) * e r₁ = e v * s₂ := by
      have h := congrArg e huv
      rwa [map_mul, map_mul, heS u u.2, heS s₂ s₂.2] at h
    rw [OreLocalization.oreDiv_mul_char r₁ r₂ s₁ s₂ v u huv, hE, hE, hE,
      OreLocalization.oreDiv_mul_char (e r₁) (e r₂) s₁ s₂ (e v) u k2, map_mul]
  have hE1 : E0 1 = 1 := by
    rw [OreLocalization.one_def, hE, map_one]
  have hE00 : E0 0 = 0 := by
    have h := hE 0 1
    rwa [map_zero, OreLocalization.zero_oreDiv] at h
  let D : OreLocalization S A →+ OreLocalization S A := AddMonoidHom.mk' D0 hDadd
  let E : OreLocalization S A →+* OreLocalization S A :=
    { toFun := E0, map_one' := hE1, map_mul' := hEmul, map_zero' := hE00, map_add' := hEadd }
  have hcyc : ∀ (z : A) (s : S), d z = 0 → D (z /ₒ s) = 0 := by
    intro z s hz
    show D0 (z /ₒ s) = 0
    rw [hD, hz, OreLocalization.zero_oreDiv]
  refine ⟨D, E, hD, hE, ?_, hDmul, ?_, ?_⟩
  · intro x
    obtain ⟨a, s, rfl⟩ := ind x
    show D0 (D0 (a /ₒ s)) = 0
    rw [hD, hD, hdd, OreLocalization.zero_oreDiv]
  · intro x
    constructor
    · intro hx
      obtain ⟨a, s, rfl⟩ := ind x
      change D0 (a /ₒ s) = 0 at hx
      rw [hD, ← OreLocalization.zero_oreDiv s, OreLocalization.oreDiv_eq_iff] at hx
      obtain ⟨u, v, h1, h2⟩ := hx
      rw [smul_zero, smul_eq_mul] at h1
      obtain ⟨w, hw⟩ := ore_right_cancel (S := S) _ _ s h2
      have ht : ((w * u : S) : A) * d a = 0 := by
        rw [Submonoid.coe_mul, hw, mul_assoc, ← h1, mul_zero]
      have hm : ((w * u : S) : A) * (s : A) ∈ S := S.mul_mem (w * u).2 s.2
      refine ⟨((w * u : S) : A) * a, ⟨_, hm⟩, ?_, ?_⟩
      · rw [hdsm _ (w * u).2, ht]
      · exact OreLocalization.expand a s _ hm
    · rintro ⟨z, s, hz, rfl⟩
      exact hcyc z s hz
  · intro z s hz
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨c, t, rfl⟩ := ind w
      change D0 (c /ₒ t) = z /ₒ s at hw
      rw [hD, eq_comm, OreLocalization.oreDiv_eq_iff] at hw
      obtain ⟨u, v, h1, h2⟩ := hw
      rw [Submonoid.smul_def, smul_eq_mul, smul_eq_mul] at h1
      refine ⟨v, (u : A) * c, ?_, ?_⟩
      · rw [← h2]
        exact S.mul_mem u.2 t.2
      · rw [hdsm u u.2, h1]
    · rintro ⟨t, c, hm, h⟩
      refine ⟨c /ₒ ⟨t * s, hm⟩, ?_⟩
      show D0 (c /ₒ ⟨t * s, hm⟩) = z /ₒ s
      rw [hD, ← h, OreLocalization.expand z s t hm]
      rfl

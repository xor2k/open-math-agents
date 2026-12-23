import OMAStatements.S_mo_59017
import Mathlib.Tactic.Abel

namespace OMA.S_mo_59017_Aux

open OMA.S_mo_59017

section Helpers

variable {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [DistribMulAction Γ V]

private lemma smul_neg' (g : Γ) (v : V) : g • (-v) = -(g • v) :=
  eq_neg_of_add_eq_zero_left (by rw [← smul_add, neg_add_cancel, smul_zero])

private lemma smul_sub' (g : Γ) (v₁ v₂ : V) : g • (v₁ - v₂) = g • v₁ - g • v₂ := by
  rw [sub_eq_add_neg, smul_add, smul_neg', ← sub_eq_add_neg]

private lemma d1_d0 (v : V) (g h : Γ) : d1 (d0 v) g h = 0 := by
  simp only [d1, d0, smul_sub', mul_smul]
  abel

private lemma d2_d1 (u : Γ → V) (g h k : Γ) : d2 (d1 u) g h k = 0 := by
  simp only [d2, d1, smul_add, smul_sub', mul_smul, mul_assoc]
  abel

private lemma isZ1c_d0c {J : Type*} (P : J → Subgroup Γ) (v : V) :
    IsZ1c P (d0c (Γ := Γ) J v) := by
  refine ⟨fun g h => d1_d0 v g h, fun j p => ?_⟩
  simp only [d1c, d0c, d0]
  abel

private lemma isZ2c_d1c {J : Type*} (P : J → Subgroup Γ) (x : (Γ → V) × (J → V)) :
    IsZ2c P (d1c P x) := by
  refine ⟨fun g h k => d2_d1 x.1 g h k, fun j p q => ?_⟩
  change d1 x.1 p.1 q.1 -
    (p.1 • (x.1 q.1 - (q.1 • x.2 j - x.2 j)) -
     (x.1 (p.1 * q.1) - ((p.1 * q.1) • x.2 j - x.2 j)) +
     (x.1 p.1 - (p.1 • x.2 j - x.2 j))) = 0
  simp only [d1, smul_sub', mul_smul]
  abel

end Helpers

section PairingHelpers

variable {Γ : Type*} [Group Γ]
variable {V : Type*} [AddCommGroup V] [DistribMulAction Γ V]
variable {W : Type*} [AddCommGroup W] [DistribMulAction Γ W]
variable {U : Type*} [AddCommGroup U] [DistribMulAction Γ U]

private lemma map_zero_left (B : EquivPairing Γ V W U) (w : W) : B.toFun 0 w = 0 := by
  have h := B.map_add_left 0 0 w
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma map_neg_left (B : EquivPairing Γ V W U) (v : V) (w : W) :
    B.toFun (-v) w = -B.toFun v w :=
  eq_neg_of_add_eq_zero_left (by rw [← B.map_add_left, neg_add_cancel, map_zero_left])

private lemma map_sub_left (B : EquivPairing Γ V W U) (v₁ v₂ : V) (w : W) :
    B.toFun (v₁ - v₂) w = B.toFun v₁ w - B.toFun v₂ w := by
  rw [sub_eq_add_neg, B.map_add_left, map_neg_left, ← sub_eq_add_neg]

private lemma map_zero_right (B : EquivPairing Γ V W U) (v : V) : B.toFun v 0 = 0 := by
  have h := B.map_add_right v 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma map_neg_right (B : EquivPairing Γ V W U) (v : V) (w : W) :
    B.toFun v (-w) = -B.toFun v w :=
  eq_neg_of_add_eq_zero_left (by rw [← B.map_add_right, neg_add_cancel, map_zero_right])

private lemma map_sub_right (B : EquivPairing Γ V W U) (v : V) (w₁ w₂ : W) :
    B.toFun v (w₁ - w₂) = B.toFun v w₁ - B.toFun v w₂ := by
  rw [sub_eq_add_neg, B.map_add_right, map_neg_right, ← sub_eq_add_neg]

private lemma isZ1_mul {u : Γ → V} (hu : IsZ1 u) (g h : Γ) :
    u (g * h) = g • u h + u g := by
  have h0 := hu g h
  unfold d1 at h0
  calc
    u (g * h) = g • u h + u g - (g • u h - u (g * h) + u g) := by abel
    _ = g • u h + u g := by rw [h0, sub_zero]

private lemma cup1_isZ2 (B : EquivPairing Γ V W U) {u₁ : Γ → V} {u₂ : Γ → W}
    (h1 : IsZ1 u₁) (h2 : IsZ1 u₂) : IsZ2 (cup1 B u₁ u₂) := by
  intro g h k
  unfold d2 cup1
  rw [isZ1_mul h1 g h, isZ1_mul h2 h k]
  rw [← B.map_smul, smul_add, mul_smul]
  rw [B.map_add_left, B.map_add_right]
  abel

private lemma cup1c_isZ2c {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    {x : (Γ → V) × (J → V)} {u₂ : Γ → W}
    (hx : IsZ1c P x) (h2 : IsZ1 u₂) : IsZ2c P (cup1c P B x u₂) := by
  refine ⟨cup1_isZ2 B hx.1 h2, fun j p q => ?_⟩
  have hxp : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
  change B.toFun (x.1 p.1) (p.1 • u₂ q.1) -
    (p.1 • B.toFun (x.2 j) (u₂ q.1) - B.toFun (x.2 j) (u₂ (p.1 * q.1)) +
     B.toFun (x.2 j) (u₂ p.1)) = 0
  rw [hxp, isZ1_mul h2 p.1 q.1, map_sub_left, B.map_smul, B.map_add_right]
  abel

private lemma cup1c_isB2c_of_isB1c {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    {x : (Γ → V) × (J → V)} {u₂ : Γ → W}
    (hx : IsB1c x) (h2 : IsZ1 u₂) : IsB2c P (cup1c P B x u₂) := by
  rcases hx with ⟨v, hv1, hv2⟩
  refine ⟨(fun g => B.toFun v (u₂ g), fun _ => 0), fun g h => ?_, fun j p => ?_⟩
  · change B.toFun (x.1 g) (g • u₂ h) =
      g • B.toFun v (u₂ h) - B.toFun v (u₂ (g * h)) + B.toFun v (u₂ g)
    rw [hv1 g]
    change B.toFun (g • v - v) (g • u₂ h) = _
    rw [isZ1_mul h2 g h, map_sub_left, B.map_smul, B.map_add_right]
    abel
  · change B.toFun (x.2 j) (u₂ p.1) = B.toFun v (u₂ p.1) - (p.1 • (0 : U) - 0)
    rw [hv2 j, smul_zero, sub_zero, sub_zero]
    rfl

private lemma cup1c_isB2c_of_isB1 {J : Type*} (P : J → Subgroup Γ) (B : EquivPairing Γ V W U)
    {x : (Γ → V) × (J → V)} {u₂ : Γ → W}
    (hx : IsZ1c P x) (h2 : IsB1 u₂) : IsB2c P (cup1c P B x u₂) := by
  rcases h2 with ⟨w, hw⟩
  refine ⟨(fun g => -B.toFun (x.1 g) (g • w), fun j => -B.toFun (x.2 j) w),
    fun g h => ?_, fun j p => ?_⟩
  · change B.toFun (x.1 g) (g • u₂ h) =
      g • (-B.toFun (x.1 h) (h • w)) - (-B.toFun (x.1 (g * h)) ((g * h) • w)) +
      (-B.toFun (x.1 g) (g • w))
    rw [hw h]
    change B.toFun (x.1 g) (g • (h • w - w)) = _
    rw [isZ1_mul hx.1 g h, smul_sub', smul_neg', ← B.map_smul, mul_smul]
    rw [B.map_add_left, map_sub_right]
    abel
  · have hxp : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
    change B.toFun (x.2 j) (u₂ p.1) =
      -B.toFun (x.1 p.1) (p.1 • w) - (p.1 • (-B.toFun (x.2 j) w) - (-B.toFun (x.2 j) w))
    rw [hw p.1, hxp]
    change B.toFun (x.2 j) (p.1 • w - w) = _
    rw [map_sub_left, map_sub_right, smul_neg', B.map_smul]
    abel

end PairingHelpers

end OMA.S_mo_59017_Aux

theorem OMA.solution : type_of% @OMA.S_mo_59017.main := by
  open OMA.S_mo_59017 OMA.S_mo_59017_Aux in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ J P V _ _
    exact ⟨d1_d0, d2_d1, isZ1c_d0c P, isZ2c_d1c P⟩
  · intro Γ _ J P V _ _ c hc
    refine ⟨⟨fun g h => ?_, fun j p => ?_⟩, ?_⟩
    · change g • (0 : V) - 0 + 0 = 0
      rw [smul_zero]
      abel
    · change (0 : V) - (p.1 • c j - c j) = 0
      rw [hc j p]
      abel
    · constructor
      · rintro ⟨v, h1, h2⟩
        refine ⟨v, fun g => ?_, h2⟩
        have hg := h1 g
        change (0 : V) = g • v - v at hg
        exact sub_eq_zero.mp hg.symm
      · rintro ⟨v, h1, h2⟩
        refine ⟨v, fun g => ?_, h2⟩
        change (0 : V) = g • v - v
        rw [h1 g, sub_self]
  · intro Γ _ J P V _ _ x hx
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨fun j => x.2 j - v, fun j p => ?_, ⟨v, hv, fun j => ?_⟩⟩
      · have hxp : x.1 p.1 = p.1 • x.2 j - x.2 j := sub_eq_zero.mp (hx.2 j p)
        have hvp : x.1 p.1 = p.1 • v - v := hv p.1
        apply sub_eq_zero.mp
        rw [smul_sub']
        calc
          p.1 • x.2 j - p.1 • v - (x.2 j - v)
              = (p.1 • x.2 j - x.2 j) - (p.1 • v - v) := by abel
          _ = x.1 p.1 - x.1 p.1 := by rw [← hxp, ← hvp]
          _ = 0 := sub_self _
      · change x.2 j - (x.2 j - v) = v
        abel
    · rintro ⟨c, _, v, hv, _⟩
      exact ⟨v, hv⟩
  · intro Γ _ J P V _ _ u hu
    constructor
    · rintro ⟨v, _, h2⟩
      exact ⟨hu, fun j => ⟨v j, fun p => sub_eq_zero.mp (h2 j p)⟩⟩
    · rintro ⟨_, hp⟩
      choose v hv using hp
      exact ⟨v, hu, fun j p => sub_eq_zero.mpr (hv j p)⟩
  · intro Γ _ J P V _ _
    refine ⟨?_, ?_⟩
    · intro α hα
      refine ⟨⟨fun g h k => ?_, fun j p q => ?_⟩, ?_⟩
      · change g • (0 : V) - 0 + 0 - 0 = 0
        rw [smul_zero]
        abel
      · change (0 : V) - (p.1 • α j q - α j (p * q) + α j p) = 0
        rw [hα j p q, sub_zero]
      · constructor
        · rintro ⟨⟨u, w⟩, h1, h2⟩
          refine ⟨u, fun g h => (h1 g h).symm, fun j => ⟨w j, fun p => ?_⟩⟩
          have hp := h2 j p
          change α j p = u p.1 - (p.1 • w j - w j) at hp
          rw [hp]
          abel
        · rintro ⟨u, hu, hp⟩
          choose w hw using hp
          refine ⟨(u, w), fun g h => (hu g h).symm, fun j p => ?_⟩
          change α j p = u p.1 - (p.1 • w j - w j)
          rw [← hw j p]
          abel
    · intro y hy
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨fun j p => y.2 j p - u p.1, fun j p q => ?_, ?_⟩
        · have hy2 : y.1 p.1 q.1 = p.1 • y.2 j q - y.2 j (p * q) + y.2 j p :=
            sub_eq_zero.mp (hy.2 j p q)
          have hu2 : y.1 p.1 q.1 = p.1 • u q.1 - u (p.1 * q.1) + u p.1 := hu p.1 q.1
          change p.1 • (y.2 j q - u q.1) - (y.2 j (p * q) - u (p.1 * q.1)) +
            (y.2 j p - u p.1) = 0
          rw [smul_sub']
          calc
            p.1 • y.2 j q - p.1 • u q.1 - (y.2 j (p * q) - u (p.1 * q.1)) + (y.2 j p - u p.1)
                = (p.1 • y.2 j q - y.2 j (p * q) + y.2 j p) -
                  (p.1 • u q.1 - u (p.1 * q.1) + u p.1) := by abel
            _ = y.1 p.1 q.1 - y.1 p.1 q.1 := by rw [← hy2, ← hu2]
            _ = 0 := sub_self _
        · refine ⟨(u, fun _ => 0), hu, fun j p => ?_⟩
          change y.2 j p - (y.2 j p - u p.1) = u p.1 - (p.1 • (0 : V) - 0)
          rw [smul_zero]
          abel
      · rintro ⟨α, _, x, hx1, _⟩
        exact ⟨x.1, hx1⟩
  · intro Γ _ J _ j₁ j₂ hne P V _ _ v₀ hv₀ htriv
    refine ⟨(fun _ => 0, fun j => if j = j₁ then v₀ else 0), ?_, ?_, ?_⟩
    · refine ⟨fun g h => ?_, fun j p => ?_⟩
      · change g • (0 : V) - 0 + 0 = 0
        rw [htriv]
        abel
      · change (0 : V) - (p.1 • (if j = j₁ then v₀ else 0) - (if j = j₁ then v₀ else 0)) = 0
        rw [htriv]
        abel
    · rintro ⟨v, _, hv⟩
      have h1 := hv j₁
      have h2 := hv j₂
      simp only [d0c, if_pos rfl, if_neg hne.symm] at h1 h2
      exact hv₀ (h1.trans h2.symm)
    · refine ⟨0, fun g => ?_⟩
      change (0 : V) = g • (0 : V) - 0
      rw [htriv, sub_self]
  · intro Γ _ J P V _ _ W _ _ U _ _ B x u₂
    exact ⟨cup1_isZ2 B, cup1c_isZ2c P B, cup1c_isB2c_of_isB1c P B, cup1c_isB2c_of_isB1 P B⟩

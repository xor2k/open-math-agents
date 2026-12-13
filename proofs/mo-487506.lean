import OMAStatements.S_mo_487506
import Mathlib.Algebra.Group.Hom.Basic

namespace OMA.S_mo_487506

private theorem conj_one {H G : Type} [Group H] [Group G] (φ : H →* G) :
    conjHom 1 φ = φ := by
  apply MonoidHom.ext
  intro h
  change 1 * φ h * (1 : G)⁻¹ = φ h
  rw [one_mul, inv_one, mul_one]

private theorem conj_mul {H G : Type} [Group H] [Group G]
    (g₁ g₂ : G) (φ : H →* G) :
    conjHom (g₁ * g₂) φ = conjHom g₁ (conjHom g₂ φ) := by
  apply MonoidHom.ext
  intro h
  change g₁ * g₂ * φ h * (g₁ * g₂)⁻¹ =
    g₁ * (g₂ * φ h * g₂⁻¹) * g₁⁻¹
  simp only [mul_inv_rev, mul_assoc]

private theorem nat_iff_conj {H G : Type} [Group H] [Group G]
    (φ₁ φ₂ : H →* G) (g : G) :
    isNatIsoBH φ₁ φ₂ g ↔ conjHom g φ₁ = φ₂ := by
  constructor
  · intro hn
    apply MonoidHom.ext
    intro h
    change g * φ₁ h * g⁻¹ = φ₂ h
    exact mul_inv_eq_iff_eq_mul.mpr (hn h)
  · intro he h
    apply mul_inv_eq_iff_eq_mul.mp
    change conjHom g φ₁ h = φ₂ h
    rw [he]

private theorem nat_comp {H G : Type} [Group H] [Group G]
    {φ₁ φ₂ φ₃ : H →* G} {g₁ g₂ : G}
    (h₁ : isNatIsoBH φ₁ φ₂ g₁) (h₂ : isNatIsoBH φ₂ φ₃ g₂) :
    isNatIsoBH φ₁ φ₃ (g₂ * g₁) := by
  intro h
  change (g₂ * g₁) * φ₁ h = φ₃ h * (g₂ * g₁)
  rw [mul_assoc g₂ g₁, h₁ h, ← mul_assoc g₂, h₂ h, mul_assoc]

end OMA.S_mo_487506

open OMA.S_mo_487506

theorem OMA.solution : type_of% @OMA.S_mo_487506.main := by
  constructor
  · intro H G _ _
    refine ⟨conj_one, conj_mul, nat_iff_conj, ?_, ?_, ?_⟩
    · intro φ h
      change 1 * φ h = φ h * 1
      rw [one_mul, mul_one]
    · intro φ₁ φ₂ φ₃ g₁ g₂ h₁ h₂
      exact nat_comp h₁ h₂
    · intro φ₁ φ₂ g hn h
      change g⁻¹ * φ₂ h = φ₁ h * g⁻¹
      symm
      apply mul_inv_eq_iff_eq_mul.mpr
      rw [mul_assoc, ← hn h, ← mul_assoc, inv_mul_cancel, one_mul]
  · intro Obj Mor idM comp id_comp H G _ _ resH resG res_id res_comp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro T g Φ hΦ U V f u h
      change resG V U u (resG U T f g * Φ U f h * (resG U T f g)⁻¹) =
        resG V T (comp V U T f u) g *
          Φ V (comp V U T f u) (resH V U u h) *
          (resG V T (comp V U T f u) g)⁻¹
      simp only [map_mul, map_inv, res_comp, hΦ U V f u h]
    · intro T Φ
      funext U f
      change conjHom (resG U T f 1) (Φ U f) = Φ U f
      rw [map_one, conj_one]
    · intro T g₁ g₂ Φ
      funext U f
      change conjHom (resG U T f (g₁ * g₂)) (Φ U f) =
        conjHom (resG U T f g₁) (conjHom (resG U T f g₂) (Φ U f))
      rw [map_mul, conj_mul]
    · intro T T' v g Φ
      funext U f
      change conjHom (resG U T (comp U T' T v f) g) (Φ U (comp U T' T v f)) =
        conjHom (resG U T' f (resG T' T v g)) (Φ U (comp U T' T v f))
      rw [res_comp]
    · intro T Φ₁ Φ₂
      have eval {η : ∀ U, Mor U T → G U}
          (hn : isPrestackMor2 comp resG T Φ₁ Φ₂ η) (U : Obj) (f : Mor U T) :
          resG U T f (η T (idM T)) = η U f := by
        simpa only [id_comp] using hn.1 T U (idM T) f
      refine ⟨?_, ?_, res_id T, fun η hn => eval hn⟩
      · intro g hg
        refine ⟨fun U V f u => res_comp V U T f u g, ?_⟩
        intro U f
        apply (nat_iff_conj _ _ _).mpr
        change presheafConj resG T g Φ₁ U f = Φ₂ U f
        rw [hg]
      · intro η hn
        funext U f
        change conjHom (resG U T f (η T (idM T))) (Φ₁ U f) = Φ₂ U f
        rw [eval hn U f]
        exact (nat_iff_conj _ _ _).mp (hn.2 U f)
    · intro T Φ₁ Φ₂ Φ₃ η₁ η₂ hn₁ hn₂
      constructor
      · intro U V f u
        change resG V U u (η₂ U f * η₁ U f) =
          η₂ V (comp V U T f u) * η₁ V (comp V U T f u)
        rw [map_mul, hn₂.1 U V f u, hn₁.1 U V f u]
      · intro U f
        exact nat_comp (hn₁.2 U f) (hn₂.2 U f)

import OMAStatements.S_mo_484750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484750.main := by
  intro R M N _ _ _ _ _ φ
  have hbij : ∀ f : M →ₗ[R] N,
      Function.Bijective f ↔ Subsingleton (LinearMap.ker f) ∧ Subsingleton (N ⧸ LinearMap.range f) :=
    fun f ↦ by
      constructor
      · rintro ⟨hinj, hsurj⟩
        refine ⟨⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (hinj (by rw [show f a = 0 from ha, show f b = 0 from hb]))⟩,
          ⟨fun x y ↦ ?_⟩⟩
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨a, ha⟩ := hsurj u
        obtain ⟨b, hb⟩ := hsurj v
        have hu0 : (Submodule.Quotient.mk u : N ⧸ LinearMap.range f) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, ha⟩
        have hv0 : (Submodule.Quotient.mk v : N ⧸ LinearMap.range f) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, hb⟩
        rw [hu0, hv0]
      · rintro ⟨hk, hc⟩
        refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
        · have hsub : a - b ∈ LinearMap.ker f := by
            change f (a - b) = 0; rw [map_sub, hab, sub_self]
          have h0 : (⟨a - b, hsub⟩ : LinearMap.ker f) = 0 := Subsingleton.elim _ _
          exact sub_eq_zero.mp (congrArg Subtype.val h0)
        · have h0 : (Submodule.Quotient.mk y : N ⧸ LinearMap.range f) = 0 := Subsingleton.elim _ _
          exact (Submodule.Quotient.mk_eq_zero _).mp h0
  refine ⟨hbij φ, fun P hP f hf ↦ (hbij f).mpr (hP f hf), ?_⟩
  constructor
  · intro hk
    exact ⟨fun a b ↦ congrArg Subtype.val
      (Subsingleton.elim (⟨a, rfl⟩ : LinearMap.ker (0 : M →ₗ[R] PUnit)) ⟨b, rfl⟩)⟩
  · intro hM
    exact ⟨fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (Subsingleton.elim a b)⟩

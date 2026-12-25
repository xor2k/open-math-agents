import OMAStatements.S_mo_22171

open OMA.S_mo_22171

namespace OMA.P22171

theorem torsion_rank_one (O C : Type) [CommRing O] [Field C] [Algebra O C]
    (hinj : Function.Injective (algebraMap O C)) (α : O) (hα : α ≠ 0) :
    Nonempty (Submodule.torsionBy O (C ⧸ LinearMap.range (Algebra.linearMap O C)) α ≃ₗ[O]
      (O ⧸ Ideal.span {α})) := by
  have hα' : algebraMap O C α ≠ 0 := fun h => hα (hinj (by rw [h, map_zero]))
  let N : Submodule O C := LinearMap.range (Algebra.linearMap O C)
  let φ : O →ₗ[O] (C ⧸ N) :=
    { toFun := fun r => Submodule.Quotient.mk ((algebraMap O C α)⁻¹ * algebraMap O C r)
      map_add' := fun r s => by rw [map_add, mul_add, Submodule.Quotient.mk_add]
      map_smul' := fun r s => by
        rw [smul_eq_mul, map_mul, RingHom.id_apply, ← Submodule.Quotient.mk_smul, Algebra.smul_def]
        congr 1
        ring }
  have hφ : ∀ r : O, φ r = Submodule.Quotient.mk ((algebraMap O C α)⁻¹ * algebraMap O C r) :=
    fun r => rfl
  have hker : LinearMap.ker φ = Ideal.span {α} := by
    ext r
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton, hφ, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hr
      obtain ⟨s, hs⟩ := LinearMap.mem_range.1 hr
      have hs' : algebraMap O C s = (algebraMap O C α)⁻¹ * algebraMap O C r := hs
      refine ⟨s, hinj ?_⟩
      rw [map_mul, hs', mul_inv_cancel_left₀ hα']
    · rintro ⟨s, rfl⟩
      refine LinearMap.mem_range.2 ⟨s, ?_⟩
      show algebraMap O C s = (algebraMap O C α)⁻¹ * algebraMap O C (α * s)
      rw [map_mul, inv_mul_cancel_left₀ hα']
  have hrange : LinearMap.range φ = Submodule.torsionBy O (C ⧸ N) α := by
    ext x
    rw [Submodule.mem_torsionBy_iff]
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := LinearMap.mem_range.1 hx
      rw [hφ, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Algebra.smul_def,
        mul_inv_cancel_left₀ hα']
      exact LinearMap.mem_range.2 ⟨r, rfl⟩
    · intro hx
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective N x
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨s, hs⟩ := LinearMap.mem_range.1 hx
      have hs' : algebraMap O C s = algebraMap O C α * c := by
        rw [← Algebra.smul_def]
        exact hs
      refine LinearMap.mem_range.2 ⟨s, ?_⟩
      rw [hφ, hs', inv_mul_cancel_left₀ hα']
  exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))).symm⟩

variable {O G A : Type} [CommRing O] [Group G] [AddCommGroup A] [Module O A] [DistribMulAction G A]
  [SMulCommClass G O A] (α : O)

theorem kummer_cocycle (a b : A) (ha : ∀ g : G, g • a = a) (hb : α • b = a) :
    (∀ g : G, α • (g • b - b) = 0) ∧ IsCocycle (fun g : G => g • b - b) := by
  constructor
  · intro g
    rw [smul_sub, ← smul_comm g α b, hb, ha g, sub_self]
  · intro g h
    show (g * h) • b - b = (g • b - b) + g • (h • b - b)
    rw [mul_smul, smul_sub]
    abel

theorem kummer_choice (a b b' : A) (hb : α • b = a) (hb' : α • b' = a) :
    ∃ c : A, α • c = 0 ∧ ∀ g : G, g • b' - b' = (g • b - b) + (g • c - c) := by
  refine ⟨b' - b, by rw [smul_sub, hb, hb', sub_self], fun g => ?_⟩
  rw [smul_sub]
  abel

theorem kummer_linear (r : O) (b b' : A) (g : G) :
    g • (r • b + b') - (r • b + b') = r • (g • b - b) + (g • b' - b') := by
  rw [smul_add, smul_comm g r b, smul_sub]
  abel

theorem kummer_injective (a b : A) (ha : ∀ g : G, g • a = a) (hb : α • b = a) :
    (∃ c : A, α • c = 0 ∧ ∀ g : G, g • b - b = g • c - c) ↔
      ∃ d : A, (∀ g : G, g • d = d) ∧ α • d = a := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨b - c, fun g => ?_, by rw [smul_sub, hb, hc, sub_zero]⟩
    have h' : g • b = b + (g • c - c) := by
      rw [← h g]
      abel
    rw [smul_sub, h']
    abel
  · rintro ⟨d, hd, hd'⟩
    refine ⟨b - d, by rw [smul_sub, hb, hd', sub_self], fun g => ?_⟩
    rw [smul_sub, hd g]
    abel

theorem kummer_exact (f : G → A) (hf : ∀ g : G, α • f g = 0) :
    (∃ b : A, ∀ g : G, f g = g • b - b) ↔
      ∃ a b : A, (∀ g : G, g • a = a) ∧ α • b = a ∧ ∀ g : G, f g = g • b - b := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨α • b, b, fun g => ?_, rfl, hb⟩
    have h := hf g
    rw [hb g, smul_sub] at h
    rw [smul_comm g α b]
    exact sub_eq_zero.1 h
  · rintro ⟨a, b, -, -, h⟩
    exact ⟨b, h⟩

theorem kummer_coker (hdiv : ∀ a : A, ∃ b : A, α • b = a) (φ : G → A) (hφ : IsCocycle φ)
    (hkill : ∃ e : A, ∀ g : G, α • φ g = g • e - e) :
    ∃ (f : G → A) (c : A), IsCocycle f ∧ (∀ g : G, α • f g = 0) ∧
      ∀ g : G, φ g = f g + (g • c - c) := by
  obtain ⟨e, he⟩ := hkill
  obtain ⟨e', he'⟩ := hdiv e
  refine ⟨fun g => φ g - (g • e' - e'), e', ?_, ?_, ?_⟩
  · intro g h
    show φ (g * h) - ((g * h) • e' - e') = φ g - (g • e' - e') + g • (φ h - (h • e' - e'))
    rw [hφ g h, mul_smul, smul_sub, smul_sub]
    abel
  · intro g
    show α • (φ g - (g • e' - e')) = 0
    rw [smul_sub, smul_sub, he g, ← smul_comm g α e', he', sub_self]
  · intro g
    show φ g = φ g - (g • e' - e') + (g • e' - e')
    abel

end OMA.P22171

open OMA.P22171

theorem OMA.solution : type_of% @OMA.S_mo_22171.main := by
  refine ⟨?_, ?_⟩
  · intro O C _ _ _ hinj α hα
    exact torsion_rank_one O C hinj α hα
  · intro O G A _ _ _ _ _ _ α
    exact ⟨kummer_cocycle α, kummer_choice α, kummer_linear, kummer_injective α, kummer_exact α,
      kummer_coker α⟩

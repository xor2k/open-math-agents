import OMAStatements.S_mo_124326
import Mathlib

namespace OMA.P124326
open OMA.S_mo_124326

theorem action_apply (K : Type) [Group K] (g : Actors K) (x : Points K) :
    action K g x = (g.1 * x.1, g.2 x.2) := rfl

theorem inj (K : Type) [Group K] : Function.Injective (action K) := by
  intro g h hgh
  have h1 : ∀ i, (g.1, g.2 i) = (h.1, h.2 i) := by
    intro i
    have := congrArg (fun p => p (1, i)) hgh
    simpa [action_apply] using this
  refine Prod.ext ?_ (Equiv.ext fun i => ?_)
  · exact (Prod.ext_iff.mp (h1 0)).1
  · exact (Prod.ext_iff.mp (h1 i)).2

theorem trans (K : Type) [Group K] : ∀ x y : Points K, ∃ g, action K g x = y := by
  intro x y
  refine ⟨(y.1 * x.1⁻¹, Equiv.swap x.2 y.2), ?_⟩
  rw [action_apply]
  ext <;> simp

theorem twoTrans4 : ∀ a b c d : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → a ≠ b → c ≠ d →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ a = c ∧ σ b = d := by
  decide

theorem oneTrans4 : ∀ c : Fin 4, c ≠ 0 → ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = c := by
  decide

theorem twoTrans (K : Type) [Group K] : hasTwoTransitiveSuborbit (action K) := by
  have stab : ∀ g : Actors K, action K g (1, 0) = (1, 0) ↔ g.1 = 1 ∧ g.2 0 = 0 := by
    intro g
    rw [action_apply]
    simp
  refine ⟨(1, 0), (1, 1), {x | x.1 = 1 ∧ x.2 ≠ 0}, by simp, by simp, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨σ, h0, h1'⟩ := oneTrans4 x.2 h2
      refine ⟨(1, σ), (stab _).2 ⟨rfl, h0⟩, ?_⟩
      rw [action_apply]; ext <;> simp [h1', h1]
    · rintro ⟨g, hg1, hg2⟩
      obtain ⟨hk, h0⟩ := (stab g).1 hg1
      subst hg2
      rw [action_apply]
      refine ⟨by simp [hk], ?_⟩
      intro h
      have : g.2 1 = g.2 0 := by simpa [h0] using h
      have := g.2.injective this
      exact absurd this (by decide)
  · refine ⟨(1, 2), ⟨rfl, show (2 : Fin 4) ≠ 0 by decide⟩, (1, 3), ⟨rfl, show (3 : Fin 4) ≠ 0 by decide⟩, ?_, ?_, ?_⟩ <;>
      simp [Prod.ext_iff]
  · rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ x' ⟨hx1', hx2'⟩ y' ⟨hy1', hy2'⟩ hxy hxy'
    obtain ⟨σ, h0, ha, hb⟩ := twoTrans4 x.2 y.2 x'.2 y'.2 hx2 hy2 hx2' hy2'
      (fun h => hxy (Prod.ext (hx1.trans hy1.symm) h)) (fun h => hxy' (Prod.ext (hx1'.trans hy1'.symm) h))
    refine ⟨(1, σ), (stab _).2 ⟨rfl, h0⟩, ?_, ?_⟩
    · rw [action_apply]; ext <;> simp [ha, hx1, hx1']
    · rw [action_apply]; ext <;> simp [hb, hy1, hy1']


theorem permRep_apply {G X : Type*} [Group G] (p : G →* Equiv.Perm X) (g : G) (f : X → ℂ) (x : X) :
    permRep p g f x = f (p g⁻¹ x) := rfl

section dim
variable (K : Type) [Group K] (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V)

abbrev infl := ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4)))

theorem h1 (T : Representation.IntertwiningMap (infl K V ρ) (permRep (action K)))
    (k : K) (v : V) (k' : K) (i : Fin 4) : T (ρ k v) (k', i) = T v (k⁻¹ * k', i) := by
  have := Representation.IntertwiningMap.isIntertwining (infl K V ρ) (permRep (action K)) T (k, 1) v
  have h := congrArg (fun f => f (k', i)) this
  simpa [permRep_apply, action_apply] using h

theorem h2 (T : Representation.IntertwiningMap (infl K V ρ) (permRep (action K)))
    (σ : Equiv.Perm (Fin 4)) (v : V) (k' : K) (i : Fin 4) : T v (k', σ i) = T v (k', i) := by
  have := Representation.IntertwiningMap.isIntertwining (infl K V ρ) (permRep (action K)) T (1, σ⁻¹) v
  have h := congrArg (fun f => f (k', i)) this
  simpa [permRep_apply, action_apply] using h.symm

theorem formula (T : Representation.IntertwiningMap (infl K V ρ) (permRep (action K)))
    (v : V) (k' : K) (i : Fin 4) : T v (k', i) = T (ρ k'⁻¹ v) (1, 0) := by
  rw [h1]
  simp only [inv_inv, mul_one]
  have := h2 K V ρ T (Equiv.swap 0 i) v k' 0
  simpa using this

/-- Evaluation at the base point. -/
noncomputable def ev : Representation.IntertwiningMap (infl K V ρ) (permRep (action K)) →ₗ[ℂ]
    Module.Dual ℂ V where
  toFun T := (LinearMap.proj ((1 : K), (0 : Fin 4)) : (Points K → ℂ) →ₗ[ℂ] ℂ) ∘ₗ T.toLinearMap
  map_add' T T' := by ext v; rfl
  map_smul' c T := by ext v; rfl

theorem ev_apply (T : Representation.IntertwiningMap (infl K V ρ) (permRep (action K))) (v : V) :
    ev K V ρ T v = T v (1, 0) := rfl

theorem ev_inj : Function.Injective (ev K V ρ) := by
  intro T T' h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  funext x
  obtain ⟨k', i⟩ := x
  have e1 := formula K V ρ T v k' i
  have e2 := formula K V ρ T' v k' i
  have := LinearMap.congr_fun h (ρ k'⁻¹ v)
  rw [ev_apply, ev_apply] at this
  show T v (k', i) = T' v (k', i)
  rw [e1, e2, this]

/-- The intertwiner attached to a linear functional. -/
noncomputable def mk (φ : Module.Dual ℂ V) :
    Representation.IntertwiningMap (infl K V ρ) (permRep (action K)) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (LinearMap.pi (fun p : Points K => φ ∘ₗ (ρ p.1⁻¹))) (by
      intro g v
      funext x
      obtain ⟨k', i⟩ := x
      change φ (ρ k'⁻¹ (ρ g.1 v)) = φ (ρ (g.1⁻¹ * k')⁻¹ v)
      rw [mul_inv_rev, inv_inv, map_mul]
      rfl)

theorem ev_surj : Function.Surjective (ev K V ρ) := by
  intro φ
  refine ⟨mk K V ρ φ, ?_⟩
  apply LinearMap.ext
  intro v
  rw [ev_apply]
  simp [mk]

theorem dimThm [FiniteDimensional ℂ V] :
    Module.finrank ℂ (Representation.IntertwiningMap (infl K V ρ) (permRep (action K))) =
      Module.finrank ℂ V := by
  rw [(LinearEquiv.ofBijective (ev K V ρ) ⟨ev_inj K V ρ, ev_surj K V ρ⟩).finrank_eq]
  exact Subspace.dual_finrank_eq

end dim

end OMA.P124326

theorem OMA.solution : type_of% @OMA.S_mo_124326.main := by
  refine ⟨fun K _ _ => ⟨OMA.P124326.inj K, OMA.P124326.trans K, OMA.P124326.twoTrans K,
    fun V _ _ _ ρ => OMA.P124326.dimThm K V ρ⟩, ?_⟩
  intro χ
  refine ⟨?_, ?_, Module.finrank_self ℂ, ?_⟩
  · refine @IsSimpleOrder.mk _ _ _ ⟨⟨⊥, ⊤, ?_⟩⟩ ?_
    · intro h
      have h' := congrArg Subrepresentation.toSubmodule h
      have : (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) := by
        have : (1 : ℂ) ∈ (⊤ : Submodule ℂ ℂ) := Submodule.mem_top
        rwa [← show (⊤ : Subrepresentation χ).toSubmodule = ⊤ from rfl, ← h'] at this
      simp at this
    · intro a
      rcases eq_bot_or_eq_top a.toSubmodule with h | h
      · exact Or.inl (Subrepresentation.toSubmodule_injective h)
      · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  · refine ⟨((-1 : ℤˣ), 1), ?_⟩
    intro h
    have := LinearMap.congr_fun h (1 : ℂ)
    simp [χ, OMA.S_mo_124326.signLine] at this
    exact absurd this (by norm_num)
  · exact (OMA.P124326.dimThm ℤˣ ℂ OMA.S_mo_124326.signLine).trans (Module.finrank_self ℂ)

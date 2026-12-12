import OMAStatements.S_mo_233145
import Mathlib

open OMA.S_mo_233145 TensorProduct

namespace Example233145

abbrev K := ZMod 2
abbrev V := K × K
abbrev G := V ≃ₗ[K] V
abbrev T := TensorProduct K V V

def e : V := (1, 0)
def f : V := (0, 1)
def s : G := LinearEquiv.prodComm K K K
def r : G := (LinearEquiv.refl K K).skewProd (LinearEquiv.refl K K) LinearMap.id

def ρ : G →* (V →ₗ[K] V) where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

lemma casesV : ∀ v : V, v = 0 ∨ v = e ∨ v = f ∨ v = e + f := by decide

lemma simple : IsSimpleRep K G V ρ := by
  refine ⟨inferInstance, fun W h => ?_⟩
  by_cases he : e ∈ W
  · have hf : f ∈ W := h s e he
    right
    apply top_unique
    intro v _
    rcases casesV v with rfl | rfl | rfl | rfl
    · exact W.zero_mem
    · exact he
    · exact hf
    · exact W.add_mem he hf
  · left
    apply bot_unique
    intro v hv
    rcases casesV v with rfl | rfl | rfl | rfl
    · exact Submodule.zero_mem _
    · exact (he hv).elim
    · exact (he (h s f hv)).elim
    · have eq : ρ r (e + f) = e := by decide
      exact (he (eq ▸ h r _ hv)).elim

noncomputable def τ := tensorRep K G V V ρ ρ
noncomputable def d : T := e ⊗ₜ[K] f + f ⊗ₜ[K] e

lemma double (x : T) : x + x = 0 := by
  have h : (1 : K) + 1 = 0 := by decide
  simpa only [add_smul, one_smul] using congrArg (fun a : K => a • x) h |>.trans (zero_smul K x)

lemma fixed (g : G) : τ g d = d := by
  have hn : g e ≠ 0 := (map_ne_zero_iff g g.injective).mpr (by decide)
  have hm : g f ≠ 0 := (map_ne_zero_iff g g.injective).mpr (by decide)
  have hne : g e ≠ g f := g.injective.ne (by decide)
  change TensorProduct.map g.toLinearMap g.toLinearMap d = d
  simp only [d, map_add, map_tmul, LinearEquiv.coe_coe]
  rcases casesV (g e) with a | a | a | a <;>
    rcases casesV (g f) with b | b | b | b <;>
    first
    | exact (hn a).elim
    | exact (hm b).elim
    | exact (hne (a.trans b.symm)).elim
    | simp only [a, b, tmul_add, add_tmul] <;> abel_nf <;> simp [two_smul, double]

lemma nonzero : d ≠ 0 := by
  intro h
  have hh := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map
    (LinearMap.fst K K K) (LinearMap.snd K K K)) h
  simp [d, e, f] at hh

def W : Submodule K T where
  carrier := {x | ∀ g, τ g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
  smul_mem' := fun c x hx g => by rw [map_smul, hx g]

end Example233145

open Example233145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  classical
  intro h
  letI : Fintype G := Fintype.ofInjective (fun g : G => (g : V → V))
    (fun _ _ eq => LinearEquiv.ext (congrFun eq))
  have inv : IsInvariant K G T τ W := by
    intro g x hx
    rw [show τ g x = x from hx g]
    exact hx
  obtain ⟨U, hu, hc⟩ := h K G V ρ simple W inv
  have hx : e ⊗ₜ[K] f ∈ W ⊔ U := by rw [hc.sup_eq_top]; trivial
  obtain ⟨w, hw, u, hu', eq⟩ := Submodule.mem_sup.mp hx
  have hd : d ∈ U := by
    have hs : τ s (e ⊗ₜ[K] f) = f ⊗ₜ[K] e := by
      change TensorProduct.map (ρ s) (ρ s) _ = _
      rw [map_tmul]
      rfl
    unfold d
    rw [← hs, ← eq, map_add, show τ s w = w from hw s, add_add_add_comm, double, zero_add]
    exact U.add_mem hu' (hu s u hu')
  exact nonzero (Submodule.disjoint_def.mp hc.disjoint d fixed hd)

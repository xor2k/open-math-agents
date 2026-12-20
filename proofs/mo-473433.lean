import OMAStatements.S_mo_473433
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_473433

def Q (N : Type*) [AddCommGroup N] [Module (ZMod 4) N] : Prop :=
  ∃ x : N, (2:ZMod 4) • x = 0 ∧ ∀ w : N, x ≠ (2:ZMod 4) • w

lemma free_half {I : Type*} (f : I →₀ ZMod 4) (hf : (2:ZMod 4) • f = 0) :
    ∃ g : I →₀ ZMod 4, f = (2:ZMod 4) • g := by
  refine ⟨f.mapRange (fun a => if a = 2 then 1 else 0) (by decide), ?_⟩
  ext i
  have := congrArg (fun h => h i) hf
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.mapRange_apply,
    smul_eq_mul] at this ⊢
  generalize f i = a at this ⊢
  revert a; decide

lemma not_Q_free {I M : Type*} [AddCommGroup M] [Module (ZMod 4) M]
    (e : (I →₀ ZMod 4) ≃ₗ[ZMod 4] M) : ¬ Q M := by
  rintro ⟨x, hx, hw⟩
  obtain ⟨g, hg⟩ := free_half (e.symm x) (by rw [← map_smul, hx, map_zero])
  apply hw (e g)
  rw [← map_smul, ← hg, e.apply_symm_apply]

lemma step {I M : Type*} [AddCommGroup M] [Module (ZMod 4) M]
    (d : (I →₀ ZMod 4) →ₗ[ZMod 4] M) (hd : Function.Surjective d) (hQ : Q M) :
    Q d.ker := by
  obtain ⟨x, hx, hw⟩ := hQ
  obtain ⟨y, rfl⟩ := hd x
  have h4 : (2:ZMod 4) * 2 = 0 := by decide
  refine ⟨⟨(2:ZMod 4) • y, by simp [LinearMap.mem_ker, hx]⟩, ?_, ?_⟩
  · apply Subtype.ext
    simp only [SetLike.val_smul, Submodule.coe_zero, smul_smul, h4, zero_smul]
  · rintro ⟨z, hz⟩ h
    have h' : (2:ZMod 4) • y = (2:ZMod 4) • z := congrArg Subtype.val h
    obtain ⟨g, hg⟩ := free_half (y - z) (by rw [smul_sub, h', sub_self])
    apply hw (d g)
    rw [← map_smul, ← hg, map_sub, LinearMap.mem_ker.mp hz, sub_zero]

lemma key : ∀ (n : ℕ) (M : ModuleCat.{u} (ZMod 4)), Q M → ¬ HasFreeResolution n M
  | 0, _, hQ, ⟨_, ⟨e⟩⟩ => not_Q_free e hQ
  | n+1, _, hQ, ⟨_, d, hd, h⟩ => key n _ (step d hd hQ) h

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473433.main) := by
  intro h
  obtain ⟨n, hn⟩ := h (ModuleCat.of (ZMod 4) (ULift (Submodule.span (ZMod 4) {(2:ZMod 4)})))
    (by change Finite (ULift _); infer_instance)
  refine OMA_Helpers.key n _ ?_ hn
  refine ⟨⟨⟨2, Submodule.subset_span rfl⟩⟩, ?_, ?_⟩
  · apply ULift.ext; apply Subtype.ext
    show (2:ZMod 4) * 2 = 0
    decide
  · rintro ⟨⟨a, ha⟩⟩ hw
    have h2 : (2:ZMod 4) = 2 * a := congrArg (fun t => t.down.val) hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    clear hw ha
    revert h2
    simp only [smul_eq_mul]
    revert c; decide

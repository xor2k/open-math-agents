import OMAStatements.S_mo_236521
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace OMA.SemimartingaleAux

open scoped BigOperators

private theorem pairing_expand {m k : ℕ} (a : Fin k → ℝ)
    (v : Fin k → Fin m → ℝ) (x y : Fin m → ℝ)
    (h : (∑ i, a i • v i) = x) :
    (∑ j, x j * y j) = ∑ i, a i * (∑ j, v i j * y j) := by
  let f := Fintype.linearCombination ℝ y
  have he := congrArg f h
  rw [map_sum] at he
  simpa only [map_smul, f, Fintype.linearCombination_apply, smul_eq_mul] using he.symm

private theorem pairing_mem {T Ω Θ : Type} {m : ℕ}
    (S : Submodule ℝ (T → Ω → ℝ)) (γ : T → Θ → Fin m → ℝ)
    (B : T → Ω → Fin m → ℝ) (φ : T → Θ → ℝ) (L : T → Θ → Ω → ℝ)
    (hL : ∀ t θ ω, L t θ ω = Real.exp ((∑ j, γ t θ j * B t ω j) + φ t θ))
    (hlog : ∀ θ, (fun t ω => Real.log (L t θ ω)) ∈ S)
    (hφ : ∀ θ, (fun t (_ : Ω) => φ t θ) ∈ S)
    (θ : Θ) : (fun t ω => ∑ j, γ t θ j * B t ω j) ∈ S := by
  have he : (fun t ω => ∑ j, γ t θ j * B t ω j) =
      (fun t ω => Real.log (L t θ ω)) - (fun t (_ : Ω) => φ t θ) := by
    funext t ω
    simp [hL, Real.log_exp]
  rw [he]
  exact S.sub_mem (hlog θ) (hφ θ)

private theorem span_pairing_mem {T Ω Θ : Type} {m : ℕ}
    (S : Submodule ℝ (T → Ω → ℝ)) (γ : Θ → Fin m → ℝ)
    (B : T → Ω → Fin m → ℝ)
    (hγ : ∀ θ, (fun t ω => ∑ j, γ θ j * B t ω j) ∈ S)
    {x : Fin m → ℝ} (hx : x ∈ Submodule.span ℝ (Set.range γ)) :
    (fun t ω => ∑ j, x j * B t ω j) ∈ S := by
  let f := Fintype.linearCombination ℝ (fun j t ω => B t ω j)
  have he (v : Fin m → ℝ) : f v = fun t ω => ∑ j, v j * B t ω j := by
    funext t ω
    simp [f, Fintype.linearCombination_apply, Finset.sum_apply, smul_eq_mul]
  have hs : Submodule.span ℝ (Set.range γ) ≤ S.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨θ, rfl⟩
    change f (γ θ) ∈ S
    rw [he]
    exact hγ θ
  have hm : f x ∈ S := hs hx
  rwa [he] at hm

end OMA.SemimartingaleAux

open OMA.SemimartingaleAux
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_236521.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro T Ω Θ m S γ B φ L hL hlog hφ
    let P := Submodule.span ℝ (Set.range γ)
    let u (θ : Θ) : P := ⟨γ θ, Submodule.subset_span (Set.mem_range_self θ)⟩
    let b := Module.finBasis ℝ P
    let f := P.subtype.comp b.equivFun.symm.toLinearMap
    have hf : Function.Injective f :=
      P.subtype_injective.comp b.equivFun.symm.injective
    have hfu (θ : Θ) : f (b.equivFun (u θ)) = γ θ := by
      change ((b.equivFun.symm (b.equivFun (u θ)) : P) : Fin m → ℝ) = γ θ
      rw [LinearEquiv.symm_apply_apply]
    have hspan : Submodule.span ℝ (Set.range (fun θ => b.equivFun (u θ))) = ⊤ := by
      apply Submodule.map_injective_of_injective hf
      rw [Submodule.map_span, ← Set.range_comp, ← LinearMap.range_eq_map]
      have hcomp : (fun θ => f (b.equivFun (u θ))) = γ := funext hfu
      change Submodule.span ℝ (Set.range (fun θ => f (b.equivFun (u θ)))) =
        LinearMap.range f
      rw [hcomp]
      change P = LinearMap.range (P.subtype.comp b.equivFun.symm.toLinearMap)
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_subtype_top]
    have hk : Module.finrank ℝ P ≤ m := by
      simpa [Module.finrank_fintype_fun_eq_card] using P.finrank_le
    refine ⟨Module.finrank ℝ P, hk, fun θ => b.equivFun (u θ),
      fun t ω i => ∑ j, (b i : Fin m → ℝ) j * B t ω j, ?_, ?_, hspan⟩
    · intro t θ ω
      have hb : (∑ i, b.equivFun (u θ) i • (b i : Fin m → ℝ)) = γ θ := by
        change (∑ i, b.equivFun (u θ) i • P.subtype (b i)) = P.subtype (u θ)
        simpa only [map_sum, map_smul] using congrArg P.subtype (b.sum_equivFun (u θ))
      rw [hL, pairing_expand _ _ _ _ hb]
    · intro i
      exact span_pairing_mem S γ B (pairing_mem S (fun _ => γ) B φ L hL hlog hφ)
        (b i).property
  · intro T Ω Θ m S γ B φ L hL hlog hφ hspan j
    have hm : Pi.single j (1 : ℝ) ∈ Submodule.span ℝ (Set.range γ) := by
      rw [hspan]
      exact Submodule.mem_top
    have hp := span_pairing_mem S γ B
      (pairing_mem S (fun _ => γ) B φ L hL hlog hφ) hm
    simpa [Pi.single_apply, ite_mul] using hp
  · intro T Ω Θ m k S γ B φ L θ₀ hL hlog hφ hspan
    have hc (t : T) (θ : Θ) : ∃ c : Fin k → ℝ, (∑ i, c i • γ t (θ₀ i)) = γ t θ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan t θ)
    choose c hc using hc
    refine ⟨c, fun t ω i => ∑ j, γ t (θ₀ i) j * B t ω j, ?_, ?_⟩
    · intro t θ ω
      rw [hL, pairing_expand _ _ _ _ (hc t θ)]
    · intro i
      exact pairing_mem S γ B φ L hL hlog hφ (θ₀ i)

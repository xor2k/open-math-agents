import OMAStatements.S_mo_324409
import Mathlib.GroupTheory.Perm.Fin

open Equiv Equiv.Perm

namespace AlternatingHelpers

private lemma noncomm {n : ℕ} (hn : 3 < n) :
    ∃ g h : alternatingGroup (Fin n), g * h ≠ h * g := by
  by_contra h
  have hc : IsMulCommutative (alternatingGroup (Fin n)) :=
    isMulCommutative_iff.mpr fun g k => by
      by_contra hne
      exact h ⟨g, k, hne⟩
  have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  exact hn.not_ge (by simpa using hle)

private lemma stabilizerIso :
    Nonempty (MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) ≃*
      alternatingGroup (Fin 5)) := by
  let extend : Perm (Fin 5) → Perm (Fin 6) := fun σ => decomposeFin.symm (0, σ)
  have atZero (σ : Perm (Fin 5)) : extend σ 0 = 0 :=
    decomposeFin_symm_apply_zero 0 σ
  have atSucc (σ : Perm (Fin 5)) (i : Fin 5) : extend σ i.succ = (σ i).succ := by
    simp [extend, decomposeFin_symm_apply_succ]
  have parity (σ : Perm (Fin 5)) : sign (extend σ) = sign σ := by
    simp [extend, decomposeFin.symm_sign]
  let f : alternatingGroup (Fin 5) →
      MulAction.stabilizer (alternatingGroup (Fin 6)) (0 : Fin 6) :=
    fun σ => ⟨⟨extend σ.val, mem_alternatingGroup.mpr
      ((parity σ.val).trans (mem_alternatingGroup.mp σ.property))⟩, atZero σ.val⟩
  have inj : Function.Injective f := by
    intro σ τ h
    have he : extend σ.val = extend τ.val := congrArg (fun x => x.val.val) h
    exact Subtype.ext (congrArg Prod.snd (decomposeFin.symm.injective he))
  have surj : Function.Surjective f := by
    intro g
    obtain ⟨⟨p, σ⟩, he⟩ := decomposeFin.symm.surjective g.val.val
    have hp : g.val.val 0 = 0 := g.property
    rw [← he, decomposeFin_symm_apply_zero] at hp
    subst p
    have hs : σ ∈ alternatingGroup (Fin 5) := by
      rw [mem_alternatingGroup, ← parity, show extend σ = g.val.val from he]
      exact mem_alternatingGroup.mp g.val.property
    exact ⟨⟨σ, hs⟩, Subtype.ext (Subtype.ext he)⟩
  refine ⟨(MulEquiv.mk' (Equiv.ofBijective f ⟨inj, surj⟩) ?_).symm⟩
  intro σ τ
  apply Subtype.ext
  apply Subtype.ext
  change extend (σ.val * τ.val) = extend σ.val * extend τ.val
  ext i
  cases i using Fin.cases with
  | zero => simp only [mul_apply, atZero]
  | succ j => simp only [mul_apply, atSucc]

end AlternatingHelpers

theorem OMA.solution : type_of% @OMA.S_mo_324409.main := by
  exact ⟨alternatingGroup.isSimpleGroup (by simp),
    AlternatingHelpers.noncomm (by decide),
    alternatingGroup.isSimpleGroup (by simp),
    AlternatingHelpers.noncomm (by decide),
    AlternatingHelpers.stabilizerIso⟩

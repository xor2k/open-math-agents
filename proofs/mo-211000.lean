import OMAStatements.S_mo_211000
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
Proof that a finite group `G` is perfect if and only if every `1`-dimensional complex
representation of `G` is trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  constructor
  · intro hG χ
    refine MonoidHom.ext fun g ↦ ?_
    have hg : g ∈ commutator G := hG ▸ Subgroup.mem_top g
    exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
  · intro hχ
    by_contra hne
    have hlt : commutator G < ⊤ := lt_top_iff_ne_top.mpr hne
    obtain ⟨g, _, hg⟩ := SetLike.exists_of_lt hlt
    have hof : Abelianization.of g ≠ 1 := by
      rwa [ne_eq, ← MonoidHom.mem_ker, Abelianization.ker_of]
    have hexp : NeZero (Monoid.exponent (Abelianization G)) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    have hexpC : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (Abelianization G) ℂ hof
    have h1 := hχ (φ.comp Abelianization.of)
    apply hφ
    simpa using DFunLike.congr_fun h1 g

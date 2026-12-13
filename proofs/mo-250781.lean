import OMAStatements.S_mo_250781
import Mathlib.LinearAlgebra.Basis.VectorSpace

open OMA.S_mo_250781

theorem OMA.solution : type_of% @OMA.S_mo_250781.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ Obj Hom idH comp rev tens u dual cyl V _ _ e t F hf hi
    have bij {X Y : Obj} (f : Hom X Y) : Function.Bijective (F f) := by
      have l : Function.LeftInverse (F (rev f)) (F f) := by
        intro x
        rw [← LinearMap.comp_apply, ← hf.2, hi.1, hf.1]
        rfl
      have r : Function.RightInverse (F (rev f)) (F f) := by
        intro y
        rw [← LinearMap.comp_apply, ← hf.2, hi.2, hf.1]
        rfl
      exact ⟨l.injective, r.surjective⟩
    refine ⟨fun f => bij f, ?_, ?_, ?_⟩
    · intro X
      let d := (t X (dual X)).symm.trans
        ((LinearEquiv.ofBijective (F (cyl X)) (bij (cyl X))).trans e)
      have hd := d.finrank_eq
      rw [Module.finrank_tensorProduct, Module.finrank_self] at hd
      exact Nat.dvd_one.mp ⟨_, hd.symm⟩
    · rintro X ⟨f⟩
      exact ⟨(LinearEquiv.ofBijective (F f) (bij f)).symm.trans e⟩
    · unfold partitionScalar
      have mul (a b : Hom u u) :
          e (F (comp a b) (e.symm 1)) =
            e (F a (e.symm 1)) * e (F b (e.symm 1)) := by
        have h (x : V u) : e x • e.symm 1 = x := by
          rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
        have hab : F (comp a b) = (F b).comp (F a) := hf.2 a b
        rw [hab, LinearMap.comp_apply, ← smul_eq_mul, ← map_smul e, ← map_smul (F b), h]
      refine ⟨by simp [hf.1], mul, ?_⟩
      intro w
      have hw := (mul (rev w) w).symm
      have hw' : F (comp (rev w) w) = LinearMap.id := (hi.2 w).trans (hf.1 u)
      rw [hw', LinearMap.id_apply, e.apply_symm_apply] at hw
      exact ⟨IsUnit.of_mul_eq_one_right _ hw, hw⟩
  · intro k A _ _ _ ε h
    have right (a : A) : algebraMap k A (ε a) = a := by
      simpa only [Algebra.smul_def, mul_one] using h.1 a
    have left (c : k) : ε (algebraMap k A c) = c := by
      have hc := map_smul ε c (1 : A)
      rw [h.2, smul_eq_mul, mul_one, Algebra.smul_def, mul_one] at hc
      exact hc
    refine ⟨?_, ?_, right, left⟩
    · intro a ha
      have hz : ε a = 0 := by simpa using ha 1
      simpa [hz] using (h.1 a).symm
    · have l : Function.LeftInverse ε (algebraMap k A) := left
      have r : Function.RightInverse ε (algebraMap k A) := right
      exact ⟨AlgEquiv.ofBijective (Algebra.ofId k A) ⟨l.injective, r.surjective⟩⟩
  · intro k _ _
    constructor
    · rintro ⟨x, y⟩ h
      apply Prod.ext
      · simpa [twoPointCounit] using h (1, 0)
      · simpa [twoPointCounit] using h (0, 1)
    · rintro ⟨ε, h⟩
      have he := h.1 (1, 0)
      have a : ε (1, 0) = 1 := by simpa using congrArg Prod.fst he
      have b : ε (1, 0) = 0 := by simpa using congrArg Prod.snd he
      exact one_ne_zero (a.symm.trans b)
  · intro k _
    refine ⟨?_, fun a => by simp, rfl⟩
    intro a ha
    simpa using ha 1

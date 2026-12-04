import OMAStatements.S_mo_220233

open OMA.S_mo_220233
open Matrix
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_220233.main := by
  classical
  intro F k n _ _ _ _ _ _ ι G A hAG hA
  let f : GL n F →* GL n k := GeneralLinearGroup.map ι
  have hfentry (a : GL n F) (i j : n) :
      (f a : Matrix n n k) i j = ι ((a : Matrix n n F) i j) := by
    rfl
  have hf : Function.Injective f := by
    intro a b hab
    apply Units.ext
    ext i j
    apply ι.injective
    simpa only [hfentry] using
      congrArg (fun c : GL n k => (c : Matrix n n k) i j) hab
  haveI : Finite (GL n F) :=
    Finite.of_injective (fun a : GL n F => (a : Matrix n n F))
      (fun a b h => Units.ext h)
  letI : Fintype A := Fintype.ofFinite A
  refine ⟨A.map f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hAG ha
  · intro x hx y hy
    rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact (hA a ha b hb).map f
  · ext a
    change f a ∈ A.map f ↔ a ∈ A
    constructor
    · intro ha
      rcases Subgroup.mem_map.mp ha with ⟨b, hb, hba⟩
      exact hf hba ▸ hb
    · intro ha
      exact Subgroup.mem_map.mpr ⟨a, ha, rfl⟩
  · let ev (x : GL n k) : MvPolynomial (n × n) F →+* k :=
      MvPolynomial.eval₂Hom ι (fun ij => (x : Matrix n n k) ij.1 ij.2)
    let E : Set (MvPolynomial (n × n) F) := {P | ∀ a : A, ev (f a) P = 0}
    refine ⟨E, fun x => ?_⟩
    change x ∈ A.map f ↔ ∀ P ∈ E, ev x P = 0
    constructor
    · intro hx P hP
      rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact hP ⟨a, ha⟩
    · intro hx
      by_contra hn
      have hd (a : A) : ∃ ij : n × n,
          (x : Matrix n n k) ij.1 ij.2 ≠ ι (((a : GL n F) : Matrix n n F) ij.1 ij.2) := by
        by_contra! h
        apply hn
        refine Subgroup.mem_map.mpr ⟨a, a.property, ?_⟩
        apply Units.ext
        ext i j
        exact (hfentry a i j).trans (h (i, j)).symm
      choose coord hcoord using hd
      let Q (a : A) : MvPolynomial (n × n) F :=
        MvPolynomial.X (coord a) -
          MvPolynomial.C (((a : GL n F) : Matrix n n F) (coord a).1 (coord a).2)
      have hQ (z : GL n k) (a : A) :
          ev z (Q a) = (z : Matrix n n k) (coord a).1 (coord a).2 -
            ι (((a : GL n F) : Matrix n n F) (coord a).1 (coord a).2) := by
        simp [ev, Q]
      let P : MvPolynomial (n × n) F := ∏ a : A, Q a
      have hP : P ∈ E := by
        intro a
        change ev (f a) (∏ b : A, Q b) = 0
        rw [map_prod]
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        rw [hQ, hfentry, sub_self]
      have hzero := hx P hP
      change ev x (∏ a : A, Q a) = 0 at hzero
      rw [map_prod] at hzero
      exact (Finset.prod_ne_zero_iff.mpr (fun a _ => by
        rw [hQ]
        exact sub_ne_zero.mpr (hcoord a))) hzero

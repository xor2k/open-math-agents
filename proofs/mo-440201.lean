import OMAStatements.S_mo_440201

open OMA.S_mo_440201

namespace OMA.Mo440201

lemma adjoin_products {K X : Type*} [RCLike K]
    (H : Submodule K (X → K)) (S : Set (X → K)) :
    Algebra.adjoin K S ∈ AlgebrasIn H ↔ ProductsIn H S := by
  classical
  constructor
  · intro h l hl
    apply h
    induction l with
    | nil => exact (Algebra.adjoin K S).one_mem
    | cons f l ih =>
        exact (Algebra.adjoin K S).mul_mem
          (Algebra.subset_adjoin (hl f (by simp)))
          (ih (fun g hg => hl g (by simp [hg])))
  · intro h
    let T : Set (X → K) := {f | ∃ l : List (X → K), (∀ g ∈ l, g ∈ S) ∧ l.prod = f}
    let P : Submodule K (X → K) := Submodule.span K T
    have hP : P ≤ H := Submodule.span_le.mpr (by
      rintro f ⟨l, hl, rfl⟩
      exact h l hl)
    have h1 : (1 : X → K) ∈ P :=
      Submodule.subset_span ⟨[], by simp, rfl⟩
    have hmul {f g : X → K} (hf : f ∈ P) (hg : g ∈ P) : f * g ∈ P := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        induction hg using Submodule.span_induction with
        | mem g hg =>
          obtain ⟨l, hl, rfl⟩ := hf
          obtain ⟨m, hm, rfl⟩ := hg
          apply Submodule.subset_span
          exact ⟨l ++ m, fun a ha => (List.mem_append.mp ha).elim (hl a) (hm a),
            List.prod_append⟩
        | zero => simpa only [mul_zero] using P.zero_mem
        | add a b ha hb iha ihb => simpa only [mul_add] using P.add_mem iha ihb
        | smul a b hb ih =>
          simpa only [mul_smul_comm] using P.smul_mem a ih
      | zero => simpa only [zero_mul] using P.zero_mem
      | add a b ha hb iha ihb => simpa only [add_mul] using P.add_mem iha ihb
      | smul a b hb ih =>
        simpa only [smul_mul_assoc] using P.smul_mem a ih
    let B : Subalgebra K (X → K) :=
      { carrier := P
        mul_mem' := hmul
        one_mem' := h1
        add_mem' := P.add_mem
        zero_mem' := P.zero_mem
        algebraMap_mem' := fun a => by
          change algebraMap K (X → K) a ∈ P
          simpa only [Algebra.smul_def, mul_one] using P.smul_mem a h1 }
    have hB : Algebra.adjoin K S ≤ B := Algebra.adjoin_le (by
      intro f hf
      change f ∈ P
      exact Submodule.subset_span ⟨[f], by simpa using hf, by simp⟩)
    exact fun f hf => hP (hB hf)

def evalMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ((Bool × Bool) → ℝ) where
  toFun u x := u 0 + (if x.1 then u 1 else 0) + (if x.2 then u 2 else 0)
  map_add' u v := by
    funext x
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> simp <;> ring
  map_smul' a u := by
    funext x
    rcases x with ⟨b, c⟩
    cases b <;> cases c <;> simp <;> ring

def coords (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

lemma evalMap_normalized : Normalized evalMap := by
  refine ⟨?_, ?_, (false, false), coords 1 0 0, ?_, ?_⟩
  · intro u v huv
    have h0 := congrFun huv (false, false)
    have h1 := congrFun huv (true, false)
    have h2 := congrFun huv (false, true)
    simp [evalMap] at h0 h1 h2
    have h : u.ofLp = v.ofLp := by
      funext i
      fin_cases i
      · exact h0
      · change u.ofLp 1 = v.ofLp 1
        linarith
      · change u.ofLp 2 = v.ofLp 2
        linarith
    simpa using congrArg (WithLp.toLp 2) h
  · intro x
    exact ((LinearMap.proj x).comp evalMap).continuous_of_finiteDimensional
  · funext x
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> simp [evalMap, coords]
  · intro u
    simp [evalMap, coords, PiLp.inner_apply, Fin.sum_univ_three]

def firstAlg : Subalgebra ℝ ((Bool × Bool) → ℝ) where
  carrier := {f | ∀ b, f (b, false) = f (b, true)}
  mul_mem' := by
    intro f g hf hg b
    change f (b, false) * g (b, false) = f (b, true) * g (b, true)
    rw [hf b, hg b]
  one_mem' := by intro b; rfl
  add_mem' := by
    intro f g hf hg b
    change f (b, false) + g (b, false) = f (b, true) + g (b, true)
    rw [hf b, hg b]
  zero_mem' := by intro b; rfl
  algebraMap_mem' := by intro a b; rfl

lemma firstAlg_in : firstAlg ∈ AlgebrasIn evalMap.range := by
  intro f hf
  change ∀ b, f (b, false) = f (b, true) at hf
  refine ⟨coords (f (false, false)) (f (true, false) - f (false, false)) 0, ?_⟩
  funext x
  rcases x with ⟨a, b⟩
  have ha := hf a
  cases a <;> cases b <;> simp [evalMap, coords] <;> linarith

lemma firstAlg_example : ∃ f ∈ firstAlg, ¬ Multiplies evalMap.range f := by
  let f : (Bool × Bool) → ℝ := fun x => if x.1 then 1 else 0
  let g : (Bool × Bool) → ℝ := fun x => if x.2 then 1 else 0
  refine ⟨f, by intro b; rfl, ?_⟩
  have hg : g ∈ evalMap.range := by
    refine ⟨coords 0 0 1, ?_⟩
    funext x
    rcases x with ⟨a, b⟩
    cases a <;> cases b <;> simp [evalMap, coords, g]
  intro hm
  obtain ⟨u, hu⟩ := hm g hg
  have h0 := congrFun hu (false, false)
  have h1 := congrFun hu (true, false)
  have h2 := congrFun hu (false, true)
  have h3 := congrFun hu (true, true)
  simp [evalMap, f, g, Pi.mul_apply] at h0 h1 h2 h3
  linarith

end OMA.Mo440201

open OMA.Mo440201

theorem OMA.solution : type_of% @OMA.S_mo_440201.main := by
  constructor
  · intro K X E _ _ _ _ J hJ
    have h1 : (1 : X → K) ∈ J.range := by
      obtain ⟨x, k, hk, _⟩ := hJ.2.2
      exact ⟨k, hk⟩
    refine ⟨adjoin_products J.range, ?_, ?_⟩
    · ext A
      constructor
      · intro hA
        have h : Algebra.adjoin K (A : Set (X → K)) = A := Algebra.adjoin_eq A
        exact ⟨A, (adjoin_products J.range _).mp (h.symm ▸ hA), h.symm⟩
      · rintro ⟨S, hS, rfl⟩
        exact (adjoin_products J.range S).mpr hS
    · let M : Subalgebra K (X → K) :=
        { carrier := {f | Multiplies J.range f}
          mul_mem' := by
            intro f g hf hg a ha
            simpa only [mul_assoc] using hf (g * a) (hg a ha)
          one_mem' := by
            intro g hg
            simpa only [one_mul] using hg
          add_mem' := by
            intro f g hf hg a ha
            simpa only [add_mul] using J.range.add_mem (hf a ha) (hg a ha)
          zero_mem' := by
            intro g hg
            simpa only [zero_mul] using J.range.zero_mem
          algebraMap_mem' := by
            intro r g hg
            simpa only [Algebra.smul_def] using J.range.smul_mem r hg }
      refine ⟨M, ?_, fun f => Iff.rfl⟩
      intro f hf
      change Multiplies J.range f at hf
      simpa only [mul_one] using hf 1 h1
  · exact ⟨evalMap, evalMap_normalized, firstAlg, firstAlg_in, firstAlg_example⟩

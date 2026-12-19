import OMAStatements.S_mo_337233
open Matrix OMA.S_mo_337233

namespace OMA_Helpers

abbrev I := Fin 4 ⊕ Fin 4
abbrev M := Matrix I I ℂ

noncomputable section

local instance instLie : LieRing M := LieRing.ofAssociativeRing

def X (a b c : ℂ) : M :=
  let A : Matrix (Fin 4) (Fin 4) ℂ :=
    !![7*c,0,0,0; 0,-5*c,-12*b,0; 0,-a,-3*c,0; 0,0,0,c]
  fromBlocks A
    !![0,a,0,0; a,0,0,0; 0,0,0,15*b; 0,0,15*b,a]
    !![0,7*b,0,0; 7*b,0,0,0; 0,0,0,a; 0,0,a,16*b] (-Aᵀ)

def V (p q r s t u v w : ℂ) : I → ℂ :=
  Sum.elim ![p,v,u,s] ![w,q,r,t]

lemma act (a b c p q r s t u v w : ℂ) :
    X a b c *ᵥ V p q r s t u v w =
    V (7*c*p+a*q) (7*b*p+5*c*q+a*r) (12*b*q+3*c*r+a*s)
      (15*b*r+c*s+a*t) (16*b*s-c*t+a*u) (15*b*t-3*c*u-a*v)
      (-12*b*u-5*c*v+a*w) (7*b*v-7*c*w) := by
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [X, V, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ] <;> ring

lemma allV (x : I → ℂ) : ∃ p q r s t u v w, x = V p q r s t u v w := by
  refine ⟨x (.inl 0), x (.inr 1), x (.inr 2), x (.inl 3), x (.inr 3),
    x (.inl 2), x (.inl 1), x (.inr 0), ?_⟩
  funext i
  rcases i with i|i <;> fin_cases i <;> rfl

lemma symp (a b c : ℂ) : X a b c ∈ LieAlgebra.Symplectic.sp (Fin 4) ℂ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  simp [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, X, J, fromBlocks_multiply,
    fromBlocks_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma tr (a b c : ℂ) : trace (centerGen 4 * X a b c) = 0 := by
  simp [centerGen, X, fromBlocks_multiply, trace, diag, Fintype.sum_sum_type,
    Fin.sum_univ_succ]
  ring

lemma bracket (a b c d e f : ℂ) :
    ⁅X a b c, X d e f⁆ = X (2*(c*d-a*f)) (2*(b*f-c*e)) (a*e-b*d) := by
  change X a b c * X d e f - X d e f * X a b c = _
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, act, act, act, act, act]
  funext i
  rcases i with i|i <;> fin_cases i <;> simp [V] <;> ring

def L : LieSubalgebra ℂ M where
  carrier := {x | ∃ a b c, x = X a b c}
  zero_mem' := by
    refine ⟨0,0,0,?_⟩
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
    rw [zero_mulVec, act]
    simp
    funext i
    rcases i with i|i <;> fin_cases i <;> rfl
  add_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    refine ⟨a+d,b+e,c+f,?_⟩
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
    rw [add_mulVec, act, act, act]
    funext i
    rcases i with i|i <;> fin_cases i <;> simp [V] <;> ring
  smul_mem' := by
    rintro k _ ⟨a,b,c,rfl⟩
    refine ⟨k*a,k*b,k*c,?_⟩
    apply Matrix.mulVec_injective
    funext x
    obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
    rw [smul_mulVec, act, act]
    funext i
    rcases i with i|i <;> fin_cases i <;> simp [V] <;> ring
  lie_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    exact ⟨_,_,_,bracket a b c d e f⟩

lemma irr : IsIrreducibleAction L := by
  intro W h
  by_cases H : ∃ z : ℂ, z ≠ 0 ∧ V z 0 0 0 0 0 0 0 ∈ W
  · right
    obtain ⟨z,hz,hw⟩ := H
    have first (p : ℂ) : V p 0 0 0 0 0 0 0 ∈ W := by
      convert W.smul_mem (p/z) hw using 1
      funext i
      rcases i with i|i <;> fin_cases i <;> simp [V, hz]
    have step (p q r s t u v w : ℂ)
        (hy : V (q/7) (r/12) (s/15) (t/16) (u/15) (v/(-12)) (w/7) 0 ∈ W) :
        V p q r s t u v w ∈ W := by
      have hh := h (X 0 1 0) ⟨0,1,0,rfl⟩ _ hy
      rw [act] at hh
      convert W.add_mem (first p) hh using 1
      funext i
      rcases i with i|i <;> fin_cases i <;> simp [V] <;> ring
    apply top_unique
    intro x _
    obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
    iterate 7
      apply step
    simp only [zero_div]
    exact first _
  · left
    let E := X 1 0 0
    have he := h E (show E ∈ L from ⟨1,0,0,rfl⟩)
    have inj (x) (hx : x ∈ W) (h0 : E *ᵥ x = 0) : x = 0 := by
      obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
      unfold E at h0
      rw [act] at h0
      have hz : q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
        simp only [funext_iff, Sum.forall, Fin.forall_fin_succ, V] at h0
        simp at h0
        tauto
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hz
      have hp : p = 0 := Classical.byContradiction fun hp => H ⟨p,hp,hx⟩
      subst p
      funext i
      rcases i with i|i <;> fin_cases i <;> rfl
    apply bot_unique
    intro x hx
    rw [Submodule.mem_bot]
    obtain ⟨p,q,r,s,t,u,v,w,rfl⟩ := allV x
    iterate 8
      apply inj _ hx
      replace hx := he _ hx
    simp [E, act]
    funext i
    rcases i with i|i <;> fin_cases i <;> rfl

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337233.main := by
  refine ⟨4, L, by decide, ?_, ?_, irr⟩
  · rintro _ ⟨a,b,c,rfl⟩
    exact symp a b c
  · rintro _ ⟨a,b,c,rfl⟩
    exact tr a b c

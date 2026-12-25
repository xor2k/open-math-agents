import OMAStatements.S_mo_406136
import Mathlib

namespace OMA_H_O
open OMA.S_mo_406136

lemma p1 (AU AS : ℕ → ℕ → Type)
      [∀ p q, AddCommGroup (AU p q)] [∀ p q, Module ℂ (AU p q)]
      [∀ p q, AddCommGroup (AS p q)] [∀ p q, Module ℂ (AS p q)]
      (dU : DolbeaultOps AU) (dS : DolbeaultOps AS)
      (ρ : DolbeaultHom dU dS) :
      (Function.Surjective (ρ.map 0 0) → SatisfiesDelDelBar11 dS →
        ∀ α : AS 1 1, IsDClosed11 dS α →
          ((∃ β : AU 1 1, IsDClosed11 dU β ∧ IsDelBarCohomologous dS (ρ.map 1 1 β) α) ↔
            (∃ β : AU 1 1, IsDClosed11 dU β ∧ ρ.map 1 1 β = α))) ∧
      ((∃ σ : DolbeaultHom dS dU, ∀ p q (x : AS p q), ρ.map p q (σ.map p q x) = x) →
        ∀ α : AS 1 1, IsDClosed11 dS α →
          ∃ β : AU 1 1, IsDClosed11 dU β ∧ ρ.map 1 1 β = α) := by
  refine ⟨fun hs hd α hα => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨β, hβ, γ, hγ⟩
    have hc : IsDClosed11 dS (ρ.map 1 1 β - α) := by
      constructor
      · rw [map_sub, hα.1, sub_zero]
        exact (ρ.comm_del 1 1 β).symm.trans (by rw [hβ.1, map_zero])
      · rw [map_sub, hα.2, sub_zero]
        exact (ρ.comm_delBar 1 1 β).symm.trans (by rw [hβ.2, map_zero])
    obtain ⟨f, hf⟩ := hd _ hc ⟨γ, hγ⟩
    obtain ⟨g, rfl⟩ := hs f
    let w : AU 1 1 := dU.del 0 1 (dU.delBar 0 0 g)
    have w1 : dU.del 1 1 w = 0 := dU.del_sq 0 1 _
    have w2 : dU.delBar 1 1 w = 0 := by
      have h1 := dU.anticomm 0 1 (dU.delBar 0 0 g)
      have h2 : dU.delBar 0 1 (dU.delBar 0 0 g) = 0 := dU.delBar_sq 0 0 g
      rw [h2, map_zero] at h1
      exact (zero_add (dU.delBar 1 1 w)).symm.trans h1
    have w3 : ρ.map 1 1 w = ρ.map 1 1 β - α := by
      rw [hf]
      refine (ρ.comm_del 0 1 _).trans ?_
      exact congrArg _ (ρ.comm_delBar 0 0 g)
    refine ⟨β - w, ⟨?_, ?_⟩, ?_⟩
    · rw [map_sub, hβ.1, w1, sub_zero]
    · rw [map_sub, hβ.2, w2, sub_zero]
    · rw [map_sub, w3, sub_sub_cancel]
  · rintro ⟨β, hβ, h⟩
    exact ⟨β, hβ, 0, by rw [h, sub_self, map_zero]⟩
  · rintro ⟨σ, hσ⟩ α hα
    refine ⟨σ.map 1 1 α, ⟨?_, ?_⟩, hσ 1 1 α⟩
    · exact (σ.comm_del 1 1 α).symm.trans (by rw [hα.1, map_zero])
    · exact (σ.comm_delBar 1 1 α).symm.trans (by rw [hα.2, map_zero])

lemma p2 (K E Q : ℕ → Type)
      [∀ n, AddCommGroup (K n)] [∀ n, Module ℂ (K n)]
      [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]
      [∀ n, AddCommGroup (Q n)] [∀ n, Module ℂ (Q n)]
      (dK : CochainOps K) (dE : CochainOps E) (dQ : CochainOps Q)
      (ι : CochainHom dK dE) (π : CochainHom dE dQ)
      (hx : IsShortExact ι π) (c : Q 1) (_ : dQ.d 1 c = 0) :
        ((∃ b : E 1, dE.d 1 b = 0 ∧ ∃ q : Q 0, π.map 1 b - c = dQ.d 0 q) ↔
          (∀ e : E 1, π.map 1 e = c → ∃ k : K 1, dE.d 1 e = ι.map 2 (dK.d 1 k))) := by
  constructor
  · rintro ⟨b, hb, q, hq⟩ e he
    obtain ⟨e0, rfl⟩ := (hx 0).2.1 q
    let w : E 1 := dE.d 0 e0
    have w1 : dE.d 1 w = 0 := dE.d_sq 0 e0
    have w2 : π.map 1 w = π.map 1 b - c := (π.comm 0 e0).trans hq.symm
    obtain ⟨k, hk⟩ := ((hx 1).2.2 (e - b + w)).1 (by
      rw [map_add, map_sub, w2, he]; abel)
    refine ⟨k, ?_⟩
    have h1 : ι.map 2 (dK.d 1 k) = dE.d 1 (ι.map 1 k) := ι.comm 1 k
    rw [h1, hk, map_add, map_sub, hb, w1, sub_zero, add_zero]
  · intro h
    obtain ⟨e, he⟩ := (hx 1).2.1 c
    obtain ⟨k, hk⟩ := h e he
    have h1 : ι.map 2 (dK.d 1 k) = dE.d 1 (ι.map 1 k) := ι.comm 1 k
    refine ⟨e - ι.map 1 k, ?_, 0, ?_⟩
    · rw [map_sub, hk, h1, sub_self]
    · rw [map_sub, ((hx 1).2.2 _).2 ⟨k, rfl⟩, he, sub_zero, sub_self, map_zero]

def cK : CochainOps (fun _ => ℂ) := ⟨fun _ => 0, fun _ _ => rfl⟩
def cE : CochainOps (fun _ => ℂ × ℂ) :=
  ⟨fun _ => (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ), fun _ x => by simp⟩
def cι : CochainHom cK cE := ⟨fun _ => LinearMap.inl ℂ ℂ ℂ, fun _ x => by simp [cK, cE]⟩
def cπ : CochainHom cE cK := ⟨fun _ => LinearMap.snd ℂ ℂ ℂ, fun _ x => by simp [cK, cE]⟩

lemma ex1 : IsShortExact cι cπ := by
  intro n
  refine ⟨fun x y h => congrArg Prod.fst h, fun y => ⟨((0 : ℂ), y), rfl⟩, fun x => ⟨fun h => ?_, ?_⟩⟩
  · exact ⟨x.1, Prod.ext rfl (Eq.symm h)⟩
  · rintro ⟨k, rfl⟩
    rfl

lemma ex2 : ¬ ∃ b : ℂ × ℂ, cE.d 1 b = 0 ∧ ∃ q : ℂ, cπ.map 1 b - (1 : ℂ) = cK.d 0 q := by
  rintro ⟨b, h1, q, h2⟩
  have h3 : b.2 = 0 := congrArg Prod.fst h1
  have h4 : b.2 - 1 = (0 : ℂ) := h2
  rw [h3] at h4
  norm_num at h4

section H
variable {n : ℕ} {W : Submodule ℂ (EuclideanSpace ℂ (Fin n))} {α : W → W → ℂ}
  (P : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] W)

lemma s1 (h : IsSesquilinear α) : IsSesquilinear (fun u v => α (P u) (P v)) := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp only [map_add, map_smul, a, b, c, d]

lemma s2 (h : IsKahlerForm α) :
    IsKahlerForm (fun u v => α (P u) (P v) + inner ℂ (v - (P v : EuclideanSpace ℂ (Fin n))) (u - P u)) := by
  obtain ⟨⟨hs, hh⟩, hp⟩ := h
  obtain ⟨a, b, c, d⟩ := s1 P hs
  let R : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    LinearMap.id - W.subtype.comp P
  have hR : ∀ v, v - (P v : EuclideanSpace ℂ (Fin n)) = R v := fun v => rfl
  simp only [hR]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro u v w
    have := a u v w
    simp only at this ⊢
    rw [this, map_add R, inner_add_right]; ring
  · intro r u w
    have := b r u w
    simp only at this ⊢
    rw [this, map_smul R, inner_smul_right]; ring
  · intro u v w
    have := c u v w
    simp only at this ⊢
    rw [this, map_add R, inner_add_left]; ring
  · intro r u w
    have := d r u w
    simp only at this ⊢
    rw [this, map_smul R, inner_smul_left]; ring
  · intro u v
    simp only
    rw [map_add, inner_conj_symm, hh (P u) (P v)]
  · intro v hv
    have hn : (inner ℂ (R v) (R v) : ℂ).re = ‖R v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    simp only [Complex.add_re, hn]
    by_cases h0 : P v = 0
    · have h1 : R v = v := by rw [← hR, h0]; simp
      have h2 : α 0 0 = 0 := by
        have := hs.2.1 0 0 0
        simpa using this
      rw [h0, h2, h1]
      have := norm_pos_iff.2 hv
      simp only [Complex.zero_re, zero_add]
      positivity
    · have := hp _ h0
      positivity
end H

lemma p3 (n : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin n))) (α : W → W → ℂ) :
      (IsSesquilinear α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsSesquilinear β ∧ ∀ u v : W, β u.1 v.1 = α u v) ∧
      (IsHermitianForm α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsHermitianForm β ∧ ∀ u v : W, β u.1 v.1 = α u v) ∧
      (IsKahlerForm α → ∃ β : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) → ℂ,
        IsKahlerForm β ∧ ∀ u v : W, β u.1 v.1 = α u v) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have hP' : ∀ u : W, P u.1 = u := fun u => LinearMap.congr_fun hP u
  refine ⟨fun h => ⟨_, s1 P h, fun u v => by simp only [hP']⟩,
    fun h => ⟨_, ⟨s1 P h.1, fun u v => h.2 _ _⟩, fun u v => by simp only [hP']⟩,
    fun h => ⟨_, s2 P h, fun u v => by simp [hP']⟩⟩
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_406136.main := by
  refine ⟨?_, ⟨?_, ?_⟩, OMA_H_O.p3⟩
  · intro AU AS _ _ _ _ dU dS ρ
    exact OMA_H_O.p1 AU AS dU dS ρ
  · intro K E Q _ _ _ _ _ _ dK dE dQ ι π hx c hc
    exact OMA_H_O.p2 K E Q dK dE dQ ι π hx c hc
  · exact ⟨fun _ => ℂ, fun _ => ℂ × ℂ, fun _ => ℂ, _, _, _, _, _, _, OMA_H_O.cK, OMA_H_O.cE,
      OMA_H_O.cK, OMA_H_O.cι, OMA_H_O.cπ, (1 : ℂ), OMA_H_O.ex1, rfl, OMA_H_O.ex2⟩

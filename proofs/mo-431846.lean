import OMAStatements.S_mo_431846

open OMA.S_mo_431846

namespace OMAQuandle431846

variable {G : Type*} [Group G] (θ : MulAut G)

def representative (g h : G) : G :=
  g * θ (g⁻¹ * h)

lemma quotient_eq (a b : G) :
    (a : G ⧸ fixedSubgroup θ) = (b : G ⧸ fixedSubgroup θ) ↔
      θ (a⁻¹ * b) = a⁻¹ * b := by
  change (a : G ⧸ fixedSubgroup θ) = (b : G ⧸ fixedSubgroup θ) ↔
    a⁻¹ * b ∈ fixedSubgroup θ
  exact QuotientGroup.eq

lemma representative_left (a b h : G) (hab : θ (a⁻¹ * b) = a⁻¹ * b) :
    representative θ a h = representative θ b h := by
  have hθ : θ b = θ a * (a⁻¹ * b) := by
    calc
      θ b = θ (a * (a⁻¹ * b)) := by exact congrArg (fun t : G => θ t) (by group)
      _ = θ a * (a⁻¹ * b) := by rw [map_mul, hab]
  simp only [representative, map_mul, map_inv, hθ]
  group

lemma representative_ratio (g a b : G) :
    (representative θ g a)⁻¹ * representative θ g b = θ (a⁻¹ * b) := by
  simp only [representative, mul_inv_rev, map_mul, map_inv]
  group

def operation : (G ⧸ fixedSubgroup θ) → (G ⧸ fixedSubgroup θ) →
    (G ⧸ fixedSubgroup θ) :=
  Quotient.lift
    (fun a : G =>
      Quotient.lift
        (fun b : G => ((representative θ a b : G) : G ⧸ fixedSubgroup θ))
        (by
          intro b c h
          have hbc : (b : G ⧸ fixedSubgroup θ) = (c : G ⧸ fixedSubgroup θ) :=
            Quotient.sound h
          have hf := (quotient_eq θ b c).mp hbc
          apply (quotient_eq θ _ _).mpr
          rw [representative_ratio, hf, hf]))
    (by
      intro a b h
      have hab : (a : G ⧸ fixedSubgroup θ) = (b : G ⧸ fixedSubgroup θ) :=
        Quotient.sound h
      funext y
      refine Quotient.inductionOn y ?_
      intro c
      change ((representative θ a c : G) : G ⧸ fixedSubgroup θ) =
        ((representative θ b c : G) : G ⧸ fixedSubgroup θ)
      rw [representative_left θ a b c ((quotient_eq θ a b).mp hab)])

lemma operation_mk (g h : G) :
    operation θ (g : G ⧸ fixedSubgroup θ) (h : G ⧸ fixedSubgroup θ) =
      ((representative θ g h : G) : G ⧸ fixedSubgroup θ) := rfl

lemma operation_bijective (x : G ⧸ fixedSubgroup θ) :
    Function.Bijective (operation θ x) := by
  refine Quotient.inductionOn x ?_
  intro g
  constructor
  · intro y z
    refine Quotient.inductionOn y ?_
    intro a
    refine Quotient.inductionOn z ?_
    intro b hab
    have hf := (quotient_eq θ (representative θ g a) (representative θ g b)).mp hab
    rw [representative_ratio] at hf
    exact (quotient_eq θ a b).mpr (θ.injective hf)
  · intro y
    refine Quotient.inductionOn y ?_
    intro h
    refine ⟨((g * θ.symm (g⁻¹ * h) : G) : G ⧸ fixedSubgroup θ), ?_⟩
    rw [operation_mk]
    have hc : g⁻¹ * (g * θ.symm (g⁻¹ * h)) = θ.symm (g⁻¹ * h) := by group
    simp [representative, hc]

end OMAQuandle431846

open OMAQuandle431846

theorem OMA.solution : type_of% @OMA.S_mo_431846.main := by
  intro G _ θ _
  refine ⟨operation θ, operation_mk θ, ?_, operation_bijective θ, ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro g
    simp [operation_mk, representative]
  · intro x y z
    refine Quotient.inductionOn x ?_
    intro g
    refine Quotient.inductionOn y ?_
    intro h
    refine Quotient.inductionOn z ?_
    intro k
    simp only [operation_mk]
    apply congrArg (fun t : G => (t : G ⧸ fixedSubgroup θ))
    simp only [representative, mul_inv_rev, map_mul, map_inv]
    group
  · intro hθ x y
    refine Quotient.inductionOn x ?_
    intro g
    refine Quotient.inductionOn y ?_
    intro h
    have hc : g⁻¹ * (g * θ (g⁻¹ * h)) = θ (g⁻¹ * h) := by group
    simp [operation_mk, representative, hc, hθ]

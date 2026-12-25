import OMAStatements.S_mo_353546
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_353546.main := by
  intro G _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨μ, a, b, h⟩ x y
    have h1 := (h (a⁻¹ * x * a)).1
    have h2 := (h (b⁻¹ * y * b)).2
    have e1 : a * (a⁻¹ * x * a) * a⁻¹ = x := by group
    have e2 : b * (b⁻¹ * y * b) * b⁻¹ = y := by group
    rw [e1] at h1
    rw [e2] at h2
    have key : ∀ P Q : (SingleObj.star G, SingleObj.star G) ⟶ (SingleObj.star G, SingleObj.star G),
        P ≫ Q = Q ≫ P → μ.map P = x → μ.map Q = y → x * y = y * x := by
      intro P Q e hP hQ
      have c1 := μ.map_comp P Q
      have c2 := μ.map_comp Q P
      rw [hP, hQ] at c1 c2
      exact c2.symm.trans ((congrArg μ.map e).symm.trans c1)
    refine key _ _ ?_ h1 h2
    refine Prod.ext ?_ ?_
    · change (1 : G) * (a⁻¹ * x * a) = (a⁻¹ * x * a) * 1
      simp
    · change (b⁻¹ * y * b) * (1 : G) = 1 * (b⁻¹ * y * b)
      simp
  · intro hc
    refine ⟨{ obj := fun _ => SingleObj.star G
              map := fun f => ((show G from f.1) * (show G from f.2) : G)
              map_id := ?_
              map_comp := ?_ }, 1, 1, ?_⟩
    · intro X
      exact mul_one (1 : G)
    · intro X Y Z f g
      obtain ⟨f1, f2⟩ := f
      obtain ⟨g1, g2⟩ := g
      have key : ∀ p q r s : G, (r * p) * (s * q) = (r * s) * (p * q) := by
        intro p q r s
        rw [mul_assoc, ← mul_assoc p s q, hc p s]
        simp only [mul_assoc]
      exact key f1 f2 g1 g2
    · intro g
      constructor
      · change g * (1 : G) = 1 * g * 1⁻¹
        simp
      · change (1 : G) * g = 1 * g * 1⁻¹
        simp
  · exact ⟨{ obj := fun p => ⟨p.1.as * p.2.as⟩
             map := fun f => Discrete.eqToHom (by
               rw [Discrete.eq_of_hom f.1, Discrete.eq_of_hom f.2])
             map_id := fun _ => Subsingleton.elim _ _
             map_comp := fun _ _ => Subsingleton.elim _ _ }, fun _ _ => rfl⟩

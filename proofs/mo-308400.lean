import OMAStatements.S_mo_308400

open OMA.S_mo_308400

namespace VertexCount

variable {a : ℕ} (K : Geometry.SimplicialComplex ℝ (Euc a))

def singletonFace (v : ↥K.vertices) : ↥K.faces :=
  ⟨{v.val}, K.mem_vertices.mp v.property⟩

lemma singletonFace_injective : Function.Injective (singletonFace K) := by
  intro v w h
  apply Subtype.ext
  exact Finset.singleton_injective (congrArg Subtype.val h)

end VertexCount

theorem OMA.solution : type_of% @OMA.S_mo_308400.main := by
  classical
  intro a b n m K L hK hL eK eL h
  letI : Finite ↥K.faces := hK
  letI : Finite ↥L.faces := hL
  letI : Finite ↥K.vertices :=
    Finite.of_injective _ (VertexCount.singletonFace_injective K)
  letI : Finite ↥L.vertices :=
    Finite.of_injective _ (VertexCount.singletonFace_injective L)
  have reps : ∀ c : SphereMapClasses n m, ∃ (p : ↥K.vertices → ↥L.vertices)
      (g : C(Sphere n, Sphere m)), Realizes eK eL p g ∧ c = classOf g := by
    intro c
    induction c using Quotient.inductionOn with
    | _ f =>
      obtain ⟨p, g, _, hg, hfg⟩ := h f
      exact ⟨p, g, hg, Quotient.sound hfg⟩
  choose p g hg hc using reps
  have inj : Function.Injective p := by
    intro c d hcd
    have eq : g c = g d := by
      apply ContinuousMap.ext
      intro y
      obtain ⟨x, rfl⟩ := eK.surjective y
      apply eL.symm.injective
      apply Subtype.ext
      obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
      obtain ⟨ι, inst, w, z, hw, hw', hz, he⟩ :=
        mem_convexHull_iff_exists_fintype.mp hx
      rw [hg c s hs ι w z hz x hw hw' he, hg d s hs ι w z hz x hw hw' he, hcd]
    exact (hc c).trans ((congrArg classOf eq).trans (hc d).symm)
  have bound := Nat.card_le_card_of_injective p inj
  rw [Nat.card_fun] at bound
  have logBound := Nat.clog_le_of_le_pow bound
  exact ⟨Finite.of_injective p inj, bound, logBound,
    logBound.trans (Nat.card_le_card_of_injective _ (VertexCount.singletonFace_injective K))⟩

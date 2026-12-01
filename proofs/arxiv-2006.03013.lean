import OMAStatements.S_arxiv_2006_03013

open OMA.S_arxiv_2006_03013

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  let generator : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩
  have hgenerator : e • generator = generator := Subtype.ext he
  let eval (g : (rightMul e).range →ₗ[H] M) : idemImage e :=
    ⟨g generator, ⟨g generator, by
      change e • g generator = g generator
      rw [← g.map_smul, hgenerator]⟩⟩
  let inverse (m : idemImage e) : (rightMul e).range →ₗ[H] M :=
    { toFun := fun z => z.val • m.val
      map_add' := fun x y => add_smul x.val y.val m.val
      map_smul' := by
        intro a z
        exact mul_smul a z.val m.val }
  refine ⟨{
    toFun := eval
    invFun := inverse
    left_inv := ?_
    right_inv := ?_
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }, fun _ => rfl⟩
  · intro g
    apply LinearMap.ext
    intro z
    change (z : H) • g generator = g z
    rw [← g.map_smul]
    congr 1
    apply Subtype.ext
    change (z : H) * e = (z : H)
    obtain ⟨a, ha⟩ := z.property
    change a * e = (z : H) at ha
    rw [← ha, mul_assoc, he]
  · intro m
    apply Subtype.ext
    change e • (m : M) = (m : M)
    obtain ⟨x, hx⟩ := m.property
    change e • x = (m : M) at hx
    rw [← hx, ← mul_smul, he]

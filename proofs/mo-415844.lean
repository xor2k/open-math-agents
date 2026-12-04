import OMAStatements.S_mo_415844

open OMA.S_mo_415844

def intComposition : GradedComposition ℤ Unit (fun _ _ _ => ℤ) where
  id := fun _ => 1
  comp := {
    toFun := fun g => {
      toFun := fun f => g * f
      map_add' := by
        intro a b
        change g * (a + b) = g * a + g * b
        exact mul_add g a b
      map_smul' := by
        intro c a
        change g * (c * a) = c * (g * a)
        ring
    }
    map_add' := by
      intro a b
      apply LinearMap.ext
      intro x
      change (a + b) * x = a * x + b * x
      exact add_mul a b x
    map_smul' := by
      intro c a
      apply LinearMap.ext
      intro x
      change (c * a) * x = c * (a * x)
      exact mul_assoc c a x
  }
  assoc := by
    intro W X Y Z p q r h g f
    change HEq ((h * g) * f) (h * (g * f))
    exact heq_of_eq (mul_assoc h g f)
  id_comp := by
    intro X Y p f
    change HEq (1 * f) f
    exact heq_of_eq (one_mul f)
  comp_id := by
    intro X Y p f
    change HEq (f * 1) f
    exact heq_of_eq (mul_one f)

theorem OMA.solution : type_of% @OMA.S_mo_415844.main := by
  constructor
  · intro R _ O H _ _ C X Y Z W p q r g f a
    exact C.assoc g f a
  · intro h
    have e := @h ℤ _ Unit (fun _ _ _ => ℤ) _ _ intComposition () () () 0 1 1 1
    change HEq (1 : ℤ) (-1 : ℤ) at e
    norm_num [heq_iff_eq] at e

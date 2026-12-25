import OMAStatements.S_mo_301615

/-!
Source: https://mathoverflow.net/questions/301615
Credit: @Kay0k1

Conditional type A1 obstruction for PGL2 with dual SL2 over characteristic
zero. Take as inputs the two Weyl labels for unipotent character sheaves
and the orbit/local-system parametrization on the dual cone (one zero
label and regular labels given by one-dimensional characters of C2).
Compute the latter characters over the complex numbers and rule out any
bijection. The geometric classification inputs are not formalized.
-/

open OMA.S_mo_301615

theorem OMA.solution : type_of% @OMA.S_mo_301615.main := by
  intro U P u p
  constructor
  · intro z
    constructor
    · intro hz
      have h : (z-1)*(z+1) = 0 := by linear_combination hz
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    · rintro (rfl | rfl) <;> norm_num
  · constructor
    intro e
    let f := (p.symm.trans e.symm).trans u
    let a : Option {z : ℂ // z^2 = 1} := some ⟨1,by norm_num⟩
    let b : Option {z : ℂ // z^2 = 1} := some ⟨-1,by norm_num⟩
    have h₁ : f none ≠ f a := f.injective.ne (by simp [a])
    have h₂ : f none ≠ f b := f.injective.ne (by simp [b])
    have h₃ : f a ≠ f b := f.injective.ne (by norm_num [a,b])
    generalize f none = x, f a = y, f b = z at *
    cases x <;> cases y <;> cases z <;> contradiction

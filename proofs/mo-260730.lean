import OMAStatements.S_mo_260730
open OMA.S_mo_260730
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  classical
  intro h
  let k := AlgebraicClosure (ZMod 3)
  let f : MvPolynomial (Fin 3) k := X 0 ^ 3 + X 1 * X 2
  have h3 : (3 : MvPolynomial (Fin 3) k) = 0 := by
    exact CharP.cast_eq_zero _ 3
  have hp (i : Fin 3) :
      pderiv i f = if i = 1 then X 2 else if i = 2 then X 1 else 0 := by
    fin_cases i <;> simp [f, pderiv_X, h3]
  have hn : ∃ i, pderiv i f ≠ 0 := by
    refine ⟨1, ?_⟩
    rw [hp, if_pos rfl]
    intro he
    have hh := congrArg (eval (fun _ : Fin 3 => (1 : k))) he
    norm_num at hh
  obtain ⟨g, hg, hs⟩ := h k f hn
  apply hg
  apply Polynomial.funext
  intro t
  have hx : ∃ x : k, x ^ 3 = t := by
    let p : Polynomial k := Polynomial.X ^ 3 - Polynomial.C t
    have hq : p.natDegree = 3 := by
      dsimp [p]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
    have hp0 : p ≠ 0 := by
      intro he
      simp [he] at hq
    have hd : 0 < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp0, hq]
      norm_num
    have hr : ∃ x : k, p.IsRoot x := by
      first
      | exact IsAlgClosed.exists_root p hd
      | exact IsAlgClosed.exists_root hd
      | exact IsAlgClosed.exists_root p (ne_of_gt hd)
      | exact IsAlgClosed.exists_root (ne_of_gt hd)
      | exact IsAlgClosed.exists_root p (by rw [hq]; decide)
      | exact @IsAlgClosed.exists_root
    obtain ⟨x, hx⟩ := hr
    exact ⟨x, sub_eq_zero.mp (by simpa [p, Polynomial.IsRoot] using hx)⟩
  obtain ⟨x, rfl⟩ := hx
  let a : Fin 3 → k := fun i => if i = 0 then x else 0
  have hf : eval a f = x ^ 3 := by simp [a, f]
  by_contra ht
  have ht' : g.eval (eval a f) ≠ 0 := by simpa [hf] using ht
  obtain ⟨i, hi⟩ := hs a ht'
  apply hi
  rw [hp]
  split
  · simp [a]
  · split <;> simp [a]

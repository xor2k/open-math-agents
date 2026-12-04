import OMAStatements.S_arxiv_2610_40235

open OMA.S_arxiv_2610_40235

lemma chiral_diagonal {R : Type*} [CommRing R] (x u y v : R)
    (hx : x * u = 1) (hy : y * v = 1) :
    (y - v) * (u - x) + (u * y + u + y - 1) * (x * v + x + v - 1) = 4 := by
  calc
    _ = (x * u) * (y * v) + x * u + y * v + 1 +
        (x * u - 1) * (y + v) + (y * v - 1) * (u + x) := by ring
    _ = 4 := by
      rw [hx, hy]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_40235.main := by
  intro p hp hodd
  let x := monomial p 1 0
  let u := monomial p (-1) 0
  let y := monomial p 0 1
  let v := monomial p 0 (-1)
  have hx : x * u = 1 := by
    change x * u = AddMonoidAlgebra.single (0, 0) (1 : ZMod p)
    norm_num [x, u, monomial, AddMonoidAlgebra.single_mul_single]
  have hy : y * v = 1 := by
    change y * v = AddMonoidAlgebra.single (0, 0) (1 : ZMod p)
    norm_num [y, v, monomial, AddMonoidAlgebra.single_mul_single]
  have hd := chiral_diagonal x u y v hx hy
  change
    !![y - v, u * y + u + y - 1; -(x * v) - x - v + 1, u - x] *
        !![u - x, -(u * y + u + y - 1); x * v + x + v - 1, y - v] =
      4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p)) ∧
    !![u - x, -(u * y + u + y - 1); x * v + x + v - 1, y - v] *
        !![y - v, u * y + u + y - 1; -(x * v) - x - v + 1, u - x] =
      4 • (1 : Matrix (Fin 2) (Fin 2) (Laurent p))
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, nsmul_eq_mul] <;>
    try rw [← hd]
  all_goals ring

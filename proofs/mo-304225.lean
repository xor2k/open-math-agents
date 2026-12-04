import OMAStatements.S_mo_304225

open OMA.S_mo_304225

namespace Mo304225Counterexample

def basePoint : Pt := (0, 32)

def rowPoint (j : ℕ) : Pt :=
  if j % 3 = 0 then (-24, 0)
  else if j % 3 = 1 then (0, 0)
  else (24, 0)

def grid (i : Fin (2 + 1)) (j : Fin 6) : Pt :=
  if i.val = 0 then basePoint else rowPoint j.val

def leftCircle : Circ := (-12, 16, 20)
def rightCircle : Circ := (12, 16, 20)
def outerCircle : Circ := (0, 7, 25)

def columnCircle (j : Fin 3) : Circ :=
  if j.val = 2 then rightCircle else leftCircle

def faceCircle (j : Fin 5) : Circ :=
  if j.val % 3 = 0 then leftCircle
  else if j.val % 3 = 1 then rightCircle
  else outerCircle

lemma on_column_circles (i : Fin (2 + 1)) (j : Fin 6) :
    On (columnCircle ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩) (grid i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [On, columnCircle, grid, basePoint, rowPoint, leftCircle, rightCircle]

lemma first_row_concyclic : ∃ c : Circ, ∀ j : Fin 6, On c (grid 0 j) := by
  refine ⟨leftCircle, ?_⟩
  intro j
  norm_num [On, grid, basePoint, leftCircle]

lemma all_faces (i : Fin 2) (j : Fin 5) : Face grid i j := by
  refine ⟨faceCircle j, ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [On, grid, basePoint, rowPoint, faceCircle, leftCircle,
      rightCircle, outerCircle, Fin.val_castSucc, Fin.val_succ]

end Mo304225Counterexample

open Mo304225Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304225.main) := by
  intro h
  obtain ⟨c, hc⟩ :=
    (h 2 grid columnCircle on_column_circles first_row_concyclic all_faces 1).2
  have h₀ := hc (0 : Fin 6)
  have h₁ := hc (1 : Fin 6)
  have h₂ := hc (2 : Fin 6)
  change ((-24 : ℝ) - c.1)^2 + (0 - c.2.1)^2 = c.2.2^2 at h₀
  change ((0 : ℝ) - c.1)^2 + (0 - c.2.1)^2 = c.2.2^2 at h₁
  change ((24 : ℝ) - c.1)^2 + (0 - c.2.1)^2 = c.2.2^2 at h₂
  have hfalse : (1152 : ℝ) = 0 := by
    linear_combination h₀ - 2 * h₁ + h₂
  norm_num at hfalse

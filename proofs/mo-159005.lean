import OMAStatements.S_mo_159005

/-!
# The Iwahori-level type for a principal series component of GL_2 meets N in N(O)

Source: https://mathoverflow.net/questions/159005
Credit: @Kay0k1

Model case of the question for G = GL_2, M the diagonal torus, P the upper triangular Borel.
For a commutative ring R (playing the role of O_F) and an ideal I (a power of the maximal
ideal), let J be the matrices over R with lower-left entry in I; types for the components
[T, chi_1 x chi_2] are (J, chi) with chi(g) = chi_1(g_00) chi_2(g_11).
(1) J is closed under products and the diagonal entries are multiplicative modulo I, so chi
is a character whenever chi_1, chi_2 are trivial on 1 + I. (2) J is closed under matrix
inverse. (3) Every upper unipotent matrix over R lies in J: J meets N in all of N(R), which
is the property asked for. (4) A lower unipotent matrix lies in J exactly when its entry is
in I (Iwahori factorisation shape). (5) Conjugating by diag(t,1) rescales the entry of an
upper unipotent by t, so conjugate types can meet N in a different lattice.
Scope: GL_2 and the torus only; general GL_n, simple and semisimple types and supercuspidal
sigma on a non-split Levi are not formalized. Flag: model case, not a full answer.
-/

open OMA.S_mo_159005

theorem OMA.solution : type_of% @OMA.S_mo_159005.main := by
  intro R _ I
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h h'
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · exact I.add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ h')
    · have : g 0 0 * g' 0 0 + g 0 1 * g' 1 0 - g 0 0 * g' 0 0 = g 0 1 * g' 1 0 := by ring
      rw [this]
      exact I.mul_mem_left _ h'
    · have : g 1 0 * g' 0 1 + g 1 1 * g' 1 1 - g 1 1 * g' 1 1 = g 1 0 * g' 0 1 := by ring
      rw [this]
      exact I.mul_mem_right _ h
  · intro g _ h
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul]
    exact I.mul_mem_left _ (I.neg_mem h)
  · intro x
    simp
  · intro y
    simp
  · intro t x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

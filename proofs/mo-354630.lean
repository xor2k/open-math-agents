import OMAStatements.S_mo_354630
import Mathlib

open Matrix MatrixGroups

namespace OMA_Helpers
open OMA.S_mo_354630

theorem center_triv : Subgroup.center (SL(3, ZMod 5)) = ⊥ := by
  ext z
  rw [Subgroup.mem_bot]
  constructor
  · intro hz
    obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
    have hr' : r ^ 3 = 1 := by simpa using hr
    have : r = 1 := by
      clear hrz hr hz; revert hr'; revert r; decide
    subst this
    apply Subtype.ext
    rw [← hrz]
    simp
  · intro h; subst h; exact Subgroup.one_mem _

theorem inj : Function.Injective projectiveBlock := by
  rw [injective_iff_map_eq_one]
  intro A hA
  have h1 : block A ∈ Subgroup.center (SL(4, ZMod 5)) := by
    exact (QuotientGroup.eq_one_iff _).mp hA
  obtain ⟨r, hr, hrz⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h1
  have hent : ∀ i j : Fin 3, A.val i j = (block A).val (blockIndex (Sum.inl i)) (blockIndex (Sum.inl j)) := by
    intro i j
    show A.val i j = (reindex blockIndex blockIndex (fromBlocks A.val 0 0 1)) (blockIndex (Sum.inl i)) (blockIndex (Sum.inl j))
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hr1 : r = 1 := by
    have := congrFun (congrFun hrz 3) 3
    have h2 : (block A).val 3 3 = 1 := by
      change (reindex blockIndex blockIndex (fromBlocks A.val 0 0 1)) 3 3 = 1
      have : (3 : Fin 4) = blockIndex (Sum.inr 0) := by decide
      rw [this]
      simp [blockIndex]
    rw [← this] at h2
    simpa using h2
  subst hr1
  apply Subtype.ext
  ext i j
  rw [hent]
  rw [← hrz]
  simp [Matrix.one_apply, blockIndex]

def xx : SL(3, ZMod 5) := ⟨Matrix.diagonal ![2,4,2], by
  rw [det_diagonal, Fin.prod_univ_three]; decide⟩
def yy : SL(3, ZMod 5) := ⟨Matrix.diagonal ![1,2,3], by
  rw [det_diagonal, Fin.prod_univ_three]; decide⟩
def c1 : SL(3, ZMod 5) := ⟨!![1,0,1;0,1,0;0,0,1], by
  rw [det_fin_three]; decide⟩
def c2 : SL(3, ZMod 5) := ⟨!![1,0,0;0,1,0;1,0,1], by
  rw [det_fin_three]; decide⟩

theorem noconj : ¬ ∃ t : MulAut (SL(3, ZMod 5)), t xx = yy := by
  rintro ⟨t, ht⟩
  have key : ∀ u : SL(3, ZMod 5), u * yy = yy * u → ∀ i j : Fin 3, i ≠ j → u.val i j = 0 := by
    intro u hu i j hij
    have h := congrFun (congrFun (congrArg Subtype.val hu) i) j
    have e1 : (u * yy).val i j = u.val i j * (![1,2,3] : Fin 3 → ZMod 5) j := by
      show (((u.val : Matrix (Fin 3) (Fin 3) (ZMod 5)) * Matrix.diagonal ![1,2,3] : Matrix (Fin 3) (Fin 3) (ZMod 5)) i j) = _
      rw [Matrix.mul_diagonal]
    have e2 : (yy * u).val i j = (![1,2,3] : Fin 3 → ZMod 5) i * u.val i j := by
      show ((Matrix.diagonal ![1,2,3] * (u.val : Matrix (Fin 3) (Fin 3) (ZMod 5)) : Matrix (Fin 3) (Fin 3) (ZMod 5)) i j) = _
      rw [Matrix.diagonal_mul]
    rw [e1, e2] at h
    revert h
    revert hij
    generalize u.val i j = a
    fin_cases i <;> fin_cases j <;> simp <;> revert a <;> decide
  have comm : ∀ u v : SL(3, ZMod 5), u * yy = yy * u → v * yy = yy * v → u * v = v * u := by
    intro u v hu hv
    have a := key u hu
    have b := key v hv
    apply Subtype.ext
    show (u.val : Matrix (Fin 3) (Fin 3) (ZMod 5)) * v.val = v.val * u.val
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [a 0 1, a 0 2, a 1 0, a 1 2, a 2 0, a 2 1, b 0 1, b 0 2, b 1 0, b 1 2, b 2 0, b 2 1] <;> ring
  have h1 : c1 * xx = xx * c1 := by
    apply Subtype.ext
    change c1.val * xx.val = xx.val * c1.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c1, xx, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : c2 * xx = xx * c2 := by
    apply Subtype.ext
    change c2.val * xx.val = xx.val * c2.val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c2, xx, Matrix.mul_apply, Fin.sum_univ_three]
  have g1 : t c1 * yy = yy * t c1 := by
    rw [← ht, ← map_mul, ← map_mul, h1]
  have g2 : t c2 * yy = yy * t c2 := by
    rw [← ht, ← map_mul, ← map_mul, h2]
  have := comm _ _ g1 g2
  rw [← map_mul, ← map_mul] at this
  have h3 := t.injective this
  have h4 := congrFun (congrFun (congrArg Subtype.val h3) 0) 0
  exact absurd h4 (by decide)

def gg : SL(4, ZMod 5) := ⟨!![1,0,0,0;0,1,0,0;0,0,0,4;0,0,1,0], by
  rw [det_succ_row_zero]; simp [Fin.sum_univ_succ, det_fin_three]; decide⟩

def ss : SL(4, ZMod 5) := ⟨Matrix.diagonal (fun _ => 2), by
  rw [det_diagonal]; simp; decide⟩

theorem ss_mem : ss ∈ Subgroup.center (SL(4, ZMod 5)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change g.val * Matrix.diagonal (fun _ => (2 : ZMod 5)) = Matrix.diagonal (fun _ => (2 : ZMod 5)) * g.val
  ext i j
  simp [mul_diagonal, diagonal_mul, mul_comm]

theorem conjT : ∃ T : MulAut (PSL(4, ZMod 5)), T (projectiveBlock xx) = projectiveBlock yy := by
  have bx : (block xx).val = !![2,0,0,0;0,4,0,0;0,0,2,0;0,0,0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have byy : (block yy).val = !![1,0,0,0;0,2,0,0;0,0,3,0;0,0,0,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hmain : gg * block xx = ss * block yy * gg := by
    apply Subtype.ext
    show gg.val * (block xx).val = ss.val * (block yy).val * gg.val
    rw [bx, byy]
    decide
  have h3 : gg * block xx * gg⁻¹ = ss * block yy := by
    rw [hmain, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨MulAut.conj (QuotientGroup.mk gg : SL(4, ZMod 5) ⧸ Subgroup.center (SL(4, ZMod 5))), ?_⟩
  change (QuotientGroup.mk gg : SL(4, ZMod 5) ⧸ Subgroup.center (SL(4, ZMod 5))) * QuotientGroup.mk (block xx) * (QuotientGroup.mk gg)⁻¹ = QuotientGroup.mk (block yy)
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, h3, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff ss).mpr ss_mem, one_mul]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_354630.main := by
  exact ⟨OMA_Helpers.center_triv, OMA_Helpers.inj, OMA_Helpers.xx, OMA_Helpers.yy, OMA_Helpers.conjT, OMA_Helpers.noconj⟩

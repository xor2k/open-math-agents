import OMAStatements.S_mo_463332
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Commute.Units

open OMA.S_mo_463332

theorem OMA.solution : type_of% @OMA.S_mo_463332.main := by
  intro k _ u
  have form (g : Matrix (Fin 2) (Fin 2) k) :
      g * kostant u = kostant u * g ↔ ∃ a b, g = centMat u a b := by
    constructor
    · intro h
      have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) h
      have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, kostant] at h₀ h₁
      refine ⟨g 0 0, g 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [centMat, h₀, h₁, mul_comm]
    · rintro ⟨a, b, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, kostant, centMat, mul_comm]
  have det (a b : k) : (centMat u a b).det = a ^ 2 - b ^ 2 * u := by
    rw [centMat, Matrix.det_fin_two_of]
    ring
  refine ⟨form, ?_, det, ?_⟩
  · intro g f hg hf
    obtain ⟨a, b, rfl⟩ := (form g).mp hg
    obtain ⟨c, d, rfl⟩ := (form f).mp hf
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, centMat] <;> ring
  intro v huv hv S φ
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hv
  have plus (x y : k) : (x + y) * v * w + (x - y) * w * v = x := by
    calc
      _ = x * (2 * v * w) := by ring
      _ = x := by rw [hw, mul_one]
  have minus (x y : k) : (x + y) * v * w - (x - y) * w * v = y := by
    calc
      _ = y * (2 * v * w) := by ring
      _ = y := by rw [hw, mul_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro g f h
    obtain ⟨a, b, hg⟩ := (form g.val).mp g.property
    obtain ⟨c, d, hf⟩ := (form f.val).mp f.property
    simp [φ, hg, hf, centMat] at h
    have ha : a = c := by
      apply hv.mul_right_cancel
      calc
        _ = ((a + b * v) + (a - b * v)) * v := by ring
        _ = c * (2 * v) := by rw [h.1, h.2]; ring
    have hb : b = d := by
      apply hv.mul_right_cancel
      calc
        _ = (a + b * v) - (a - b * v) := by ring
        _ = d * (2 * v) := by rw [h.1, h.2]; ring
    apply Subtype.ext
    rw [hg, hf, ha, hb]
  · rintro ⟨x, y⟩
    let a := (x + y) * v * w
    let b := (x - y) * w
    refine ⟨⟨centMat u a b, (form _).mpr ⟨a, b, rfl⟩⟩, ?_⟩
    exact Prod.ext (plus x y) (minus x y)
  · intro g f
    obtain ⟨a, b, hg⟩ := (form g.val).mp g.property
    obtain ⟨c, d, hf⟩ := (form f.val).mp f.property
    apply Prod.ext <;>
      simp [φ, hg, hf, centMat, Matrix.mul_apply, Fin.sum_univ_two, huv] <;> ring
  · intro g
    obtain ⟨a, b, hg⟩ := (form g.val).mp g.property
    dsimp only [φ]
    rw [hg, det, huv, ← IsUnit.mul_iff]
    rw [show a ^ 2 - b ^ 2 * v ^ 2 = (a + b * v) * (a - b * v) by ring]
    <;> rfl

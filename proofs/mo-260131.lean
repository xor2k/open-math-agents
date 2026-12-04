import OMAStatements.S_mo_260131

open OMA.S_mo_260131

namespace PellLattice

def matrix (p : ℤ × ℤ) : Mat :=
  !![(p.1 : ℚ), 2 * (p.2 : ℚ); (p.2 : ℚ), (p.1 : ℚ)]

def lattice : (ℤ × ℤ) →ₗ[ℤ] Mat where
  toFun := matrix
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, Matrix.add_apply] <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrix, Matrix.smul_apply, zsmul_eq_mul] <;> ring

lemma lattice_injective : Function.Injective lattice := by
  intro p q h
  have hx : (p.1 : ℚ) = (q.1 : ℚ) := congrArg (fun A : Mat => A 0 0) h
  have hy : (p.2 : ℚ) = (q.2 : ℚ) := congrArg (fun A : Mat => A 1 0) h
  exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)

lemma lattice_det (p : ℤ × ℤ) :
    (lattice p).det = (p.1 : ℚ)^2 - 2 * (p.2 : ℚ)^2 := by
  change (matrix p).det = _
  rw [Matrix.det_fin_two]
  simp [matrix]
  ring

lemma lattice_det_ne (p : ℤ × ℤ) (hp : lattice p ≠ 0) :
    (lattice p).det ≠ 0 := by
  rw [lattice_det]
  intro h
  by_cases hy : p.2 = 0
  · have hx : p.1 = 0 := by simpa [hy, pow_eq_zero_iff] using h
    have hz : p = 0 := Prod.ext hx hy
    exact hp (hz ▸ lattice.map_zero)
  · let q : ℚ := (p.1 : ℚ) / (p.2 : ℚ)
    have hq : q^2 = 2 := by
      have hyq : (p.2 : ℚ) ≠ 0 := by exact_mod_cast hy
      dsimp [q]
      rw [div_pow, div_eq_iff (pow_ne_zero _ hyq)]
      exact sub_eq_zero.mp h
    have hr : (q : ℝ)^2 = 2 := by exact_mod_cast hq
    have ha : Real.sqrt 2 = |(q : ℝ)| := by
      rw [← hr, Real.sqrt_sq_eq_abs]
    have hi := irrational_sqrt_two
    apply hi
    refine ⟨|q|, ?_⟩
    simpa using ha.symm

def pell : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (pell n).1 + 4 * (pell n).2, 2 * (pell n).1 + 3 * (pell n).2)

lemma pell_pos (n : ℕ) : 0 < (pell n).1 ∧ 0 ≤ (pell n).2 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    rcases ih with ⟨hx, hy⟩
    change 0 < 3 * (pell n).1 + 4 * (pell n).2 ∧
      0 ≤ 2 * (pell n).1 + 3 * (pell n).2
    constructor <;> omega

lemma pell_injective : Function.Injective pell := by
  have h : StrictMono (fun n => (pell n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have ⟨hx, hy⟩ := pell_pos n
    change (pell n).1 < 3 * (pell n).1 + 4 * (pell n).2
    omega
  intro n m he
  exact h.injective (congrArg Prod.fst he)

lemma pell_norm (n : ℕ) : (pell n).1^2 - 2 * (pell n).2^2 = 1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    change (3 * (pell n).1 + 4 * (pell n).2)^2 -
      2 * (2 * (pell n).1 + 3 * (pell n).2)^2 = 1
    linear_combination ih

lemma pell_det (n : ℕ) : (lattice (pell n)).det = 1 := by
  rw [lattice_det]
  exact_mod_cast pell_norm n

def pellIndex (n : ℕ) : {A : Mat // A ∈ LinearMap.range lattice ∧ A ≠ 0} :=
  ⟨lattice (pell n), ⟨⟨pell n, rfl⟩, by
    intro hz
    have hd := pell_det n
    rw [hz] at hd
    norm_num at hd⟩⟩

end PellLattice

theorem OMA.solution : type_of% @OMA.S_mo_260131.main := by
  classical
  open PellLattice in
  refine ⟨lattice, lattice_injective, ?_, ?_⟩
  · rintro A ⟨p, rfl⟩
    exact lattice_det_ne p
  · intro s hs
    have hi : Function.Injective pellIndex := by
      intro n m h
      exact pell_injective (lattice_injective (congrArg Subtype.val h))
    have ht := (hs.comp_injective hi).tendsto_atTop_zero
    have hone : (fun n : ℕ => (((|(pellIndex n).val.det| : ℚ) : ℂ) ^ (-s))) =
        (fun _ : ℕ => (1 : ℂ)) := by
      funext n
      change ((|(lattice (pell n)).det| : ℚ) : ℂ) ^ (-s) = 1
      rw [pell_det]
      simp
    change Filter.Tendsto (fun n : ℕ => (((|(pellIndex n).val.det| : ℚ) : ℂ) ^ (-s)))
      Filter.atTop (nhds (0 : ℂ)) at ht
    rw [hone] at ht
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

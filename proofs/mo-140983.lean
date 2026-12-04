import OMAStatements.S_mo_140983

open OMA.S_mo_140983
open MvPolynomial

namespace Mo140983

noncomputable def quadric : Poly :=
  X 0 * X 1 + X 2 ^ 2

abbrev R := MvPolynomial (Fin 3) ℂ

noncomputable def q : Polynomial R :=
  Polynomial.C (X 0) * Polynomial.X + Polynomial.C (X 1 ^ 2)

lemma quadric_image : finSuccEquiv ℂ 3 quadric = q := by
  have h1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := rfl
  have h2 : (2 : Fin 4) = Fin.succ (1 : Fin 3) := rfl
  unfold quadric
  rw [h1, h2, map_add, map_mul, map_pow, finSuccEquiv_X_zero,
    finSuccEquiv_X_succ, finSuccEquiv_X_succ, ← map_pow]
  unfold q
  rw [mul_comm Polynomial.X]

lemma q_coeff_one : q.coeff 1 = X 0 := by
  simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X]
  simp

lemma q_coeff_zero : q.coeff 0 = X 1 ^ 2 := by
  simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
    Polynomial.coeff_X]
  simp

lemma q_degree : q.natDegree = 1 := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    have h0 : N ≠ 0 := by omega
    have h1 : N ≠ 1 := by omega
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X]
    simp [h0, Ne.symm h1]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [q_coeff_one]
    exact X_ne_zero 0

lemma q_constant_factor {c : R} {b : Polynomial R}
    (h : q = Polynomial.C c * b) : IsUnit (Polynomial.C c) := by
  have h1 : X (0 : Fin 3) = c * b.coeff 1 := by
    simpa only [q_coeff_one, Polynomial.coeff_C_mul] using
      congrArg (fun f : Polynomial R => f.coeff 1) h
  have h0 : X (1 : Fin 3) ^ 2 = c * b.coeff 0 := by
    simpa only [q_coeff_zero, Polynomial.coeff_C_mul] using
      congrArg (fun f : Polynomial R => f.coeff 0) h
  rcases (X_prime : Prime (X (0 : Fin 3) : R)).irreducible.isUnit_or_isUnit h1
    with hc | hu
  · exact hc.map Polynomial.C
  · exfalso
    have hx : X (0 : Fin 3) ∣ c := hu.dvd_mul_right.mp (h1 ▸ dvd_rfl)
    obtain ⟨k, hk⟩ := hx.trans (show c ∣ X (1 : Fin 3) ^ 2 from ⟨b.coeff 0, h0⟩)
    have he := congrArg (eval (Pi.single (1 : Fin 3) (1 : ℂ))) hk
    simp at he

lemma q_irreducible : Irreducible q := by
  have hq : q ≠ 0 := by
    intro h
    simpa [h] using q_degree
  apply irreducible_iff.mpr
  constructor
  · intro hu
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hu
    simpa [← hc] using q_degree
  · intro a b h
    have ha : a ≠ 0 := left_ne_zero_of_mul (h ▸ hq)
    have hb : b ≠ 0 := right_ne_zero_of_mul (h ▸ hq)
    have hdeg := q_degree
    rw [h, Polynomial.natDegree_mul ha hb] at hdeg
    have hz : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
    rcases hz with hza | hzb
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hza] at h ⊢
      exact q_constant_factor h
    · right
      rw [mul_comm, Polynomial.eq_C_of_natDegree_eq_zero hzb] at h
      rw [Polynomial.eq_C_of_natDegree_eq_zero hzb]
      exact q_constant_factor h

lemma quadric_irreducible : Irreducible quadric := by
  apply (MulEquiv.irreducible_iff (finSuccEquiv ℂ 3).toRingEquiv.toMulEquiv).mp
  change Irreducible (finSuccEquiv ℂ 3 quadric)
  rw [quadric_image]
  exact q_irreducible

lemma quadric_homogeneous : quadric.IsHomogeneous 2 := by
  exact ((isHomogeneous_X ℂ (0 : Fin 4)).mul (isHomogeneous_X ℂ 1)).add
    ((isHomogeneous_X ℂ (2 : Fin 4)).pow 2)

def mults (i : Fin 3) : ℕ := if i = 0 then 2 else 1

def index (i : Fin 3) : Fin 4 := if i = 0 then 3 else if i = 1 then 0 else 1

lemma quadric_mult (i : Fin 3) :
    multiplicityAtLeast quadric (Pi.single (index i) 1) (mults i) := by
  intro s hs
  fin_cases i
  · have hl : s.length < 2 := by simpa [mults] using hs
    cases s with
    | nil => simp [repeatedDerivative, quadric, index]
    | cons j s =>
      have hls : s.length + 1 < 2 := hl
      have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
      subst s
      fin_cases j <;> simp [repeatedDerivative, quadric, index, pow_two]
  · have hl : s.length < 1 := hs
    have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    simp [repeatedDerivative, quadric, index]
  · have hl : s.length < 1 := hs
    have hz : s = [] := List.length_eq_zero_iff.mp (by omega)
    subst s
    simp [repeatedDerivative, quadric, index]

def columns {K : Type} [Zero K] [One K] (p : Fin 3 → Fin 4 → K) :
    Matrix (Fin 4) (Fin 4) K :=
  fun i j => if j = 0 then p 1 i else if j = 1 then p 2 i else
    if j = 2 then (if i = 2 then 1 else 0) else p 0 i

lemma columns_mul {p : Tuple 2} (i : Fin 3) :
    (columns p).mulVec (Pi.single (index i) 1) = p i := by
  rw [Matrix.mulVec_single]
  fin_cases i <;> ext j <;> simp [columns, index, Matrix.col]

lemma admits_quadric (p : Tuple 2) (h : IsUnit (columns p).det) : admitsSurface p mults 2 := by
  refine ⟨(columns p)⁻¹, quadric, Matrix.isUnit_nonsing_inv_det _ h,
    quadric_homogeneous, quadric_irreducible, ?_⟩
  intro i
  rw [← columns_mul (p := p) i, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]
  exact quadric_mult i

noncomputable def minor : MvPolynomial (Fin 3 × Fin 4) ℂ :=
  (columns (fun i j => X (i, j) : Fin 3 → Fin 4 → MvPolynomial (Fin 3 × Fin 4) ℂ)).det

lemma eval_minor (p : Tuple 2) :
    eval (fun j => p j.1 j.2) minor = (columns p).det := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  change eval (fun j => p j.1 j.2) (columns (fun a b => X (a, b)) i j) = _
  fin_cases j <;> simp [columns, apply_ite]

lemma minor_ne_zero : minor ≠ 0 := by
  let p : Tuple 2 := fun i => Pi.single (index i) 1
  have hp : columns p = 1 := by
    ext i j
    fin_cases j <;> simp [columns, p, index, Pi.single_apply, Matrix.one_apply, eq_comm]
  intro hz
  have he := eval_minor p
  rw [hz, map_zero, hp, Matrix.det_one] at he
  exact zero_ne_one he

lemma bound_fails {d : ℕ} (hd : d ≤ 2) : ¬ proposedBound mults d := by
  intro h
  have hm := Finset.inf'_le mults (Finset.mem_univ (Fin.last 2))
  have hs : Finset.univ.erase (Fin.last 2) = ({0, 1} : Finset (Fin 3)) := by decide
  unfold proposedBound at h
  rw [hs] at h
  simp [mults, Finset.sum_insert] at hm h
  have hi : Finset.univ.inf' Finset.univ_nonempty mults = 0 ∨
      Finset.univ.inf' Finset.univ_nonempty mults = 1 := by omega
  rcases hi with hi | hi <;> rw [hi] at h <;> interval_cases d <;> norm_num at h

end Mo140983

open Mo140983

theorem OMA.solution : type_of% @OMA.S_mo_140983.main := by
  classical
  intro H
  have hm : ∀ i, 0 < mults i := by
    intro i
    unfold mults
    split <;> decide
  obtain ⟨F, hF, hgood⟩ := H 2 mults hm
  have hn : F * minor ≠ 0 := mul_ne_zero hF minor_ne_zero
  have hex : ∃ x : Fin 3 × Fin 4 → ℂ, eval x (F * minor) ≠ 0 := by
    by_contra! h
    apply hn
    apply MvPolynomial.funext
    simpa using h
  obtain ⟨x, hx⟩ := hex
  let p : Tuple 2 := fun i j => x (i, j)
  change eval (fun j => p j.1 j.2) (F * minor) ≠ 0 at hx
  rw [map_mul, eval_minor] at hx
  have ha := admits_quadric p (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hx))
  have hw : ∃ d, admitsSurface p mults d := ⟨2, ha⟩
  have hg := hgood p (left_ne_zero_of_mul hx)
  exact bound_fails (Nat.find_min' hw ha)
    (hg (Nat.find hw) (Nat.find_spec hw) (fun _ he => Nat.find_min' hw he))

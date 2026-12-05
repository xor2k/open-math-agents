import OMAStatements.S_mo_397898

open OMA.S_mo_397898
open Polynomial

lemma oma397898_triple_mul {K : Type*} [Field K] (t x w : K) :
    triple on (Pt.aff 0 0) (Pt.aff 1 t) (Pt.aff x w) ↔ w = x * t := by
  constructor
  · rintro ⟨l, h₀, h₁, hw⟩
    cases l with
    | graph m b =>
      simp only [on, mul_zero, zero_add, mul_one] at h₀ h₁ hw
      subst b
      simp only [add_zero] at h₁ hw
      simpa [h₁, mul_comm] using hw
    | vert c =>
      change (0 : K) = c at h₀
      change (1 : K) = c at h₁
      exact (zero_ne_one (h₀.trans h₁.symm)).elim
    | infinity => exact h₀.elim
  · intro h
    exact ⟨Ln.graph t 0, by simp [on], by simp [on], by simpa [on, mul_comm] using h⟩

lemma oma397898_triple_add {K : Type*} [Field K] (b w v : K) :
    triple on (Pt.dir 1) (Pt.aff 0 b) (Pt.aff w v) ↔ v = b + w := by
  constructor
  · rintro ⟨l, hd, hb, hv⟩
    cases l with
    | graph m c =>
      change (1 : K) = m at hd
      subst m
      simp only [on, one_mul, zero_add] at hb hv
      simpa [hb, add_comm] using hv
    | vert c => exact hd.elim
    | infinity => exact hb.elim
  · intro h
    exact ⟨Ln.graph 1 b, by simp [on], by simp [on], by simpa [on, add_comm] using h⟩

noncomputable def oma397898_poly {K : Type*} [Field K] : List K → K[X]
  | [] => 1
  | b :: bs => C b + X * oma397898_poly bs

lemma oma397898_steps {K : Type*} [Field K] (x : K) (bs : List K) (v : K) :
    steps on Pt.aff (Pt.dir 1) 0 1 x bs v ↔ v = (oma397898_poly bs).eval x := by
  induction bs generalizing v with
  | nil => simp [steps, oma397898_poly]
  | cons b bs ih =>
    simp only [steps, oma397898_poly, oma397898_triple_mul, oma397898_triple_add,
      ih, eval_add, eval_C, eval_mul, eval_X]
    constructor
    · rintro ⟨t, w, rfl, rfl, hv⟩
      exact hv
    · intro hv
      exact ⟨_, _, rfl, rfl, hv⟩

lemma oma397898_poly_monic {K : Type*} [Field K] (bs : List K) :
    (oma397898_poly bs).Monic := by
  induction bs with
  | nil => simpa [oma397898_poly] using (monic_one : (1 : K[X]).Monic)
  | cons b bs ih =>
    rw [oma397898_poly]
    apply (monic_X.mul ih).add_of_right
    apply lt_of_le_of_lt degree_C_le
    exact natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_mul ih.ne_zero]; omega)

lemma oma397898_poly_pos {K : Type*} [Field K] (b : K) (bs : List K) :
    0 < (oma397898_poly (b :: bs)).degree := by
  have h := (oma397898_poly_monic bs).ne_zero
  have hlt : (C b).natDegree < (X * oma397898_poly bs).natDegree := by
    rw [natDegree_C, natDegree_X_mul h]
    omega
  apply natDegree_pos_iff_degree_pos.mp
  rw [oma397898_poly, add_comm, natDegree_add_eq_left_of_natDegree_lt hlt,
    natDegree_X_mul h]
  omega

lemma oma397898_representation {K : Type*} [Field K] (p : K[X]) (hp : p.Monic) :
    ∃ bs, oma397898_poly bs = p := by
  generalize he : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : p.natDegree = 0
    · have hc : p.coeff 0 = 1 := by
        calc
          p.coeff 0 = p.leadingCoeff := by rw [← hn, coeff_natDegree]
          _ = 1 := hp
      exact ⟨[], by simpa [oma397898_poly, hc] using (eq_C_of_natDegree_eq_zero hn).symm⟩
    · have hs : C (p.coeff 0) + X * p.divX = p := by
        rw [add_comm, X_mul_divX_add]
      have hq : p.divX ≠ 0 := by
        intro hz
        have hc : C (p.coeff 0) = p := by simpa [hz] using hs
        exact hn (by rw [← hc, natDegree_C])
      have hlt : (C (p.coeff 0)).natDegree < (X * p.divX).natDegree := by
        rw [natDegree_C, natDegree_X_mul hq]
        omega
      have hd : p.divX.natDegree < n := by
        have hd' := natDegree_add_eq_left_of_natDegree_lt hlt
        rw [add_comm, hs, natDegree_X_mul hq] at hd'
        omega
      have hdeg : (C (p.coeff 0)).degree < (X * p.divX).degree :=
        lt_of_le_of_lt degree_C_le
          (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_X_mul hq]; omega))
      have hpm : p.divX.Monic := by
        have hl := leadingCoeff_add_of_degree_lt hdeg
        rw [hs, leadingCoeff_mul, leadingCoeff_X, one_mul] at hl
        exact hl.symm.trans hp
      obtain ⟨bs, hbs⟩ := ih p.divX.natDegree hd p.divX hpm rfl
      exact ⟨p.coeff 0 :: bs, by rw [oma397898_poly, hbs, hs]⟩

theorem OMA.solution : type_of% @OMA.S_mo_397898.main := by
  intro K _
  constructor
  · intro h
    letI := h
    intro b bs
    obtain ⟨x, hx⟩ :=
      IsAlgClosed.exists_root (oma397898_poly (b :: bs)) (oma397898_poly_pos b bs).ne'
    exact ⟨x, (oma397898_steps x (b :: bs) 0).mpr (IsRoot.def.mp hx).symm⟩
  · intro h
    apply IsAlgClosed.of_exists_root K
    intro p hp hi
    have hpos := degree_pos_of_irreducible hi
    obtain ⟨bs, hbs⟩ := oma397898_representation p hp
    cases bs with
    | nil =>
      subst p
      simp [oma397898_poly] at hpos
    | cons b bs =>
      obtain ⟨x, hx⟩ := h b bs
      exact ⟨x, hbs ▸ ((oma397898_steps x (b :: bs) 0).mp hx).symm⟩

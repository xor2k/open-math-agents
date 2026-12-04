import OMAStatements.S_mo_340220
open OMA.S_mo_340220
open scoped BigOperators
namespace YoungProof

abbrev P (k : ℕ) := Equiv.Perm (Fin k)

variable {k : ℕ} {μ : YoungDiagram} (T : Fin k ≃ μ.cells)

abbrev row (i : Fin k) := (T i).1.1
abbrev col (i : Fin k) := (T i).1.2
abbrev R (p : P k) := ∀ i, row T (p i) = row T i
abbrev C (p : P k) := ∀ i, col T (p i) = col T i

lemma cell_ext {i j : Fin k} (h : row T i = row T j) (g : col T i = col T j) :
    i = j :=
  T.injective (Subtype.ext (Prod.ext h g))

lemma factor (p : P k)
    (h : ∀ i j, col T i = col T j → row T (p i) = row T (p j) → i = j) :
    ∃ r q : P k, R T r ∧ C T q ∧ p = r * q := by
  classical
  have valid (i : Fin k) : (row T (p i), col T i) ∈ μ.cells := by
    let d := row T (p i)
    let cols := Finset.univ.image (col T)
    let A (c : ℕ) := (Finset.univ : Finset (Fin k)).filter
      (fun j => col T j = c ∧ row T (p j) < d)
    let B (c : ℕ) := (Finset.univ : Finset (Fin k)).filter
      (fun j => col T j = c ∧ row T j < d)
    have bound (c : ℕ) : (A c).card ≤ (B c).card := by
      by_cases hc : (d,c) ∈ μ.cells
      · have hm (j : Fin k) (hj : j ∈ A c) : (row T (p j), c) ∈ μ.cells :=
          μ.isLowerSet (show (row T (p j), c) ≤ (d,c) from
            ⟨(Finset.mem_filter.mp hj).2.2.le, le_rfl⟩) hc
        refine Finset.card_le_card_of_injOn
          (fun j => if hj : j ∈ A c then T.symm ⟨_, hm j hj⟩ else j) ?_ ?_
        · intro j hj
          change j ∈ A c at hj
          have hj' := (Finset.mem_filter.mp hj).2
          simp [hj, B, row, col, hj'.2]
        · intro j hj l hl e
          change j ∈ A c at hj
          change l ∈ A c at hl
          simp only [dif_pos hj, dif_pos hl] at e
          apply h
          · exact (Finset.mem_filter.mp hj).2.1.trans (Finset.mem_filter.mp hl).2.1.symm
          · exact congrArg (fun x => x.val.1) (T.symm.injective e)
      · have low (j : Fin k) (hj : col T j = c) : row T j < d := by
          by_contra! hn
          exact hc (μ.isLowerSet (show (d,c) ≤ (T j).val from ⟨hn, hj.ge⟩) (T j).property)
        exact Finset.card_le_card (fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.1, low j (Finset.mem_filter.mp hj).2.1⟩)
    have count (f : P k) :
        (∑ c ∈ cols, ((Finset.univ : Finset (Fin k)).filter
          (fun j => col T j = c ∧ row T (f j) < d)).card) =
          ∑ j : Fin k, if row T (f j) < d then 1 else 0 := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single (col T j)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · intro hc
        exact (hc (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).elim
    have totals : (∑ c ∈ cols, (A c).card) = ∑ c ∈ cols, (B c).card := by
      exact (count p).trans ((Equiv.sum_comp p (fun j => if row T j < d then (1 : ℕ) else 0)).trans (count 1).symm)
    by_contra hm
    have low (j : Fin k) (hj : col T j = col T i) : row T j < d := by
      by_contra! hn
      exact hm (μ.isLowerSet (show (d,col T i) ≤ (T j).val from ⟨hn, hj.ge⟩) (T j).property)
    have lt : (A (col T i)).card < (B (col T i)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro j hj
        have hc := (Finset.mem_filter.mp hj).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, low j hc⟩
      · intro eq
        have hi : i ∈ B (col T i) := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, low i rfl⟩
        rw [← eq] at hi
        exact (Nat.lt_irrefl d) (Finset.mem_filter.mp hi).2.2
    exact (ne_of_lt (Finset.sum_lt_sum (fun c _ => bound c)
      ⟨col T i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, lt⟩)) totals
  let f (i : Fin k) := T.symm ⟨_, valid i⟩
  have hf : Function.Injective f := by
    intro i j e
    have e' := congrArg (fun x : μ.cells => x.val) (T.symm.injective e)
    have e'' : (row T (p i), col T i) = (row T (p j), col T j) := e'
    have ec := congrArg Prod.snd e''
    have er := congrArg Prod.fst e''
    exact h i j ec er
  let q : P k := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have cq : C T q := by
    intro i
    change (T (T.symm _)).val.2 = _
    rw [T.apply_symm_apply]
  have rq (i : Fin k) : row T (q i) = row T (p i) := by
    change (T (T.symm _)).val.1 = _
    rw [T.apply_symm_apply]
  refine ⟨p * q⁻¹, q, ?_, cq, by group⟩
  intro i
  change row T (p (q.symm i)) = row T i
  rw [← rq, q.apply_symm_apply]

open MonoidAlgebra

noncomputable abbrev D (p : P k) : GroupAlg k := single p 1
abbrev sg (p : P k) : ℂ := ((Equiv.Perm.sign p : ℤ) : ℂ)

lemma sg_mul (p q : P k) : sg (p*q) = sg p * sg q := by
  simp [sg]

lemma sg_swap {i j : Fin k} (h : i ≠ j) : sg (Equiv.swap i j) = -1 := by
  classical
  simp [sg, Equiv.Perm.sign_swap h]

lemma coeffs {ι : Type*} (s : Finset ι) (f : ι → GroupAlg k) (p : P k) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  rw [coeff_sum, Finsupp.finsetSum_apply]

lemma ac (p : P k) : (rowSymmetrizer T).coeff p = if R T p then 1 else 0 := by
  classical
  simp [rowSymmetrizer, coeff_single, Finsupp.single_apply, rowGroup,
    Finset.sum_ite_eq']

lemma bc (p : P k) : (colAntisymmetrizer T).coeff p = if C T p then sg p else 0 := by
  classical
  simp [colAntisymmetrizer, coeff_single, Finsupp.single_apply, colGroup,
    Finset.sum_ite_eq']

lemma ract (r : P k) (hr : R T r) :
    D r * rowSymmetrizer T = rowSymmetrizer T := by
  apply MonoidAlgebra.ext
  ext p
  rw [coeff_single_mul_apply, one_mul, ac, ac]
  congr 1
  apply propext
  have hh (i : Fin k) : row T (r⁻¹ i) = row T i := by
    simpa using (hr (r⁻¹ i)).symm
  simp only [R, Equiv.Perm.mul_apply, hh]

lemma cact (q : P k) (hq : C T q) :
    colAntisymmetrizer T * D q = sg q • colAntisymmetrizer T := by
  classical
  apply MonoidAlgebra.ext
  ext p
  rw [coeff_mul_single_apply, mul_one, coeff_smul, Finsupp.smul_apply, bc, bc]
  have hh (i : Fin k) : col T (q⁻¹ i) = col T i := by
    simpa using (hq (q⁻¹ i)).symm
  have he : C T (p*q⁻¹) ↔ C T p := by
    constructor
    · intro hp i
      simpa [hq i] using hp (q i)
    · intro hp i
      exact (hp (q⁻¹ i)).trans (hh i)
  by_cases hp : C T p
  · rw [if_pos (he.mpr hp), if_pos hp]
    have hs : sg (p*q⁻¹) * sg q = sg p := by rw [← sg_mul]; congr 1; group
    have hq2 : sg q * sg q = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [sg, h]
    calc
      sg (p*q⁻¹) = (sg (p*q⁻¹) * sg q) * sg q := by rw [mul_assoc, hq2, mul_one]
      _ = sg q • sg p := by rw [hs, smul_eq_mul, mul_comm]
  · rw [if_neg (mt he.mp hp), if_neg hp, smul_zero]

lemma cr (r : P k) (hr : R T r) :
    D r * youngSymmetrizer T = youngSymmetrizer T := by
  rw [youngSymmetrizer, ← mul_assoc, ract T r hr]

lemma cc (q : P k) (hq : C T q) :
    youngSymmetrizer T * D q = sg q • youngSymmetrizer T := by
  rw [youngSymmetrizer, mul_assoc, cact T q hq, mul_smul_comm]

lemma mulcoeff (x y : GroupAlg k) (p : P k) :
    (x*y).coeff p = ∑ q : P k, x.coeff q * y.coeff (q⁻¹*p) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype]
  simp

lemma c_one : (youngSymmetrizer T).coeff 1 = 1 := by
  classical
  rw [youngSymmetrizer, mulcoeff, Finset.sum_eq_single 1]
  · simp [ac, bc, R, C, sg]
  · intro p _ hp
    rw [ac, bc]
    split_ifs with hr hc
    · exfalso
      apply hp
      apply Equiv.ext
      intro i
      apply cell_ext T (hr i)
      simpa using (hc (p i)).symm
    all_goals simp
  · simp

lemma swap_stab (f : Fin k → ℕ) {i j : Fin k} (h : f i = f j) (l : Fin k) :
    f (Equiv.swap i j l) = f l := by
  simp only [Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · simpa [h₁] using h.symm
  · simpa [h₂] using h
  · rfl

lemma eig_coeff (x : GroupAlg k)
    (hx : ∀ r, R T r → D r * x = x)
    (hy : ∀ q, C T q → x * D q = sg q • x)
    (p : P k) :
    x.coeff p = (youngSymmetrizer T).coeff p * x.coeff 1 := by
  classical
  have left (r : P k) (hr : R T r) (s : P k) : x.coeff (r*s) = x.coeff s := by
    simpa [coeff_single_mul_apply, ← mul_assoc] using
      (congrArg (fun y : GroupAlg k => y.coeff (r*s)) (hx r hr)).symm
  have right (q : P k) (hq : C T q) (s : P k) :
      x.coeff s = sg q * x.coeff (s*q) := by
    simpa [coeff_mul_single_apply, mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul] using
      congrArg (fun y : GroupAlg k => y.coeff (s*q)) (hy q hq)
  have right' (q : P k) (hq : C T q) (s : P k) :
      x.coeff (s*q) = sg q * x.coeff s := by
    have hq2 : sg q * sg q = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [sg, h]
    conv_rhs => rw [right q hq s]
    rw [← mul_assoc, hq2, one_mul]
  have aux (y : GroupAlg k)
      (hl : ∀ r, R T r → ∀ s, y.coeff (r*s) = y.coeff s)
      (hh : ∀ q, C T q → ∀ s, y.coeff (s*q) = sg q * y.coeff s) :
      y.coeff p = (if ∃ r q : P k, R T r ∧ C T q ∧ p = r*q
        then (youngSymmetrizer T).coeff p else 0) * y.coeff 1 := by
    by_cases h : ∃ r q : P k, R T r ∧ C T q ∧ p = r*q
    · simp only [if_pos h]
      obtain ⟨r,q,hr,hq,rfl⟩ := h
      rw [hl r hr, ← one_mul q, hh q hq 1, one_mul]
      have h₁ := congrArg (fun z : GroupAlg k => z.coeff (r*q)) (cr T r hr)
      have h₂ := congrArg (fun z : GroupAlg k => z.coeff q) (cc T q hq)
      simp [coeff_single_mul_apply, ← mul_assoc] at h₁
      simp [coeff_mul_single_apply, coeff_smul, Finsupp.smul_apply, c_one T, smul_eq_mul] at h₂
      have hq2 : sg q * sg q = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [sg, h]
      have hh₂ : (youngSymmetrizer T).coeff q = sg q := by
        calc
          _ = (sg q * sg q) * (youngSymmetrizer T).coeff q := by rw [hq2, one_mul]
          _ = _ := by rw [mul_assoc, ← h₂, mul_one]
      rw [← h₁, hh₂]
    · simp only [if_neg h, zero_mul]
      have hn : ¬ (∀ i j, col T i = col T j → row T (p i) = row T (p j) → i = j) :=
        fun hp => h (factor T p hp)
      push Not at hn
      obtain ⟨i,j,hc,hr,hne⟩ := hn
      let r : P k := Equiv.swap (p i) (p j)
      let q : P k := Equiv.swap i j
      have he : r*p = p*q := by
        apply Equiv.ext
        intro l
        change Equiv.swap (p i) (p j) (p l) = p (Equiv.swap i j l)
        simp only [Equiv.swap_apply_def, p.injective.eq_iff]
        split_ifs <;> rfl
      have hz := (hl r (swap_stab (row T) hr) p).symm.trans
        ((congrArg y.coeff he).trans (hh q (swap_stab (col T) hc) p))
      rw [show sg q = -1 from sg_swap hne, neg_one_mul] at hz
      linear_combination hz / 2
  have hcx (r : P k) (hr : R T r) (s : P k) :
      (youngSymmetrizer T).coeff (r*s) = (youngSymmetrizer T).coeff s := by
    simpa [coeff_single_mul_apply, ← mul_assoc] using
      (congrArg (fun y : GroupAlg k => y.coeff (r*s)) (cr T r hr)).symm
  have hcy (q : P k) (hq : C T q) (s : P k) :
      (youngSymmetrizer T).coeff (s*q) = sg q * (youngSymmetrizer T).coeff s := by
    have hh := congrArg (fun y : GroupAlg k => y.coeff (s*q)) (cc T q hq)
    simp [coeff_mul_single_apply, mul_assoc, coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hh
    have hq2 : sg q * sg q = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [sg, h]
    conv_rhs => rw [hh]
    rw [← mul_assoc, hq2, one_mul]
  have he := aux (youngSymmetrizer T) hcx hcy
  rw [c_one T, mul_one] at he
  rw [aux x left right', ← he]

lemma wc (p : P k) :
    (omega T).coeff p = ∑ q : P k, (youngSymmetrizer T).coeff (q⁻¹*p*q) := by
  classical
  unfold omega
  rw [coeffs]
  apply Finset.sum_congr rfl
  intro q _
  simp [coeff_mul_single_apply, coeff_single_mul_apply, mul_assoc]

lemma wconj (p g : P k) :
    (omega T).coeff (g*p*g⁻¹) = (omega T).coeff p := by
  classical
  rw [wc, wc]
  rw [← Equiv.sum_comp (Equiv.mulLeft g)]
  apply Finset.sum_congr rfl
  intro q _
  change (youngSymmetrizer T).coeff ((g*q)⁻¹*(g*p*g⁻¹)*(g*q)) = _
  congr 1
  group

lemma wcomm (g : P k) : D g * omega T = omega T * D g := by
  apply MonoidAlgebra.ext
  ext p
  rw [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one]
  simpa [mul_assoc] using (wconj T (g⁻¹*p) g).symm

lemma winv (p : P k) : (omega T).coeff p⁻¹ = (omega T).coeff p := by
  have hc : IsConj p p⁻¹ := Equiv.Perm.isConj_iff_cycleType_eq.mpr
    (Equiv.Perm.cycleType_inv p).symm
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  rw [← hg, wconj]

lemma wone : (omega T).coeff 1 = (Fintype.card (P k) : ℂ) := by
  classical
  simp [wc, c_one T]

lemma c_real (p : P k) : (starRingEnd ℂ) ((youngSymmetrizer T).coeff p) =
    (youngSymmetrizer T).coeff p := by
  classical
  rw [youngSymmetrizer, mulcoeff, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [ac, bc]
  split_ifs <;> simp [sg]

lemma w_real (p : P k) : (starRingEnd ℂ) ((omega T).coeff p) = (omega T).coeff p := by
  classical
  simp [wc, map_sum, c_real]

lemma wc_real (p : P k) : (starRingEnd ℂ) ((omega T * youngSymmetrizer T).coeff p) =
    (omega T * youngSymmetrizer T).coeff p := by
  classical
  simp [mulcoeff, map_sum, w_real, c_real]

lemma wsquare (m : ℂ) (hm : omega T * youngSymmetrizer T = m • youngSymmetrizer T) :
    omega T * omega T = m • omega T := by
  classical
  conv_lhs => rhs; unfold omega
  rw [Finset.mul_sum]
  conv_rhs => rhs; unfold omega
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  change omega T * (D g * youngSymmetrizer T * D g⁻¹) = m • (D g * youngSymmetrizer T * D g⁻¹)
  calc
    _ = D g * (omega T * youngSymmetrizer T) * D g⁻¹ := by
      simp only [← mul_assoc, ← wcomm T g]
    _ = _ := by rw [hm, mul_smul_comm, smul_mul_assoc]

lemma w_pos : 0 < ((omega T * omega T).coeff 1).re := by
  classical
  rw [mulcoeff]
  simp only [mul_one, winv T]
  have hr (q : P k) : (((omega T).coeff q).re : ℂ) = (omega T).coeff q :=
    Complex.conj_eq_iff_re.mp (w_real T q)
  have he : (∑ q : P k, (omega T).coeff q * (omega T).coeff q) =
      ↑(∑ q : P k, ((omega T).coeff q).re * ((omega T).coeff q).re) := by
    rw [Complex.ofReal_sum]
    simp only [Complex.ofReal_mul, hr]
  rw [he, Complex.ofReal_re]
  apply Finset.sum_pos'
  · intro q _
    exact mul_self_nonneg _
  · refine ⟨1, Finset.mem_univ _, ?_⟩
    rw [wone]
    have hn : 0 < Fintype.card (P k) := Fintype.card_pos
    have hh : 0 < (Fintype.card (P k) : ℝ) := by exact_mod_cast hn
    simpa only [Complex.natCast_re] using mul_pos hh hh

end YoungProof

theorem OMA.solution : type_of% @OMA.S_mo_340220.main := by
  classical
  intro k μ T
  have hn : omega T ≠ 0 := by
    intro hz
    have hp := YoungProof.w_pos T
    simp [hz] at hp
  let m := (omega T * youngSymmetrizer T).coeff 1
  have hm : omega T * youngSymmetrizer T = m • youngSymmetrizer T := by
    apply MonoidAlgebra.ext
    ext p
    rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm m]
    apply YoungProof.eig_coeff T
    · intro r hr
      rw [← mul_assoc, YoungProof.wcomm T r, mul_assoc, YoungProof.cr T r hr]
    · intro q hq
      rw [mul_assoc, YoungProof.cc T q hq, mul_smul_comm]
  have he := YoungProof.wsquare T m hm
  have hr : (m.re : ℂ) = m := Complex.conj_eq_iff_re.mp (YoungProof.wc_real T 1)
  refine ⟨hn, m.re, ?_, by rw [hr]; exact he⟩
  intro hz
  have hzero : m = 0 := by simpa [hz] using hr.symm
  have hp := YoungProof.w_pos T
  simp [he, hzero] at hp

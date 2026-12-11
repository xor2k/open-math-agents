import OMAStatements.S_mo_317717

namespace OMA.Helper
open OMA.S_mo_317717 MeasureTheory Set

lemma norm_sub_le_of {n : ℕ} (x y : Sample n) (δ : ℝ) (h : ∀ j, |x j - y j| ≤ δ) (i : Fin n) :
    ‖vehicle x i - vehicle y i‖ ≤ 2 * δ ∧ ‖rider x i - rider y i‖ ≤ 2 * δ := by
  constructor
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [vehicle, Complex.sub_re, Complex.sub_im]
    linarith [h (i,0), h (i,1)]
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [rider, Complex.sub_re, Complex.sub_im]
    linarith [h (i,2), h (i,3)]

lemma route_le {n : ℕ} (x y : Sample n) (δ : ℝ) (h : ∀ j, |x j - y j| ≤ δ)
    (p : Equiv.Perm (Fin n)) : route x p ≤ route y p + 4 * n * δ := by
  unfold route
  have key : ∀ i, ‖vehicle x (p i) - rider x i‖ ≤ ‖vehicle y (p i) - rider y i‖ + 4 * δ := by
    intro i
    have h1 := (norm_sub_le_of x y δ h (p i)).1
    have h2 := (norm_sub_le_of x y δ h i).2
    have e : vehicle x (p i) - rider x i = (vehicle y (p i) - rider y i) +
        ((vehicle x (p i) - vehicle y (p i)) - (rider x i - rider y i)) := by ring
    rw [e]
    calc _ ≤ ‖vehicle y (p i) - rider y i‖ +
          ‖(vehicle x (p i) - vehicle y (p i)) - (rider x i - rider y i)‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_sub_le (vehicle x (p i) - vehicle y (p i)) (rider x i - rider y i)]
  calc ∑ i, ‖vehicle x (p i) - rider x i‖ ≤ ∑ i, (‖vehicle y (p i) - rider y i‖ + 4 * δ) :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

lemma cost_le {n : ℕ} (x y : Sample n) (δ : ℝ) (h : ∀ j, |x j - y j| ≤ δ) :
    cost x ≤ cost y + 4 * n * δ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := Equiv.Perm (Fin n))) (route y)
  unfold cost
  rw [hp]
  exact (Finset.inf'_le _ (Finset.mem_univ p)).trans (route_le x y δ h p)

lemma cost_abs {n : ℕ} (x y : Sample n) (δ : ℝ) (h : ∀ j, |x j - y j| ≤ δ) :
    |cost x - cost y| ≤ 4 * n * δ := by
  have h' : ∀ j, |y j - x j| ≤ δ := fun j => by rw [abs_sub_comm]; exact h j
  rw [abs_le]; constructor <;> linarith [cost_le x y δ h, cost_le y x δ h']

lemma mk_cont {n : ℕ} (j k : Coord n) :
    Continuous fun x : Sample n => (⟨x j, x k⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun x : Sample n => (x j, x k)) (by fun_prop)

lemma cost_cont (n : ℕ) : Continuous (cost (n := n)) := by
  unfold cost
  refine Continuous.finset_inf'_apply _ (fun p _ => ?_)
  unfold route
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine Continuous.norm (Continuous.sub ?_ ?_)
  · unfold vehicle
    exact mk_cont _ _
  · unfold rider
    exact mk_cont _ _

def box {n : ℕ} (m : ℕ) (a : Coord n → Fin m) : Set (Sample n) :=
  pi univ fun j => Ico (((a j).val : ℝ) / m) ((((a j).val : ℝ) + 1) / m)

lemma cube_eq (n m : ℕ) (hm : 0 < m) : cube n = ⋃ a : Coord n → Fin m, box m a := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  ext x
  simp only [cube, box, mem_pi, mem_univ, true_implies, mem_Ico, mem_iUnion]
  constructor
  · intro hx
    refine ⟨fun j => ⟨⌊(m:ℝ) * x j⌋₊, ?_⟩, fun j => ?_⟩
    · have := (hx j).2
      rw [Nat.floor_lt (by nlinarith [(hx j).1])]
      nlinarith
    · simp only
      rw [div_le_iff₀ hm', lt_div_iff₀ hm']
      constructor
      · have := Nat.floor_le (a := (m:ℝ) * x j) (by nlinarith [(hx j).1])
        linarith
      · have := Nat.lt_floor_add_one ((m:ℝ) * x j)
        linarith
  · rintro ⟨a, ha⟩ j
    obtain ⟨h1, h2⟩ := ha j
    have h3 : ((a j).val : ℝ) + 1 ≤ m := by exact_mod_cast (a j).isLt
    constructor
    · exact le_trans (by positivity) h1
    · exact lt_of_lt_of_le h2 (by rw [div_le_one hm']; exact h3)

lemma box_disj (n m : ℕ) (hm : 0 < m) : Pairwise (Function.onFun Disjoint (box (n := n) m)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro x hxa hxb
  apply hab
  funext j
  simp only [box, mem_pi, mem_univ, true_implies, mem_Ico] at hxa hxb
  obtain ⟨h1, h2⟩ := hxa j
  obtain ⟨h3, h4⟩ := hxb j
  have e1 : ((a j).val : ℝ) < (b j).val + 1 := by
    have := lt_of_le_of_lt h1 h4
    rwa [div_lt_div_iff_of_pos_right hm'] at this
  have e2 : ((b j).val : ℝ) < (a j).val + 1 := by
    have := lt_of_le_of_lt h3 h2
    rwa [div_lt_div_iff_of_pos_right hm'] at this
  have e1' : (a j).val < (b j).val + 1 := by exact_mod_cast e1
  have e2' : (b j).val < (a j).val + 1 := by exact_mod_cast e2
  exact Fin.ext (by omega)

lemma box_vol {n m : ℕ} (hm : 0 < m) (a : Coord n → Fin m) :
    volume (box m a) = ENNReal.ofReal (1 / (m:ℝ) ^ (4 * n)) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [box, Real.volume_pi_Ico]
  have : ∀ j : Coord n, (((a j).val : ℝ) + 1) / m - ((a j).val : ℝ) / m = 1 / m := by
    intro j; field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp [Fintype.card_prod, Fintype.card_fin, mul_comm]

end OMA.Helper

open OMA.S_mo_317717 OMA.Helper MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_317717.main := by
  intro n m hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hvol : ∀ a : Coord n → Fin m, volume.real (box m a) = 1 / (m:ℝ) ^ (4 * n) := by
    intro a; rw [Measure.real, box_vol hm, ENNReal.toReal_ofReal (by positivity)]
  have hfin : ∀ a : Coord n → Fin m, volume (box m a) < ⊤ := by
    intro a; rw [box_vol hm]; exact ENNReal.ofReal_lt_top
  have hint : ∀ a : Coord n → Fin m, IntegrableOn cost (box m a) volume := by
    intro a
    refine IntegrableOn.mono_set (t := pi univ fun j => Icc (((a j).val : ℝ) / m)
      ((((a j).val : ℝ) + 1) / m)) ?_ ?_
    · exact (cost_cont n).continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
    · exact pi_mono fun _ _ => Ico_subset_Icc_self
  have hmeas : ∀ a : Coord n → Fin m, MeasurableSet (box m a) := by
    intro a
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have h1 : expected n = ∑ a : Coord n → Fin m, ∫ x in box m a, cost x := by
    rw [expected, cube_eq n m hm]
    exact integral_iUnion_fintype hmeas (box_disj n m hm) hint
  have h2 : gridMean n m = ∑ a : Coord n → Fin m, ∫ x in box m a, cost (corner a) := by
    rw [gridMean, Finset.sum_div]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [setIntegral_const, hvol, smul_eq_mul]
    ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have h3 : ∀ a : Coord n → Fin m, |(∫ x in box m a, cost x) - ∫ x in box m a, cost (corner a)|
      ≤ 4 * n / m * (1 / (m:ℝ) ^ (4 * n)) := by
    intro a
    have hc : IntegrableOn (fun _ : Sample n => cost (corner a)) (box m a) volume :=
      integrableOn_const (hfin a).ne
    have e : ∫ x in box m a, (cost x - cost (corner a)) =
        (∫ x in box m a, cost x) - ∫ x in box m a, cost (corner a) := integral_sub (hint a) hc
    have hb : ∀ x ∈ box m a, ‖cost x - cost (corner a)‖ ≤ 4 * n / m := by
      intro x hx
      rw [Real.norm_eq_abs]
      have := cost_abs x (corner a) (1 / m) (fun j => ?_)
      · calc _ ≤ _ := this
          _ = _ := by ring
      · simp only [box, mem_pi, mem_univ, true_implies, mem_Ico] at hx
        obtain ⟨u, v⟩ := hx j
        simp only [corner]
        rw [abs_le]
        constructor
        · have : (0:ℝ) ≤ 1 / m := by positivity
          linarith
        · have : (((a j).val : ℝ) + 1) / m = (a j).val / m + 1 / m := by ring
          linarith
    have := norm_setIntegral_le_of_norm_le_const (hfin a) hb
    rw [← e, ← hvol a, ← Real.norm_eq_abs]
    exact this
  calc _ ≤ ∑ a : Coord n → Fin m, |(∫ x in box m a, cost x) - ∫ x in box m a, cost (corner a)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Coord n → Fin m, 4 * n / m * (1 / (m:ℝ) ^ (4 * n)) :=
        Finset.sum_le_sum fun a _ => h3 a
    _ = 4 * n / m := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have : ((m:ℝ) ^ (n * 4)) = (m:ℝ) ^ (4 * n) := by rw [mul_comm]
        rw [this]
        field_simp

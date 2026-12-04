import OMAStatements.S_mo_299998

open OMA.S_mo_299998

namespace OMA.Mo299998

variable {K : Type} [Field K] {n : ℕ} {i : Fin n}

def chart (x : Fin i.val → K) (j : Fin n) : K :=
  if h : j.val < i.val then x ⟨j.val, h⟩ else if j = i then 1 else 0

lemma chart_at (x : Fin i.val → K) : chart x i = 1 := by
  simp [chart]

lemma chart_below (x : Fin i.val → K) {j : Fin n} (h : j < i) :
    chart x j = x ⟨j.val, h⟩ := by
  exact dif_pos h

lemma chart_above (x : Fin i.val → K) {j : Fin n} (h : i < j) : chart x j = 0 := by
  have h' : ¬ j.val < i.val := not_lt_of_ge (le_of_lt h)
  simp [chart, h', ne_of_gt h]

lemma chart_ne_zero (x : Fin i.val → K) : chart x ≠ 0 := by
  intro h
  have hi := congrFun h i
  rw [chart_at] at hi
  exact one_ne_zero hi

def toProjective (p : Σ i : Fin n, Fin i.val → K) : Projectivization K (Fin n → K) :=
  Projectivization.mk K (chart p.2) (chart_ne_zero p.2)

lemma toProjective_injective :
    Function.Injective (toProjective (K := K) (n := n)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  dsimp only [toProjective] at h
  obtain ⟨a, hscale⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h.symm
  have he (k : Fin n) : a * chart x k = chart y k := congrFun hscale k
  have ha : (a : K) ≠ 0 := a.ne_zero
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have hh := he j
      rw [chart_above x hij, mul_zero, chart_at] at hh
      exact (zero_ne_one hh).elim
    · exact hij
    · have hh := he i
      rw [chart_at, mul_one, chart_above y hij] at hh
      exact (ha hh).elim
  subst j
  have ha1 : (a : K) = 1 := by
    simpa only [chart_at, mul_one] using he i
  apply congrArg (Sigma.mk i)
  funext k
  let l : Fin n := ⟨k.val, k.isLt.trans i.isLt⟩
  have hl : l < i := k.isLt
  simpa only [ha1, one_mul, chart_below _ hl] using he l

lemma toProjective_surjective :
    Function.Surjective (toProjective (K := K) (n := n)) := by
  classical
  apply Projectivization.ind
  intro v hv
  let s := Finset.univ.filter fun k : Fin n => v k ≠ 0
  have hs : s.Nonempty := by
    by_contra hn
    apply hv
    funext k
    change v k = 0
    by_contra hk
    exact hn ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  let i := s.max' hs
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hzero (k : Fin n) (hk : i < k) : v k = 0 := by
    by_contra hk0
    exact (not_le_of_gt hk) (Finset.le_max' s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0⟩))
  let x (k : Fin i.val) : K := v ⟨k.val, k.isLt.trans i.isLt⟩ / v i
  refine ⟨⟨i, x⟩, ?_⟩
  symm
  apply (Projectivization.mk_eq_mk_iff K _ _ _ _).mpr
  refine ⟨Units.mk0 (v i) hvi, ?_⟩
  funext k
  change v i * chart x k = v k
  rcases lt_trichotomy k i with hk | hk | hk
  · rw [chart_below x hk]
    change v i * (v k / v i) = v k
    rw [mul_comm, div_mul_cancel₀ _ hvi]
  · subst k
    rw [chart_at, mul_one]
  · rw [chart_above x hk, mul_zero, hzero k hk]

end OMA.Mo299998

theorem OMA.solution : type_of% @OMA.S_mo_299998.main := by
  classical
  have h (K : Type) [Field K] (n : ℕ) :
      Nonempty ((Σ i : Fin n, Fin i.val → K) ≃ Projectivization K (Fin n → K)) :=
    ⟨Equiv.ofBijective _ ⟨OMA.Mo299998.toProjective_injective, OMA.Mo299998.toProjective_surjective⟩⟩
  refine ⟨h, ?_, ?_⟩
  · intro K _ _ n
    obtain ⟨e⟩ := h K n
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp
  · intro n
    simp [Finset.card_powersetCard]

import OMAStatements.S_arxiv_1911_00309

open OMA.S_arxiv_1911_00309
open FirstOrder Language

lemma oma_multiple_realize {Γ α : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (t : orderedGroupLanguage.Term α) (v : α → Γ) (n : ℕ) :
    (multipleTerm t n).realize v = n • t.realize v := by
  induction n with
  | zero =>
    change (0 : Γ) = 0 • t.realize v
    rw [zero_nsmul]
  | succ n ih =>
    change t.realize v + (multipleTerm t n).realize v = (n + 1) • t.realize v
    rw [ih, succ_nsmul, add_comm]

lemma oma_interval_realize {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    (p : ℕ) (x : Γ) :
    (intervalFormula p).Realize (fun _ => x) ↔
      ∀ y : Γ, 0 ≤ y → (y ≤ x ∨ y ≤ -x) → ∃ z : Γ, p • z = y := by
  simp [intervalFormula, Formula.Realize, Relations.boundedFormula₂,
    Relations.boundedFormula, BoundedFormula.Realize, oma_multiple_realize, and_imp,
    Term.realize]
  rfl

def omaInterval {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] (p : ℕ) (x : Γ) : Prop :=
  ∀ y : Γ, 0 ≤ y → y ≤ |x| → ∃ z : Γ, p • z = y

lemma omaInterval_mono {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    {p : ℕ} {a b : Γ} (h : |a| ≤ |b|) (hb : omaInterval p b) : omaInterval p a :=
  fun y hy hya => hb y hy (hya.trans h)

def omaIntervalSubgroup {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (p : ℕ) : AddSubgroup Γ where
  carrier := {x | omaInterval p x}
  zero_mem' := by
    intro y hy hy'
    have h : y = 0 := le_antisymm (by simpa using hy') hy
    exact ⟨0, by simp [h]⟩
  neg_mem' := by
    intro a ha y hy hy'
    exact ha y hy (by simpa using hy')
  add_mem' := by
    intro a b ha hb y hy hy'
    have hsum : y ≤ |a| + |b| := hy'.trans (abs_add_le a b)
    by_cases h : y ≤ |a|
    · exact ha y hy h
    · obtain ⟨u, hu⟩ := ha |a| (abs_nonneg _) le_rfl
      obtain ⟨v, hv⟩ := hb (y - |a|) (sub_nonneg.mpr (le_of_not_ge h))
        (sub_le_iff_le_add.mpr (by simpa [add_comm] using hsum))
      refine ⟨u + v, ?_⟩
      rw [nsmul_add, hu, hv]
      abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_00309.main := by
  intro p hp Γ _ _ _
  let H : AddSubgroup Γ := omaIntervalSubgroup p
  have hmem (x : Γ) : x ∈ H ↔ omaInterval p x := Iff.rfl
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · constructor
    intro a ha b hb x hx
    by_cases h : 0 ≤ x
    · apply (hmem x).2 (omaInterval_mono _ ((hmem b).1 hb))
      rw [abs_of_nonneg h]
      exact hx.2.trans (le_abs_self b)
    · apply (hmem x).2 (omaInterval_mono _ ((hmem a).1 ha))
      rw [abs_of_nonpos (le_of_not_ge h)]
      exact (neg_le_neg hx.1).trans (neg_le_abs a)
  · intro x hx
    have h := (hmem x).1 hx
    obtain ⟨z, hz⟩ := h |x| (abs_nonneg _) le_rfl
    have hzle : |z| ≤ |x| := by
      have hza : p • |z| = |x| := by simpa only [abs_nsmul, abs_abs] using congrArg abs hz
      rw [← hza]
      cases p with
      | zero => exact (hp.ne_zero rfl).elim
      | succ n =>
        rw [succ_nsmul]
        exact le_add_of_nonneg_left (nsmul_nonneg (abs_nonneg z) n)
    have hzmem : z ∈ H := (hmem z).2 (omaInterval_mono hzle h)
    by_cases hxp : 0 ≤ x
    · exact ⟨z, hzmem, by simpa [abs_of_nonneg hxp] using hz⟩
    · exact ⟨-z, H.neg_mem hzmem, by rw [smul_neg, hz, abs_of_nonpos (le_of_not_ge hxp), neg_neg]⟩
  · intro K hK x hx
    apply (hmem x).2
    intro y hy hy'
    have hax : |x| ∈ K := by
      by_cases h : 0 ≤ x
      · simpa [abs_of_nonneg h] using hx
      · simpa [abs_of_nonpos (le_of_not_ge h)] using K.neg_mem hx
    obtain ⟨z, _, hz⟩ := hK.2 y (hK.1.out (K.zero_mem) hax ⟨hy, hy'⟩)
    exact ⟨z, hz⟩
  · intro x
    rw [oma_interval_realize, hmem]
    simp [omaInterval, abs_eq_max_neg]

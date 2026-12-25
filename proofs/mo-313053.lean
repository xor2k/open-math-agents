import OMAStatements.S_mo_313053

open OMA.S_mo_313053

def rhsF {Y : ℕ → Type} [∀ i, AddCommGroup (Y i)] (p : ℕ) (T : ∀ i, Y i →+ Y i) (i : ℕ)
    (x : Y i) : Y i :=
  if Even i then T i x - x else ∑ k ∈ Finset.range p, (T i)^[k] x

theorem iter_sub {V : Type} [AddCommGroup V] (T : V →+ V) (k : ℕ) (x y : V) :
    T^[k] (x - y) = T^[k] x - T^[k] y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_sub, ih]

theorem tele1 {V : Type} [AddCommGroup V] (T : V →+ V) (p : ℕ) (x : V) :
    T (∑ k ∈ Finset.range p, T^[k] x) - ∑ k ∈ Finset.range p, T^[k] x = T^[p] x - x := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  have : ∀ k, T (T^[k] x) - T^[k] x = T^[k + 1] x - T^[k] x := by
    intro k; rw [Function.iterate_succ_apply']
  simp only [this]
  rw [Finset.sum_range_sub (fun k => T^[k] x) p]
  rfl

theorem tele2 {V : Type} [AddCommGroup V] (T : V →+ V) (p : ℕ) (x : V) :
    ∑ k ∈ Finset.range p, T^[k] (T x - x) = T^[p] x - x := by
  have : ∀ k, T^[k] (T x - x) = T^[k + 1] x - T^[k] x := by
    intro k; rw [iter_sub, Function.iterate_succ_apply]
  simp only [this]
  rw [Finset.sum_range_sub (fun k => T^[k] x) p]
  rfl

theorem d_iter {Y : ℕ → Type} [∀ i, AddCommGroup (Y i)] (T : ∀ i, Y i →+ Y i)
    (d : ∀ i, Y (i + 1) →+ Y i) (hdT : ∀ i y, d i (T (i + 1) y) = T i (d i y))
    (i k : ℕ) (y : Y (i + 1)) : d i ((T (i + 1))^[k] y) = (T i)^[k] (d i y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hdT]

theorem OMA.solution : type_of% @OMA.S_mo_313053.main := by
  intro p m Y _ A _ T d ε a hdT hεT hTp ⟨y0, hy0⟩ hex0 hex
  have key : ∀ N, N ≤ m → ∃ e : ∀ i, Y i, ε (e 0) = a ∧
      ∀ i, i + 1 ≤ N → d i (e (i + 1)) = rhsF p T i (e i) := by
    intro N
    induction N with
    | zero =>
      intro _
      refine ⟨Function.update (fun i => (0 : Y i)) 0 y0, ?_, ?_⟩
      · rw [Function.update_self]; exact hy0
      · intro i hi; omega
    | succ N ih =>
      intro hN
      obtain ⟨e, he0, he⟩ := ih (by omega)
      have hz : ∃ z : Y (N + 1), d N z = rhsF p T N (e N) := by
        cases N with
        | zero =>
          apply hex0
          simp only [rhsF, Even.zero, if_true, map_sub, hεT, sub_self]
        | succ j =>
          apply hex j (by omega)
          have hc := he j (le_refl _)
          by_cases hj : Even j
          · have hj1 : ¬ Even (j + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hj
            simp only [rhsF, hj1, if_false, map_sum, d_iter T d hdT]
            simp only [rhsF, hj, if_true] at hc
            rw [hc, tele2, hTp, sub_self]
          · have hj1 : Even (j + 1) := by rw [Nat.even_add_one]; exact hj
            simp only [rhsF, hj1, if_true, map_sub, hdT]
            simp only [rhsF, hj, if_false] at hc
            rw [hc, tele1, hTp, sub_self]
      obtain ⟨z, hz⟩ := hz
      refine ⟨Function.update e (N + 1) z, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]; exact he0
      · intro i hi
        rcases Nat.lt_or_ge i N with hlt | hge
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact he i (by omega)
        · have hiN : i = N := by omega
          subst hiN
          rw [Function.update_self, Function.update_of_ne (by omega)]
          exact hz
  obtain ⟨e, he0, he⟩ := key m le_rfl
  exact ⟨e, he0, fun i hi => he i hi⟩

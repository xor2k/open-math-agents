import OMAStatements.S_mo_363258
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_363258_helpers

private lemma shift_duality
    {M C A : Type} [AddCommGroup M] [AddCommGroup C] [AddCommGroup A]
    (d ι : M →+ M) (b j : C →+ C) (pair : C →+ M →+ A)
    (hbd : ∀ c x, pair (b c) x = pair c (d x))
    (hjι : ∀ c x, pair (j c) x = pair c (ι x))
    (N : ℕ) (c : ℕ → C) (ω : ℕ → M) (hc : c N = 0) :
    (∑ k : Fin N, pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1)) =
      ∑ k : Fin N, pair (c k.1) (match k.1 with
        | 0 => d (ω 0)
        | k + 1 => d (ω (k + 1)) - ι (ω k)) := by
  cases N with
  | zero => simp
  | succ n =>
    let f : ℕ → A := fun k => pair (c k) (d (ω k))
    let g : ℕ → A := fun k => pair (c (k + 1)) (ι (ω k))
    have hg : g n = 0 := by
      change pair (c (n + 1)) (ι (ω n)) = 0
      rw [hc, map_zero, AddMonoidHom.zero_apply]
    have hleft (k : Fin (n + 1)) :
        pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1) = f k.1 - g k.1 := by
      rw [map_sub, AddMonoidHom.sub_apply, hbd, hjι]
    simp only [hleft, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_castSucc (fun k : Fin (n + 1) => g k.1)]
    change (∑ k : Fin (n + 1), f k.1) - ((∑ k : Fin n, g k.1) + g n) = _
    rw [hg, add_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
    change f 0 + (∑ k : Fin n, f (k.1 + 1)) - (∑ k : Fin n, g k.1) =
      f 0 + ∑ k : Fin n, pair (c (k.1 + 1)) (d (ω (k.1 + 1)) - ι (ω k.1))
    simp only [map_sub]
    change f 0 + (∑ k : Fin n, f (k.1 + 1)) - (∑ k : Fin n, g k.1) =
      f 0 + ∑ k : Fin n, (f (k.1 + 1) - g k.1)
    rw [Finset.sum_sub_distrib, add_sub_assoc]

private lemma sum_antisymm {C : Type} [AddCommGroup C] :
    ∀ (r : ℕ) (g : Fin r → Fin r → C),
      (∀ a, g a a = 0) →
      (∀ a b, g a b + g b a = 0) →
      (∑ a : Fin r, ∑ b : Fin r, g a b) = 0
  | 0, _, _, _ => by simp
  | r + 1, g, hdiag, hanti => by
    have ih := sum_antisymm r (fun a b => g a.succ b.succ)
      (fun a => hdiag a.succ) (fun a b => hanti a.succ b.succ)
    have hcross : (∑ a : Fin r, g a.succ 0) + ∑ a : Fin r, g 0 a.succ = 0 := by
      rw [← Finset.sum_add_distrib]
      simp only [hanti, Finset.sum_const_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (g _), Finset.sum_add_distrib]
    rw [hdiag, zero_add, ih, add_zero, add_comm]
    exact hcross

end OMA.S_mo_363258_helpers

theorem OMA.solution : type_of% @OMA.S_mo_363258.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C A _ _ _ d ι b j pair hd hι hb hj hbd hjι
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      refine ⟨hd _, ?_⟩
      intro k
      cases k <;> simp [hd, hι] <;> abel
    · intro c
      refine ⟨hb _, ?_⟩
      intro k
      cases k <;> simp [hb, hj] <;> abel
    · intro c k
      simp [hb, hj]
      abel
    · intro c x
      simp [map_add, hbd, hjι, add_comm]
    · exact OMA.S_mo_363258_helpers.shift_duality d ι b j pair hbd hjι
  · intro R C _ _ _ r b j u hb hj hanti
    dsimp only
    intro x
    have hdouble : (∑ a : Fin r, u a • ∑ t : Fin r, u t • j a (j t x)) = 0 := by
      simp only [Finset.smul_sum, smul_smul]
      exact OMA.S_mo_363258_helpers.sum_antisymm r
        (fun a t => (u a * u t) • j a (j t x))
        (fun a => by simp [hj])
        (fun a t => by
          change (u a * u t) • j a (j t x) + (u t * u a) • j t (j a x) = 0
          rw [mul_comm (u t) (u a), ← smul_add, hanti, smul_zero])
    simp only [map_sub, map_sum, LinearMap.map_smul, smul_sub, Finset.sum_sub_distrib,
      hb, hdouble, sub_zero, smul_add, Finset.sum_add_distrib]
    abel
  · intro bS jS b_eS N0 S0 e0 σ0
    have hzero (c : ℕ → Fin 4 → ℤ) (k : ℕ) : b_eS c k 0 = c k 2 := by
      cases k <;> simp [b_eS, bS, jS]
    have hone (c : ℕ → Fin 4 → ℤ) (k : ℕ) : b_eS c k 1 = -(c k 2) := by
      cases k <;> simp [b_eS, bS, jS]
    have htwo (c : ℕ → Fin 4 → ℤ) (k : ℕ) : b_eS c k 2 = 0 := by
      cases k <;> rfl
    have hcycle (c : ℕ → Fin 4 → ℤ) : b_eS c = 0 ↔ ∀ k, c k 2 = 0 := by
      constructor
      · intro hc k
        simpa only [hzero, Pi.zero_apply] using congrFun (congrFun hc k) 0
      · intro hc
        funext k i
        cases k <;> fin_cases i <;> simp [b_eS, bS, jS, hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro v
      funext i
      fin_cases i <;> rfl
    · intro v i
      fin_cases i <;> rfl
    · intro c
      exact (hcycle _).2 (htwo c)
    · intro eConst
      refine ⟨?_, ?_, ?_⟩
      · funext i
        fin_cases i <;> rfl
      · funext i
        fin_cases i <;> rfl
      · intro k
        funext i
        fin_cases i <;> rfl
    · intro z hz k
      have hk := (hcycle z).1 hz k
      refine ⟨hk, ?_⟩
      funext i
      fin_cases i <;> simp [bS, hk]
    · intro z hz
      let w : ℕ → Fin 4 → ℤ := fun k i => if i = 2 then z k 1 else 0
      let z' : ℕ → Fin 4 → ℤ := z + b_eS w
      have hz' (k : ℕ) : z' k 2 = 0 := by
        change z k 2 + b_eS w k 2 = 0
        rw [(hcycle z).1 hz, htwo, add_zero]
      refine ⟨z', w, (hcycle _).2 hz', ?_, fun _ _ => rfl, ?_⟩
      · intro k
        refine ⟨?_, hz' k⟩
        change z k 1 + b_eS w k 1 = 0
        simp [hone, w]
      · intro K hK k hk
        cases k with
        | zero => exact (Nat.not_succ_le_zero K hk).elim
        | succ k =>
          have hprev := hK k (Nat.le_of_succ_le_succ hk)
          have hcurr := hK (k + 1) (Nat.le_trans (Nat.le_succ K) hk)
          funext i
          change z (k + 1) i + b_eS w (k + 1) i = 0
          fin_cases i <;> simp [b_eS, bS, jS, w, hprev, hcurr]
    · intro z₁ z₂ w hz₁ hz₂ hdiff
      have hw : b_eS w = 0 := (hcycle w).2 (fun k => by
        have h := hdiff k 1
        rw [(hz₁ k).1, (hz₂ k).1, sub_zero, hone] at h
        exact neg_eq_zero.mp h.symm)
      funext k i
      apply sub_eq_zero.mp
      rw [hdiff, hw]
      rfl

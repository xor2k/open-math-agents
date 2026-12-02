import OMAStatements.S_mo_304776
import Mathlib

namespace H304776
open OMA.S_mo_304776
def walks {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (n : ℕ) (i j : V) : Finset (Fin (n + 1) → V) :=
  Finset.univ.filter (fun w => w 0 = i ∧ w (Fin.last n) = j ∧
    ∀ t : Fin n, adj (w t.castSucc) (w t.succ))

lemma pow_eq {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] :
    ∀ n (i j : V), (adjMat adj ^ n) i j = (walks adj n i j).card := by
  intro n
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      symm; rw [Finset.card_eq_one]
      refine ⟨fun _ => i, ?_⟩
      ext w; simp [walks]
      constructor
      · intro hw; funext k; rw [Fin.fin_one_eq_zero k]; simp_all
      · rintro rfl; simp
    · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw; simp [walks] at hw
      exact h (hw.1 ▸ hw.2 ▸ rfl)
  | succ n ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    -- bijection: walks (n+1) i j ≃ Σ k, walks n i k with adj k j
    have : (walks adj (n+1) i j) = ((Finset.univ : Finset V).filter (fun k => adj k j)).biUnion
        (fun k => (walks adj n i k).image (fun w => Fin.snoc w j)) := by
      ext w
      simp only [walks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image]
      constructor
      · rintro ⟨h0, hl, ht⟩
        refine ⟨w (Fin.last n).castSucc, by simpa [hl] using ht (Fin.last n), Fin.init w, ⟨?_, ?_, ?_⟩, ?_⟩
        · simpa [Fin.init] using h0
        · simp [Fin.init]
        · intro t; simpa [Fin.init] using ht t.castSucc
        · rw [← hl]; exact Fin.snoc_init_self w
      · rintro ⟨k, hk, v, ⟨h0, hl, ht⟩, rfl⟩
        refine ⟨?_, by simp, ?_⟩
        · have : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
          rw [this, Fin.snoc_castSucc]; exact h0
        · intro t
          refine Fin.lastCases ?_ (fun s => ?_) t
          · simp [hl]; exact hk
          · rw [← Fin.castSucc_succ]
            simp only [Fin.snoc_castSucc]
            exact ht s
    have hinj : Function.Injective (fun w : Fin (n+1) → V => (Fin.snoc w j : Fin (n+2) → V)) := by
      intro a b h
      have := congrArg Fin.init h
      simpa using this
    rw [this, Finset.card_biUnion]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.card_image_of_injective _ hinj]
      split_ifs with h <;> simp [adjMat, h]
    · intro k _ k' _ hkk'
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw hw'
      simp only [Finset.mem_image, walks, Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      obtain ⟨v, ⟨-, hv, -⟩, rfl⟩ := hw
      obtain ⟨v', ⟨-, hv', -⟩, he⟩ := hw'
      have := hinj he
      subst this
      exact hkk' (hv.symm.trans hv')
end H304776

theorem OMA.solution : type_of% @OMA.S_mo_304776.main := by
  intro V _ _ adj _ n
  rw [Matrix.trace]
  simp only [Matrix.diag, H304776.pow_eq]
  rw [← Finset.card_biUnion]
  · congr 1
    ext w
    simp [H304776.walks, OMA.S_mo_304776.closedWalks, eq_comm]
  · intro k _ k' _ h
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    simp [H304776.walks] at hw hw'
    exact h (hw.1.symm.trans hw'.1)

import OMAStatements.S_mo_270103
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.S_mo_270103.Sol

private def qiInv (z : ℚ × ℚ) : ℚ × ℚ :=
  (z.1 / (z.1 * z.1 + z.2 * z.2), -z.2 / (z.1 * z.1 + z.2 * z.2))

private lemma normSq_ne_zero {z : ℚ × ℚ} (hz : z ≠ (0, 0)) :
    z.1 * z.1 + z.2 * z.2 ≠ 0 := by
  intro h
  have h1 : z.1 * z.1 = 0 := by linarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
  have h2 : z.2 * z.2 = 0 := by linarith [mul_self_nonneg z.1, mul_self_nonneg z.2]
  exact hz (Prod.ext (mul_self_eq_zero.mp h1) (mul_self_eq_zero.mp h2))

private lemma sub_zero_iff (a b : ℚ × ℚ) : qiSub a b = (0, 0) ↔ a = b := by
  simp [qiSub, sub_eq_zero, Prod.ext_iff]

private lemma mul_swap (a b c : ℚ × ℚ) :
    qiMul a (qiMul b c) = qiMul b (qiMul a c) := by
  ext <;> simp [qiMul] <;> ring

private lemma mul_assoc_qi (a b c : ℚ × ℚ) :
    qiMul (qiMul a b) c = qiMul a (qiMul b c) := by
  ext <;> simp [qiMul] <;> ring

private lemma qiMul_zero (a : ℚ × ℚ) : qiMul a (0, 0) = (0, 0) := by
  simp [qiMul]

private lemma zero_qiMul (a : ℚ × ℚ) : qiMul (0, 0) a = (0, 0) := by
  simp [qiMul]

private lemma mul_inv_qi {z : ℚ × ℚ} (hz : z ≠ (0, 0)) :
    qiMul z (qiInv z) = (1, 0) := by
  apply Prod.ext <;> dsimp only [qiMul, qiInv]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, mul_neg, sub_neg_eq_add,
      div_self (normSq_ne_zero hz)]
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_comm z.2 z.1,
      neg_add_cancel, zero_div]

private lemma solve_mul {w : ℚ × ℚ} (hw : w ≠ (0, 0)) (z : ℚ × ℚ) :
    qiMul w (qiMul (qiInv w) z) = z := by
  rw [← mul_assoc_qi, mul_inv_qi hw]
  simp [qiMul]

private lemma cancel_mul {w : ℚ × ℚ} (hw : w ≠ (0, 0)) :
    Function.Injective (qiMul w) := by
  intro a b h
  have e := congrArg (qiMul (qiInv w)) h
  rwa [mul_swap, mul_swap (qiInv w), solve_mul hw, solve_mul hw] at e

private lemma local_exact (lam1 lam2 : ℚ × ℚ) (hlam : lam1 ≠ (1, 0)) :
    (∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0)) ∧
    (∀ x, locD0 lam1 lam2 x = ((0, 0), (0, 0)) → x = (0, 0)) ∧
    (∀ ab, locD1 lam1 lam2 ab = (0, 0) ↔ ∃ x, locD0 lam1 lam2 x = ab) ∧
    (∀ z, ∃ ab, locD1 lam1 lam2 ab = z) := by
  have hw : qiSub lam1 (1, 0) ≠ (0, 0) := mt (sub_zero_iff _ _).mp hlam
  have comp : ∀ x, locD1 lam1 lam2 (locD0 lam1 lam2 x) = (0, 0) := by
    intro x
    exact (sub_zero_iff _ _).mpr (mul_swap _ _ x)
  refine ⟨comp, ?_, ?_, ?_⟩
  · intro x hx
    apply cancel_mul hw
    rw [qiMul_zero]
    exact congrArg Prod.fst hx
  · intro ab
    constructor
    · intro hab
      have e := (sub_zero_iff _ _).mp hab
      refine ⟨qiMul (qiInv (qiSub lam1 (1, 0))) ab.1, ?_⟩
      apply Prod.ext
      · exact solve_mul hw ab.1
      · apply cancel_mul hw
        dsimp only [locD0]
        rw [mul_swap, solve_mul hw]
        exact e.symm
    · rintro ⟨x, rfl⟩
      exact comp x
  · intro z
    refine ⟨((0, 0), qiMul (qiInv (qiSub lam1 (1, 0))) z), ?_⟩
    dsimp only [locD1]
    rw [solve_mul hw, qiMul_zero]
    simp [qiSub]

private lemma punctured {t : ℚ × ℚ}
    (ht0 : 0 < t.1 * t.1 + t.2 * t.2) (ht1 : t.1 * t.1 + t.2 * t.2 < 1)
    (m n : ℤ) : dbarEig t m n ≠ (0, 0) := by
  intro h
  have h1 : (m : ℚ) + t.1 = 0 := congrArg Prod.fst h
  have h2 : -(n : ℚ) + t.2 = 0 := congrArg Prod.snd h
  have hsum : t.1 * t.1 + t.2 * t.2 = ((m * m + n * n : ℤ) : ℚ) := by
    rw [show t.1 = -(m : ℚ) by linarith, show t.2 = (n : ℚ) by linarith]
    push_cast
    ring
  rw [hsum] at ht0 ht1
  have hk0 : (0 : ℤ) < m * m + n * n := by exact_mod_cast ht0
  have hk1 : m * m + n * n < (1 : ℤ) := by exact_mod_cast ht1
  omega

private lemma central (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) :
    dbarEig (0, 0) m n ≠ (0, 0) := by
  intro heq
  simp [dbarEig] at heq
  exact h.elim (fun hm => hm heq.1) (fun hn => hn heq.2)

private lemma at_origin (f : ℤ × ℤ → ℚ × ℚ) :
    dbarOp (0, 0) f (0, 0) = (0, 0) := by
  simp [dbarOp, dbarEig, zero_qiMul]

private lemma kernel (f : ℤ × ℤ → ℚ × ℚ) :
    dbarOp (0, 0) f = (fun _ => (0, 0)) ↔
      ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) → f (m, n) = (0, 0) := by
  constructor
  · intro hf m n h
    apply cancel_mul (central m n h)
    rw [qiMul_zero]
    exact congrFun hf (m, n)
  · intro hf
    funext ⟨m, n⟩
    by_cases h : m ≠ 0 ∨ n ≠ 0
    · simp only [dbarOp, hf m n h, qiMul_zero]
    · simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact at_origin f

end OMA.S_mo_270103.Sol

open OMA.S_mo_270103 OMA.S_mo_270103.Sol

theorem OMA.solution : type_of% @OMA.S_mo_270103.main := by
  refine ⟨local_exact, ?_, ?_, ?_, ?_⟩
  · intro t ht0 ht1
    have he := punctured ht0 ht1
    have inj : Function.Injective (dbarOp t) := by
      intro f g h
      funext mn
      exact cancel_mul (he mn.1 mn.2) (congrFun h mn)
    refine ⟨he, fun _ _ h => inj h, ?_, ?_⟩
    · intro g
      refine ⟨fun mn => qiMul (qiInv (dbarEig t mn.1 mn.2)) (g mn), ?_⟩
      funext mn
      exact solve_mul (he mn.1 mn.2) (g mn)
    · intro f hf
      apply inj
      rw [hf]
      funext mn
      exact (qiMul_zero _).symm
  · refine ⟨by simp [dbarEig], central, kernel, ?_, ?_⟩
    · intro g
      constructor
      · rintro ⟨f, rfl⟩
        exact at_origin f
      · intro hg
        refine ⟨fun mn => qiMul (qiInv (dbarEig (0, 0) mn.1 mn.2)) (g mn), ?_⟩
        funext ⟨m, n⟩
        by_cases h : m ≠ 0 ∨ n ≠ 0
        · exact solve_mul (central m n h) (g (m, n))
        · simp at h
          obtain ⟨rfl, rfl⟩ := h
          rw [at_origin, hg]
    · refine ⟨fun mn => if mn = (0, 0) then (1, 0) else (0, 0), ?_, ?_⟩
      · intro hf
        have h := congrFun hf (0, 0)
        simp at h
      · apply (kernel _).mpr
        intro m n h
        apply if_neg
        intro e
        exact h.elim (fun hm => hm (congrArg Prod.fst e)) (fun hn => hn (congrArg Prod.snd e))
  · simp [delEig0]
  · intro lam2
    have hn : ((-1 : ℚ), (0 : ℚ)) ≠ (1, 0) := by norm_num
    refine ⟨fun ab hab => ((local_exact (-1, 0) lam2 hn).2.2.1 ab).mp hab,
      fun _ => (1, 0), ?_⟩
    intro f hf
    have h := congrFun hf (0, 0)
    rw [at_origin] at h
    simp at h

import OMAStatements.S_arxiv_2109_14517
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_arxiv_2109_14517

namespace QuiverProof

private theorem binom_vanish (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binom]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih k (by omega), ih (k + 1) (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binom, ih, binom_vanish n (n + 1) (by omega)]

private theorem shuf_props {α : Type} (u v : List α) :
    (shuf u v).length = binom (u.length + v.length) u.length ∧
    ∀ w ∈ shuf u v, w.length = u.length + v.length := by
  induction u generalizing v with
  | nil => simp [shuf, binom]
  | cons a u ihu =>
    induction v with
    | nil => simp [shuf, binom_self]
    | cons b v ihv =>
      have ih := ihu (b :: v)
      constructor
      · rw [shuf, List.length_append, List.length_map, List.length_map, ih.1, ihv.1]
        simp only [List.length_cons, Nat.succ_add, Nat.add_succ, binom]
      · intro w hw
        rw [shuf, List.mem_append, List.mem_map, List.mem_map] at hw
        rcases hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
        · rw [List.length_cons, ih.2 x hx]
          simp only [List.length_cons, Nat.succ_add, Nat.add_succ]
        · rw [List.length_cons, ihv.2 x hx]
          simp only [List.length_cons, Nat.add_succ]

private theorem factor (q : Int) :
    smul4 q (Rmat q) = mul4 (Rdiag q) (Rupper q) := by
  funext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [smul4, mul4, Rmat, Rdiag, Rupper] <;> ring

set_option maxHeartbeats 4000000 in
private theorem qybe (q : Int) :
    mul8 (mul8 (R12 q) (R13 q)) (R23 q) = mul8 (mul8 (R23 q) (R13 q)) (R12 q) := by
  funext ⟨a, b, c⟩ ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [mul8, R12, R13, R23, Rmat] <;> ring

end QuiverProof

open QuiverProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_14517.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d e
    exact Int.add_comm (eulerA2 d e) (eulerA2 e d)
  · rintro ⟨x, y⟩
    have hf : cartanA2 (x, y) (x, y) = x * x + y * y + (x - y) * (x - y) := by
      simp only [cartanA2, eulerA2]
      ring
    have hx := mul_self_nonneg x
    have hy := mul_self_nonneg y
    have hxy := mul_self_nonneg (x - y)
    refine ⟨hf, by omega, ?_⟩
    constructor
    · intro h
      exact Prod.ext (mul_self_eq_zero.mp (show x * x = 0 by omega))
        (mul_self_eq_zero.mp (show y * y = 0 by omega))
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
  · intro α u v
    exact shuf_props u v
  · intro d1 d2 n1 n2 h
    simp only [slopeLe, Int.natCast_add, Int.mul_add, Int.add_mul] at h ⊢
    constructor <;> omega
  · intro d1 d2 n1 n2 h
    simp only [slopeEq, Int.natCast_add, Int.mul_add, Int.add_mul] at h ⊢
    rw [h]
  · intro q
    exact ⟨factor q, qybe q⟩
  · decide

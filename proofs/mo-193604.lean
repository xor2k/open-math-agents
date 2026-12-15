import OMAStatements.S_mo_193604
import Mathlib

open OMA.S_mo_193604
namespace DHelper

lemma addS {m : ℕ} (v w : Fin m → ℤ) :
    sumFin m (vecAdd v w) = sumFin m v + sumFin m w := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, vecAdd] at *
    have e := ih (fun i => v i.castSucc) (fun i => w i.castSucc)
    unfold vecAdd at e
    rw [e]
    ring

lemma parity {m : ℕ} (v : Fin m → ℤ) (a : ℤ) (h : ∀ i, v i % 2 = a % 2) :
    sumFin m v % 2 = (m * a) % 2 := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have t := ih (fun i => v i.castSucc) (fun i => h _)
    rw [sumFin, Nat.cast_succ, add_mul, one_mul]
    have := h (Fin.last m)
    omega

variable {n : ℕ}

lemma evenS (hn : 1 ≤ n) {v : Fin (2*n) → ℤ} (h : InWeightLattice n v) :
    sumFin (2*n) v % 2 = 0 := by
  rw [parity v (v ⟨0, by omega⟩) (fun i => h i _)]
  push_cast
  rw [mul_assoc]
  omega

lemma xorS (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    decide ((a+b)%4 ≠ 0) = xor (decide (a%4 ≠ 0)) (decide (b%4 ≠ 0)) := by
  by_cases x : a%4 = 0 <;> by_cases y : b%4 = 0 <;> simp [x,y] <;> omega

lemma hom (hn : 1 ≤ n) (v w) (hv : InWeightLattice n v) (hw : InWeightLattice n w) :
    InWeightLattice n (vecAdd v w) ∧
    centerMap hn (vecAdd v w) = z2Add (centerMap hn v) (centerMap hn w) := by
  constructor
  · intro i j
    have := hv i j
    have := hw i j
    unfold vecAdd
    omega
  · apply Prod.ext
    · simp only [centerMap, phi1, z2Add, vecAdd]
      apply (show ∀ a b : ℤ, decide ((a+b)%2 ≠ 0) =
          xor (decide (a%2 ≠ 0)) (decide (b%2 ≠ 0)) from by
        intro a b
        by_cases x : a%2 = 0 <;> by_cases y : b%2 = 0 <;> simp [x,y] <;> omega)
    · simp only [centerMap, phi2, z2Add, addS]
      exact xorS _ _ (evenS hn hv) (evenS hn hw)

def tip (m : ℕ) (i : Fin m) : ℤ := if i.val + 1 = m then 2 else 0

lemma tipS {m : ℕ} (hm : 0 < m) :
    sumFin m (tip m) = 2 ∧ normSq (tip m) = 4 := by
  cases m with
  | zero => omega
  | succ m =>
    have z : ∀ k, sumFin k (fun _ => 0) = 0 := by
      intro k
      induction k <;> simp_all [sumFin]
    have t (i : Fin m) : tip (m+1) i.castSucc = 0 := by
      simp [tip, Nat.ne_of_lt i.isLt]
    have l : tip (m+1) (Fin.last m) = 2 := by simp [tip]
    simp [normSq, dotInt, sumFin, t, l, z]

lemma tipE (m : ℕ) (i : Fin m) : tip m i % 2 = 0 := by
  unfold tip
  split <;> decide

lemma flipP (v : Fin (2*n) → ℤ) (i) : outerFlip v i % 2 = v i % 2 := by
  unfold outerFlip
  split <;> omega

lemma flipW (v : Fin (2*n) → ℤ) :
    InWeightLattice n v ↔ InWeightLattice n (outerFlip v) := by
  simp only [InWeightLattice, flipP]

lemma flipS {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) :
    ∃ i, sumFin m (fun j => if j.val + 1 = m then -v j else v j) =
      sumFin m v - 2 * v i := by
  cases m with
  | zero => omega
  | succ m =>
    refine ⟨Fin.last m, ?_⟩
    rw [sumFin, sumFin]
    simp [fun i : Fin m => Nat.ne_of_lt i.isLt]
    ring

lemma squareE (x : ℤ) (h : x % 2 = 0) : (x*x - 2*x) % 8 = 0 := by
  let k := x / 4
  have t : x = 4*k ∨ x = 4*k+2 := by unfold k; omega
  rcases t with e|e
  · rw [e, show 4*k*(4*k)-2*(4*k) = 8*(2*k*k-k) by ring]
    omega
  · rw [e, show (4*k+2)*(4*k+2)-2*(4*k+2) = 8*(2*k*k+k) by ring]
    omega

lemma bounds {m : ℕ} (v : Fin m → ℤ) :
    ((∀ i, v i % 2 = 0) → (normSq v - 2 * sumFin m v) % 8 = 0) ∧
    ((∀ i, v i % 2 ≠ 0) → (m : ℤ) ≤ normSq v) := by
  unfold normSq dotInt
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    specialize ih (fun i => v i.castSucc)
    simp only [sumFin, Nat.cast_succ]
    constructor
    · intro h
      have := ih.1 (fun i => h _)
      have := squareE _ (h (Fin.last m))
      omega
    · intro h
      have := ih.2 (fun i => h _)
      have ne : v (Fin.last m) ≠ 0 := by
        have := h (Fin.last m)
        omega
      have := mul_self_pos.mpr ne
      omega

lemma obstruction (hn : 3 ≤ n) (v) (h : InWeightLattice n v)
    (hs : v ⟨0, by omega⟩ % 2 = 0 → sumFin (2*n) v % 4 = 0) :
    normSq v ≠ 4 := by
  by_cases e : v ⟨0, by omega⟩ % 2 = 0
  · have := (bounds v).1 (fun i => (h i _).trans e)
    specialize hs e
    omega
  · have t := (bounds v).2 (fun i => (h i _).trans_ne e)
    push_cast at t
    omega

lemma four (v : Fin 4 → ℤ) :
    sumFin 4 v = v 0 + v 1 + v 2 + v 3 := by
  simp [sumFin]

lemma rows (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) :
    2 * triality4 v 0 = v 0 + v 1 + v 2 + v 3 ∧
    2 * triality4 v 1 = v 0 + v 1 - v 2 - v 3 ∧
    2 * triality4 v 2 = v 0 - v 1 + v 2 - v 3 ∧
    2 * triality4 v 3 = v 0 - v 1 - v 2 + v 3 := by
  have a : v 0 % 2 = v 1 % 2 := h _ _
  have b : v 2 % 2 = v 3 % 2 := h _ _
  change 2 * ((v 0 + v 1 + v 2 + v 3) / 2) = _ ∧
    2 * ((v 0 + v 1 - v 2 - v 3) / 2) = _ ∧
    2 * ((v 0 - v 1 + v 2 - v 3) / 2) = _ ∧
    2 * ((v 0 - v 1 - v 2 + v 3) / 2) = _
  omega

lemma tw (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) :
    InWeightLattice 2 (triality4 v) := by
  have a : v 0 % 2 = v 1 % 2 := h _ _
  have b : v 0 % 2 = v 2 % 2 := h _ _
  have c : v 0 % 2 = v 3 % 2 := h _ _
  have r := rows v h
  have e (i : Fin 4) : triality4 v i % 2 = triality4 v 0 % 2 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega
  exact fun i j => (e i).trans (e j).symm

lemma ts (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) :
    sumFin 4 (triality4 v) = 2 * v 0 := by
  rw [four]
  have := rows v h
  omega

lemma ti (v : Fin 4 → ℤ) (h : InWeightLattice 2 v) :
    triality4 (triality4 v) = v := by
  have := rows v h
  have := rows _ (tw v h)
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] <;> omega

lemma td (v w : Fin 4 → ℤ) (h : InWeightLattice 2 v) (g : InWeightLattice 2 w) :
    dotInt (triality4 v) (triality4 w) = dotInt v w := by
  obtain ⟨a,b,c,d⟩ := rows v h
  obtain ⟨e,f,g,k⟩ := rows w g
  apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
  unfold dotInt
  rw [four, four]
  simp only [mul_add, show ∀ x y : ℤ, 4 * (x*y) = (2*x)*(2*y) by intros; ring]
  rw [a,b,c,d,e,f,g,k]
  ring

lemma onto (hn : 1 ≤ n) (c : Bool × Bool) :
    ∃ v, InWeightLattice n v ∧ centerMap hn v = c := by
  let v : Fin (2*n) → ℤ := fun _ => if c.1 then 1 else 0
  have hv : InWeightLattice n v := fun _ _ => rfl
  have p : phi1 hn v = c.1 := by cases e : c.1 <;> simp [phi1, v, e]
  by_cases q : phi2 v = c.2
  · exact ⟨v, hv, by simp [centerMap, p, q]⟩
  have ht : InWeightLattice n (tip (2*n)) :=
    fun i j => (tipE _ i).trans (tipE _ j).symm
  obtain ⟨h,e⟩ := hom hn _ _ hv ht
  refine ⟨_, h, e.trans ?_⟩
  have a : phi1 hn (tip (2*n)) = false := by simp [phi1, tipE]
  have b : phi2 (tip (2*n)) = true := by
    simp [phi2, (tipS (m := 2*n) (by omega)).1]
  apply Prod.ext
  · simp [z2Add, centerMap, p, a]
  · simp [z2Add, centerMap, b]
    <;> cases x : phi2 v <;> cases y : c.2 <;> simp_all

end DHelper
open DHelper

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_193604.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨hom hn, ?_, onto hn, ?_⟩
    · intro v h
      simp only [centerMap, Prod.mk.injEq, phi1, phi2, decide_eq_false_iff_not,
        not_not, InRootLattice]
      exact and_congr_left' ⟨fun e i => (h i _).trans e, fun e => e _⟩
    · intro S z add
      simp [Prod.forall, Bool.forall_bool, z2Add, z] at add ⊢
      tauto
  · intro n hn
    refine ⟨?_, ?_, flipW, ?_, ?_, ?_⟩
    · intro v
      funext i
      unfold outerFlip
      split <;> simp
    · intro v w
      unfold dotInt
      congr 1
      funext i
      unfold outerFlip
      split <;> simp
    · intro v
      obtain ⟨i,e⟩ := flipS (m := 2*n) (by omega) v
      change sumFin _ (outerFlip v) = _ at e
      simp only [InRootLattice, flipP, e]
      apply and_congr_right
      intro h
      have := h i
      omega
    · intro v
      simp only [InSO, ← flipW, phi1, flipP]
    · intro v
      obtain ⟨i,e⟩ := flipS (m := 2*n) (by omega) v
      change sumFin _ (outerFlip v) = _ at e
      simp only [InSemiSpinPlus, InSemiSpinMinus, ← flipW, phi1, flipP, phi2, e]
      apply and_congr_right
      intro h
      have := evenS hn h
      have := h i ⟨0, by omega⟩
      simp only [decide_eq_false_iff_not, not_not, decide_eq_decide]
      omega
  · refine ⟨ti, td, tw, ?_, ?_⟩
    · intro v h
      have w : InWeightLattice 2 v := fun i j => (h.1 i).trans (h.1 j).symm
      constructor
      · intro i
        rw [tw v w i 0]
        have e : sumFin 4 v % 4 = 0 := h.2
        rw [four] at e
        have := (rows v w).1
        change triality4 v 0 % 2 = 0
        omega
      · change sumFin 4 (triality4 v) % 4 = 0
        rw [ts v w]
        have : v (0 : Fin 4) % 2 = 0 := h.1 _
        omega
    · intro v h
      simp only [InSO, InSemiSpinPlus, h, tw v h, true_and, phi1, phi2,
        decide_eq_false_iff_not, not_not]
      change v (0 : Fin 4) % 2 = 0 ↔ sumFin 4 (triality4 v) % 4 = 0
      rw [ts v h]
      omega
  · intro n hn
    have so : InSO n (by omega) (tip (2*n)) := by
      exact ⟨fun i j => (tipE _ i).trans (tipE _ j).symm, by simp [phi1, tipE]⟩
    have sq := (tipS (m := 2*n) (by omega)).2
    have p : ∀ v, InSemiSpinPlus n v → normSq v ≠ 4 := by
      rintro v ⟨w,h⟩
      apply obstruction hn v w
      simp only [phi2, decide_eq_false_iff_not, not_not] at h
      exact fun _ => h
    have q : ∀ v, InSemiSpinMinus n (by omega) v → normSq v ≠ 4 := by
      rintro v ⟨w,h⟩
      apply obstruction hn v w
      intro e
      simpa [phi1, phi2, e] using h
    refine ⟨⟨_,so,sq⟩, p, q, ?_, ?_⟩
    · rintro ⟨f,e,h⟩
      exact p _ (h _ so) ((e _).trans sq)
    · rintro ⟨f,e,h⟩
      exact q _ (h _ so) ((e _).trans sq)

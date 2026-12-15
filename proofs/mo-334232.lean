import OMAStatements.S_mo_334232

namespace OMA.S_mo_334232.Helper

private lemma finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g :=
  congrArg (finSum n) (funext h)

private lemma finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

private lemma finSum_ite_eq {n : Nat} (a : Fin n) (g : Fin n → Int) :
    finSum n (fun i => if a = i then g i else 0) = g a := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    refine Fin.lastCases ?_ ?_ a
    · have hne : ∀ i : Fin n, Fin.last n ≠ i.castSucc := by
        intro i h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      simp [hne, finSum_zero]
    · intro j
      have hne : j.castSucc ≠ Fin.last n := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hv
        omega
      simp only [Fin.castSucc_inj, if_neg hne, Int.add_zero]
      exact ih j (fun i => g i.castSucc)

private lemma finSum_nonneg {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    omega

private lemma finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [finSum]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

private lemma finSum_lt {n : Nat} {f g : Fin n → Int} (hle : ∀ i, f i ≤ g i)
    {a : Fin n} (hlt : f a < g a) :
    finSum n f < finSum n g := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    simp only [finSum]
    revert hlt
    refine Fin.lastCases ?_ ?_ a
    · intro hlt
      have h1 := finSum_le (fun i : Fin n => hle i.castSucc)
      omega
    · intro j hlt
      have h1 := ih (fun i => hle i.castSucc) hlt
      have h2 := hle (Fin.last n)
      omega

private lemma finSum_ge_eval {n : Nat} {f : Fin n → Int} (hf : ∀ i, 0 ≤ f i) (a : Fin n) :
    f a ≤ finSum n f := by
  rw [← finSum_ite_eq a f]
  apply finSum_le
  intro i
  split
  · exact Int.le_refl _
  · exact hf i

private lemma finSum3_ite_eq {r : Nat} (a0 b0 c0 : Fin r)
    (g : Fin r → Fin r → Fin r → Int) :
    finSum r (fun a => finSum r (fun b => finSum r (fun c =>
      if (a0, b0, c0) = (a, b, c) then g a b c else 0))) = g a0 b0 c0 := by
  rw [finSum_congr (g := fun a => if a0 = a then
      finSum r (fun b => if b0 = b then
        finSum r (fun c => if c0 = c then g a b c else 0) else 0) else 0)]
  · rw [finSum_ite_eq, finSum_ite_eq, finSum_ite_eq]
  · intro a
    by_cases ha : a0 = a
    · simp only [ha, ↓reduceIte]
      apply finSum_congr
      intro b
      by_cases hb : b0 = b <;> simp [hb, finSum_zero]
    · simp [ha, finSum_zero]

private lemma finSum3_ge_eval {r : Nat} {f : Fin r → Fin r → Fin r → Int}
    (hf : ∀ a b c, 0 ≤ f a b c) (a0 b0 c0 : Fin r) :
    f a0 b0 c0 ≤ finSum r (fun a => finSum r (fun b => finSum r (fun c => f a b c))) := by
  have h1 := finSum_ge_eval (fun c => hf a0 b0 c) c0
  have h2 := finSum_ge_eval (fun b => finSum_nonneg (fun c => hf a0 b c)) b0
  have h3 := finSum_ge_eval (fun a => finSum_nonneg (fun b => finSum_nonneg (fun c => hf a b c))) a0
  exact Int.le_trans h1 (Int.le_trans h2 h3)

private lemma finSum3_lt {r : Nat} {f g : Fin r → Fin r → Fin r → Int}
    (hle : ∀ a b c, f a b c ≤ g a b c)
    {a0 b0 c0 : Fin r} (hlt : f a0 b0 c0 < g a0 b0 c0) :
    finSum r (fun a => finSum r (fun b => finSum r (fun c => f a b c))) <
    finSum r (fun a => finSum r (fun b => finSum r (fun c => g a b c))) := by
  refine finSum_lt (a := a0)
    (fun a => finSum_le (fun b => finSum_le (fun c => hle a b c))) ?_
  refine finSum_lt (a := b0)
    (fun b => finSum_le (fun c => hle a0 b c)) ?_
  exact finSum_lt (a := c0) (fun c => hle a0 b0 c) hlt

private lemma matMul_hypInv1 (r : Nat) (dual : Fin r → Fin r) (U : Fin r → Fin r → Int)
    (a c : Fin r) :
    matMul r (hypInv1 r dual) U a c = U (dual a) c := by
  unfold matMul hypInv1
  rw [finSum_congr (g := fun b => if dual a = b then U b c else 0)]
  · exact finSum_ite_eq (dual a) (fun b => U b c)
  · intro b
    split <;> simp

private lemma spineMul_hypInv2_spineId (r : Nat) (dual : Fin r → Fin r)
    (N : Fin r → Fin r → Fin r → Nat) (a b c : Fin r) :
    spineMul r (hypInv2 r dual N) (spineId r N) (a, b, c) (a, b, c) =
      if (dual a, dual b, dual c) = (a, b, c) ∧ N a b c = 1 then 1 else 0 := by
  unfold spineMul hypInv2 spineId
  rw [finSum_congr (g := fun a' => finSum r (fun b' => finSum r (fun c' =>
    if (dual a, dual b, dual c) = (a', b', c') then
      (if N a b c = 1 then 1 else 0) *
      (if (a', b', c') = (a, b, c) ∧ N a' b' c' = 1 then 1 else 0)
    else 0)))]
  · rw [finSum3_ite_eq]
    by_cases h1 : (dual a, dual b, dual c) = (a, b, c)
    · have ha : dual a = a := congrArg Prod.fst h1
      have hbc : (dual b, dual c) = (b, c) := congrArg Prod.snd h1
      have hb : dual b = b := congrArg Prod.fst hbc
      have hc : dual c = c := congrArg Prod.snd hbc
      rw [ha, hb, hc]
      by_cases h2 : N a b c = 1 <;> simp [h2]
    · simp [h1]
  · intro a'
    apply finSum_congr
    intro b'
    apply finSum_congr
    intro c'
    by_cases h : (dual a, dual b, dual c) = (a', b', c') <;> simp [h]

private def z3Dual : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

private def z3N (a b c : Fin 3) : Nat :=
  if (a.val + b.val + c.val) % 3 = 0 then 1 else 0

end OMA.S_mo_334232.Helper

open OMA.S_mo_334232 OMA.S_mo_334232.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_334232.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r dual N ⟨_, ⟨e, he_dual, he_N⟩, _⟩ ⟨a0, ha0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold wrtTrace
      rw [finSum_congr (fun a => matMul_hypInv1 r dual (matId r) a a)]
      have hge := finSum_ge_eval (f := fun a => matId r (dual a) a)
        (fun a => by unfold matId; split <;> omega) e
      have he1 : matId r (dual e) e = 1 := by simp [matId, he_dual]
      omega
    · unfold wrtTrace
      rw [finSum_congr (fun a => matMul_hypInv1 r dual (matId r) a a)]
      refine finSum_lt (a := a0) (fun a => by unfold matId; split <;> simp) ?_
      simp [matId, ha0]
    · unfold spineTrace
      rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
        spineMul_hypInv2_spineId r dual N a b c)))]
      have hge := finSum3_ge_eval
        (f := fun a b c => if (dual a, dual b, dual c) = (a, b, c) ∧ N a b c = 1 then 1 else 0)
        (fun a b c => by split <;> omega) e e e
      have he1 : (if (dual e, dual e, dual e) = (e, e, e) ∧ N e e e = 1 then (1 : Int) else 0) = 1 := by
        have hNeee : N e e e = 1 := by rw [he_N]; simp [he_dual]
        simp [he_dual, hNeee]
      omega
    · unfold spineTrace
      rw [finSum_congr (fun a => finSum_congr (fun b => finSum_congr (fun c =>
        spineMul_hypInv2_spineId r dual N a b c)))]
      refine finSum3_lt (a0 := a0) (b0 := dual a0) (c0 := e)
        (fun a b c => by
          unfold spineId
          by_cases h1 : (dual a, dual b, dual c) = (a, b, c) <;>
          by_cases h2 : N a b c = 1 <;> simp [h1, h2]) ?_
      have hN : N a0 (dual a0) e = 1 := by rw [he_N]; simp
      simp [spineId, hN, ha0]
  · intro r dual N _ hself
    refine ⟨?_, ?_⟩
    · intro U
      unfold wrtTrace
      apply finSum_congr
      intro a
      rw [matMul_hypInv1, hself a]
    · intro U hU
      have hEq : hypInv2 r dual N = spineId r N := by
        funext x y
        rcases x with ⟨a, b, c⟩
        simp [hypInv2, spineId, hself]
      rw [hEq, hU]
  · refine ⟨z3Dual, z3N, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by decide, ⟨⟨0, by decide⟩, by decide, by decide⟩, by decide⟩
    · decide
    · decide
    · decide
    · decide

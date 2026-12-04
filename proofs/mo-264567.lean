import OMAStatements.S_mo_264567
open OMA.S_mo_264567

namespace BraidProof

def adj (i : ℕ) : Equiv.Perm ℕ := Equiv.swap i (i + 1)

lemma adj_braid (i : ℕ) :
    adj i * adj (i + 1) * adj i =
    adj (i + 1) * adj i * adj (i + 1) := by
  ext x
  simp only [Equiv.Perm.mul_apply, adj, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma adj_comm (i j : ℕ) (h : i + 2 ≤ j) :
    adj i * adj j = adj j * adj i := by
  ext x
  simp only [Equiv.Perm.mul_apply, adj, Equiv.swap_apply_def]
  split_ifs <;> omega

def perm (n : ℕ) : BraidGroup n →* Equiv.Perm ℕ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => adj i.val) (by
    rintro r ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · simp only [map_mul, map_inv, mul_inv_eq_one]
      simpa [h] using adj_braid i.val
    · simp only [map_mul, map_inv, mul_inv_eq_one]
      simpa using adj_comm i.val j.val h)

def gen {n : ℕ} (i : Fin (n - 1)) : BraidGroup n :=
  PresentedGroup.mk (braidRels n) (FreeGroup.of i)

lemma perm_gen {n : ℕ} (i : Fin (n - 1)) : perm n (gen i) = adj i.val := by
  change (FreeGroup.lift (fun j : Fin (n - 1) => adj j.val)) (FreeGroup.of i) = _
  simp

lemma braid {n : ℕ} (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    gen i * gen j * gen i = gen j * gen i * gen j := by
  have he := PresentedGroup.one_of_mem (rels := braidRels n)
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)
    ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  simpa only [map_mul, map_inv, mul_inv_eq_one, gen] using he

lemma conj_adj {n : ℕ} (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    IsConj (gen i) (gen j) := by
  refine ⟨⟨gen i * gen j, (gen i * gen j)⁻¹, mul_inv_cancel _, inv_mul_cancel _⟩, ?_⟩
  change gen i * gen j * gen i = gen j * (gen i * gen j)
  rw [← mul_assoc, braid i j h]

lemma conj_gen {n : ℕ} (h : 0 < n - 1) (k : ℕ) (hk : k < n - 1) :
    IsConj (gen (⟨0, h⟩ : Fin (n - 1))) (gen (⟨k, hk⟩ : Fin (n - 1))) := by
  induction k with
  | zero => exact IsConj.refl _
  | succ k ih => exact (ih (by omega)).trans (conj_adj _ _ rfl)

lemma adj_le (i x : ℕ) : adj i x ≤ x + 1 := by
  simp only [adj, Equiv.swap_apply_def]
  split_ifs <;> omega

lemma adj_inv (i : ℕ) : (adj i)⁻¹ = adj i := by
  rfl

lemma perm_eval_bound {n : ℕ} (w : Word n) (x : ℕ) :
    perm n (evalWord w) x ≤ x + w.length := by
  induction w with
  | nil => simp [evalWord, wordToFree]
  | cons l w ih =>
    obtain ⟨i, s⟩ := l
    have hh : evalWord ((i, s) :: w) =
        (if s then gen i else (gen i)⁻¹) * evalWord w := by
      cases s <;> simp [evalWord, wordToFree, gen]
    have hm : perm n (evalWord ((i, s) :: w)) =
        adj i.val * perm n (evalWord w) := by
      cases s <;> simp [hh, perm_gen, adj_inv]
    rw [hm, Equiv.Perm.mul_apply, List.length_cons]
    have := adj_le i.val (perm n (evalWord w) x)
    omega

lemma word_lower {n : ℕ} (h : 0 < n - 1) (k : ℕ) (hk : k < n - 1)
    (w : Word n)
    (hw : gen (⟨k, hk⟩ : Fin (n - 1)) =
      evalWord w * gen (⟨0, h⟩ : Fin (n - 1)) * (evalWord w)⁻¹) :
    k ≤ w.length := by
  let p := perm n (evalWord w)
  have he : adj k * p = p * adj 0 := by
    have hh := congrArg (perm n) hw
    simp only [perm_gen, map_mul, map_inv] at hh
    change adj k = p * adj 0 * p⁻¹ at hh
    rw [hh, mul_assoc (_ * _) _, inv_mul_cancel, mul_one]
  have hx := congrArg (fun q : Equiv.Perm ℕ => q 0) he
  simp only [Equiv.Perm.mul_apply] at hx
  have hz : adj 0 0 = 1 := by simp [adj]
  rw [hz] at hx
  have hn : p 0 ≠ p 1 := by
    intro e
    have := p.injective e
    omega
  have hb : k ≤ p 0 := by
    rw [adj, Equiv.swap_apply_def] at hx
    split_ifs at hx <;> omega
  have hh := perm_eval_bound w 0
  change p 0 ≤ 0 + w.length at hh
  omega

def stmtBound {K : Type} {Γ : K → Type} {Λ σ : Type} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ s => stmtBound s + 1
  | .peek _ _ s => stmtBound s
  | .pop _ _ s => stmtBound s
  | .load _ s => stmtBound s
  | .branch _ s t => stmtBound s + stmtBound t
  | .goto _ => 0
  | .halt => 0

lemma stepAux_bound {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]
    (s : Turing.TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((Turing.TM2.stepAux s v S).stk k).length ≤ (S k).length + stmtBound s := by
  induction s generalizing v S with
  | push j f s ih =>
    simp only [Turing.TM2.stepAux, stmtBound]
    refine (ih _ _).trans ?_
    by_cases h : k = j
    · subst k
      simp
      omega
    · simp [Function.update_of_ne h]
  | peek j f s ih => exact ih _ _
  | pop j f s ih =>
    simp only [Turing.TM2.stepAux, stmtBound]
    refine (ih _ _).trans ?_
    by_cases h : k = j
    · subst k
      simp
    · simp [Function.update_of_ne h]
  | load f s ih => exact ih _ _
  | branch f s t ihs iht =>
    simp only [Turing.TM2.stepAux, stmtBound]
    cases f v <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact (iht _ _).trans (by omega)
    · exact (ihs _ _).trans (by omega)
  | goto => simp [Turing.TM2.stepAux, stmtBound]
  | halt => simp [Turing.TM2.stepAux, stmtBound]

lemma tm_step_bound (tm : Turing.FinTM2) :
    ∃ B : ℕ, ∀ (a b : tm.Cfg), tm.step a = some b →
      ∀ k, (b.stk k).length ≤ (a.stk k).length + B := by
  classical
  let : Fintype tm.Λ := tm.ΛFin
  let B := Finset.univ.sup (fun l : tm.Λ => stmtBound (tm.m l))
  refine ⟨B, ?_⟩
  intro a b hab k
  rcases a with ⟨l, v, S⟩
  cases l with
  | none => simp [Turing.FinTM2.step, Turing.TM2.step] at hab
  | some l =>
    change some (Turing.TM2.stepAux (tm.m l) v S) = some b at hab
    have hb := Option.some.inj hab
    subst b
    exact (stepAux_bound (tm.m l) v S k).trans
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => stmtBound (tm.m l))
        (Finset.mem_univ l)) _)

lemma iterate_bound (tm : Turing.FinTM2) (B : ℕ)
    (hb : ∀ (a b : tm.Cfg), tm.step a = some b →
      ∀ k, (b.stk k).length ≤ (a.stk k).length + B)
    (a : tm.Cfg) (s : ℕ) (b : tm.Cfg)
    (hs : (flip Option.bind tm.step)^[s] (some a) = some b)
    (k : tm.K) : (b.stk k).length ≤ (a.stk k).length + B * s := by
  induction s generalizing b with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hs
    subst b
    simp
  | succ s ih =>
    rw [Function.iterate_succ_apply'] at hs
    change ((flip Option.bind tm.step)^[s] (some a)).bind tm.step = some b at hs
    cases hc : (flip Option.bind tm.step)^[s] (some a) with
    | none =>
      rw [hc] at hs
      cases hs
    | some c =>
      rw [hc] at hs
      have hh := hb c b hs k
      have hi := ih c hc
      rw [Nat.mul_succ]
      omega

lemma output_bound (tm : Turing.FinTM2) :
    ∃ B : ℕ, ∀ (l : List (tm.Γ tm.k₀)) (o : List (tm.Γ tm.k₁)) (t : ℕ),
      Turing.TM2OutputsInTime tm l (some o) t →
      o.length ≤ l.length + B * t := by
  obtain ⟨B, hB⟩ := tm_step_bound tm
  refine ⟨B, ?_⟩
  intro l o t h
  change StateTransition.EvalsToInTime tm.step (Turing.initList tm l)
    (some (Turing.haltList tm o)) t at h
  obtain ⟨⟨s, hs⟩, hst⟩ := h
  have hh := iterate_bound tm B hB _ s _ hs tm.k₁
  change s ≤ t at hst
  have ht := Nat.mul_le_mul_left B hst
  have hl : ((Turing.initList tm l).stk tm.k₁).length ≤ l.length := by
    simp only [Turing.initList]
    split
    · rename_i e
      have cast_length {A D : Type} (h : A = D) (v : List A) :
          (cast (congrArg List h) v).length = v.length := by
        cases h
        rfl
      exact le_of_eq (cast_length (congrArg tm.Γ e.symm) l)
    · simp
  have ho : ((Turing.haltList tm o).stk tm.k₁).length = o.length := by
    simp [Turing.haltList]
  omega

lemma poly_bound (p : Polynomial ℕ) :
    ∃ C d : ℕ, ∀ x : ℕ, 1 ≤ x → p.eval x ≤ C * x ^ d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, d, hd⟩ := hp
    obtain ⟨B, e, he⟩ := hq
    refine ⟨A + B, max d e, fun x hx => ?_⟩
    rw [Polynomial.eval_add, add_mul]
    exact Nat.add_le_add
      ((hd x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_left _ _))))
      ((he x hx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_right _ _))))
  | monomial d C =>
    exact ⟨C, d, fun x _ => by simp [Polynomial.eval_monomial]⟩

lemma poly_lt_pow (p : Polynomial ℕ) : ∃ m : ℕ, p.eval m < 2 ^ m := by
  obtain ⟨C, d, hp⟩ := poly_bound p
  let r := C + 2 * d + 1
  let m := 2 ^ (2 * r)
  have hc : C ≤ 2 ^ C := (Nat.lt_two_pow_self).le
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  refine ⟨m, (hp m hm).trans_lt ?_⟩
  have h₁ : C + (2 * r) * d ≤ r * r := by
    calc
      C + (2 * r) * d ≤ r + (2 * r) * d :=
        Nat.add_le_add_right (by
          dsimp [r]
          omega) _
      _ = r * (2 * d + 1) := by ring
      _ ≤ r * r := Nat.mul_le_mul_left _ (by
          dsimp [r]
          omega)
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  have h₂ : r * r < m := by
    dsimp [m]
    rw [Nat.mul_comm 2 r, pow_mul, pow_two]
    exact Nat.mul_lt_mul_of_lt_of_le hr hr.le (by positivity)
  calc
    C * m ^ d ≤ 2 ^ C * m ^ d := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (C + (2 * r) * d) := by simp only [m, pow_add, pow_mul]
    _ < 2 ^ m := Nat.pow_lt_pow_right (by decide) (h₁.trans_lt h₂)

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial d C =>
    simpa only [Polynomial.eval_monomial] using
      Nat.mul_le_mul_left C (Nat.pow_le_pow_left h d)

lemma enc_nat_length (k : ℕ) : (encNat k).length = 2 * k.size + 2 := by
  have hh (l : List Bool) :
      (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  unfold encNat
  rw [List.length_append, hh, ← Nat.size_eq_bits_len]
  rfl

lemma enc_word_lower {n : ℕ} (w : Word n) : w.length ≤ (encWord w).length := by
  have hh (l : Word n) :
      l.length ≤ (l.flatMap (fun a => encNat a.1.val ++ [a.2])).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  unfold encWord
  rw [List.length_append]
  exact (hh w).trans (Nat.le_add_left _ _)

lemma enc_instance_bound (m : ℕ) (n : ℕ) (hn : n = 2 ^ m + 2)
    (i j : Fin (n - 1)) (hi : i.val = 0) (hj : j.val = 2 ^ m) :
    (encInstance [(i, true)] [(j, true)]).length ≤ 8 * m + 30 := by
  have hsize : n.size ≤ m + 2 := by
    by_contra! h
    have hh := Nat.lt_size.mp h
    rw [hn, pow_add] at hh
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    norm_num at hh
    omega
  simp only [encInstance, encWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add, hi, hj,
    enc_nat_length, Nat.size_pow]
  have hzero : (0 : ℕ).size = 0 := by decide
  have hone : (1 : ℕ).size = 1 := by decide
  rw [hzero, hone]
  omega

end BraidProof

open BraidProof

theorem OMA.solution : type_of% @OMA.S_mo_264567.main := by
  rintro ⟨f, ⟨M⟩, hf⟩
  obtain ⟨B, hB⟩ := output_bound M.tm
  let p : Polynomial ℕ := Polynomial.X + Polynomial.C B * M.time
  let q : Polynomial ℕ := p.comp (Polynomial.C 8 * Polynomial.X + Polynomial.C 30)
  obtain ⟨m, hm⟩ := poly_lt_pow q
  let k := 2 ^ m
  let n := k + 2
  have hj : k < n - 1 := by
    dsimp [n]
    omega
  have hi : 0 < n - 1 := by omega
  let i : Fin (n - 1) := ⟨0, hi⟩
  let j : Fin (n - 1) := ⟨k, hj⟩
  let x : Word n := [(i, true)]
  let y : Word n := [(j, true)]
  have hx : evalWord x = gen i := by simp [x, evalWord, wordToFree, gen]
  have hy : evalWord y = gen j := by simp [y, evalWord, wordToFree, gen]
  have hxy : IsConj (evalWord x) (evalWord y) := by
    rw [hx, hy]
    exact conj_gen hi k hj
  obtain ⟨z, hz, hz'⟩ := hf n x y hxy
  rw [hx, hy] at hz'
  have hl := word_lower hi k hj z hz'
  let a := encInstance x y
  have hlen : a.length ≤ 8 * m + 30 :=
    enc_instance_bound m n rfl i j rfl rfl
  have hout : (f a).length ≤ a.length + B * M.time.eval a.length := by
    have ht := hB _ _ _ (M.outputsFun a)
    simpa only [id_eq, List.length_map] using ht
  change f a = encWord z at hz
  have hfinal : k ≤ p.eval a.length := by
    have hzz := enc_word_lower z
    rw [hz] at hout
    simpa [p] using hl.trans (hzz.trans hout)
  have heval : q.eval m = p.eval (8 * m + 30) := by
    simp [q, Polynomial.eval_comp]
  have habs : k ≤ q.eval m := by
    rw [heval]
    exact hfinal.trans (eval_mono p hlen)
  exact (Nat.not_lt_of_ge habs) hm

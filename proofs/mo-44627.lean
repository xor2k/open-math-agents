import OMAStatements.S_mo_44627
import Mathlib

open OMA.S_mo_44627
namespace FourierAux
variable {n p q : ℕ}

lemma fs (f : Fin q → ℂ) : finSum f = ∑ i, f i := by
  induction q with
  | zero => simp [finSum]
  | succ q ih => rw [finSum, Fin.sum_univ_succ, ih]

lemma cz (x : Fin n) (J : Fin q → Fin n) : consIdx x J 0 = x := rfl
lemma cs (x : Fin n) (J : Fin q → Fin n) (i : Fin q) :
    consIdx x J i.succ = J i := rfl

lemma eta (J : Fin (q+1) → Fin n) :
    consIdx (J 0) (fun i => J i.succ) = J := by
  funext i
  cases i using Fin.cases <;> rfl

lemma sk (r : Fin (q+1)) (s : Fin q) :
    skipIdx r.succ s.succ = (skipIdx r s).succ := by
  simp only [skipIdx, Fin.val_succ, Nat.succ_lt_succ_iff]
  split <;> rfl

variable (a : Fin n → ℂ)

lemma base (f : (Fin 0 → Fin n) → ℂ) (x : Fin n) (J : Fin 0 → Fin n) :
    wedge01 a f (consIdx x J) = a x * f J := by
  simp [wedge01, finSum, cz, Subsingleton.elim (fun s : Fin 0 =>
    consIdx x J (skipIdx 0 s)) J]

lemma step (f : (Fin (q+1) → Fin n) → ℂ) (x : Fin n) (J : Fin (q+1) → Fin n) :
    wedge01 a f (consIdx x J) = a x * f J -
      wedge01 a (fun K => f (consIdx x K)) J := by
  have e (r : Fin (q+1)) :
      (fun s => consIdx x J (skipIdx r.succ s)) =
      consIdx x (fun s => J (skipIdx r s)) := by
    funext s
    cases s using Fin.cases with
    | zero => simp [skipIdx]; rfl
    | succ i => rw [sk, cs, cs]
  have z (s : Fin (q+1)) : skipIdx 0 s = s.succ := by simp [skipIdx]; rfl
  unfold wedge01
  rw [finSum]
  simp only [cz, z, cs, e, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ, mul_neg_one, neg_mul, fs, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma lin (f g : (Fin q → Fin n) → ℂ) (c : ℂ) (J : Fin (q+1) → Fin n) :
    wedge01 a (fun K => c * f K - g K) J = c * wedge01 a f J - wedge01 a g J := by
  simp only [wedge01, fs, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma square (f : (Fin q → Fin n) → ℂ) (J : Fin (q+2) → Fin n) :
    wedge01 a (wedge01 a f) J = 0 := by
  induction q with
  | zero =>
    rw [← eta J, step, ← eta (fun i : Fin 1 => J i.succ)]
    simp only [base]
    ring
  | succ q ih =>
    rw [← eta J, step]
    simp only [step, lin, ih, sub_zero, sub_self]

lemma swaps (x : Fin n) (J : Fin q → Fin n) (i j : Fin q) :
    (fun k => consIdx x J (swapFin i.succ j.succ k)) =
      consIdx x (fun k => J (swapFin i j k)) := by
  funext k
  cases k using Fin.cases with
  | zero => simp [swapFin, cz, Ne.symm (Fin.succ_ne_zero _)]
  | succ k => simp only [swapFin, Fin.succ_inj, cs]; split_ifs <;> rfl

lemma tailAlt {f : (Fin (q+1) → Fin n) → ℂ} (h : IsAlt n _ f) (x : Fin n) :
    IsAlt n q (fun K => f (consIdx x K)) := by
  constructor
  · intro J i j hij he
    exact h.1 (consIdx x J) i.succ j.succ (by simpa) he
  · intro J i j hij
    dsimp only
    rw [← swaps x J i j]
    exact h.2 _ _ _ (by simpa)

lemma flip (x y : Fin n) (J : Fin q → Fin n) :
    (fun k => consIdx x (consIdx y J) (swapFin 0 (Fin.succ 0) k)) =
      consIdx y (consIdx x J) := by
  funext k
  cases k using Fin.cases with
  | zero => simp only [swapFin, cs, cz, ↓reduceIte]
  | succ k =>
    cases k using Fin.cases <;> simp only [swapFin, cs, cz, Fin.succ_ne_zero, Fin.succ_inj, ↓reduceIte]

lemma flipAlt {f : (Fin (q+2) → Fin n) → ℂ} (h : IsAlt n _ f)
    (x y : Fin n) (J : Fin q → Fin n) :
    f (consIdx y (consIdx x J)) = -f (consIdx x (consIdx y J)) := by
  rw [← flip]
  exact h.2 _ _ _ (Fin.succ_ne_zero _).symm

lemma buildAlt (f : (Fin (q+2) → Fin n) → ℂ)
    (ht : ∀ x, IsAlt n (q+1) (fun K => f (consIdx x K)))
    (hf : ∀ x y J, f (consIdx y (consIdx x J)) = -f (consIdx x (consIdx y J))) :
    IsAlt n _ f := by
  have t (J : Fin (q+2) → Fin n) (i j : Fin (q+1)) (h : i ≠ j) :
      f (fun k => J (swapFin i.succ j.succ k)) = -f J := by
    rw [← eta J, swaps]
    exact (ht (J 0)).2 (fun i => J i.succ) i j h
  have u (J : Fin (q+2) → Fin n) :
      f (fun k => J (swapFin 0 (Fin.succ 0) k)) = -f J := by
    rw [← eta J, ← eta (fun i : Fin (q+1) => J i.succ), flip]
    exact hf _ _ _
  have v (J : Fin (q+2) → Fin n) (i : Fin (q+1)) :
      f (fun k => J (swapFin 0 i.succ k)) = -f J := by
    by_cases h : i = 0
    · subst i
      exact u J
    let s := swapFin i.succ (Fin.succ 0)
    have e (k) : swapFin 0 i.succ k = s (swapFin 0 (Fin.succ 0) (s k)) := by
      have h1 := Fin.succ_ne_zero i
      have h2 := Fin.succ_ne_zero (0 : Fin (q+1))
      have h3 : i.succ ≠ Fin.succ 0 := by simpa only [Ne, Fin.succ_inj] using h
      unfold s swapFin
      grind
    simp only [e]
    calc
      _ = -f (fun k => J (s (swapFin 0 (Fin.succ 0) k))) :=
        t (fun k => J (s (swapFin 0 (Fin.succ 0) k))) i 0 h
      _ = - -f (fun k => J (s k)) := congrArg Neg.neg (u (fun k => J (s k)))
      _ = -f J := by rw [neg_neg]; exact t J i 0 h
  have w (J : Fin (q+2) → Fin n) (i j) (h : i ≠ j) :
      f (fun k => J (swapFin i j k)) = -f J := by
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · exact v J _
    · rename_i i
      have e (k) : swapFin i.succ 0 k = swapFin 0 i.succ k := by unfold swapFin; grind
      simp only [e]
      exact v J _
    · exact t J _ _ (by simpa using h)
  refine ⟨?_, w⟩
  intro J i j h he
  have E : (fun k => J (swapFin i j k)) = J := by
    funext k
    unfold swapFin
    split_ifs <;> grind
  have H := w J i j h
  rw [E] at H
  apply (mul_eq_zero.mp (show (2 : ℂ) * f J = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp H)).resolve_left (by norm_num)

lemma wedgeAlt {f : (Fin q → Fin n) → ℂ} (h : IsAlt n q f) :
    IsAlt n (q+1) (wedge01 a f) := by
  induction q with
  | zero =>
    constructor <;> intro J i j hij <;> exact (hij (by omega)).elim
  | succ q ih =>
    apply buildAlt
    · intro x
      have H := ih (tailAlt h x)
      constructor
      · intro J i j hij he
        dsimp only
        rw [step, h.1 J i j hij he, H.1 J i j hij he]
        ring
      · intro J i j hij
        simp only [step, h.2 J i j hij, H.2 J i j hij]
        ring
    · intro x y J
      cases q with
      | zero => simp only [step, base]; ring
      | succ q =>
        simp only [step]
        have e : (fun K => f (consIdx y (consIdx x K))) =
            (fun K => -f (consIdx x (consIdx y K))) := funext (flipAlt h x y)
        rw [e]
        simp only [wedge01, fs, mul_neg, Finset.sum_neg_distrib]
        ring

lemma sumAlt {m : ℕ} (c : Fin m → ℂ) (f : Fin m → (Fin q → Fin n) → ℂ)
    (h : ∀ i, IsAlt n q (f i)) :
    IsAlt n q (fun J => finSum (fun i => c i * f i J)) := by
  constructor
  · intro J r s hrs he
    simp [fs, fun i => (h i).1 J r s hrs he]
  · intro J r s hrs
    simp [fs, fun i => (h i).2 J r s hrs, Finset.sum_neg_distrib]

variable (v : Fin n → ℂ)

lemma ca {f : (Fin p → Fin n) → (Fin (q+1) → Fin n) → ℂ}
    (h : IsBidegreeAlt n p _ f) : IsBidegreeAlt n p q (contractForm v f) := by
  constructor
  · intro J
    exact sumAlt v (fun i I => f I (consIdx i J)) (fun i => h.1 _)
  · intro I
    exact sumAlt v (fun i J => f I (consIdx i J)) (tailAlt (h.2 I))

lemma cartan (f : (Fin (q+1) → Fin n) → ℂ) (J : Fin (q+1) → Fin n) :
    wedge01 a (contract01 v f) J + contract01 v (wedge01 a f) J =
      finSum (fun j => a j * v j) * f J := by
  unfold contract01
  simp only [step]
  simp only [wedge01, fs, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_sub, Finset.mul_sum]
  have aux (c d : ℂ) : c * (v i * d) = v i * (c * d) := by ring
  simp only [aux]
  ring

lemma cartanZero (f : (Fin 0 → Fin n) → ℂ) (J : Fin 0 → Fin n) :
    contract01 v (wedge01 a f) J = finSum (fun j => a j * v j) * f J := by
  simp only [contract01, base, fs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intros
  ring

variable {Γ : Type} {z : Γ} {l : Γ → Fin n → ℂ}

lemma dual (h : IsNondegSpectrum Γ z n l) (c : Γ → ℂ) (hc : c z = 0) :
    ∃ V : Γ → Fin n → ℂ, ∀ k, finSum (fun j => l k j * V k j) = c k := by
  apply Classical.axiomOfChoice (r := fun k (w : Fin n → ℂ) => finSum (fun j => l k j * w j) = c k)
  intro k
  by_cases hk : k = z
  · subst k
    exact ⟨fun _ => 0, by simp [fs, hc]⟩
  obtain ⟨i, hi⟩ := h.2 k hk
  refine ⟨fun j => if j = i then c k / l k i else 0, ?_⟩
  simp [fs, mul_ite, hi, mul_div_cancel₀]

lemma vanish (h : IsNondegSpectrum Γ z n l)
    (f : Γ → (Fin p → Fin n) → (Fin 0 → Fin n) → ℂ)
    (hf : dbar l f = (fun _ _ _ => 0)) {k : Γ} (hk : k ≠ z)
    (I : Fin p → Fin n) (J : Fin 0 → Fin n) : f k I J = 0 := by
  obtain ⟨i, hi⟩ := h.2 k hk
  have E : wedge01 (l k) (f k I) (consIdx i J) = 0 :=
    congrFun (congrFun (congrFun hf k) I) _
  rw [base] at E
  exact (mul_eq_zero.mp E).resolve_left hi

lemma primitive (h : IsNondegSpectrum Γ z n l) (c : Γ → ℂ) (hc : c z = 0)
    (f : Γ → (Fin p → Fin n) → (Fin (q+1) → Fin n) → ℂ)
    (ha : IsPeriodicForm Γ n p _ f) (hf : dbar l f = (fun _ _ _ => 0)) :
    ∃ g, IsPeriodicForm Γ n p q g ∧ dbar l g = (fun k I J => c k * f k I J) := by
  obtain ⟨V, hV⟩ := dual h c hc
  refine ⟨fun k => contractForm (V k) (f k), fun k => ca _ (ha k), ?_⟩
  funext k I J
  have E : wedge01 (l k) (f k I) = (fun _ => 0) := congrFun (congrFun hf k) I
  have H := cartan (l k) (V k) (f k I) J
  rw [E, hV] at H
  simpa [contract01, fs, dbar, wedgeForm, contractForm] using H

end FourierAux

open FourierAux

theorem OMA.solution : type_of% @OMA.S_mo_44627.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p q a f h
    refine ⟨⟨?_, fun I => wedgeAlt a (h.2 I)⟩, ?_⟩
    · intro J
      exact sumAlt (fun r => (-1 : ℂ) ^ (r : Fin (q+1)).val * a (J r))
        (fun r I => f I (fun s => J (skipIdx r s))) (fun r => h.1 _)
    · funext I J
      exact square a (f I) J
  · intro n p a v f I J
    exact cartanZero a v (f I) J
  · intro n p q a v f h
    exact ⟨ca v h, fun I J => cartan a v (f I) J⟩
  · intro Γ inst z n p l h
    constructor
    · intro f _ hf
      funext k I J
      by_cases hk : k = z
      · simp [avgForm, constForm, hk]
      · simp [avgForm, constForm, hk, vanish h f hf hk I J]
    · intro q f ha hf
      obtain ⟨g, hg, E⟩ := primitive h (fun k => if k = z then 0 else 1)
        (by simp) f ha hf
      refine ⟨g, hg, E.trans ?_⟩
      funext k I J
      by_cases hk : k = z <;> simp [subForm, avgForm, constForm, hk]
  · intro Γ inst z n p l phase h hp
    constructor
    · intro f _ hf
      funext k I J
      by_cases hk : k = z
      · simp [subForm, translateForm, hk, hp]
      · simp [subForm, translateForm, vanish h f hf hk I J]
    · intro q f ha hf
      obtain ⟨g, hg, E⟩ := primitive h (fun k => phase k - 1) (by simp [hp]) f ha hf
      refine ⟨g, hg, E.trans ?_⟩
      funext k I J
      simp [subForm, translateForm, sub_mul]
  · intro Γ inst z n p q l h
    constructor
    · intro c d g E
      funext I J
      have H := congrFun (congrFun (congrFun E z) I) J
      apply sub_eq_zero.mp
      simpa [dbar, wedgeForm, wedge01, h.1, fs, subForm, constForm] using H.symm
    · constructor
      · funext j
        simp [stdSpectrum]
      · intro k hk
        by_contra! H
        apply hk
        apply Prod.ext
        · funext j
          simpa [stdSpectrum] using congrArg Complex.im (H j)
        · funext j
          simpa [stdSpectrum] using congrArg Complex.re (H j)

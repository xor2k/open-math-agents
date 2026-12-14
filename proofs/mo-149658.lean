import OMAStatements.S_mo_149658
import Mathlib

open OMA.S_mo_149658
namespace TestJets

noncomputable section
variable {m : ℕ}

def mon (a : ℝ) (n : ℕ) (x : ℝ) := (x - a) ^ n

lemma scale (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    deriv^[k] (fun x => c * f x) = fun x => c * deriv^[k] f x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact deriv_const_mul_field' c

lemma jet (a : ℝ) (n k : ℕ) :
    deriv^[k] (mon a n) a ≠ 0 ↔ k = n := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [mon]
  | succ k ih =>
    have hd : deriv (mon a n) = fun x => (n : ℝ) * mon a (n - 1) x := by
      funext x
      unfold mon
      rw [deriv_comp_sub_const (f := fun y : ℝ => y ^ n), deriv_pow_field]
    rw [Function.iterate_succ_apply, hd, scale, mul_ne_zero_iff, ih]
    simp only [Ne, Nat.cast_eq_zero]
    omega

abbrev Pt (m : ℕ) := (Fin m → ℝ) × ℝ

def sep (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (p : Pt m) :=
  g p.2 * ∏ j, f j (p.1 j)

lemma time (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (k : ℕ) :
    partialT^[k] (sep g f) = sep (deriv^[k] g) f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext p
    unfold partialT sep
    dsimp only
    rw [deriv_mul_const_field]

lemma space (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (i : Fin m) :
    partialX i (sep g f) = sep g (Function.update f i (deriv (f i))) := by
  funext p
  let r := ∏ j ∈ Finset.univ.erase i, f j (p.1 j)
  have he (s : ℝ) : sep g f (Function.update p.1 i s, p.2) =
      g p.2 * (f i s * r) := by
    unfold sep
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  unfold partialX
  simp_rw [he]
  rw [deriv_const_mul_field, deriv_mul_const_field]
  unfold sep
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma spaces (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (i : Fin m) (k : ℕ) :
    (partialX i)^[k] (sep g f) = sep g (Function.update f i (deriv^[k] (f i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, space, Function.update_self,
      Function.update_idem, Function.iterate_succ_apply']

lemma fold (g : ℝ → ℝ) (f : Fin m → ℝ → ℝ) (b : Fin m → ℕ)
    (l : List (Fin m)) (hl : l.Nodup) :
    l.foldr (fun i acc => (partialX i)^[b i] acc) (sep g f) =
      sep g (fun j => if j ∈ l then deriv^[b j] (f j) else f j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih ht, spaces]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [Function.update_of_ne h, h]

def test (p : Pt m) (a : Fin m → ℕ) (n : ℕ) :=
  sep (mon p.2 n) (fun i => mon (p.1 i) (a i))

lemma detect (p : Pt m) (a b : Fin m → ℕ) (n k : ℕ) :
    partialMulti b k (test p a n) p ≠ 0 ↔ (b, k) = (a, n) := by
  unfold partialMulti partialXMulti test
  rw [time, fold _ _ _ _ (List.nodup_finRange m)]
  simp only [List.mem_finRange, if_true, sep, mul_ne_zero_iff, jet,
    Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left, Prod.mk.injEq]
  rw [and_comm, funext_iff (f := b) (g := a)]

lemma commute (φ : ℝ → ℝ) (u : Pt m → ℝ) (a : Fin m → ℕ) :
    partialXMulti a (fun q => φ q.2 * u q) =
      fun q => φ q.2 * partialXMulti a u q := by
  have step (i : Fin m) (v : Pt m → ℝ) (n : ℕ) :
      (partialX i)^[n] (fun q => φ q.2 * v q) =
        fun q => φ q.2 * (partialX i)^[n] v q := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      funext p
      unfold partialX
      dsimp only
      rw [deriv_const_mul_field]
  unfold partialXMulti
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, step, List.foldr_cons]

end
end TestJets
open TestJets

theorem OMA.solution : type_of% @OMA.S_mo_149658.main := by
  intro m S c
  constructor
  · intro h idx hi hn p
    obtain ⟨a, n⟩ := idx
    change 0 < n at hn
    let u : Pt m → ℝ := fun q => ∏ i, mon (p.1 i) (a i) (q.1 i)
    have hu : ContDiff ℝ (⊤ : ℕ∞) u := by
      unfold u
      apply contDiff_prod
      intro i _
      unfold mon
      fun_prop
    have e := h (mon p.2 n) u (by unfold mon; fun_prop) hu p
    have hz : mon p.2 n p.2 = 0 := by simp [mon, hn.ne']
    rw [hz, zero_mul] at e
    change applyDiffOp S c (test p a n) p = 0 at e
    unfold applyDiffOp at e
    rw [Finset.sum_eq_single_of_mem (a,n) hi] at e
    · exact (mul_eq_zero.mp e).resolve_right ((detect p a a n n).mpr rfl)
    · rintro ⟨b,k⟩ _ hne
      exact mul_eq_zero_of_right _ (not_ne_iff.mp (mt (detect p a b n k).mp hne))
  · intro h φ u _ _ p
    unfold applyDiffOp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a,n⟩ hi
    cases n with
    | zero =>
      simp only [partialMulti, Function.iterate_zero_apply, commute]
      ring
    | succ k =>
      rw [h _ hi (Nat.succ_pos k) p, zero_mul, zero_mul, mul_zero]

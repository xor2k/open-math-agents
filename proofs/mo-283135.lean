import OMAStatements.S_mo_283135
import Mathlib

open OMA.S_mo_283135 Finset
namespace CartanProof
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    {u : Fin n → ℚ}

def row (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℚ) (i : Fin n) :=
  ∑ j, (A i j : ℚ) * u j

lemma expand (x : Fin n → ℚ) :
    symmForm A d x = ∑ i, (d i : ℚ) * x i * row A x i := by
  simp only [symmForm, row, mul_sum, Int.cast_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def edge (A : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (u y : Fin n → ℚ)
    (i j : Fin n) : ℚ :=
  -((d i * A i j : ℤ) : ℚ) * u i * u j * (y i - y j)^2

lemma ep (g : IsGCM A) (s : IsSymmetrizable A d) (p : ∀ i, 0 < u i)
    (y : Fin n → ℚ) (i j : Fin n) : 0 ≤ edge A d u y i j := by
  by_cases h : i = j
  · simp [edge, h]
  have h₁ : 0 ≤ -((d i * A i j : ℤ) : ℚ) :=
    neg_nonneg.mpr (by exact_mod_cast mul_nonpos_of_nonneg_of_nonpos (s.1 i).le (g.2.1 i j h))
  exact mul_nonneg (mul_nonneg (mul_nonneg h₁ (p i).le) (p j).le) (sq_nonneg _)

lemma energy (s : IsSymmetrizable A d) (u y : Fin n → ℚ) :
    2 * symmForm A d (fun i => u i * y i) =
    (∑ i, ∑ j, edge A d u y i j) +
    ∑ i, 2 * (d i : ℚ) * u i * (y i)^2 * row A u i := by
  let f (i j : Fin n) := ((d i * A i j : ℤ) : ℚ) * u i * u j * y i ^ 2
  have t : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := sum_comm
  have b : (∑ i, 2 * (d i : ℚ) * u i * (y i)^2 * row A u i) =
      (∑ i, ∑ j, f i j) + ∑ i, ∑ j, f j i := by
    rw [← t, ← two_mul]
    simp only [row, mul_sum, f, Int.cast_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [b]
  simp only [symmForm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold edge f
  rw [s.2 j i]
  ring

lemma liftVec (p : ∀ i, 0 < u i) (x : Fin n → ℚ) :
    ∃ y : Fin n → ℚ, x = fun i => u i * y i :=
  ⟨fun i => x i / u i, funext fun i => (mul_div_cancel₀ _ (p i).ne').symm⟩

lemma finitePos (g : IsGCM A) (s : IsSymmetrizable A d)
    (h : IsFiniteGCM A) (x : Fin n → ℚ) (hx : ∃ i, x i ≠ 0) :
    0 < symmForm A d x := by
  obtain ⟨v,p,r⟩ := h
  obtain ⟨y,rfl⟩ := liftVec p x
  obtain ⟨k,hk⟩ := hx
  have e := sum_nonneg (s := univ) fun i _ =>
    sum_nonneg (s := univ) fun j _ => ep g s p y i j
  have b (i : Fin n) : 0 < 2 * (d i : ℚ) * v i :=
    mul_pos (mul_pos (by norm_num) (by exact_mod_cast s.1 i)) (p i)
  have z : 0 < ∑ i, 2 * (d i : ℚ) * v i * (y i)^2 * row A v i :=
    sum_pos' (fun i _ => mul_nonneg (mul_nonneg (b i).le (sq_nonneg _)) (r i).le)
      ⟨k, mem_univ _, mul_pos (mul_pos (b k) (sq_pos_of_ne_zero
        (right_ne_zero_of_mul hk))) (r k)⟩
  linarith [energy s v y]

lemma kerQ (d : Fin n → ℤ) (x : Fin n → ℚ) (h : ∀ i, row A x i = 0) :
    symmForm A d x = 0 := by simp [expand, h]

lemma scalar (r : ∀ i, row A u i = 0) (x : Fin n → ℚ)
    (h : ∃ c : ℚ, ∀ i, x i = c * u i) : ∀ i, row A x i = 0 := by
  obtain ⟨c,hc⟩ := h
  intro i
  calc
    _ = c * row A u i := by
      simp only [row, hc, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [r, mul_zero]

lemma aff (hn : 0 < n) (g : IsGCM A) (s : IsSymmetrizable A d)
    (p : ∀ i, 0 < u i) (r : ∀ i, row A u i = 0) (x : Fin n → ℚ) :
    0 ≤ symmForm A d x ∧ (IsIndecomposable A → symmForm A d x = 0 →
      ∃ c : ℚ, ∀ i, x i = c * u i) := by
  obtain ⟨y,rfl⟩ := liftVec p x
  have E := energy s u y
  simp only [r, mul_zero, sum_const_zero, add_zero] at E
  have H (i : Fin n) : 0 ≤ ∑ j, edge A d u y i j :=
    sum_nonneg fun j _ => ep g s p y i j
  constructor
  · linarith [sum_nonneg (s := univ) fun i _ => H i]
  intro conn hz
  rw [hz, mul_zero] at E
  let k : Fin n := ⟨0,hn⟩
  let S := univ.filter fun i => y i = y k
  have all : S = univ := by
    by_contra h
    obtain ⟨i,hi,j,hj,a⟩ := conn S ⟨k, by simp [S]⟩ h
    have z := (sum_eq_zero_iff_of_nonneg fun l _ => H l).mp E.symm i (mem_univ _)
    have w := (sum_eq_zero_iff_of_nonneg fun l _ => ep g s p y i l).mp z j (mem_univ _)
    have nz : ((d i * A i j : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (s.1 i).ne' a
    have eq : y i = y j := by
      by_contra ne
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr nz)
        (p i).ne') (p j).ne') (pow_ne_zero 2 (sub_ne_zero.mpr ne)) w
    exact hj (mem_filter.mpr ⟨mem_univ _, eq.symm.trans (mem_filter.mp hi).2⟩)
  refine ⟨y k, fun i => ?_⟩
  have hi : i ∈ S := all.symm ▸ mem_univ i
  change u i * y i = _
  rw [(mem_filter.mp hi).2, mul_comm]

lemma negQ (hn : 0 < n) (s : IsSymmetrizable A d) (h : IsIndefiniteGCM A) :
    ∃ x, symmForm A d x < 0 := by
  obtain ⟨v,p,r⟩ := h
  refine ⟨v, ?_⟩
  rw [expand]
  have z (i : Fin n) : (d i : ℚ) * v i * row A v i < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by exact_mod_cast s.1 i) (p i)) (r i)
  exact sum_neg' (fun i _ => (z i).le) ⟨⟨0,hn⟩, mem_univ _, z _⟩

def chain (n : ℕ) (b : Bool) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then 2 else 0) -
    (if j.val + 1 = i.val then 1 else 0) -
    (if j.val = i.val + 1 then 1 else 0) -
    (if b = true ∧ i.val = 0 ∧ j.val + 1 = n then 1 else 0) -
    (if b = true ∧ i.val + 1 = n ∧ j.val = 0 then 1 else 0)

lemma fullConn (h : ∀ i j, i ≠ j → A i j ≠ 0) : IsIndecomposable A := by
  rintro S ⟨i,hi⟩ hs
  obtain ⟨j,hj⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hs)
  exact ⟨i,hi,j,hj,h i j (by rintro rfl; contradiction)⟩

lemma sym (h : ∀ i j, A i j = A j i) : IsSymmetrizable A (fun _ => 1) :=
  ⟨fun _ => by norm_num, fun i j => by rw [h i j]⟩

lemma chainProps (b : Bool) (hn : b = true → 2 ≤ n) :
    IsGCM (chain n b) ∧ IsIndecomposable (chain n b) ∧
    IsSymmetrizable (chain n b) (fun _ => 1) := by
  have t (i j : Fin n) : chain n b i j = chain n b j i := by
    simp only [chain, eq_comm (a := j) (b := i), eq_comm (a := j.val + 1) (b := i.val),
      eq_comm (a := j.val) (b := i.val + 1), and_comm]
    ring
  refine ⟨⟨?_, ?_, fun i j => by rw [t i j]⟩, ?_, sym t⟩
  · intro i
    unfold chain
    split_ifs <;> grind
  · intro i j h
    unfold chain
    rw [if_neg h]
    split_ifs <;> omega
  intro S hs hp
  by_contra! h
  have step (i j : Fin n) (e : i.val + 1 = j.val) : i ∈ S ↔ j ∈ S := by
    have a : chain n b i j ≠ 0 := by
      unfold chain
      rw [if_neg (show i ≠ j by omega), if_pos e.symm]
      split_ifs <;> omega
    exact ⟨fun hi => Classical.byContradiction fun hj => a (h i hi j hj),
      fun hj => Classical.byContradiction fun hi => a ((t i j).trans (h j hj i hi))⟩
  obtain ⟨k,hk⟩ := hs
  have z : 0 < n := Nat.zero_lt_of_lt k.isLt
  have same (m : ℕ) (hm : m < n) : (⟨m,hm⟩ : Fin n) ∈ S ↔ ⟨0,z⟩ ∈ S := by
    induction m with
    | zero => rfl
    | succ m ih => exact (step ⟨m,by omega⟩ ⟨m+1,hm⟩ rfl).symm.trans (ih (by omega))
  exact hp (eq_univ_iff_forall.mpr fun i => (same i i.isLt).mpr ((same k k.isLt).mp hk))

lemma select (v : ℕ → ℚ) (a c : ℕ) :
    (∑ j : Fin n, if j.val + c = a then v j.val else 0) =
      if c ≤ a ∧ a - c < n then v (a-c) else 0 := by
  split
  next h =>
    obtain ⟨hc,h⟩ := h
    rw [sum_eq_single (⟨a-c,h⟩ : Fin n)]
    · simp [Nat.sub_add_cancel hc]
    · intro j _ hj
      rw [if_neg (by intro eq; apply hj; ext; dsimp; omega)]
    · simp
  next h => exact sum_eq_zero fun j _ => if_neg (by omega)

lemma chainRow (b : Bool) (v : ℕ → ℚ) (i : Fin n) :
    row (chain n b) (fun j => v j.val) i =
    2 * v i.val - (if 1 ≤ i.val then v (i.val-1) else 0) -
    (if i.val+1 < n then v (i.val+1) else 0) -
    (if b = true ∧ i.val = 0 then v (n-1) else 0) -
    (if b = true ∧ i.val+1 = n then v 0 else 0) := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have hl : n-1 < n := by omega
  have hi : i.val-1 < n := by omega
  have pull (P : Prop) [Decidable P] (f : Fin n → ℚ) :
      (∑ j, if P then f j else 0) = if P then ∑ j, f j else 0 := by
    by_cases h : P <;> simp [h]
  simp only [row, chain, Int.cast_sub, Int.cast_ite, Int.cast_ofNat, Int.cast_one,
    Int.cast_zero, sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib,
    ← and_assoc, ite_and, pull]
  simp only [sum_ite_eq, mem_univ, if_true, select v i.val 1, select v n 1,
    show (∑ j : Fin n, if j.val = i.val+1 then v j.val else 0) =
      _ from select (n := n) v (i.val+1) 0,
    show (∑ j : Fin n, if j.val = 0 then v j.val else 0) =
      _ from select (n := n) v 0 0]
  simp [hi, hl, hn, show 1 ≤ n from hn]

lemma pathPos (i : Fin n) :
    0 < row (chain n false) (fun j => ((j.val : ℚ)+1) * (n - (j.val : ℚ))) i := by
  rw [chainRow false (fun k => ((k : ℚ)+1) * (n - (k : ℚ)))]
  simp only [Bool.false_eq_true, false_and, if_false, sub_zero, Nat.cast_add, Nat.cast_one]
  split_ifs with h k k
  · rw [Nat.cast_sub h, Nat.cast_one]
    linarith
  · rw [Nat.cast_sub h, Nat.cast_one,
      show (n : ℚ) = ↑(i.val+1 : ℕ) by exact_mod_cast (show n = i.val + 1 by omega)]
    push_cast
    linarith
  · rw [show i.val = 0 by omega]
    norm_num
  · have hn : (0 : ℚ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [show i.val = 0 by omega]
    norm_num
    exact Nat.zero_lt_of_lt i.isLt

lemma cycleZero (i : Fin n) :
    row (chain n true) (fun _ => 1) i = 0 := by
  rw [chainRow true (fun _ => 1)]
  simp only [true_and]
  split_ifs <;> norm_num <;> omega

def dense (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (if i = j then (k : ℤ)+5 else 0) - (k+3 : ℤ)

lemma inj (hn : 2 ≤ n) : Function.Injective (dense n) := by
  intro k l h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i j) h
  simp [dense, show i ≠ j by simp [i,j]] at e
  omega

lemma denseProps (hn : 2 ≤ n) (k : ℕ) :
    IsGCM (dense n k) ∧ IsIndecomposable (dense n k) ∧
    IsSymmetrizable (dense n k) (fun _ => 1) ∧ IsIndefiniteGCM (dense n k) := by
  have t (i j : Fin n) : dense n k i j = dense n k j i := by simp [dense, eq_comm]
  refine ⟨⟨fun i => ?_, fun i j h => ?_, fun i j => by rw [t]⟩,
    fullConn (fun i j h => ?_), sym t, fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
  · simp [dense]
  · simp [dense,h]
  · simp [dense,h]; omega
  · simp [dense, sum_sub_distrib]
    have h : (2 : ℚ) ≤ n := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℚ) k]

lemma incompatible (hn : 0 < n) (g : IsGCM A) (s : IsSymmetrizable A d)
    (h : IsIndefiniteGCM A) : ¬ (IsFiniteGCM A ∨ IsAffineGCM A) := by
  obtain ⟨x,hx⟩ := negQ hn s h
  rintro (f | ⟨v,p,r⟩)
  · have ne : ∃ i, x i ≠ 0 := by
      by_contra! e
      simp [symmForm,e] at hx
    exact hx.not_ge (finitePos g s f x ne).le
  · exact hx.not_ge (aff hn g s p r x).1

lemma big (hn : 3 ≤ n) (k : ℕ) : ¬ IsHyperbolicGCM (dense n k) := by
  intro h
  let e : Fin 2 ↪ Fin n := Fin.castLEEmb (by omega)
  have he : principalSubmatrix (dense n k) e = dense 2 k := by
    ext i j
    simp [principalSubmatrix, dense]
  obtain ⟨g,c,s,r⟩ := denseProps (n := 2) le_rfl k
  have a := h.2.2.2 2 (by decide) (by omega) e
  rw [he] at a
  exact incompatible (by decide) g s r (a c)

variable (σ : Equiv.Perm (Fin n))

lemma inv (P : Matrix (Fin n) (Fin n) ℤ → Prop)
    (h : ∀ τ B, P B → P (relabelMatrix τ B)) :
    P (relabelMatrix σ A) ↔ P A := by
  refine ⟨fun a => ?_, h σ A⟩
  have e : relabelMatrix σ.symm (relabelMatrix σ A) = A := by
    ext
    simp [relabelMatrix]
  exact e ▸ h σ.symm _ a

lemma rg (g : IsGCM A) : IsGCM (relabelMatrix σ A) :=
  ⟨fun i => g.1 _, fun i j h => g.2.1 _ _ (σ.injective.ne h), fun i j => g.2.2 _ _⟩

lemma rc (c : IsIndecomposable A) : IsIndecomposable (relabelMatrix σ A) := by
  intro S hs hp
  have mem (i : Fin n) : i ∈ S.image σ ↔ σ.symm i ∈ S := by
    rw [mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      simpa
    · exact fun hi => ⟨_,hi,σ.apply_symm_apply i⟩
  have h : S.image σ ≠ univ := by
    intro e
    apply hp
    refine eq_univ_iff_forall.mpr fun i => ?_
    simpa using (mem (σ i)).mp (by rw [e]; simp)
  obtain ⟨i,hi,j,hj,a⟩ := c _ (hs.image σ) h
  exact ⟨σ.symm i,(mem i).mp hi,σ.symm j,mt (mem j).mpr hj,by simpa [relabelMatrix]⟩

lemma rv (P : ℚ → Prop)
    (h : ∃ v, (∀ i, 0 < v i) ∧ ∀ i, P (row A v i)) :
    ∃ v, (∀ i, 0 < v i) ∧ ∀ i, P (row (relabelMatrix σ A) v i) := by
  obtain ⟨v,p,r⟩ := h
  refine ⟨v ∘ σ, fun i => p _, fun i => ?_⟩
  have e : row (relabelMatrix σ A) (v ∘ σ) i = row A v (σ i) :=
    Fintype.sum_equiv σ _ _ fun j => rfl
  rw [e]
  exact r _

lemma rh (h : IsHyperbolicGCM A) : IsHyperbolicGCM (relabelMatrix σ A) :=
  ⟨rg σ h.1, rc σ h.2.1, rv σ (· < 0) h.2.2.1,
    fun m p q e => h.2.2.2 m p q (e.trans σ.toEmbedding)⟩
end CartanProof
open CartanProof

theorem OMA.solution : type_of% @OMA.S_mo_283135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n A d hn g s
    refine ⟨finitePos g s, ?_, negQ hn s, ?_,
      fun h => incompatible hn g s h.2 (.inl h.1),
      fun h => incompatible hn g s h.2 (.inr h.1)⟩
    · rintro ⟨u,p,r⟩ c
      refine ⟨fun x => (aff hn g s p r x).1, u, p, fun x =>
        ⟨(aff hn g s p r x).2 c, fun h => kerQ d x (scalar r x h)⟩,
        fun x => ⟨fun h => (aff hn g s p r x).2 c (kerQ d x h), scalar r x⟩⟩
    · rintro ⟨f,u,p,r⟩
      exact (finitePos g s f u ⟨⟨0,hn⟩, (p _).ne'⟩).ne' (kerQ d u r)
  · intro n hn
    obtain ⟨g,c,s⟩ := chainProps (n := n) false (by simp)
    exact ⟨_,_,g,c,s, fun j => ((j.val : ℚ)+1) * (n - (j.val : ℚ)),
      fun j => mul_pos (by positivity) (sub_pos.mpr (by exact_mod_cast j.isLt)), pathPos⟩
  · intro n hn
    obtain ⟨g,c,s⟩ := chainProps true (fun _ => hn)
    exact ⟨_,_,g,c,s,fun _ => 1, fun _ => by norm_num, cycleZero⟩
  · refine ⟨dense 2, inj le_rfl, fun k => ?_⟩
    obtain ⟨g,c,s,r⟩ := denseProps (n := 2) le_rfl k
    refine ⟨⟨g,c,r,?_⟩,_,s⟩
    intro m p q e _
    obtain rfl : m = 1 := by omega
    left
    refine ⟨fun _ => 1, fun _ => by norm_num, fun i => ?_⟩
    have hi := Subsingleton.elim i (0 : Fin 1)
    subst i
    simp [principalSubmatrix, g.1]
  · intro n hn
    refine ⟨dense n, inj (by omega), fun k => ?_⟩
    obtain ⟨g,c,s,r⟩ := denseProps (n := n) (by omega) k
    exact ⟨g,c,⟨_,s⟩,r,big hn k⟩
  · exact fun _ _ g => ⟨fun i => (g.1 i).le,g.2⟩
  · intro n hn
    let f : ℕ → Matrix (Fin n) (Fin n) ℤ := fun k _ _ => -(k : ℤ)-1
    let i : Fin n := ⟨0,hn⟩
    refine ⟨f, ?_, fun k => ⟨⟨?_,?_,fun _ _ => Iff.rfl⟩,fullConn ?_,
      ⟨_,sym (fun _ _ => rfl)⟩,?_⟩⟩
    · intro k l e
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M i i) e
      dsimp [f] at h
      omega
    · intro j
      dsimp [f]
      omega
    · intro j l _
      dsimp [f]
      omega
    · intro j l _
      dsimp [f]
      omega
    · intro g
      have h := g.1 i
      dsimp [f] at h
      omega
  · intro n σ A
    refine ⟨inv σ IsGCM (fun τ _ => rg τ), inv σ IsBorcherdsCartan ?_,
      inv σ IsIndecomposable (fun τ _ => rc τ),
      inv σ (fun B => ∃ d, IsSymmetrizable B d) ?_,
      inv σ IsFiniteGCM (fun τ _ => rv τ (0 < ·)),
      inv σ IsAffineGCM (fun τ _ => rv τ (· = 0)),
      inv σ IsIndefiniteGCM (fun τ _ => rv τ (· < 0)),
      inv σ IsHyperbolicGCM (fun τ _ => rh τ)⟩
    · exact fun τ _ g => ⟨fun i => g.1 _, fun i j h => g.2.1 _ _ (τ.injective.ne h),
        fun i j => g.2.2 _ _⟩
    · rintro τ B ⟨d,p,s⟩
      exact ⟨d ∘ τ, fun i => p _, fun i j => s _ _⟩

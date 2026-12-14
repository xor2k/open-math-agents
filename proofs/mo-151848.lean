import OMAStatements.S_mo_151848
import Mathlib

open OMA.S_mo_151848

namespace TreeProof

private abbrev Bits (d : ℕ) := Fin d → Bool
private abbrev Fn (d : ℕ) := Bits d → Bool
private abbrev Seed (k : ℕ) := Bits (k + 1)
private abbrev Pair (k : ℕ) := Seed k × Seed k
private abbrev Aux (k d : ℕ) := Fin (2 ^ d - 1) → Pair k
private abbrev Sample (k d : ℕ) := Seed k × Aux k d

variable {A B : Type} [Fintype A] [Fintype B]

private lemma reindex (e : A ≃ B) (f : B → ℚ) :
    unifAvg (fun a => f (e a)) = unifAvg f := by
  unfold unifAvg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ f (fun _ => rfl)]

private lemma prodAvg (f : A × B → ℚ) :
    unifAvg f = unifAvg (fun a => unifAvg (fun b => f (a,b))) := by
  unfold unifAvg
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, Fintype.card_prod,
    Nat.cast_mul, mul_comm (Fintype.card B : ℚ)]

private lemma swapAvg (f : A → B → ℚ) :
    unifAvg (fun a => unifAvg (fun b => f a b)) =
    unifAvg (fun b => unifAvg (fun a => f a b)) := by
  unfold unifAvg
  rw [← Finset.sum_div, ← Finset.sum_div, div_div, div_div, Finset.sum_comm, mul_comm]

private lemma constAvg [Nonempty A] (c : ℚ) :
    unifAvg (fun _ : A => c) = c := by
  have hn : (Fintype.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [unifAvg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ hn]

private lemma avgCongr {f g : A → ℚ} (h : ∀ a, f a = g a) : unifAvg f = unifAvg g :=
  congrArg unifAvg (funext h)

private def splitTable (T : Type) (d : ℕ) :
    (Fin (2 ^ (d + 1) - 1) → T) ≃
      T × (Fin (2 ^ d - 1) → T) × (Fin (2 ^ d - 1) → T) where
  toFun a := (auxRoot a, auxLeft a, auxRight a)
  invFun p i :=
    if h : i.val = 0 then p.1
    else if h' : i.val < 2 ^ d then p.2.1 ⟨i.val - 1, by omega⟩
    else p.2.2 ⟨i.val - 2 ^ d, by
      have hp : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ, Nat.mul_two]
      omega⟩
  left_inv a := by
    funext i
    dsimp only [auxRoot, auxLeft, auxRight]
    split_ifs <;> apply congrArg a <;> apply Fin.ext <;> dsimp <;> omega
  right_inv p := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext j
      have hj : j.val + 1 < 2 ^ d := by omega
      simp [auxLeft, hj]
    · funext j
      have h' : ¬ j.val + 2 ^ d < 2 ^ d := by omega
      simp [auxRight, h']

private def join (d : ℕ) : Fn d × Fn d ≃ Fn (d+1) where
  toFun p x := if x 0 = false then p.1 (fun j => x j.succ) else p.2 (fun j => x j.succ)
  invFun f := (fun y => f (Fin.cons false y), fun y => f (Fin.cons true y))
  left_inv p := by ext <;> simp
  right_inv f := by
    funext x
    have hx : Fin.cons (x 0) (fun j : Fin d => x j.succ) = x := Fin.cons_self_tail x
    cases h : x 0 <;> rw [h] at hx <;> simp [h, hx]

variable {k : ℕ} (G : Seed k → Pair k)

private def children (k d : ℕ) : Aux k (d+1) ≃ Sample k d × Sample k d :=
  (splitTable (Pair k) d).trans (Equiv.prodProdProdComm _ _ _ _)

private lemma splitAvg (d : ℕ) (f : Sample k d → Sample k d → ℚ) :
    unifAvg (fun a : Aux k (d+1) =>
      f ((auxRoot a).1, auxLeft a) ((auxRoot a).2, auxRight a)) =
    unifAvg (fun l => unifAvg (fun r => f l r)) :=
  (reindex (children k d) (fun p => f p.1 p.2)).trans (prodAvg _)

private lemma treeZero (d : ℕ) (s : Seed k) (a : Aux k d) (x : Bits d) :
    ggmTree G d 0 s a x = ggmEval G d s x := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    simp only [ggmTree, ggmEval, ih]

private lemma hybridZero (d : ℕ) (s : Seed k) (a : Aux k d) :
    hybridFunc G d 0 s a = ggmFunc G d s := by
  funext x
  simp only [hybridFunc, ggmFunc, treeZero]

private def H (d i : ℕ) (h : Fn d → ℚ) : ℚ :=
  unifAvg (fun p : Sample k d => h (hybridFunc G d i p.1 p.2))

private lemma start (d : ℕ) (h : Fn d → ℚ) :
    H G d 0 h = unifAvg (fun s => h (ggmFunc G d s)) := by
  unfold H
  rw [prodAvg]
  simp only [hybridZero, constAvg]

private lemma branch (d c : ℕ) (h : Fn (d+1) → ℚ) :
    H G (d+1) (c+1) h =
    H G d (min c (2^d-1)) (fun l =>
      H G d (c - (2^d-1)) (fun r => h (join d (l,r)))) := by
  let f := fun (l r : Sample k d) =>
    h (join d (hybridFunc G d (min c (2^d-1)) l.1 l.2,
      hybridFunc G d (c - (2^d-1)) r.1 r.2))
  refine Eq.trans ?_ (splitAvg d f)
  unfold H
  rw [prodAvg, swapAvg]
  apply avgCongr
  intro a
  refine Eq.trans ?_ (constAvg (A := Seed k) _)
  apply avgCongr
  intro s
  apply congrArg h
  funext x
  simp only [join, Equiv.coe_fn_mk, hybridFunc, ggmTree]
  split <;> rfl

private lemma sizeEq (d : ℕ) :
    2^(d+1)-1 = (2^d-1) + (2^d-1) + 1 := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.mul_two]
  omega

private lemma full (d : ℕ) (h : Fn d → ℚ) :
    H G d (2^d-1) h = unifAvg h := by
  induction d with
  | zero =>
    change H G 0 0 h = _
    rw [start]
    let e : Bool × Bits k ≃ Seed k := Fin.consEquiv (fun _ => Bool)
    let u : Fn 0 ≃ Bool := Equiv.funUnique _ _
    rw [← reindex e, prodAvg, ← reindex u.symm h]
    apply avgCongr
    intro b
    change unifAvg (fun _ : Bits k => h (u.symm b)) = _
    exact constAvg _
  | succ d ih =>
    rw [sizeEq, branch, min_eq_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
      ih, ← reindex (join d) h, prodAvg]
    exact avgCongr (fun l => ih (fun r => h (join d (l,r))))

variable (F : A → Pair k)

private def P (d i : ℕ) (h : Fn d → ℚ) : ℚ :=
  unifAvg (fun a : Aux k d => unifAvg (fun v => h (plugFunc G d i (F v) a)))

private lemma atRoot (d : ℕ) (h : Fn (d+1) → ℚ) :
    P G F (d+1) 0 h =
      unifAvg (fun v => h (join d (ggmFunc G d (F v).1, ggmFunc G d (F v).2))) := by
  unfold P
  refine Eq.trans ?_ (constAvg (A := Aux k (d+1)) _)
  apply avgCongr
  intro a
  apply avgCongr
  intro v
  apply congrArg h
  funext x
  simp only [plugFunc, ggmPlug, join, Equiv.coe_fn_mk, ggmFunc]
  split <;> rfl

private lemma leftStep (d c : ℕ) (hc : c < 2^d-1) (h : Fn (d+1) → ℚ) :
    P G F (d+1) (c+1) h =
    P G F d c (fun l => H G d 0 (fun r => h (join d (l,r)))) := by
  let f := fun (l r : Sample k d) => unifAvg (fun v =>
    h (join d (plugFunc G d c (F v) l.2, hybridFunc G d 0 r.1 r.2)))
  refine Eq.trans (Eq.trans ?_ (splitAvg d f)) ?_
  · apply avgCongr
    intro a
    apply avgCongr
    intro v
    apply congrArg h
    funext x
    simp only [plugFunc, ggmPlug, if_pos hc, join, Equiv.coe_fn_mk, hybridZero, ggmFunc]
    split <;> rfl
  · rw [prodAvg]
    dsimp only [f]
    rw [constAvg]
    apply avgCongr
    intro a
    exact swapAvg (fun (r : Sample k d) v =>
      h (join d (plugFunc G d c (F v) a, hybridFunc G d 0 r.1 r.2)))

private lemma rightStep (d c : ℕ) (hc : ¬ c < 2^d-1) (h : Fn (d+1) → ℚ) :
    P G F (d+1) (c+1) h =
    H G d (2^d-1) (fun l => P G F d (c - (2^d-1)) (fun r => h (join d (l,r)))) := by
  let f := fun (l r : Sample k d) => unifAvg (fun v =>
    h (join d (hybridFunc G d (2^d-1) l.1 l.2, plugFunc G d (c - (2^d-1)) (F v) r.2)))
  refine Eq.trans (Eq.trans ?_ (splitAvg d f)) ?_
  · apply avgCongr
    intro a
    apply avgCongr
    intro v
    apply congrArg h
    funext x
    simp only [plugFunc, ggmPlug, if_neg hc, join, Equiv.coe_fn_mk, hybridFunc]
    split <;> rfl
  · apply avgCongr
    intro l
    rw [prodAvg]
    dsimp only [f]
    rw [constAvg]
    rfl

private lemma propagate (t : ℕ) (ht : t ≤ 1)
    (base : ∀ d h, P G F (d+1) 0 h = H G (d+1) t h)
    (d i : ℕ) (hi : i < 2^d-1) (h : Fn d → ℚ) :
    P G F d i h = H G d (i+t) h := by
  induction d generalizing i with
  | zero => simp at hi
  | succ d ih =>
    cases i with
    | zero => rw [Nat.zero_add, base]
    | succ c =>
      rw [sizeEq] at hi
      rw [Nat.succ_add, branch]
      by_cases hc : c < 2^d-1
      · rw [leftStep G F d c hc, ih c hc, min_eq_left (by omega),
          Nat.sub_eq_zero_of_le (by omega)]
      · rw [rightStep G F d c hc, min_eq_right (by omega),
          show c + t - (2^d-1) = c - (2^d-1) + t by omega]
        apply congrArg (H G d (2^d-1))
        funext l
        exact ih _ (by omega) _

private lemma before (d i : ℕ) (hi : i < 2^d-1) (h : Fn d → ℚ) :
    P G G d i h = H G d i h := by
  refine propagate G G 0 (by decide) ?_ d i hi h
  intro n g
  rw [atRoot, start]
  apply avgCongr
  intro s
  apply congrArg g
  funext x
  simp only [join, Equiv.coe_fn_mk, ggmFunc, ggmEval]
  split <;> rfl

private lemma after (d i : ℕ) (hi : i < 2^d-1) (h : Fn d → ℚ) :
    P G id d i h = H G d (i+1) h := by
  refine propagate G id 1 le_rfl ?_ d i hi h
  intro n g
  rw [atRoot, prodAvg, branch, Nat.zero_min, Nat.zero_sub, start]
  exact avgCongr (fun l => (start G n (fun r => g (join n (ggmFunc G n l, r)))).symm)

private lemma pick [Nonempty A] (f : A → ℚ) :
    ∃ a, |unifAvg f| ≤ |f a| := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun x => |f x|)
    Finset.univ_nonempty
  refine ⟨a, ?_⟩
  calc
    |unifAvg f| ≤ unifAvg (fun x => |f x|) := by
      unfold unifAvg
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (Fintype.card A : ℚ))]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ unifAvg (fun _ : A => |f a|) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum ha) (Nat.cast_nonneg _)
    _ = _ := constAvg _

private lemma telescope [Nonempty A] (n : ℕ) (hn : 0 < n) (p : ℕ → ℚ)
    (u v : ℕ → A → ℚ)
    (step : ∀ i, i < n → unifAvg (v i) = p i ∧ unifAvg (u i) = p (i+1)) :
    ∃ (i : Fin n) (a : A), |p n - p 0| / (n : ℚ) ≤ |u i a - v i a| := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f := fun i : Fin n => fun a => u i a - v i a
  have diff (i : Fin n) : unifAvg (f i) = p (i.val+1) - p i.val := by
    rw [← (step i i.isLt).2, ← (step i i.isLt).1]
    simp only [unifAvg, f, Finset.sum_sub_distrib, sub_div]
  have he : |unifAvg (fun i => unifAvg (f i))| = |p n - p 0| / (n : ℚ) := by
    simp_rw [diff]
    unfold unifAvg
    rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun j => p (j+1) - p j),
      Finset.sum_range_sub, abs_div, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (n : ℚ))]
  obtain ⟨i, hi⟩ := pick (fun i => unifAvg (f i))
  obtain ⟨a, ha⟩ := pick (f i)
  exact ⟨i, a, he.symm.le.trans (hi.trans ha)⟩

end TreeProof

open TreeProof

theorem OMA.solution : type_of% @OMA.S_mo_151848.main := by
  intro k m hm G C
  let h := fun f => if C f then (1 : ℚ) else 0
  let p := fun i => H G m i h
  let u := fun (i : ℕ) (a : Aux k m) => boolProb (fun z => C (plugFunc G m i z a))
  let v := fun (i : ℕ) (a : Aux k m) => boolProb (fun s => C (plugFunc G m i (G s) a))
  have h₀ : p 0 = boolProb (fun s => C (ggmFunc G m s)) := start G m h
  have h₁ : p (2^m-1) = boolProb C := full G m h
  have step : ∀ i, i < 2^m-1 → unifAvg (v i) = p i ∧ unifAvg (u i) = p (i+1) :=
    fun i hi => ⟨before G m i hi h, after G m i hi h⟩
  have hn : 0 < 2^m-1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  obtain ⟨i, a, ha⟩ := telescope _ hn p u v step
  rw [h₁, h₀] at ha
  refine ⟨h₀, h₁, step, ⟨i, a, ha⟩, ?_⟩
  intro δ hz hδ
  have hz' : boolProb (fun s => C (ggmFunc G m s)) = 0 := by
    simp [boolProb, unifAvg, hz]
  rw [hz', sub_zero] at ha
  exact ⟨i, a, (div_le_div_of_nonneg_right (hδ.trans (le_abs_self _))
    (Nat.cast_nonneg _)).trans ha⟩

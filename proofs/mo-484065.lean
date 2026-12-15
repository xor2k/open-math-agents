import OMAStatements.S_mo_484065
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Rat

open OMA.S_mo_484065

namespace SphereProof

private scoped instance asRing (R : OMA.S_mo_484065.CommRing) : _root_.CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  _root_.CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

variable (R : OMA.S_mo_484065.CommRing) {n : ℕ} (K : SimplicialComplex n)

private lemma zeroR : R.zero = (0 : R.Carrier) := rfl
private lemma oneR : R.one = (1 : R.Carrier) := rfl
private lemma addR (a b : R.Carrier) : R.add a b = a + b := rfl
private lemma subR (a b : R.Carrier) : rsub R a b = a - b := rfl
private lemma mulR (a b : R.Carrier) : R.mul a b = a * b := rfl

private lemma castR (m : ℤ) : intCast R m = (m : R.Carrier) := by
  have hn : ∀ k : ℕ, natCast R k = (k : R.Carrier) := by
    intro k
    induction k with
    | zero => simp [natCast, zeroR]
    | succ k ih => simp [natCast, addR, ih, oneR]
  cases m with
  | ofNat k => simpa [intCast] using hn k
  | negSucc k =>
    rw [intCast, hn, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rfl

private lemma total (f : Fin n → R.Carrier) : sumFin R n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin, zeroR]
  | succ k ih =>
    rw [sumFin, Fin.sum_univ_succ, ih]
    rfl

private lemma totalZ (f : Fin n → ℤ) : sumFinInt n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih => rw [sumFinInt, Fin.sum_univ_succ, ih]; rfl

private lemma weighted (p : Prop) [Decidable p] (m : ℤ) (x : R.Carrier) :
    (if p then (m : R.Carrier) * (if p then x else 0) else 0) =
    ((if p then m else 0 : ℤ) : R.Carrier) * x := by
  by_cases h : p <;> simp [h]

private lemma dual0 (f : Cochain0 R n) (c : Chain1 n) :
    pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c) := by
  simp only [pair1, pair0, cobdry0, total, zeroR, subR, mulR, castR, weighted,
    bdry1, totalZ, Int.cast_sub, Int.cast_sum, sub_mul, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) Finset.sum_comm rfl

private lemma dual1 (α : Cochain1 R n) (c : Chain2 n) :
    pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c) := by
  have off (u v : Fin n) (h : K.hasEdge u v ≠ true) : bdry2 K c u v = 0 := by
    have h₁ (a) : K.hasFace a u v ≠ true := fun e => h (K.face_edges _ _ _ e).2.1
    have h₂ (b) : K.hasFace u b v ≠ true := fun e => h (K.face_edges _ _ _ e).2.2
    have h₃ (d) : K.hasFace u v d ≠ true := fun e => h (K.face_edges _ _ _ e).1
    simp [bdry2, totalZ, h₁, h₂, h₃]
  have drop (u v : Fin n) :
      (if K.hasEdge u v then (bdry2 K c u v : R.Carrier) * α u v else 0) =
      (bdry2 K c u v : R.Carrier) * α u v := by
    split
    · rfl
    · next h => simp [off u v h]
  simp only [pair2, pair1, cobdry1, total, zeroR, subR, addR, mulR, castR, weighted, drop]
  simp only [bdry2, totalZ, Int.cast_add, Int.cast_sub, Int.cast_sum,
    add_mul, sub_mul, Finset.sum_mul, mul_add, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) rfl
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma dual2 (β : Cochain2 R n) (c : Chain3 n) :
    pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c) := by
  have off (u v w : Fin n) (h : K.hasFace u v w ≠ true) : bdry3 K c u v w = 0 := by
    have h₁ (a) : K.hasTet a u v w ≠ true := fun e => h (K.tet_faces _ _ _ _ e).1
    have h₂ (b) : K.hasTet u b v w ≠ true := fun e => h (K.tet_faces _ _ _ _ e).2.1
    have h₃ (d) : K.hasTet u v d w ≠ true := fun e => h (K.tet_faces _ _ _ _ e).2.2.1
    have h₄ (e) : K.hasTet u v w e ≠ true := fun t => h (K.tet_faces _ _ _ _ t).2.2.2
    simp [bdry3, totalZ, h₁, h₂, h₃, h₄]
  have drop (u v w : Fin n) :
      (if K.hasFace u v w then (bdry3 K c u v w : R.Carrier) * β u v w else 0) =
      (bdry3 K c u v w : R.Carrier) * β u v w := by
    split
    · rfl
    · next h => simp [off u v w h]
  have alt (x y z w : R.Carrier) : x + z - (y + w) = x - y + z - w := by ring
  simp only [pair3, pair2, cobdry2, total, zeroR, subR, addR, mulR, castR, weighted, drop, alt]
  simp only [bdry3, totalZ, Int.cast_add, Int.cast_sub, Int.cast_sum,
    add_mul, sub_mul, Finset.sum_mul, mul_add, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) rfl
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma period1 (α : Cochain1 R n) (θ : Cochain0 R n)
    (hl : HasCircularLift R K α θ) (z : Chain1 n) (hz : IsCycle1 K z) :
    ∃ k : ℤ, pair1 R K α z = intCast R k := by
  let m : Chain1 n := fun a b =>
    if h : K.hasEdge a b = true then (hl a b h).choose else 0
  refine ⟨∑ a, ∑ b, z a b * m a b, ?_⟩
  have hzero : pair1 R K (cobdry0 R K θ) z = 0 := by
    rw [dual0]
    simp [pair0, total, mulR, castR, show ∀ v, bdry1 K z v = 0 from hz]
  rw [← sub_zero (pair1 R K α z), ← hzero]
  simp only [pair1, total, mulR, castR, zeroR, ← Finset.sum_sub_distrib,
    Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases e : K.hasEdge a b = true
  · have hm := (hl a b e).choose_spec
    rw [castR] at hm
    rw [show m a b = (hl a b e).choose from dif_pos e, ← hm]
    simp [e, cobdry0, subR, ← mul_sub]
  · simp [e, m]

private lemma period2 (β : Cochain2 R n) (m : Chain2 n) (η : Cochain1 R n)
    (h : ∀ a b c, K.hasFace a b c = true →
      β a b c = R.add (intCast R (m a b c)) (cobdry1 R K η a b c))
    (z : Chain2 n) (hz : IsCycle2 K z) : ∃ k : ℤ, pair2 R K β z = intCast R k := by
  refine ⟨∑ a, ∑ b, ∑ c, if K.hasFace a b c then z a b c * m a b c else 0, ?_⟩
  have hzero : pair2 R K (cobdry1 R K η) z = 0 := by
    rw [dual1]
    simp [pair1, total, mulR, castR, zeroR, show ∀ u v, bdry2 K z u v = 0 from hz]
  rw [← sub_zero (pair2 R K β z), ← hzero]
  simp only [pair2, total, mulR, castR, zeroR, ← Finset.sum_sub_distrib, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  by_cases e : K.hasFace a b c = true
  · simp [e, h a b c e, addR, castR, ← mul_sub]
  · simp [e]

private lemma fundamental : IsCycle2 sphereS2 fundCycleS2 := by
  simp only [IsCycle2, Fin.forall_fin_succ]
  decide

private lemma faces {a b c : Fin 4} (h : sphereS2.hasFace a b c = true) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨
    (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 3) := by
  have ht : a.val < b.val ∧ b.val < c.val := of_decide_eq_true h
  omega

private lemma generate (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : ℤ, ∀ a b c, sphereS2.hasFace a b c = true →
      z a b c = d * fundCycleS2 a b c := by
  refine ⟨z 1 2 3, ?_⟩
  have h₁ := hz 1 2
  have h₂ := hz 1 3
  have h₃ := hz 2 3
  norm_num [bdry2, totalZ, Fin.sum_univ_four, sphereS2] at h₁ h₂ h₃
  intro a b c h
  rcases faces h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [fundCycleS2] <;> omega

private lemma evaluate (β : Cochain2 R 4) :
    pair2 R sphereS2 β fundCycleS2 = -β 0 1 2 + β 0 1 3 - β 0 2 3 + β 1 2 3 := by
  simp only [pair2, total, Fin.sum_univ_four, zeroR, mulR, castR]
  simp +decide [fundCycleS2, sub_eq_add_neg]

private lemma degree (ω : Cochain2 R 4) (hw : pair2 R sphereS2 ω fundCycleS2 = R.one)
    (z : Chain2 4) (hz : IsCycle2 sphereS2 z) :
    ∃ d : ℤ, pair2 R sphereS2 ω z = intCast R d := by
  obtain ⟨d, hd⟩ := generate z hz
  refine ⟨d, ?_⟩
  rw [castR, ← mul_one (d : R.Carrier), ← oneR, ← hw]
  simp only [pair2, total, mulR, castR, zeroR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  by_cases e : sphereS2.hasFace a b c = true
  · simp [e, hd a b c e, mul_assoc]
  · simp [e]

private lemma criterion (β : Cochain2 R 4) :
    (∃ (m : Chain2 4) (η : Cochain1 R 4), ∀ a b c, sphereS2.hasFace a b c = true →
      β a b c = R.add (intCast R (m a b c)) (cobdry1 R sphereS2 η a b c)) ↔
    (∃ k : ℤ, pair2 R sphereS2 β fundCycleS2 = intCast R k) := by
  constructor
  · rintro ⟨m, η, h⟩
    exact period2 R sphereS2 β m η h fundCycleS2 fundamental
  · rintro ⟨k, hk⟩
    rw [evaluate, castR] at hk
    refine ⟨fun a _ _ => if a = 0 then 0 else k,
      fun a b => if a = 0 then 0 else β 0 a b, ?_⟩
    intro a b c h
    unfold cobdry1
    rw [if_pos h, addR, addR, subR, castR]
    rcases faces h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [← hk] <;> ring

private def rational : OMA.S_mo_484065.CommRing where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := left_distrib

private lemma ratCast (m : ℤ) : intCast rational m = (m : ℚ) := by
  have hn : ∀ k : ℕ, natCast rational k = (k : ℚ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [natCast, ih, Nat.cast_succ]
      rfl
  cases m with
  | ofNat k => simpa [intCast] using hn k
  | negSucc k =>
    rw [intCast, hn, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rfl

end SphereProof

open SphereProof

theorem OMA.solution : type_of% @OMA.S_mo_484065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R n K
    refine ⟨?_, ?_, dual0 R K, dual1 R K, dual2 R K⟩
    · intro f a b c
      by_cases h : K.hasFace a b c = true
      · obtain ⟨e, g, i⟩ := K.face_edges a b c h
        simp only [cobdry1, cobdry0, h, e, g, i, ↓reduceIte, addR, subR, zeroR]
        ring
      · simp [cobdry1, h]
    · intro α a b c d
      by_cases h : K.hasTet a b c d = true
      · obtain ⟨e, g, i, j⟩ := K.tet_faces a b c d h
        simp only [cobdry2, cobdry1, h, e, g, i, j, ↓reduceIte, addR, subR, zeroR]
        ring
      · simp [cobdry2, h]
  · intro R n K
    refine ⟨?_, period1 R K⟩
    intro m f α h a b e
    refine ⟨m a b, ?_⟩
    simp [h a b e, cobdry0, e, addR, subR]
  · refine ⟨fundamental, generate, ?_, ?_⟩
    · intro R n K Φ hΦ ω hw z hz
      exact degree R ω hw (Φ z) (hΦ z hz)
    · intro R n K
      exact period2 R K
  · refine ⟨criterion, ?_, ?_⟩
    · intro R half hh hno
      let β : Cochain2 R 4 := fun a _ _ => if a = 0 then R.zero else half
      have hp : pair2 R sphereS2 β fundCycleS2 = half := by
        rw [evaluate]
        simp [β, zeroR]
      have ne (m : ℤ) (e : pair2 R sphereS2 β fundCycleS2 = intCast R m) : False := by
        rw [hp] at e
        exact hno m (e ▸ hh)
      refine ⟨β, fun _ _ _ _ => rfl, hp, ?_, ?_⟩
      · intro h
        exact (criterion R β |>.mp h).elim ne
      · intro Φ hΦ ω hw eq
        obtain ⟨m, hm⟩ := degree R ω hw _ (hΦ _ fundamental)
        exact ne m (eq.symm.trans hm)
    · refine ⟨rational, (1 / 2 : ℚ), ?_, ?_⟩
      · change (1 / 2 : ℚ) + 1 / 2 = 1
        norm_num
      · intro m h
        rw [ratCast] at h
        change (m : ℚ) + (m : ℚ) = 1 at h
        have he : m + m = (1 : ℤ) := by exact_mod_cast h
        omega

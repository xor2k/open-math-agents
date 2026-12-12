import OMAStatements.S_mo_385298
import Mathlib

open OMA.S_mo_385298
open scoped BigOperators

namespace OMA.MomentProof

noncomputable section

private class Model (F : Type) where
  data : OrderedField F

private abbrev K (F : Type) [Model F] : OrderedField F := Model.data

variable {F : Type} [Model F]

private theorem zero_ne_one_raw : (K F).zero ≠ (K F).one := by
  intro h
  exact (K F).lt_irrefl _ (h ▸ (K F).zero_lt_one)

private noncomputable def normalizedInv (a : F) : F := by
  classical
  exact if a = (K F).zero then (K F).zero else (K F).inv a

scoped instance : Field F := by
  let k := K F
  letI : Add F := ⟨k.add⟩
  letI : Mul F := ⟨k.mul⟩
  letI : Neg F := ⟨k.neg⟩
  letI : Inv F := ⟨normalizedInv⟩
  letI : Zero F := ⟨k.zero⟩
  letI : One F := ⟨k.one⟩
  refine Field.ofMinimalAxioms F k.add_assoc k.zero_add (fun a => ?_)
    k.mul_assoc k.mul_comm k.one_mul (fun a ha => ?_) ?_ k.left_distrib
    ⟨k.zero, k.one, zero_ne_one_raw⟩
  · change k.add (k.neg a) a = k.zero
    rw [k.add_comm]
    exact k.add_neg a
  · change (K F).mul a (normalizedInv a) = (K F).one
    rw [normalizedInv, if_neg (show a ≠ (K F).zero from ha)]
    exact k.mul_inv ha
  · change normalizedInv (K F).zero = (K F).zero
    simp [normalizedInv]

scoped instance : LinearOrder F := by
  classical
  let k := K F
  refine {
    le := fle k
    lt := k.lt
    le_refl := fun a => Or.inr rfl
    le_trans := ?_
    le_antisymm := ?_
    lt_iff_le_not_ge := ?_
    le_total := ?_
    toDecidableLE := Classical.decRel _
    toDecidableLT := Classical.decRel _
    toDecidableEq := Classical.decEq F
  }
  · rintro a b c (hab | rfl) (hbc | rfl)
    · exact Or.inl (k.lt_trans hab hbc)
    · exact Or.inl hab
    · exact Or.inl hbc
    · exact Or.inr rfl
  · intro a b
    constructor
    · intro hab
      refine ⟨Or.inl hab, ?_⟩
      rintro (hba | rfl)
      · exact k.lt_irrefl a (k.lt_trans hab hba)
      · exact k.lt_irrefl _ hab
    · rintro ⟨hab | rfl, hn⟩
      · exact hab
      · exact (hn (Or.inr rfl)).elim
  · intro a b hab hba
    rcases hab with hab | hab
    · rcases hba with hba | hba
      · exact (k.lt_irrefl a (k.lt_trans hab hba)).elim
      · exact hba.symm
    · exact hab
  · intro a b
    rcases k.le_total a b with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)

scoped instance : IsOrderedAddMonoid F where
  add_le_add_left a b h c := by
    change fle (K F) a b at h
    rcases h with hab | rfl
    · apply Or.inl
      change (K F).lt ((K F).add a c) ((K F).add b c)
      rw [(K F).add_comm a c, (K F).add_comm b c]
      exact (K F).lt_add_left c hab
    · exact Or.inr rfl

scoped instance : IsStrictOrderedRing F := by
  let : ZeroLEOneClass F := ⟨Or.inl (K F).zero_lt_one⟩
  apply IsStrictOrderedRing.of_mul_pos
  intro a b ha hb
  have h := (K F).lt_mul_pos ha hb
  change a * 0 < a * b at h
  simpa only [mul_zero] using h

private theorem div_bridge (a b : F) (hb : b ≠ 0) : fdiv (K F) a b = a / b := by
  change (K F).mul a ((K F).inv b) = (K F).mul a (normalizedInv b)
  simp [normalizedInv, show b ≠ (K F).zero from hb]

private theorem sum_bridge {r : Nat} (f : Fin r → F) :
    fsum (K F) f = ∑ i, f i := by
  induction r with
  | zero => rw [fsum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, fsum, ih]
    rfl

private def dot {n : Nat} (u v : Fin n → F) : F := ∑ j, u j * v j

private theorem dot_bridge {n : Nat} (u v : Fin n → F) :
    fdot (K F) u v = dot u v := sum_bridge _

private def moment {r n : Nat} (A : Fin r → Fin n → F) (w : Fin r → F)
    (j : Fin n) : F := (∑ i, w i * A i j) / ∑ i, w i

private theorem moment_bridge {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (hw : ∑ i, w i ≠ 0) :
    algMoment (K F) A w = moment A w := by
  funext j
  unfold algMoment moment
  rw [sum_bridge, sum_bridge]
  exact div_bridge _ _ hw

private theorem scale_moment {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (a : F) (ha : a ≠ 0) (hw : ∑ i, w i ≠ 0) :
    algMoment (K F) A (fun i => a * w i) = algMoment (K F) A w := by
  have hs : (∑ i, a * w i) = a * ∑ i, w i := (Finset.mul_sum _ _ _).symm
  rw [moment_bridge A _ (hs ▸ mul_ne_zero ha hw), moment_bridge A _ hw]
  funext j
  simp only [moment, hs, mul_assoc a, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ ha

private theorem dot_moment {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (c : Fin n → F) :
    dot c (moment A w) = (∑ i, w i * dot c (A i)) / ∑ i, w i := by
  simp only [dot, moment, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

private theorem sign_invariant {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (s : Fin r → Bool) :
    sympMoment (K F) A (fun i => if s i then (K F).neg (w i) else w i) =
      sympMoment (K F) A w := by
  unfold sympMoment
  congr 1
  funext i
  change (if s i then -w i else w i) * (if s i then -w i else w i) = w i * w i
  cases s i <;> simp

private theorem scale_bridge (p : Nat) (a : F) :
    fscale (K F) p a = (p : F) * a := by
  induction p with
  | zero => change (0 : F) = ((0 : Nat) : F) * a; simp
  | succ p ih =>
    change fscale (K F) p a + a = ((p + 1 : Nat) : F) * a
    rw [ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]

private theorem pow_bridge (p : Nat) (a : F) :
    fpow (K F) a p = a ^ p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change fpow (K F) a p * a = a ^ (p + 1)
    rw [ih, pow_succ]

private theorem exp_pow (E : ExpData (K F)) (p : Nat) (a : F) :
    E.exp ((p : F) * a) = E.exp a ^ p := by
  have hadd (x y : F) : E.exp (x + y) = E.exp x * E.exp y := E.exp_add x y
  have hpos : (0 : F) < E.exp 0 := E.exp_pos _
  have hzero : E.exp (0 : F) = 1 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact (mul_left_cancel₀ hpos.ne' (by simpa only [mul_one] using h.symm) : E.exp 0 = 1)
  induction p with
  | zero => simpa using hzero
  | succ p ih => rw [Nat.cast_succ, add_mul, one_mul, hadd, ih, pow_succ]

private theorem intertwine {r n : Nat} (A : Fin r → Fin n → F)
    (E : ExpData (K F)) (p : Nat) (α : Fin n → F) :
    powMoment (K F) A p (torusWeights (K F) E A α) =
      algMoment (K F) A (torusWeights (K F) E A (fun j => fscale (K F) p (α j))) := by
  unfold powMoment torusWeights
  congr 1
  funext i
  simp only [pow_bridge, dot_bridge, scale_bridge, dot, mul_assoc, ← Finset.mul_sum, exp_pow]

private theorem intertwine_two {r n : Nat} (A : Fin r → Fin n → F)
    (E : ExpData (K F)) (α : Fin n → F) :
    sympMoment (K F) A (torusWeights (K F) E A α) =
      algMoment (K F) A (torusWeights (K F) E A (fun j => (K F).add (α j) (α j))) := by
  have hscale (a : F) : fscale (K F) 2 a = (K F).add a a := by
    change (0 + a) + a = a + a
    rw [zero_add]
  have hpow (a : F) : fpow (K F) a 2 = (K F).mul a a := by
    change (1 * a) * a = a * a
    rw [one_mul]
  simpa only [powMoment, sympMoment, hscale, hpow] using intertwine A E 2 α

private theorem scale_symp {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (a : F) (ha : a ≠ 0)
    (hw : fsum (K F) (fun i => (K F).mul (w i) (w i)) ≠ (K F).zero) :
    sympMoment (K F) A (fun i => (K F).mul a (w i)) =
      sympMoment (K F) A w := by
  rw [sum_bridge] at hw
  have h (x : F) : (a * x) * (a * x) = (a * a) * (x * x) := by ring
  change algMoment (K F) A (fun i => (a * w i) * (a * w i)) =
    algMoment (K F) A (fun i => w i * w i)
  simp only [h]
  exact scale_moment A _ _ (mul_ne_zero ha ha) hw

private theorem bounds {r n : Nat} (A : Fin r → Fin n → F)
    (w : Fin r → F) (c : Fin n → F) (m M : F)
    (hw : ∀ i, 0 ≤ w i) (hS : 0 < ∑ i, w i)
    (hm : ∀ i, m ≤ fdot (K F) c (A i))
    (hM : ∀ i, fdot (K F) c (A i) ≤ M) :
    m ≤ fdot (K F) c (algMoment (K F) A w) ∧
    fdot (K F) c (algMoment (K F) A w) ≤ M ∧
    (fdot (K F) c (algMoment (K F) A w) = M ↔
      ∀ i, fdot (K F) c (A i) < M → w i = 0) := by
  rw [moment_bridge A w hS.ne']
  simp only [dot_bridge, dot_moment] at hm hM ⊢
  let d := fun i => dot c (A i)
  have hlo : m * (∑ i, w i) ≤ ∑ i, w i * d i := by
    rw [mul_comm m, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hm i) (hw i)
  have hhi : (∑ i, w i * d i) ≤ M * (∑ i, w i) := by
    rw [mul_comm M, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hM i) (hw i)
  refine ⟨(le_div_iff₀ hS).2 hlo, (div_le_iff₀ hS).2 hhi, ?_⟩
  have hgap : (∑ i, w i * (M - d i)) =
      M * (∑ i, w i) - ∑ i, w i * d i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm (∑ i, w i) M]
  rw [div_eq_iff hS.ne']
  have heq : (∑ i, w i * d i) = M * (∑ i, w i) ↔
      (∑ i, w i * (M - d i)) = 0 := by
    rw [hgap, sub_eq_zero, eq_comm]
  change ((∑ i, w i * d i) = M * (∑ i, w i)) ↔ ∀ i, d i < M → w i = 0
  rw [heq, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hM i)))]
  constructor
  · intro h i hi
    exact (mul_eq_zero.mp (h i (Finset.mem_univ _))).resolve_right (sub_pos.mpr hi).ne'
  · intro h i _
    rcases (hM i).lt_or_eq with hi | hi
    · simp [h i hi]
    · simp [hi]

private theorem dot_sub_left {n : Nat} (a b c : Fin n → F) :
    dot (fun j => a j - b j) c = dot a c - dot b c := by
  simp only [dot, sub_mul, Finset.sum_sub_distrib]

private theorem dot_sub_right {n : Nat} (a b c : Fin n → F) :
    dot a (fun j => b j - c j) = dot a b - dot a c := by
  simp only [dot, mul_sub, Finset.sum_sub_distrib]

private theorem birch {r n : Nat} (E : ExpData (K F)) (A : Fin r → Fin n → F)
    (α β : Fin n → F) (hr : 0 < r) :
    let a := algMoment (K F) A (torusWeights (K F) E A α)
    let b := algMoment (K F) A (torusWeights (K F) E A β)
    let v := fun j => β j - α j
    0 ≤ dot v (fun j => b j - a j) ∧
      (b = a ↔ ∀ i k, dot v (A i) = dot v (A k)) := by
  dsimp only
  let v : Fin n → F := fun j => β j - α j
  let d : Fin r → F := fun i => dot v (A i)
  let x := torusWeights (K F) E A α
  let z : Fin r → F := fun i => x i * E.exp (d i)
  have he (a b : F) : E.exp (a + b) = E.exp a * E.exp b := E.exp_add a b
  have hz : torusWeights (K F) E A β = z := by
    funext i
    change E.exp (fdot (K F) β (A i)) =
      E.exp (fdot (K F) α (A i)) * E.exp (dot v (A i))
    rw [dot_bridge, dot_bridge, ← he, dot_sub_left]
    congr 1
    ring
  have hxpos (i : Fin r) : 0 < x i := E.exp_pos _
  have hzpos (i : Fin r) : 0 < z i := mul_pos (hxpos i) (E.exp_pos _)
  have huniv : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have hxS : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hxpos i) huniv
  have hzS : 0 < ∑ i, z i := Finset.sum_pos (fun i _ => hzpos i) huniv
  let C := (∑ i, x i * d i) / ∑ i, x i
  have hC : (∑ i, x i * d i) = C * ∑ i, x i :=
    (div_eq_iff hxS.ne').1 rfl
  have hcenter : (∑ i, x i * (d i - C)) = 0 := by
    rw [show (∑ i, x i * (d i - C)) = (∑ i, x i * d i) - (∑ i, x i) * C by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]]
    rw [hC, mul_comm C, sub_self]
  let g : Fin r → F := fun i => x i * ((E.exp (d i) - E.exp C) * (d i - C))
  have hg (i : Fin r) : 0 ≤ g i ∧ (g i = 0 ↔ d i = C) := by
    have hpos : d i ≠ C → 0 < g i := by
      intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact mul_pos (hxpos i) (mul_pos_of_neg_of_neg
          (sub_neg.mpr (E.exp_strictMono h)) (sub_neg.mpr h))
      · exact mul_pos (hxpos i) (mul_pos
          (sub_pos.mpr (E.exp_strictMono h)) (sub_pos.mpr h))
    have hzero : d i = C → g i = 0 := by intro h; simp [g, h]
    refine ⟨?_, ⟨?_, hzero⟩⟩
    · by_cases h : d i = C
      · exact le_of_eq (hzero h).symm
      · exact (hpos h).le
    · intro h
      by_contra hn
      exact (hpos hn).ne' h
  have hgap : (∑ i, g i) = (∑ i, z i * d i) - C * (∑ i, z i) := by
    have ht (i : Fin r) : g i = z i * (d i - C) - E.exp C * (x i * (d i - C)) := by
      dsimp [g, z]
      ring
    simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hcenter, mul_zero, sub_zero]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [mul_comm C]
  have hmono : C ≤ (∑ i, z i * d i) / ∑ i, z i := by
    apply (le_div_iff₀ hzS).2
    exact sub_nonneg.mp (hgap ▸ Finset.sum_nonneg fun i _ => (hg i).1)
  change 0 ≤ dot v (fun j => algMoment (K F) A (torusWeights (K F) E A β) j -
      algMoment (K F) A x j) ∧
    (algMoment (K F) A (torusWeights (K F) E A β) = algMoment (K F) A x ↔
      ∀ i k, d i = d k)
  rw [hz]
  refine ⟨?_, ?_⟩
  · rw [dot_sub_right, moment_bridge A z hzS.ne', moment_bridge A x hxS.ne',
      dot_moment, dot_moment]
    exact sub_nonneg.mpr hmono
  · constructor
    · intro h i k
      have hh := congrArg (dot v) h
      rw [moment_bridge A z hzS.ne', moment_bridge A x hxS.ne',
        dot_moment, dot_moment] at hh
      change ((∑ i, z i * d i) / ∑ i, z i) = C at hh
      have hsum : (∑ i, g i) = 0 := by
        rw [hgap, (div_eq_iff hzS.ne').1 hh, sub_self]
      have hall (j : Fin r) : d j = C :=
        (hg j).2.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => (hg i).1)).1 hsum j (Finset.mem_univ _))
      exact (hall i).trans (hall k).symm
    · intro h
      let i₀ : Fin r := ⟨0, hr⟩
      have hscale : z = fun i => E.exp (d i₀) * x i := by
        funext i
        change x i * E.exp (d i) = E.exp (d i₀) * x i
        rw [h i i₀, mul_comm]
      rw [hscale]
      exact scale_moment A x _ (ne_of_gt (E.exp_pos _)) hxS.ne'

private theorem p1_square (t : F) :
    sympMoment (K F) (p1Config (K F)) (p1Point (K F) t) =
      algMoment (K F) (p1Config (K F)) (p1Point (K F) (t * t)) := by
  unfold sympMoment
  congr 1
  funext i
  fin_cases i
  · change (1 : F) * 1 = 1
    exact one_mul _
  · rfl

private theorem p1_scalar (t : F) (ht : 0 ≤ t) (j : Fin 1) :
    algMoment (K F) (p1Config (K F)) (p1Point (K F) t) j = t / (1 + t) := by
  have hs : (∑ i, p1Point (K F) t i) = 1 + t := by
    rw [Fin.sum_univ_two]
    rfl
  have hp : (0 : F) < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht
  rw [moment_bridge _ _ (by rw [hs]; exact hp.ne')]
  unfold moment
  rw [hs, Fin.sum_univ_two]
  change ((1 : F) * 0 + t * 1) / (1 + t) = t / (1 + t)
  simp

private theorem p1_distinct (j : Fin 1) :
    algMoment (K F) (p1Config (K F)) (p1Point (K F) (1 + 1)) j ≠
      sympMoment (K F) (p1Config (K F)) (p1Point (K F) (1 + 1)) j := by
  rw [p1_square, p1_scalar _ (by positivity), p1_scalar _ (mul_self_nonneg _)]
  norm_num

private theorem p1_forward (j : Fin 1) (y : F) (hy : 0 < y) (hy₁ : y < 1) :
    algMoment (K F) (p1Config (K F)) (p1Point (K F) (fdiv (K F) y (1 - y))) j = y := by
  have hp : 0 < 1 - y := sub_pos.mpr hy₁
  rw [div_bridge _ _ hp.ne', p1_scalar _ (div_pos hy hp).le]
  apply (div_eq_iff (add_pos zero_lt_one (div_pos hy hp)).ne').2
  field_simp [hp.ne']
  ring

private theorem p1_backward (j : Fin 1) (t : F) (ht : 0 < t) :
    let y := algMoment (K F) (p1Config (K F)) (p1Point (K F) t) j
    0 < y ∧ y < 1 ∧ fdiv (K F) y (1 - y) = t := by
  dsimp only
  rw [p1_scalar _ ht.le]
  have hp : 0 < 1 + t := add_pos zero_lt_one ht
  have hy : t / (1 + t) < 1 := by
    apply (div_lt_iff₀ hp).2
    simpa only [one_mul] using lt_add_of_pos_left t (zero_lt_one : (0 : F) < 1)
  have hq : 0 < 1 - t / (1 + t) := sub_pos.mpr hy
  refine ⟨div_pos ht hp, hy, ?_⟩
  rw [div_bridge _ _ hq.ne']
  apply (div_eq_iff hq.ne').2
  field_simp [hp.ne']
  ring

end
end OMA.MomentProof

open OMA.MomentProof
open scoped OMA.MomentProof

theorem OMA.solution : type_of% @OMA.S_mo_385298.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F k r n A
    let : Model F := ⟨k⟩
    refine ⟨sign_invariant A, intertwine A, intertwine_two A, ?_, scale_symp A⟩
    intro w a ha hw
    change fsum (K F) w ≠ 0 at hw
    rw [sum_bridge] at hw
    exact scale_moment A w a ha hw
  · intro F k r n A w c m M hw hS hm hM
    let : Model F := ⟨k⟩
    change 0 < fsum (K F) w at hS
    rw [sum_bridge] at hS
    exact bounds A w c m M hw hS hm hM
  · intro F k E r n A α β hr
    let : Model F := ⟨k⟩
    change (0 ≤ fdot (K F) (fun j => β j - α j)
        (fun j => algMoment (K F) A (torusWeights (K F) E A β) j -
          algMoment (K F) A (torusWeights (K F) E A α) j)) ∧
      (algMoment (K F) A (torusWeights (K F) E A β) =
        algMoment (K F) A (torusWeights (K F) E A α) ↔
        ∀ i j, fdot (K F) (fun l => β l - α l) (A i) =
          fdot (K F) (fun l => β l - α l) (A j))
    simp only [dot_bridge]
    exact birch E A α β hr
  · intro F k
    let : Model F := ⟨k⟩
    dsimp only
    refine ⟨p1_distinct _, fun t => congrFun (p1_square t) _, ?_, ?_⟩
    · exact p1_forward _
    · exact p1_backward _

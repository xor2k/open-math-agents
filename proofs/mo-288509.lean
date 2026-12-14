import OMAStatements.S_mo_288509
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Linarith

open OMA.S_mo_288509

namespace WordGrowth

private abbrev groupOf (G : Grp) : Group G.carrier :=
  letI : Mul G.carrier := ⟨G.mul⟩
  letI : One G.carrier := ⟨G.one⟩
  letI : Inv G.carrier := ⟨G.inv⟩
  Group.ofLeftAxioms G.mul_assoc G.one_mul G.inv_mul

private lemma mono {G : Grp} {S : List G.carrier} {m n : Nat} {g : G.carrier}
    (h : m ≤ n) (b : Ball G S m g) : Ball G S n g := by
  induction b generalizing n with
  | one => exact .one _
  | step_pos hs _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step_pos hs (ih (by omega))
  | step_neg hs _ ih =>
    cases n with
    | zero => omega
    | succ n => exact .step_neg hs (ih (by omega))

private lemma product {G : Grp} {S : List G.carrier} {m n : Nat} {a b : G.carrier}
    (ha : Ball G S m a) (hb : Ball G S n b) : Ball G S (m + n) (G.mul a b) := by
  induction ha with
  | one m =>
    rw [G.one_mul]
    exact mono (Nat.le_add_left n m) hb
  | step_pos hs _ ih =>
    rw [G.mul_assoc, Nat.add_right_comm]
    exact .step_pos hs ih
  | step_neg hs _ ih =>
    rw [G.mul_assoc, Nat.add_right_comm]
    exact .step_neg hs ih

private lemma inverse {G : Grp} {S : List G.carrier} {n : Nat} {a : G.carrier}
    (h : Ball G S n a) : Ball G S n (G.inv a) := by
  letI := groupOf G
  have rev (x y : G.carrier) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) :=
    mul_inv_rev x y
  have unit (x : G.carrier) : G.mul x G.one = x := mul_one x
  induction h with
  | one n =>
    rw [show G.inv G.one = G.one from inv_one]
    exact .one _
  | @step_pos m s g hs _ ih =>
    rw [rev]
    have b : Ball G S 1 (G.mul (G.inv s) G.one) := .step_neg hs (.one 0)
    rw [unit] at b
    exact product ih b
  | @step_neg m s g hs _ ih =>
    rw [rev, show G.inv (G.inv s) = s from inv_inv s]
    have b : Ball G S 1 (G.mul s G.one) := .step_pos hs (.one 0)
    rw [unit] at b
    exact product ih b

private lemma imageBall (G Q : Grp) (f : GrpHom G Q) (S : List G.carrier)
    (n : Nat) (g : G.carrier) (h : Ball G S n g) :
    Ball Q (S.map f.toFun) n (f.toFun g) := by
  letI := groupOf G
  letI := groupOf Q
  let F : G.carrier →* Q.carrier := MonoidHom.mk' f.toFun f.map_mul
  induction h with
  | one n =>
    rw [show f.toFun G.one = Q.one from F.map_one]
    exact .one n
  | step_pos hs _ ih =>
    rw [f.map_mul]
    exact .step_pos (List.mem_map_of_mem hs) ih
  | @step_neg m s g hs _ ih =>
    rw [f.map_mul, show f.toFun (G.inv s) = Q.inv (f.toFun s) from F.map_inv s]
    exact .step_neg (List.mem_map_of_mem hs) ih

private lemma bound (G : Grp) (S T : List G.carrier)
    (h : ∀ s ∈ S, ∃ k, Ball G T k s) : ∃ K, ∀ s ∈ S, Ball G T K s := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons s S ih =>
    obtain ⟨k, hk⟩ := h s (by simp)
    obtain ⟨l, hl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨k + l, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mono (by omega) hk
    · exact mono (by omega) (hl x hx)

private lemma rescale {G : Grp} {S T : List G.carrier} {C : Nat}
    (hc : ∀ s ∈ S, Ball G T C s) {n : Nat} {g : G.carrier}
    (h : Ball G S n g) : Ball G T (C * n) g := by
  induction h with
  | one => exact .one _
  | step_pos hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact product (hc _ hs) ih
  | step_neg hs _ ih =>
    rw [Nat.mul_succ, Nat.add_comm]
    exact product (inverse (hc _ hs)) ih

private lemma changeGen (G : Grp) (S T : List G.carrier)
    (h : ∀ s ∈ S, ∃ k, Ball G T k s) (h' : ∀ s ∈ T, ∃ k, Ball G S k s) :
    ∃ C ≥ 1, ∀ n g, (Ball G S n g → Ball G T (C * n) g) ∧
      (Ball G T n g → Ball G S (C * n) g) := by
  obtain ⟨k, hk⟩ := bound G S T h
  obtain ⟨l, hl⟩ := bound G T S h'
  refine ⟨k + l + 1, by omega, fun n g => ⟨?_, ?_⟩⟩
  · apply rescale
    exact fun s hs => mono (by omega) (hk s hs)
  · apply rescale
    exact fun s hs => mono (by omega) (hl s hs)

private lemma enumerate {α : Type} {n : Nat} (f : (Fin n → Bool) → α)
    (hf : Function.Injective f) (P : α → Prop) (hp : ∀ x, P (f x)) :
    ∃ L : List α, L.Nodup ∧ L.length = 2 ^ n ∧ ∀ g ∈ L, P g := by
  classical
  refine ⟨Finset.univ.toList.map f, (Finset.nodup_toList _).map hf, ?_, ?_⟩
  · simp [Fintype.card_fun]
  · intro g hg
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
    exact hp x

private lemma subsetBall (G : Grp) (S : List G.carrier) (C : Nat) (x : Nat → G.carrier)
    (hx : ∀ k, Ball G S (C * (k + 1)) (x k)) (m : Nat) (f : Fin m → Bool) :
    Ball G S (C * (m * m)) (subsetProd G x m f) := by
  induction m with
  | zero => exact .one _
  | succ m ih =>
    rw [subsetProd]
    have hr := ih (fun i => f i.castSucc)
    have h : C * (m + 1) + C * (m * m) ≤ C * ((m + 1) * (m + 1)) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left C (by nlinarith)
    split
    · exact mono h (product (hx m) hr)
    · exact mono ((Nat.le_add_left _ _).trans h) hr

private abbrev pack (α : Type) [Group α] : Grp :=
  ⟨α, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩

private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private def entries (g : SL) : SL2ZMat :=
  ⟨g 0 0, g 0 1, g 1 0, g 1 1, by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    exact h⟩

private lemma entries_inj (g h : SL) (he : entries g = entries h) : g = h := by
  apply Subtype.ext
  rw [Matrix.eta_fin_two g.val, Matrix.eta_fin_two h.val]
  exact congrArg (fun M : SL2ZMat => !![M.a, M.b; M.c, M.d]) he

private lemma entries_surj (M : SL2ZMat) : ∃ g, entries g = M := by
  refine ⟨⟨!![M.a, M.b; M.c, M.d], ?_⟩, rfl⟩
  rw [Matrix.det_fin_two_of]
  exact M.det_one

private abbrev reduceMod (m : Nat) :=
  Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod m))

private lemma separates (g : SL) (hg : g ≠ 1) :
    ∃ m : Nat, m ≠ 0 ∧ reduceMod m g ≠ 1 := by
  by_contra! h
  apply hg
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  let d := g i j - (1 : SL) i j
  let m := d.natAbs + 1
  have he : reduceMod m g = reduceMod m 1 := by
    rw [map_one]
    exact h m (Nat.succ_ne_zero _)
  have hc : (g i j : ZMod m) = ((1 : SL) i j : ZMod m) :=
    congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) (ZMod m) => A i j) he
  have hd : (m : ℤ) ∣ d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd d m).mp
    rw [show d = g i j - (1 : SL) i j from rfl, Int.cast_sub, hc, sub_self]
  have hn : m ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hn (Nat.lt_succ_self _)))

private lemma residual (g : SL) (hg : g ≠ 1) :
    ∃ (F : Grp) (phi : GrpHom (pack SL) F) (L : List F.carrier),
      (∀ y, y ∈ L) ∧ phi.toFun g ≠ F.one := by
  obtain ⟨m, hm, h⟩ := separates g hg
  letI : NeZero m := ⟨hm⟩
  let T := Matrix.SpecialLinearGroup (Fin 2) (ZMod m)
  letI : Fintype T := Fintype.ofFinite T
  exact ⟨pack T, ⟨reduceMod m, (reduceMod m).map_mul⟩, (Finset.univ : Finset T).toList,
    fun y => Finset.mem_toList.mpr (Finset.mem_univ y), h⟩

private def A : SL := ⟨!![1, 2; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩
private def B : SL := ⟨!![1, 0; 2, 1], by rw [Matrix.det_fin_two_of]; decide⟩

private def row (g : SL) (i : Fin 2) : ℤ := g i 0 + g i 1

private lemma row_mul (g h : SL) (i : Fin 2) :
    row (g * h) i = g i 0 * row h 0 + g i 1 * row h 1 := by
  change (g.val * h.val) i 0 + (g.val * h.val) i 1 =
    g.val i 0 * (h.val 0 0 + h.val 0 1) + g.val i 1 * (h.val 1 0 + h.val 1 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma rowsA (g : SL) :
    row (A * g) 0 = row g 0 + 2 * row g 1 ∧ row (A * g) 1 = row g 1 := by
  rw [row_mul, row_mul]
  change 1 * row g 0 + 2 * row g 1 = _ ∧ 0 * row g 0 + 1 * row g 1 = _
  simp

private lemma rowsB (g : SL) :
    row (B * g) 0 = row g 0 ∧ row (B * g) 1 = 2 * row g 0 + row g 1 := by
  rw [row_mul, row_mul]
  change 1 * row g 0 + 0 * row g 1 = _ ∧ 2 * row g 0 + 1 * row g 1 = _
  simp

private def word : (n : Nat) → (Fin n → Bool) → SL
  | 0, _ => 1
  | n + 1, f => (if f 0 then A else B) * word n (fun i => f i.succ)

private lemma wordBall (n : Nat) (f : Fin n → Bool) :
    Ball (pack SL) [A, B] n (word n f) := by
  induction n with
  | zero => exact .one 0
  | succ n ih =>
    rw [word]
    exact Ball.step_pos (s := if f 0 then A else B) (by split <;> simp)
      (ih (fun i => f i.succ))

private lemma positive (n : Nat) (f : Fin n → Bool) :
    0 < row (word n f) 0 ∧ 0 < row (word n f) 1 := by
  induction n with
  | zero =>
    change 0 < row (1 : SL) 0 ∧ 0 < row (1 : SL) 1
    decide
  | succ n ih =>
    have hp := ih (fun i => f i.succ)
    rw [word]
    split
    · rw [(rowsA _).1, (rowsA _).2]
      omega
    · rw [(rowsB _).1, (rowsB _).2]
      omega

private lemma firstBit (n : Nat) (f : Fin (n + 1) → Bool) :
    f 0 = true ↔ row (word (n + 1) f) 1 < row (word (n + 1) f) 0 := by
  have hp := positive n (fun i => f i.succ)
  rw [word]
  cases f 0
  · simp only [Bool.false_eq_true, if_false, false_iff, (rowsB _).1, (rowsB _).2]
    omega
  · simp only [if_true, true_iff, (rowsA _).1, (rowsA _).2]
    omega

private lemma wordInj (n : Nat) : Function.Injective (word n) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro f g h
    have h0 : f 0 = g 0 := by
      have hh : f 0 = true ↔ g 0 = true := by rw [firstBit, firstBit, h]
      exact Bool.eq_iff_iff.mpr hh
    rw [word, word, h0] at h
    have ht := ih (mul_left_cancel h)
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

private abbrev Z : Grp :=
  ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, neg_add_cancel⟩

private def steps : List ℤ := [1, -1]

private lemma addBound (m : Nat) (s g : ℤ) (hs : s ∈ steps)
    (ih : -(m : ℤ) ≤ g ∧ g ≤ (m : ℤ)) :
    (-((m + 1 : Nat) : ℤ) ≤ s + g ∧ s + g ≤ ((m + 1 : Nat) : ℤ)) ∧
    (-((m + 1 : Nat) : ℤ) ≤ -s + g ∧ -s + g ≤ ((m + 1 : Nat) : ℤ)) := by
  simp [steps] at hs
  rcases hs with rfl | rfl <;> omega

private lemma bounds {n : Nat} {x : Z.carrier} (h : Ball Z steps n x) :
    -(n : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ (n : ℤ) := by
  induction h with
  | one n =>
    change -(n : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ n
    omega
  | @step_pos m s g hs _ ih => exact (addBound m s g hs ih).1
  | @step_neg m s g hs _ ih => exact (addBound m s g hs ih).2

private lemma zBall (n : Nat) (x : ℤ) :
    Ball Z steps n x ↔ -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  refine ⟨bounds, ?_⟩
  induction n generalizing x with
  | zero =>
    intro h
    rw [show x = 0 by omega]
    exact .one _
  | succ n ih =>
    intro h
    by_cases hp : 0 < x
    · have b := ih (x - 1) (by omega)
      have e : x = Z.mul (1 : ℤ) (x - 1) := by change x = 1 + (x - 1); omega
      rw [e]
      exact .step_pos (by simp [steps]) b
    by_cases hn : x < 0
    · have b := ih (x + 1) (by omega)
      have e : x = Z.mul (-1 : ℤ) (x + 1) := by change x = -1 + (x + 1); omega
      rw [e]
      exact .step_pos (by simp [steps]) b
    rw [show x = 0 by omega]
    exact .one _

private lemma zList (n : Nat) :
    ∃ L : List ℤ, L.Nodup ∧ L.length = 2 * n + 1 ∧ ∀ x, x ∈ L ↔ Ball Z steps n x := by
  refine ⟨(List.range (2 * n + 1)).map (fun i : Nat => (i : ℤ) - n), ?_, by simp, ?_⟩
  · apply List.Nodup.map _ List.nodup_range
    intro i j h
    dsimp at h
    omega
  · intro x
    rw [zBall]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro h
      exact ⟨(x + n).toNat, by omega, by omega⟩

private lemma expBound (m : Nat) (hm : m ≥ 7) : 2 * (m * m) + 1 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    nlinarith [Nat.mul_le_mul hk hk]

end WordGrowth

open WordGrowth

theorem OMA.solution : type_of% @OMA.S_mo_288509.main := by
  refine ⟨changeGen, imageBall, fun _ _ _ _ _ _ ha hb => product ha hb, ?_, ?_, ?_⟩
  · intro G S C x _ hx hi m _
    exact enumerate (subsetProd G x m) (fun _ _ => hi m _ _) _ (subsetBall G S C x hx m)
  · refine ⟨pack SL, entries, [A, B], entries_inj, entries_surj, rfl, residual, ?_⟩
    intro n
    exact enumerate (word n) (wordInj n) _ (wordBall n)
  · exact ⟨Z, id, steps, fun _ _ h => h, fun z => ⟨z, rfl⟩, rfl, zBall, zList, expBound⟩

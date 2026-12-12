import OMAStatements.S_mo_440983
import Mathlib

open OMA.S_mo_440983 Finset
namespace ArfProof

abbrev F := ZMod 2
abbrev V (g : ℕ) := Fin (2 * g) → F
variable {g : ℕ}

def e (k : Fin g) : Fin (2*g) := ⟨2*k.val, by omega⟩
def o (k : Fin g) : Fin (2*g) := ⟨2*k.val+1, by omega⟩

lemma cover (i : Fin (2*g)) : ∃ k : Fin g, i = e k ∨ i = o k := by
  refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
  simp only [Fin.ext_iff, e, o]
  omega

def pairs (x : V g) (k : Fin g) := (x (e k), x (o k))

lemma bij : Function.Bijective (@pairs g) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro x y h
    funext i
    obtain ⟨k, rfl | rfl⟩ := cover i
    · exact congrArg Prod.fst (congrFun h k)
    · exact congrArg Prod.snd (congrFun h k)
  · simp [V, pow_mul, sq]

def term (a b : F) (z : F × F) := a*z.1 + b*z.2 + z.1*z.2

lemma expand (q : V g → F) (hq : IsQuadRefinement g q) (x : V g) :
    q x = ∑ k : Fin g, term (q (stdVec2 (e k))) (q (stdVec2 (o k))) (pairs x k) := by
  let r : V g → F := fun y =>
    ∑ k : Fin g, term (q (stdVec2 (e k))) (q (stdVec2 (o k))) (pairs y k)
  have hr (u v : V g) : r (u + v) = r u + r v + sympForm2 g u v := by
    unfold r sympForm2
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    simp only [term, pairs, Pi.add_apply, e, o]
    ring
  let d : V g →+ F := {
    toFun := fun u => q u - r u
    map_zero' := by simp [hq.1, r, term, pairs]
    map_add' := by
      intro u v
      have h : q (u + v) = _ := hq.2 u v
      rw [hr, h]
      ring }
  have hd (i : Fin (2*g)) : d (stdVec2 i) = 0 := by
    change q _ - r _ = 0
    apply sub_eq_zero.mpr
    obtain ⟨k, rfl | rfl⟩ := cover i
    all_goals
      unfold r
      rw [sum_eq_single k]
      · simp [term, pairs, stdVec2, show e k ≠ o k by simp [Fin.ext_iff, e, o], Ne.symm (show e k ≠ o k by simp [Fin.ext_iff, e, o])]
      · intro j _ hj
        have h1 : e j ≠ e k := by simp [e, Fin.ext_iff] ; omega
        have h2 : o j ≠ o k := by simp [o, Fin.ext_iff] ; omega
        have h3 : e j ≠ o k := by simp [e, o, Fin.ext_iff] ; omega
        have h4 : o j ≠ e k := by simp [e, o, Fin.ext_iff] ; omega
        simp [term, pairs, stdVec2, h1, h2, h3, h4]
      · simp
  change q x = r x
  apply sub_eq_zero.mp
  change d x = 0
  have hx : x = ∑ i, x i • stdVec2 i := by
    funext j
    simp [Finset.sum_apply, stdVec2]
  rw [hx, map_sum]
  apply sum_eq_zero
  intro i _
  rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) (x i) with h | h <;> simp [h, hd]

def sign (x : F) : ℤ := (-1 : ℤ) ^ x.val

lemma small : ∀ a b : F, (∑ z : F × F, sign (term a b z)) = sign (a*b) * 2 := by
  decide

lemma signs (f : Fin g → F) : sign (∑ k, f k) = ∏ k, sign (f k) := by
  have ha : ∀ a b : F, sign (a+b) = sign a * sign b := by decide
  induction (univ : Finset (Fin g)) using Finset.induction_on with
  | empty => simp [sign]
  | @insert a s h ih => rw [sum_insert h, prod_insert h, ha, ih]

lemma brown (q : V g → F) (hq : IsQuadRefinement g q) :
    brownSum g q = sign (arfInv g q) * 2^g := by
  let a := fun k : Fin g => q (stdVec2 (e k))
  let b := fun k : Fin g => q (stdVec2 (o k))
  change (∑ x : V g, sign (q x)) = sign (∑ k, a k * b k) * 2^g
  rw [signs, show (2 : ℤ)^g = ∏ _ : Fin g, (2 : ℤ) by simp, ← prod_mul_distrib]
  simp_rw [← small]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  apply Fintype.sum_equiv (Equiv.ofBijective pairs bij)
  intro x
  rw [expand q hq, signs]
  rfl

variable {n : ℕ} {A : Fin n → Fin n → ℤ}

lemma sym (h : IsSymMat A) (x y : Fin n → ℤ) : bilForm A x y = bilForm A y x := by
  unfold bilForm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [h j i]
  ring

lemma shift (h : IsSymMat A) (w v : Fin n → ℤ) (c : ℤ) :
    quadForm A (fun i => w i + c * v i) =
    quadForm A w + c * (bilForm A w v + bilForm A w v) + c^2 * quadForm A v := by
  nth_rw 2 [sym h w v]
  unfold quadForm bilForm
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma eight (h : IsSymMat A) {w : Fin n → ℤ} (hw : IsCharacteristic A w) (v : Fin n → ℤ) :
    (8 : ℤ) ∣ quadForm A (fun i => w i + 2 * v i) - quadForm A w := by
  rw [shift h]
  have := hw v
  norm_num
  omega

lemma inverse {P B : Fin n → Fin n → ℤ}
    (h : ∀ i j, (∑ k, P i k * B k j) = if i = j then 1 else 0)
    (x : Fin n → ℤ) : matVec P (matVec B x) = x := by
  funext i
  simp only [matVec, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h]
  simp

lemma coord {B : Fin n → Fin n → ℤ}
    (h : ∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0)
    (w : Fin n → ℤ) (j : Fin n) : bilForm A w (fun k => B k j) = w j := by
  unfold bilForm
  simp_rw [mul_right_comm (A _ _) (w _), ← sum_mul, h]
  simp

lemma diag (a w : Fin n → ℤ) : quadForm (diagForm a) w = ∑ i, a i * w i * w i := by
  simp [quadForm, bilForm, diagForm]

end ArfProof

open ArfProof

theorem OMA.solution : type_of% @OMA.S_mo_440983.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro g q hq
    refine ⟨brown q hq, ?_⟩
    intro T U hU hT hz ha hs
    have hr : IsQuadRefinement g (fun x => q (T x)) := by
      refine ⟨by simp only [hz, hq.1], ?_⟩
      intro u v
      simp only [ha, hq.2, hs]
    have he : brownSum g (fun x => q (T x)) = brownSum g q :=
      Equiv.sum_comp (⟨T, U, hU, hT⟩ : V g ≃ V g) (fun x => ArfProof.sign (q x))
    rw [brown _ hr, brown _ hq] at he
    have hi : ∀ a b : F, ArfProof.sign a = ArfProof.sign b → a = b := by decide
    exact hi _ _ (mul_right_cancel₀ (by norm_num : (2 : ℤ)^g ≠ 0) he)
  · intro n A h hun w u hw hu
    obtain ⟨B, hb, _⟩ := hun
    have hp (i : Fin n) : (2 : ℤ) ∣ w i - u i := by
      have hw' := hw (fun k => B k i)
      have hu' := hu (fun k => B k i)
      rw [coord hb] at hw' hu'
      omega
    refine ⟨hp, ?_⟩
    choose v hv using hp
    have he : w = fun i => u i + 2 * v i := by
      funext i
      have := hv i
      omega
    rw [he]
    exact eight h hu v
  · intro n a ha w hw
    rw [ArfProof.diag, ← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have hi := hw (fun j => if i = j then 1 else 0)
    simp [quadForm, bilForm, diagForm] at hi
    have hp : (2 : ℤ) ∣ w i - 1 := by
      rcases ha i with h | h <;> rw [h] at hi <;> omega
    obtain ⟨k, hk⟩ := hp
    have hd : (2 : ℤ) ∣ k * (k+1) := by
      have : (2 : ℤ) ∣ k ∨ (2 : ℤ) ∣ k+1 := by omega
      exact this.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
    obtain ⟨l, hl⟩ := hd
    refine ⟨-a i * l, ?_⟩
    rw [show w i = 2*k+1 by omega]
    linear_combination -4 * a i * hl
  · intro w hw
    have h := hw (fun i => if i = 0 then 1 else 0)
    have k := hw (fun i => if i = 1 then 1 else 0)
    simp [quadForm, bilForm, hypForm, Fin.sum_univ_two] at h k ⊢
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := k
    refine ⟨a*b, ?_⟩
    rw [ha, hb]
    ring
  · intro n A D P B σ h hi he w
    have hq (x : Fin n → ℤ) : quadForm D (matVec P x) = quadForm A x := he x x
    refine ⟨⟨?_, ?_⟩, hq w, by rw [hq], ?_⟩
    · intro hw x
      rw [← inverse hi x, he, hq]
      exact hw _
    · intro hw x
      simpa only [he, hq] using hw (matVec P x)
    · intro hw v
      refine ⟨eight h hw v, ?_⟩
      rw [shift h]
      unfold fkArf
      rw [ZMod.intCast_eq_intCast_iff]
      unfold Int.ModEq
      norm_num
      omega

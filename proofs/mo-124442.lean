import OMAStatements.S_mo_124442
import Mathlib.Tactic

namespace OMA.S_mo_124442_aux

open OMA.S_mo_124442

private lemma map_congr_fn {K : FinDeltaSet} {m n : ℕ} {f g : Fin (m + 1) → Fin (n + 1)}
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ x, f x = g x) (σ : K.simplex n) :
    K.map f hf σ = K.map g hg σ := by
  obtain rfl : f = g := funext h
  rfl

private lemma val_skip {n : ℕ} (i : Fin (n + 1)) (k : Fin n) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split <;> rfl

private lemma face_comp {K : FinDeltaSet} {n : ℕ} {i : Fin (n + 3)} {j : Fin (n + 2)}
    (h : i.val ≤ j.val) (σ : K.simplex (n + 2)) :
    face K j (face K i σ) =
      face K (⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ : Fin (n + 2)) (face K j.succ σ) := by
  simp only [face, ← K.map_comp]
  apply map_congr_fn
  intro k
  apply Fin.ext
  simp only [Function.comp_apply, val_skip, Fin.val_succ]
  split_ifs <;> omega

private lemma coboundary_coboundary (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (α : K.simplex n → R) :
    coboundary K (coboundary K α) = 0 := by
  funext σ
  simp only [coboundary, Pi.zero_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let t (ij : Fin (n + 3) × Fin (n + 2)) :=
    (-1 : R) ^ ij.1.val * ((-1 : R) ^ ij.2.val * α (face K ij.2 (face K ij.1 σ)))
  change (∑ ij, t ij) = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij => ij.1.val ≤ ij.2.val) t]
  rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij h => (ij.2.succ, ⟨ij.1.val, ?_⟩)) ?_ ?_ ?_ ?_
  · have hh := (Finset.mem_filter.mp h).2
    exact Nat.lt_of_le_of_lt hh ij.2.isLt
  · intro ij h
    have hh := (Finset.mem_filter.mp h).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    omega
  · intro x hx y hy h
    apply Prod.ext
    · exact Fin.ext (congrArg (fun w : Fin (n + 3) × Fin (n + 2) => w.2.val) h)
    · apply Fin.ext
      have hh := congrArg (fun w : Fin (n + 3) × Fin (n + 2) => w.1.val) h
      simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hh
  · intro ij h
    have hh := (Finset.mem_filter.mp h).2
    refine ⟨(ij.2.castSucc, ⟨ij.1.val - 1, by have := ij.1.isLt; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
      omega
    · apply Prod.ext
      · apply Fin.ext
        simp only [Fin.val_succ]
        omega
      · rfl
  · intro ij h
    have hh := (Finset.mem_filter.mp h).2
    dsimp only [t]
    rw [face_comp hh]
    simp only [Fin.val_succ, pow_succ]
    ring

private lemma mono_front (p q : ℕ) : StrictMono (frontMap p q) :=
  fun _ _ h => h

private lemma mono_back (p q : ℕ) : StrictMono (backMap p q) :=
  fun _ _ h => Nat.add_lt_add_left h p

private lemma mono_cast {n m : ℕ} (h : n = m) : StrictMono (Fin.cast h) :=
  fun _ _ hlt => hlt

private def front (K : FinDeltaSet) (p q : ℕ) (σ : K.simplex (p + q)) : K.simplex p :=
  K.map (frontMap p q) (mono_front p q) σ

private def back (K : FinDeltaSet) (p q : ℕ) (σ : K.simplex (p + q)) : K.simplex q :=
  K.map (backMap p q) (mono_back p q) σ

private def shift (K : FinDeltaSet) (p q : ℕ) (σ : K.simplex (p + q + 1)) :
    K.simplex (p + 1 + q) :=
  K.map (Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))) (mono_cast _) σ

private def splitIndex (p q : ℕ) : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) :=
  finCongr (by omega)

private lemma coboundary_cupProd (K : FinDeltaSet) (R : Type) [CommRing R] (p q : ℕ)
    (α : K.simplex p → R) (β : K.simplex q → R) (σ : K.simplex (p + q + 1)) :
    coboundary K (cupProd K α β) σ =
      cupProd K (coboundary K α) β
        (K.map (Fin.cast (congrArg (· + 1) (Nat.add_right_comm p 1 q))) (fun _ _ h => h) σ) +
      (-1 : R) ^ p * cupProd K α (coboundary K β) σ := by
  let f (i : Fin (p + q + 2)) :=
    (-1 : R) ^ i.val * (α (front K p q (face K i σ)) * β (back K p q (face K i σ)))
  let a (i : Fin (p + 2)) :=
    (-1 : R) ^ i.val * α (face K i (front K (p + 1) q (shift K p q σ)))
  let b (i : Fin (q + 2)) :=
    (-1 : R) ^ i.val * β (face K i (back K p (q + 1) σ))
  let x := α (front K p (q + 1) σ)
  let y := β (back K (p + 1) q (shift K p q σ))
  let e := splitIndex p q
  change (∑ i, f i) = (∑ i, a i) * y + (-1 : R) ^ p * (x * ∑ i, b i)
  have hl (i : Fin (p + 1)) : f (e (i.castAdd (q + 1))) = a i.castSucc * y := by
    have hfront : front K p q (face K (e (i.castAdd (q + 1))) σ) =
        face K i.castSucc (front K (p + 1) q (shift K p q σ)) := by
      simp only [front, face, shift, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, e, splitIndex, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_castSucc, frontMap]
    have hback : back K p q (face K (e (i.castAdd (q + 1))) σ) =
        back K (p + 1) q (shift K p q σ) := by
      simp only [back, face, shift, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, e, splitIndex, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, backMap]
      split_ifs <;> omega
    dsimp only [f, a, y]
    rw [hfront, hback]
    simp only [e, splitIndex, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      Fin.val_castSucc, mul_assoc]
  have hr (i : Fin (q + 1)) : f (e (Fin.natAdd (p + 1) i)) = (-1 : R) ^ p * (x * b i.succ) := by
    have hfront : front K p q (face K (e (Fin.natAdd (p + 1) i)) σ) =
        front K p (q + 1) σ := by
      simp only [front, face, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, e, splitIndex, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, frontMap]
      split_ifs <;> omega
    have hback : back K p q (face K (e (Fin.natAdd (p + 1) i)) σ) =
        face K i.succ (back K p (q + 1) σ) := by
      simp only [back, face, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, e, splitIndex, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Fin.val_succ, backMap]
      split_ifs <;> omega
    have hi : (e (Fin.natAdd (p + 1) i)).val = p + i.succ.val := by
      simp only [e, splitIndex, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      omega
    dsimp only [f, b, x]
    rw [hfront, hback, hi, pow_add]
    ring
  have hm : a (Fin.last (p + 1)) * y + (-1 : R) ^ p * (x * b 0) = 0 := by
    have hfront : face K (Fin.last (p + 1)) (front K (p + 1) q (shift K p q σ)) =
        front K p (q + 1) σ := by
      simp only [front, face, shift, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, Fin.val_cast, Fin.val_last, frontMap]
      split_ifs <;> omega
    have hback : face K (0 : Fin (q + 2)) (back K p (q + 1) σ) =
        back K (p + 1) q (shift K p q σ) := by
      simp only [back, face, shift, ← K.map_comp]
      apply map_congr_fn
      intro k
      apply Fin.ext
      simp only [Function.comp_apply, val_skip, Fin.val_cast, Fin.val_zero, backMap,
        Nat.not_lt_zero, if_false]
      omega
    simp only [a, b, x, y, hfront, hback, Fin.val_last, Fin.val_zero, pow_zero, pow_succ]
    ring
  calc
    (∑ i, f i) = ∑ i, f (e i) := (Equiv.sum_comp e f).symm
    _ = (∑ i : Fin (p + 1), a i.castSucc * y) +
        ∑ i : Fin (q + 1), (-1 : R) ^ p * (x * b i.succ) := by
      rw [Fin.sum_univ_add (a := p + 1) (b := q + 1) (fun i => f (e i))]
      simp only [hl, hr]
    _ = (∑ i, a i) * y + (-1 : R) ^ p * (x * ∑ i, b i) := by
      have ha := Fin.sum_univ_castSucc (n := p + 1) a
      have hb := Fin.sum_univ_succ (n := q + 1) b
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
      linear_combination -hm

private lemma mapCochain_naturality (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (p q : ℕ) (α : K.simplex p → R) (β : K.simplex q → R) :
    mapCochain K φ (coboundary K α) = coboundary K (mapCochain K φ α) ∧
    mapCochain K φ (cupProd K α β) = cupProd K (mapCochain K φ α) (mapCochain K φ β) := by
  constructor
  · funext σ
    simp only [mapCochain, coboundary, map_sum, map_mul, map_pow, map_neg, map_one]
  · funext σ
    simp only [mapCochain, cupProd, map_mul]

private lemma kronecker_adjoint (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (c : K.simplex (n + 1) → R) (α : K.simplex n → R) :
    kronecker K (boundary K c) α = kronecker K c (coboundary K α) := by
  simp only [kronecker, boundary, coboundary, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

private lemma kronecker_invariant (K : FinDeltaSet) (R : Type) [CommRing R] (n : ℕ)
    (z : K.simplex (n + 1) → R) (b : K.simplex (n + 2) → R)
    (α : K.simplex (n + 1) → R) (β : K.simplex n → R)
    (hz : boundary K z = 0) (hα : coboundary K α = 0) :
    kronecker K (z + boundary K b) (α + coboundary K β) = kronecker K z α := by
  have haddL (u v w : K.simplex (n + 1) → R) :
      kronecker K (u + v) w = kronecker K u w + kronecker K v w := by
    simp only [kronecker, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have haddR (u v w : K.simplex (n + 1) → R) :
      kronecker K u (v + w) = kronecker K u v + kronecker K u w := by
    simp only [kronecker, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have h₁ : kronecker K z (coboundary K β) = 0 := by
    rw [← kronecker_adjoint, hz]
    simp [kronecker]
  have h₂ : kronecker K (boundary K b) α = 0 := by
    rw [kronecker_adjoint, hα]
    simp [kronecker]
  have h₃ : kronecker K (boundary K b) (coboundary K β) = 0 := by
    rw [kronecker_adjoint, coboundary_coboundary]
    simp [kronecker]
  simp only [haddL, haddR, h₁, h₂, h₃, add_zero]

private lemma kronecker_naturality (K : FinDeltaSet) (R S : Type) [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (c α : K.simplex n → R) :
    φ (kronecker K c α) = kronecker K (mapCochain K φ c) (mapCochain K φ α) := by
  simp only [kronecker, mapCochain, map_sum, map_mul]

private lemma rp2_obstructions :
    (∀ x : ℤ, rp2Coboundary1 x ≠ 1) ∧
    (∃ y : ℚ, rp2Coboundary1 y = ((1 : ℤ) : ℚ)) ∧
    rp2Coboundary1 (1 : ZMod 2) = 0 ∧
    (∀ x : ZMod 2, rp2Coboundary0 x ≠ 1) ∧
    (∀ z : ℤ, rp2Coboundary1 z = 0 → (z : ZMod 2) ≠ 1) ∧
    (∀ z : ℤ, rp2Boundary2 z = 0 → z = 0) ∧
    rp2Boundary2 (1 : ZMod 2) = 0 ∧
    (1 : ZMod 2) * (1 : ZMod 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    unfold rp2Coboundary1
    omega
  · exact ⟨1 / 2, by norm_num [rp2Coboundary1]⟩
  · decide
  · intro x
    simp [rp2Coboundary0]
  · intro z hz
    unfold rp2Coboundary1 at hz
    have hz0 : z = 0 := by omega
    subst z
    decide
  · intro z hz
    unfold rp2Boundary2 at hz
    omega
  · decide
  · decide

end OMA.S_mo_124442_aux

theorem OMA.solution : type_of% @OMA.S_mo_124442.main :=
  ⟨OMA.S_mo_124442_aux.coboundary_coboundary,
   OMA.S_mo_124442_aux.coboundary_cupProd,
   OMA.S_mo_124442_aux.mapCochain_naturality,
   OMA.S_mo_124442_aux.kronecker_adjoint,
   OMA.S_mo_124442_aux.kronecker_invariant,
   OMA.S_mo_124442_aux.kronecker_naturality,
   OMA.S_mo_124442_aux.rp2_obstructions⟩

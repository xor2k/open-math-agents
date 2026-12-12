import OMAStatements.S_mo_328271
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace OMA.Mo328271

open OMA.S_mo_328271
open Finset

variable {K : Type*} [Field K]

private def degreeMap {m n : ℕ} {C D : TruncComplex K m n}
    (f : ComplexHom C D) (i : Fin n) :
    (Fin (C.dim i) → K) →ₗ[K] (Fin (D.dim i) → K) where
  toFun := f.map i
  map_add' := f.map_add i
  map_smul' := f.map_smul i

private lemma iso_dim {m n : ℕ} {C D : TruncComplex K m n}
    (f : ComplexHom C D) (g : ComplexHom D C) (h : IsComplexIso f g) (i : Fin n) :
    C.dim i = D.dim i := by
  let e : (Fin (C.dim i) → K) ≃ₗ[K] (Fin (D.dim i) → K) :=
    { degreeMap f i with
      invFun := g.map i
      left_inv := h.1 i
      right_inv := h.2 i }
  simpa only [Module.finrank_fin_fun] using LinearEquiv.finrank_eq e

private lemma empty_degree {V : Type*} {q : ℕ} (h : q = 0) (x y : Fin q → V) : x = y := by
  subst q
  exact Subsingleton.elim _ _

private lemma one_degree {q : ℕ} (h : q = 1)
    (L : (Fin q → K) →ₗ[K] (Fin q → K))
    (hL : ∀ x, L (L x) = L x) :
    (∀ x, L x = 0) ∨ ∀ x, L x = x := by
  subst q
  let e : Fin 1 → K := fun _ => 1
  let c := L e 0
  have hx (x : Fin 1 → K) : x = x 0 • e := by
    funext r
    rw [Subsingleton.elim r (0 : Fin 1)]
    simp [e]
  have hc : L e = c • e := hx (L e)
  have he : c * c = c := by
    have hh := hL e
    conv at hh => lhs; rw [hc, map_smul, hc]
    exact (by simpa [e, mul_assoc] using congrFun hh 0 : c * c = c)
  have hz : c * (c - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · left
    intro x
    conv_lhs => rw [hx x, map_smul, hc, h0, zero_smul, smul_zero]
  · right
    intro x
    conv_lhs => rw [hx x, map_smul, hc, sub_eq_zero.mp h1, one_smul]
    exact (hx x).symm

private lemma stalk_indec (n : ℕ) (k : Fin n) :
    IsIndecomposable (stalkComplex K n k) := by
  refine ⟨⟨k, by simp [stalkComplex]⟩, ?_⟩
  intro f hf
  have h := one_degree (by simp [stalkComplex]) (degreeMap f k) (hf k)
  rcases h with h | h
  · left
    intro i x
    by_cases hi : i = k
    · subst i
      exact h x
    · exact empty_degree (by simp [stalkComplex, hi]) _ _
  · right
    intro i x
    by_cases hi : i = k
    · subst i
      exact h x
    · exact empty_degree (by simp [stalkComplex, hi]) _ _

private lemma pair_indec (n : ℕ) (j : Fin (n - 1)) :
    IsIndecomposable (pairComplex K n j) := by
  let i₀ : Fin n := ⟨j.val, by omega⟩
  let i₁ : Fin n := ⟨j.val + 1, by omega⟩
  have h₀ : (pairComplex K n j).dim i₀ = 1 := by simp [pairComplex, i₀]
  have h₁ : (pairComplex K n j).dim i₁ = 1 := by simp [pairComplex, i₁]
  refine ⟨⟨i₀, by rw [h₀]; decide⟩, ?_⟩
  intro f hf
  have hinj : Function.Injective ((pairComplex K n j).diff j) := by
    intro x y h
    funext r
    rcases r with ⟨r, hr⟩
    change r < (pairComplex K n j).dim i₁ at hr
    rw [h₁, ← h₀] at hr
    simpa only [pairComplex, ↓reduceDIte] using congrFun h ⟨r, hr⟩
  rcases one_degree h₀ (degreeMap f i₀) (hf i₀) with h | h
  · left
    intro i x
    by_cases hi₀ : i.val = j.val
    · have he : i = i₀ := Fin.ext hi₀
      subst i
      exact h x
    · by_cases hi₁ : i.val = j.val + 1
      · have he : i = i₁ := Fin.ext hi₁
        subst i
        apply hinj
        rw [← f.map_comm_d j]
        exact (h _).trans (by simp only [pairComplex, ↓reduceDIte]; rfl)
      · exact empty_degree (by simp [pairComplex, hi₀, hi₁]) _ _
  · right
    intro i x
    by_cases hi₀ : i.val = j.val
    · have he : i = i₀ := Fin.ext hi₀
      subst i
      exact h x
    · by_cases hi₁ : i.val = j.val + 1
      · have he : i = i₁ := Fin.ext hi₁
        subst i
        apply hinj
        rw [← f.map_comm_d j]
        exact h _
      · exact empty_degree (by simp [pairComplex, hi₀, hi₁]) _ _

private lemma stalk_ne_iso (n : ℕ) (k l : Fin n) (hne : k ≠ l) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k) (stalkComplex K n l))
        (g : ComplexHom (stalkComplex K n l) (stalkComplex K n k)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  simpa [stalkComplex, hne] using iso_dim f g h k

private lemma pair_ne_iso (n : ℕ) (j l : Fin (n - 1)) (hne : j ≠ l) :
    ¬ ∃ (f : ComplexHom (pairComplex K n j) (pairComplex K n l))
        (g : ComplexHom (pairComplex K n l) (pairComplex K n j)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  have hv : j.val ≠ l.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hv with hlt | hlt
  · have h₁ : j.val ≠ l.val := by omega
    have h₂ : j.val ≠ l.val + 1 := by omega
    simpa [pairComplex, h₁, h₂] using iso_dim f g h ⟨j.val, by omega⟩
  · have h₁ : l.val ≠ j.val := by omega
    have h₂ : l.val ≠ j.val + 1 := by omega
    simpa [pairComplex, h₁, h₂] using iso_dim f g h ⟨l.val, by omega⟩

private lemma stalk_pair_ne_iso (n : ℕ) (k : Fin n) (j : Fin (n - 1)) :
    ¬ ∃ (f : ComplexHom (stalkComplex K n k) (pairComplex K n j))
        (g : ComplexHom (pairComplex K n j) (stalkComplex K n k)), IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  by_cases hk : k.val = j.val
  · have hne : (⟨j.val + 1, by omega⟩ : Fin n) ≠ k := fun he => by
      have := congrArg Fin.val he
      simp only at this
      omega
    simpa [stalkComplex, pairComplex, hne] using iso_dim f g h ⟨j.val + 1, by omega⟩
  · have hne : (⟨j.val, by omega⟩ : Fin n) ≠ k := fun he => hk (congrArg Fin.val he).symm
    simpa [stalkComplex, pairComplex, hne] using iso_dim f g h ⟨j.val, by omega⟩

private def slot {V : Type*} [Zero V] {k : ℕ} (j : Fin k) (v : V) :
    Fin k → V := fun i => if i = j then v else 0

private lemma slot_zero {V : Type*} [Zero V] {k : ℕ} (j : Fin k) :
    slot j (0 : V) = 0 := by
  funext i
  simp [slot]

private lemma slot_smul {V : Type*} [AddCommGroup V] [Module K V]
    {k : ℕ} (j : Fin k) (c : K) (v : V) :
    slot j (c • v) = c • slot j v := by
  funext i
  by_cases h : i = j <;> simp [slot, h]

private lemma sum_slots {V : Type*} [AddCommMonoid V] {k : ℕ} (x : Fin k → V) :
    (∑ j, slot j (x j)) = x := by
  funext i
  simp [Finset.sum_apply, slot]

private lemma map_row {V : Type*} [AddCommGroup V] [Module K V] {k : ℕ}
    (L : (Fin k → V) →ₗ[K] (Fin k → V)) (x : Fin k → V) (i : Fin k) :
    L x i = ∑ j, L (slot j (x j)) i := by
  conv_lhs => rw [← sum_slots x, map_sum, Finset.sum_apply]

private lemma triangular_idem_zero {V : Type*} [AddCommGroup V] [Module K V] {k : ℕ}
    (L : (Fin k → V) →ₗ[K] (Fin k → V)) (hL : ∀ x, L (L x) = L x)
    (hz : ∀ (i j : Fin k), i.val ≤ j.val → ∀ v, L (slot j v) i = 0) :
    ∀ x, L x = 0 := by
  intro x
  have step (i : ℕ) : ∀ hi : i < k, L x ⟨i, hi⟩ = 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      rw [← hL x, map_row]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val < i
      · rw [ih j.val hj j.isLt, slot_zero, map_zero]
        rfl
      · exact hz ⟨i, hi⟩ j (by change i ≤ j.val; omega) _
  funext i
  exact step i.val i.isLt

private lemma shift_zero {d : ℕ} : jordanShift (0 : Fin d → K) = 0 := by
  funext i
  simp [jordanShift]

private lemma shift_sub {d : ℕ} (x y : Fin d → K) :
    jordanShift (x - y) = jordanShift x - jordanShift y := by
  funext i
  by_cases h : i.val + 1 < d <;> simp [jordanShift, h]

private lemma shift_first {d : ℕ} (hd : 0 < d) :
    jordanShift (slot ⟨0, hd⟩ (1 : K)) = 0 := by
  funext i
  simp [jordanShift, slot, Fin.ext_iff]

private lemma shift_succ {d j : ℕ} (hj : j + 1 < d) :
    jordanShift (slot ⟨j + 1, hj⟩ (1 : K)) = slot ⟨j, by omega⟩ 1 := by
  funext i
  by_cases hi : i.val + 1 < d
  · simp [jordanShift, hi, slot, Fin.ext_iff]
  · have hne : i.val ≠ j := by omega
    simp [jordanShift, hi, slot, Fin.ext_iff, hne]

private lemma shift_kernel {d : ℕ} (hd : 0 < d) (x : Fin d → K)
    (hx : jordanShift x = 0) :
    x = x ⟨0, hd⟩ • slot ⟨0, hd⟩ 1 := by
  funext i
  by_cases hi : i.val = 0
  · have he : i = ⟨0, hd⟩ := Fin.ext hi
    simp [he, slot]
  · have hp : i.val - 1 + 1 < d := by have := i.isLt; omega
    have he := congrFun hx ⟨i.val - 1, by omega⟩
    have he' : (⟨i.val - 1 + 1, hp⟩ : Fin d) = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    simp only [jordanShift, hp, ↓reduceDIte, he', Pi.zero_apply] at he
    simp [slot, Fin.ext_iff, hi, he]

private lemma shift_idem_zero {d : ℕ} (hd : 0 < d)
    (L : (Fin d → K) →ₗ[K] (Fin d → K)) (hL : ∀ x, L (L x) = L x)
    (hc : ∀ x, L (jordanShift x) = jordanShift (L x))
    (hz : L (slot ⟨0, hd⟩ 1) = 0) :
    ∀ x, L x = 0 := by
  have hb (j : ℕ) : ∀ hj : j < d, L (slot ⟨j, hj⟩ 1) = 0 := by
    induction j with
    | zero => intro hj; exact hz
    | succ j ih =>
      intro hj
      let v : Fin d → K := slot ⟨j + 1, hj⟩ 1
      have hv : jordanShift (L v) = 0 := by
        rw [← hc, show jordanShift v = slot ⟨j, by omega⟩ 1 from shift_succ hj, ih]
      calc
        L v = L (L v) := (hL v).symm
        _ = 0 := by rw [shift_kernel hd _ hv, map_smul, hz, smul_zero]
  intro x
  calc
    L x = ∑ j, L (slot j (x j)) := by
      conv_lhs => rw [← sum_slots x, map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [show slot j (x j) = x j • slot j 1 by rw [← slot_smul, smul_eq_mul, mul_one]]
      rw [map_smul, hb j.val j.isLt, smul_zero]

private lemma shift_idem {d : ℕ} (hd : 0 < d)
    (L : (Fin d → K) →ₗ[K] (Fin d → K)) (hL : ∀ x, L (L x) = L x)
    (hc : ∀ x, L (jordanShift x) = jordanShift (L x)) :
    (∀ x, L x = 0) ∨ ∀ x, L x = x := by
  let e : Fin d → K := slot ⟨0, hd⟩ 1
  let c := L e ⟨0, hd⟩
  have hv : jordanShift (L e) = 0 := by
    rw [← hc, show jordanShift e = 0 from shift_first hd, map_zero]
  have he : L e = c • e := shift_kernel hd _ hv
  have he' := hL e
  conv at he' => lhs; rw [he, map_smul, he]
  have hcc : c * c = c := by simpa [e, slot, mul_assoc] using congrFun he' ⟨0, hd⟩
  have hz : c * (c - 1) = 0 := by rw [mul_sub, hcc, mul_one, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl (shift_idem_zero hd L hL hc (by rw [show L (slot ⟨0, hd⟩ 1) = c • e from he,
        h0, zero_smul]))
  · right
    let P : (Fin d → K) →ₗ[K] (Fin d → K) := LinearMap.id - L
    have hP (x : Fin d → K) : P x = x - L x := rfl
    have hh := shift_idem_zero hd P
      (fun x => by rw [hP, hP x, map_sub, hL]; abel)
      (fun x => by rw [hP, hP, shift_sub, hc])
      (show P e = 0 by rw [hP, he, sub_eq_zero.mp h1, one_smul, sub_self])
    exact fun x => (sub_eq_zero.mp (hh x)).symm

private abbrev Block (K : Type*) (d k : ℕ) := Fin k → Fin d → K

private lemma first_two {d : ℕ} (L : Block K d 2 →ₗ[K] Block K d 2)
    (hc : ∀ x, L (tBlock2 x) = tBlock2 (L x)) :
    ∀ x, L x 0 = L (slot 0 (x 0)) 0 := by
  intro x
  have h (v : Fin d → K) : L (slot 1 v) = tBlock2 (L (slot 0 v)) := by
    have he : tBlock2 (slot 0 v) = slot 1 v := by funext i; fin_cases i <;> rfl
    rw [← he, hc]
  rw [map_row, Fin.sum_univ_two, h]
  change L (slot 0 (x 0)) 0 + 0 = _
  rw [add_zero]

private lemma two_zero {d : ℕ} (L : Block K d 2 →ₗ[K] Block K d 2)
    (hL : ∀ x, L (L x) = L x) (hc : ∀ x, L (tBlock2 x) = tBlock2 (L x))
    (hz : ∀ v, L (slot 0 v) 0 = 0) : ∀ x, L x = 0 := by
  have h (v : Fin d → K) : L (slot 1 v) = tBlock2 (L (slot 0 v)) := by
    have he : tBlock2 (slot 0 v) = slot 1 v := by funext i; fin_cases i <;> rfl
    rw [← he, hc]
  apply triangular_idem_zero L hL
  intro i j hij v
  fin_cases i <;> fin_cases j
  · exact hz v
  · erw [h]; rfl
  · exact (by decide : ¬ (1 : ℕ) ≤ 0) hij |>.elim
  · erw [h]; exact hz v

private def corner {d : ℕ} (A : Block K d 2 →ₗ[K] Block K d 2) :
    (Fin d → K) →ₗ[K] (Fin d → K) where
  toFun := fun v => A (slot 0 v) 0
  map_add' x y := by
    have h : slot (0 : Fin 2) (x + y) = slot 0 x + slot 0 y := by
      funext i; fin_cases i <;> simp [slot]
    rw [h, map_add]; rfl
  map_smul' c x := by rw [slot_smul, map_smul]; rfl

private lemma block_relations {d : ℕ}
    (A : Block K d 2 →ₗ[K] Block K d 2)
    (B : Block K d 6 →ₗ[K] Block K d 6)
    (C : Block K d 2 →ₗ[K] Block K d 2)
    (hA : ∀ x, A (A x) = A x) (hB : ∀ x, B (B x) = B x)
    (hC : ∀ x, C (C x) = C x)
    (ha : ∀ x, A (tBlock2 x) = tBlock2 (A x))
    (hb : ∀ x, B (tBlock6 x) = tBlock6 (B x))
    (hc : ∀ x, C (tBlock2 x) = tBlock2 (C x))
    (hg : ∀ x, A (diffGBlock x) = diffGBlock (B x))
    (hf : ∀ x, B (diffFBlock x) = diffFBlock (C x)) :
    let P := corner A
    (∀ x, P (P x) = P x) ∧ (∀ x, P (jordanShift x) = jordanShift (P x)) ∧
      ((∀ x, P x = 0) → (∀ x, A x = 0) ∧ (∀ x, B x = 0) ∧ (∀ x, C x = 0)) := by
  intro P
  have p (v : Fin d → K) : P v = A (slot 0 v) 0 := rfl
  have a₁ (v : Fin d → K) : A (slot 1 v) = tBlock2 (A (slot 0 v)) := by
    have he : tBlock2 (slot 0 v) = slot 1 v := by funext i; fin_cases i <;> rfl
    rw [← he, ha]
  have b₁ (v : Fin d → K) : B (slot 1 v) = tBlock6 (B (slot 0 v)) := by
    have he : tBlock6 (slot 0 v) = slot 1 v := by funext i; fin_cases i <;> rfl
    rw [← he, hb]
  have b₃ (v : Fin d → K) : B (slot 3 v) = tBlock6 (tBlock6 (B (slot 0 v))) := by
    have he : tBlock6 (slot 1 v) = slot 3 v := by funext i; fin_cases i <;> rfl
    rw [← he, hb, b₁]
  have b₄ (v : Fin d → K) : B (slot 4 v) = tBlock6 (B (slot 2 v)) := by
    have he : tBlock6 (slot 2 v) = slot 4 v := by funext i; fin_cases i <;> rfl
    rw [← he, hb]
  have b₅ (v : Fin d → K) :
      B (slot 5 v) = tBlock6 (tBlock6 (tBlock6 (B (slot 0 v)))) := by
    have he : tBlock6 (slot 3 v) = slot 5 v := by funext i; fin_cases i <;> rfl
    rw [← he, hb, b₃]
  have b₂ (v : Fin d → K) : tBlock6 (tBlock6 (B (slot 2 v))) = 0 := by
    have he : tBlock6 (slot 4 v) = 0 := by funext i; fin_cases i <;> rfl
    rw [← b₄, ← hb, he, map_zero]
  have b₂₀ (v : Fin d → K) : B (slot 2 v) 0 = 0 := congrFun (b₂ v) 3
  have b₂₁ (v : Fin d → K) : B (slot 2 v) 1 = 0 := congrFun (b₂ v) 5
  have f₀ (v : Fin d → K) : B (slot 3 v) + B (slot 4 v) =
      diffFBlock (C (slot 0 v)) := by
    have he : diffFBlock (slot 0 v) = slot 3 v + slot 4 v := by
      funext i
      fin_cases i <;> simp [diffFBlock, slot, Fin.ext_iff, Pi.add_apply]
    rw [← map_add, ← he, hf]
  have bc₀ (v : Fin d → K) : B (slot 0 v) 0 = C (slot 0 v) 0 := by
    have he := congrFun (f₀ v) 3
    rw [Pi.add_apply, b₃, b₄] at he
    change B (slot 0 v) 0 + B (slot 2 v) 1 = C (slot 0 v) 0 at he
    rwa [b₂₁, add_zero] at he
  have bc₂ (v : Fin d → K) : B (slot 2 v) 2 = C (slot 0 v) 0 := by
    have he := congrFun (f₀ v) 4
    rw [Pi.add_apply, b₃, b₄] at he
    change 0 + B (slot 2 v) 2 = C (slot 0 v) 0 at he
    rwa [zero_add] at he
  have bp₂ (v : Fin d → K) : B (slot 2 v) 2 = P v := by
    have he : diffGBlock (slot 2 v) = slot 1 (-v) := by
      funext i
      fin_cases i <;>
        simp [diffGBlock, slot, shift_zero, Fin.ext_iff]
    have hh := congrFun (hg (slot 2 v)) 1
    rw [he, a₁] at hh
    change P (-v) = jordanShift (B (slot 2 v) 1) - B (slot 2 v) 2 at hh
    rw [b₂₁, shift_zero, zero_sub, map_neg] at hh
    exact (neg_inj.mp hh).symm
  have cp₀ (v : Fin d → K) : C (slot 0 v) 0 = P v := (bc₂ v).symm.trans (bp₂ v)
  have bp₀ (v : Fin d → K) : B (slot 0 v) 0 = P v := (bc₀ v).trans (cp₀ v)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact (first_two A ha (A (slot 0 v))).symm.trans (congrFun (hA (slot 0 v)) 0)
  · intro v
    have he : diffGBlock (slot 0 v) = slot 0 (jordanShift v) := by
      funext i
      fin_cases i <;> simp [diffGBlock, slot, shift_zero, Fin.ext_iff]
    have hh := congrFun (hg (slot 0 v)) 0
    rw [he] at hh
    change P (jordanShift v) = jordanShift (B (slot 0 v) 0) at hh
    rwa [bp₀] at hh
  · intro hz
    refine ⟨two_zero A hA ha (fun v => (p v).symm.trans (hz v)), ?_,
      two_zero C hC hc (fun v => (cp₀ v).trans (hz v))⟩
    apply triangular_idem_zero B hB
    intro i j hij v
    fin_cases i <;> fin_cases j <;> first
      | (exfalso; revert hij; decide)
      | (erw [b₁] <;> first | rfl | exact (bp₀ v).trans (hz v))
      | (erw [b₃] <;> first | rfl | exact (bp₀ v).trans (hz v))
      | (erw [b₄] <;> first | rfl | exact b₂₀ v | exact b₂₁ v | exact (bp₂ v).trans (hz v))
      | (erw [b₅] <;> first | rfl | exact (bp₀ v).trans (hz v))
      | exact b₂₀ v
      | exact b₂₁ v
      | exact (bp₂ v).trans (hz v)
      | exact (bp₀ v).trans (hz v)

omit [Field K] in
private lemma unpack_pack {k d : ℕ} (hd : 0 < d) (x : Block K d k) :
    unpackBlock (packBlock hd x) = x := by
  funext b r
  simp only [unpackBlock, packBlock]
  have hdiv : (b.val * d + r.val) / d = b.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt r.isLt, zero_add]
  have hmod : (b.val * d + r.val) % d = r.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  congr 1 <;> exact Fin.ext (by assumption)

private def packEquiv {k d : ℕ} (hd : 0 < d) :
    Block K d k ≃ₗ[K] (Fin (k * d) → K) where
  toFun := packBlock hd
  invFun := unpackBlock
  left_inv := unpack_pack hd
  right_inv x := by
    funext i
    simp only [packBlock, unpackBlock]
    congr 1
    exact Fin.ext (by simpa [Nat.mul_comm] using Nat.div_add_mod i.val d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def transport {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) (L : W →ₗ[K] W) : V →ₗ[K] V :=
  e.symm.toLinearMap.comp (L.comp e.toLinearMap)

private lemma transport_comm {V V' W W' : Type*}
    [AddCommGroup V] [AddCommGroup V'] [AddCommGroup W] [AddCommGroup W']
    [Module K V] [Module K V'] [Module K W] [Module K W']
    (e : V ≃ₗ[K] W) (e' : V' ≃ₗ[K] W') (L : W →ₗ[K] W) (L' : W' →ₗ[K] W')
    (g : V → V') (h : ∀ x, L' (e' (g (e.symm x))) = e' (g (e.symm (L x)))) :
    ∀ x, transport e' L' (g x) = g (transport e L x) := by
  intro x
  apply e'.injective
  change e' (e'.symm (L' (e' (g x)))) = e' (g (e.symm (L (e x))))
  simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using h (e x)

private lemma transport_idem {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) (L : W →ₗ[K] W)
    (h : ∀ x, L (L x) = L x) :
    ∀ x, transport e L (transport e L x) = transport e L x := by
  intro x
  change e.symm (L (e (e.symm (L (e x))))) = e.symm (L (e x))
  rw [e.apply_symm_apply, h]

private lemma transport_zero {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (e : V ≃ₗ[K] W) (L : W →ₗ[K] W)
    (h : ∀ x, transport e L x = 0) : ∀ x, L x = 0 := by
  intro x
  have he := congrArg e (h (e.symm x))
  change e (e.symm (L (e (e.symm x)))) = e 0 at he
  simpa only [LinearEquiv.apply_symm_apply, map_zero] using he

private def complement {m n : ℕ} {C : TruncComplex K m n}
    (f : ComplexHom C C) : ComplexHom C C where
  map i x := x - f.map i x
  map_add i x y := by rw [f.map_add]; abel
  map_smul i c x := by rw [f.map_smul, smul_sub]
  map_comm_t i x := by
    let T : (Fin (C.dim i) → K) →ₗ[K] (Fin (C.dim i) → K) :=
      ⟨⟨C.tOp i, C.tOp_add i⟩, C.tOp_smul i⟩
    change C.tOp i x - f.map i (C.tOp i x) = T (x - f.map i x)
    rw [map_sub, f.map_comm_t]
    rfl
  map_comm_d i x := by
    let D : (Fin (C.dim ⟨i.val + 1, by omega⟩) → K) →ₗ[K]
        (Fin (C.dim ⟨i.val, by omega⟩) → K) :=
      ⟨⟨C.diff i, C.diff_add i⟩, C.diff_smul i⟩
    change D x - _ = D (x - _)
    rw [map_sub, f.map_comm_d]
    rfl

private lemma complement_idem {m n : ℕ} {C : TruncComplex K m n}
    (f : ComplexHom C C) (h : ∀ i x, f.map i (f.map i x) = f.map i x) :
    ∀ i x, (complement f).map i ((complement f).map i x) = (complement f).map i x := by
  intro i x
  change (x - f.map i x) - degreeMap f i (x - f.map i x) = _
  rw [map_sub]
  change x - f.map i x - (f.map i x - f.map i (f.map i x)) = x - f.map i x
  rw [h, sub_self, sub_zero]

private def bandCorner {m n d : ℕ} {hm : 4 ≤ m} {hn : 3 ≤ n} {hd : 0 < d}
    (f : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd)) :
    (Fin d → K) →ₗ[K] (Fin d → K) :=
  corner (transport (packEquiv (k := 2) hd) (by exact degreeMap f ⟨0, by omega⟩))

private lemma band_data {m n d : ℕ} {hm : 4 ≤ m} {hn : 3 ≤ n} {hd : 0 < d}
    (f : ComplexHom (bandComplex K m n hm hn d hd) (bandComplex K m n hm hn d hd))
    (hf : ∀ i x, f.map i (f.map i x) = f.map i x) :
    (∀ x, bandCorner f (bandCorner f x) = bandCorner f x) ∧
    (∀ x, bandCorner f (jordanShift x) = jordanShift (bandCorner f x)) ∧
    ((∀ x, bandCorner f x = 0) → ∀ i x, f.map i x = 0) := by
  let e₂ : Block K d 2 ≃ₗ[K] (Fin (2 * d) → K) := packEquiv hd
  let e₆ : Block K d 6 ≃ₗ[K] (Fin (6 * d) → K) := packEquiv hd
  let A : (Fin (2 * d) → K) →ₗ[K] (Fin (2 * d) → K) := by
    exact degreeMap f ⟨0, by omega⟩
  let B : (Fin (6 * d) → K) →ₗ[K] (Fin (6 * d) → K) := by
    exact degreeMap f ⟨1, by omega⟩
  let C : (Fin (2 * d) → K) →ₗ[K] (Fin (2 * d) → K) := by
    exact degreeMap f ⟨2, by omega⟩
  have ha := transport_comm e₂ e₂ A A tBlock2 (by exact f.map_comm_t ⟨0, by omega⟩)
  have hb := transport_comm e₆ e₆ B B tBlock6 (by exact f.map_comm_t ⟨1, by omega⟩)
  have hc := transport_comm e₂ e₂ C C tBlock2 (by exact f.map_comm_t ⟨2, by omega⟩)
  have hg := transport_comm e₆ e₂ B A diffGBlock (by exact f.map_comm_d ⟨0, by omega⟩)
  have hh := transport_comm e₂ e₆ C B diffFBlock (by exact f.map_comm_d ⟨1, by omega⟩)
  obtain ⟨hi, hj, hz⟩ := block_relations (transport e₂ A) (transport e₆ B) (transport e₂ C)
    (transport_idem e₂ A (by exact hf ⟨0, by omega⟩))
    (transport_idem e₆ B (by exact hf ⟨1, by omega⟩))
    (transport_idem e₂ C (by exact hf ⟨2, by omega⟩)) ha hb hc hg hh
  refine ⟨hi, hj, ?_⟩
  intro h i x
  obtain ⟨hA, hB, hC⟩ := hz h
  rcases i with ⟨i, hi⟩
  match i with
  | 0 => exact transport_zero e₂ A hA x
  | 1 => exact transport_zero e₆ B hB x
  | 2 => exact transport_zero e₂ C hC x
  | _ + 3 => exact empty_degree rfl _ _

private lemma band_indec (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n) (d : ℕ) (hd : 0 < d) :
    IsIndecomposable (bandComplex K m n hm hn d hd) := by
  refine ⟨⟨⟨0, by omega⟩, ?_⟩, ?_⟩
  · change 0 < 2 * d
    omega
  · intro f hf
    obtain ⟨hi, hc, hz⟩ := band_data f hf
    rcases shift_idem hd (bandCorner f) hi hc with h0 | h1
    · exact Or.inl (hz h0)
    · right
      obtain ⟨_, _, hcomp⟩ := band_data (complement f) (complement_idem f hf)
      have hh (v : Fin d → K) : bandCorner (complement f) v = 0 := by
        change unpackBlock (packBlock hd (slot (0 : Fin 2) v)) 0 - bandCorner f v = 0
        rw [unpack_pack, h1]
        exact sub_self v
      exact fun i x => (sub_eq_zero.mp (hcomp hh i x)).symm

private lemma band_ne_iso (m n : ℕ) (hm : 4 ≤ m) (hn : 3 ≤ n)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hne : d₁ ≠ d₂) :
    ¬ ∃ (f : ComplexHom (bandComplex K m n hm hn d₁ hd₁) (bandComplex K m n hm hn d₂ hd₂))
        (g : ComplexHom (bandComplex K m n hm hn d₂ hd₂) (bandComplex K m n hm hn d₁ hd₁)),
      IsComplexIso f g := by
  rintro ⟨f, g, h⟩
  have he := iso_dim f g h ⟨0, by omega⟩
  change 2 * d₁ = 2 * d₂ at he
  omega

end OMA.Mo328271

open OMA.Mo328271 in
theorem OMA.solution : type_of% @OMA.S_mo_328271.main := by
  refine ⟨fun K _ n _ => ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun K _ m n hm hn => ⟨?_, ?_⟩⟩
  · exact stalk_indec n
  · exact pair_indec n
  · exact stalk_ne_iso n
  · exact pair_ne_iso n
  · exact stalk_pair_ne_iso n
  · exact band_indec m n hm hn
  · exact band_ne_iso m n hm hn

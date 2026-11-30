import OMAStatements.S_mo_87509
import Mathlib

namespace OMA.Sol87509
open OMA.S_mo_87509

lemma cls_mul (n p : ℕ) (x y : ↥(K n p)) : cls n p (x * y) = cls n p x + cls n p y := by
  unfold cls
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  have : Finsupp.single (x * y) (1 : ℚ) - (Finsupp.single x 1 + Finsupp.single y 1) =
      Finsupp.single (x * y) (1 : ℚ) - Finsupp.single x 1 - Finsupp.single y 1 := by abel
  rw [this]
  exact Submodule.subset_span ⟨x, y, rfl⟩

lemma cls_one (n p : ℕ) : cls n p 1 = 0 := by
  have h := cls_mul n p 1 1
  rw [mul_one] at h
  have : cls n p 1 + 0 = cls n p 1 + cls n p 1 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

lemma cls_inv (n p : ℕ) (x : ↥(K n p)) : cls n p x⁻¹ = - cls n p x := by
  have h := cls_mul n p x x⁻¹
  rw [mul_inv_cancel, cls_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- the subgroup of elements of K whose class lies in the span of S -/
def T (n p : ℕ) : Subgroup ↥(K n p) where
  carrier := {y | cls n p y ∈ Submodule.span ℚ (S n p)}
  mul_mem' := by
    intro a b ha hb
    show cls n p (a * b) ∈ Submodule.span ℚ (S n p)
    rw [cls_mul]
    exact Submodule.add_mem _ ha hb
  one_mem' := by
    show cls n p 1 ∈ Submodule.span ℚ (S n p)
    rw [cls_one]
    exact Submodule.zero_mem _
  inv_mem' := by
    intro a ha
    show cls n p a⁻¹ ∈ Submodule.span ℚ (S n p)
    rw [cls_inv]
    exact Submodule.neg_mem _ ha

lemma span_top_of (n p : ℕ) (h : ∀ y : ↥(K n p), y ∈ T n p) : Submodule.span ℚ (S n p) = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  induction t using Submodule.Quotient.induction_on with
  | H f =>
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hf hg
    | single y c =>
      have : (Submodule.Quotient.mk (Finsupp.single y c) : H1 n p) = c • cls n p y := by
        unfold cls
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (h y)


def a0 : FreeGroup (Fin 2) := FreeGroup.of 0
def b0 : FreeGroup (Fin 2) := FreeGroup.of 1

def U : Subgroup (FreeGroup (Fin 2)) :=
  Subgroup.closure {z | ∃ x, IsPrimitive x ∧ z = x ^ 2}

lemma prim_conj (g x : FreeGroup (Fin 2)) (hx : IsPrimitive x) : IsPrimitive (g * x * g⁻¹) := by
  obtain ⟨σ, i, hσ⟩ := hx
  exact ⟨MulAut.conj g * σ, i, by simp [hσ]⟩

instance U_normal : U.Normal := ⟨by
  intro z hz g
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    apply Subgroup.subset_closure
    exact ⟨g * x * g⁻¹, prim_conj g x hx, (conj_pow).symm⟩
  | one => simp
  | mul x y _ _ hx hy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]; exact U.mul_mem hx hy
  | inv x _ hx =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]; exact U.inv_mem hx⟩

noncomputable def tau : MulAut (FreeGroup (Fin 2)) :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a0 * b0 else b0))
    (FreeGroup.lift (fun i : Fin 2 => if i = 0 then a0 * b0⁻¹ else b0))
    (by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [a0, b0])
    (by
      apply FreeGroup.ext_hom
      intro i
      fin_cases i <;> simp [a0, b0])

lemma tau_a : tau a0 = a0 * b0 := by
  simp [tau, a0, b0]

lemma prim_a : IsPrimitive a0 := ⟨1, 0, rfl⟩
lemma prim_b : IsPrimitive b0 := ⟨1, 1, rfl⟩
lemma prim_ab : IsPrimitive (a0 * b0) := ⟨tau, 0, tau_a⟩

lemma sq_mem {x : FreeGroup (Fin 2)} (hx : IsPrimitive x) : x ^ 2 ∈ U :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

lemma modP_one_of_mem {y : FreeGroup (Fin 2)} (hy : y ∈ U) : modP 2 2 y = 1 := by
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, _, rfl⟩ := hz
    rw [map_pow]
    have h : 2 • (modP 2 2 x).toAdd = 0 := by
      ext i
      simp
      left; rfl
    rw [show (modP 2 2 x) ^ 2 = Multiplicative.ofAdd (2 • (modP 2 2 x).toAdd) from rfl, h]
    rfl
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, one_mul]
  | inv x _ hx => rw [map_inv, hx, inv_one]


lemma modP_a : modP 2 2 a0 ≠ 1 := by
  intro h
  have := congrArg (fun z => (Multiplicative.toAdd z) 0) h
  simp [modP, a0] at this

lemma modP_b : modP 2 2 b0 ≠ 1 := by
  intro h
  have := congrArg (fun z => (Multiplicative.toAdd z) 1) h
  simp [modP, b0] at this

lemma modP_ab : modP 2 2 (a0 * b0) ≠ 1 := by
  intro h
  have := congrArg (fun z => (Multiplicative.toAdd z) 0) h
  simp [modP, a0, b0] at this

lemma K_le_U {y : FreeGroup (Fin 2)} (hy : modP 2 2 y = 1) : y ∈ U := by
  set f := QuotientGroup.mk' U with hfdef
  have hf : ∀ z, f z = 1 ↔ z ∈ U := fun z => QuotientGroup.eq_one_iff z
  set A := f a0 with hAdef
  set B := f b0 with hBdef
  have hA : A * A = 1 := by
    rw [hAdef, ← map_mul, hf, ← pow_two]; exact sq_mem prim_a
  have hB : B * B = 1 := by
    rw [hBdef, ← map_mul, hf, ← pow_two]; exact sq_mem prim_b
  have hAB : (A * B) * (A * B) = 1 := by
    rw [hAdef, hBdef, ← map_mul f a0 b0, ← map_mul, hf, ← pow_two]; exact sq_mem prim_ab
  have hAi : A⁻¹ = A := inv_eq_of_mul_eq_one_right hA
  have hBi : B⁻¹ = B := inv_eq_of_mul_eq_one_right hB
  have hABi : (A * B)⁻¹ = A * B := inv_eq_of_mul_eq_one_right hAB
  have hBA : B * A = A * B := by
    rw [← hABi, mul_inv_rev, hAi, hBi]
  have hAAx : ∀ x, A * (A * x) = x := fun x => by rw [← mul_assoc, hA, one_mul]
  have hBAx : ∀ x, B * (A * x) = A * (B * x) := fun x => by
    rw [← mul_assoc, hBA, mul_assoc]
  have hC : ∀ c d : FreeGroup (Fin 2) ⧸ U,
      (c = 1 ∨ c = A ∨ c = B ∨ c = A * B) → (d = 1 ∨ d = A ∨ d = B ∨ d = A * B) →
      (c * d = 1 ∨ c * d = A ∨ c * d = B ∨ c * d = A * B) := by
    intro c d hc hd
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;>
      simp [mul_assoc, hA, hB, hBA, hAAx, hBAx]
  have hall : ∀ g : FreeGroup (Fin 2), (f g = 1 ∨ f g = A ∨ f g = B ∨ f g = A * B) := by
    intro g
    have hof : ∀ i : Fin 2, f (FreeGroup.of i) = A ∨ f (FreeGroup.of i) = B := by
      intro i; fin_cases i
      · left; rfl
      · right; rfl
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of i => rcases hof i with h | h <;> simp [h]
    | inv_of i => rcases hof i with h | h <;> simp [map_inv, h, hAi, hBi]
    | mul x y hx hy => rw [map_mul]; exact hC _ _ hx hy
  have key : ∀ c : FreeGroup (Fin 2), modP 2 2 c ≠ 1 → f y ≠ f c := by
    intro c hc h
    apply hc
    have : f (y * c⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have h2 := modP_one_of_mem ((hf _).1 this)
    rw [map_mul, hy, one_mul, map_inv, inv_eq_one] at h2
    exact h2
  rcases hall y with h | h | h | h
  · exact (hf y).1 h
  · exact absurd h (key a0 modP_a)
  · exact absurd h (key b0 modP_b)
  · exact absurd (by rw [h, map_mul]) (key (a0 * b0) modP_ab)


lemma U_le_T : ∀ z, z ∈ U → ∀ (h : z ∈ K 2 2), (⟨z, h⟩ : ↥(K 2 2)) ∈ T 2 2 := by
  intro z hz
  induction hz using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    intro h
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  | one => intro h; exact (T 2 2).one_mem
  | mul x y hxU hyU hx hy =>
    intro h
    have hxK : x ∈ K 2 2 := modP_one_of_mem hxU
    have hyK : y ∈ K 2 2 := modP_one_of_mem hyU
    exact (T 2 2).mul_mem (hx hxK) (hy hyK)
  | inv x hxU hx =>
    intro h
    have hxK : x ∈ K 2 2 := modP_one_of_mem hxU
    exact (T 2 2).inv_mem (hx hxK)

theorem span_eq_top : Submodule.span ℚ (S 2 2) = ⊤ := by
  apply span_top_of
  rintro ⟨y, hy⟩
  exact U_le_T y (K_le_U hy) hy

end OMA.Sol87509

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87509.main) := fun H =>
  H 2 2 le_rfl Nat.prime_two OMA.Sol87509.span_eq_top

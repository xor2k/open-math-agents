import OMAStatements.S_mo_248275
import Mathlib

namespace LowerTriProof

structure LowerTri (K : Type) where
  a : K
  b : K
  c : K

private lemma LowerTri.ext_eq {K : Type} {x y : LowerTri K} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by cases x; cases y; simp_all

section
variable {K : Type} [Field K]

instance : Zero (LowerTri K) := ⟨⟨0, 0, 0⟩⟩
instance : One (LowerTri K) := ⟨⟨1, 0, 1⟩⟩
instance : Add (LowerTri K) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance : Neg (LowerTri K) := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
instance : Sub (LowerTri K) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩
instance : Mul (LowerTri K) := ⟨fun x y => ⟨x.a * y.a, x.b * y.a + x.c * y.b, x.c * y.c⟩⟩
instance : SMul K (LowerTri K) := ⟨fun k x => ⟨k * x.a, k * x.b, k * x.c⟩⟩

@[simp] lemma zero_a : (0 : LowerTri K).a = 0 := rfl
@[simp] lemma zero_b : (0 : LowerTri K).b = 0 := rfl
@[simp] lemma zero_c : (0 : LowerTri K).c = 0 := rfl
@[simp] lemma one_a : (1 : LowerTri K).a = 1 := rfl
@[simp] lemma one_b : (1 : LowerTri K).b = 0 := rfl
@[simp] lemma one_c : (1 : LowerTri K).c = 1 := rfl
@[simp] lemma add_a (x y : LowerTri K) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : LowerTri K) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : LowerTri K) : (x + y).c = x.c + y.c := rfl
@[simp] lemma neg_a (x : LowerTri K) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : LowerTri K) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : LowerTri K) : (-x).c = -x.c := rfl
@[simp] lemma sub_a (x y : LowerTri K) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : LowerTri K) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : LowerTri K) : (x - y).c = x.c - y.c := rfl
@[simp] lemma mul_a (x y : LowerTri K) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : LowerTri K) : (x * y).b = x.b * y.a + x.c * y.b := rfl
@[simp] lemma mul_c (x y : LowerTri K) : (x * y).c = x.c * y.c := rfl
@[simp] lemma smul_a (k : K) (x : LowerTri K) : (k • x).a = k * x.a := rfl
@[simp] lemma smul_b (k : K) (x : LowerTri K) : (k • x).b = k * x.b := rfl
@[simp] lemma smul_c (k : K) (x : LowerTri K) : (k • x).c = k * x.c := rfl

instance : Ring (LowerTri K) where
  add_assoc x y z := by apply LowerTri.ext_eq <;> simp [add_assoc]
  zero_add x := by apply LowerTri.ext_eq <;> simp
  add_zero x := by apply LowerTri.ext_eq <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by apply LowerTri.ext_eq <;> simp
  add_comm x y := by apply LowerTri.ext_eq <;> simp [add_comm]
  left_distrib x y z := by apply LowerTri.ext_eq <;> simp <;> ring
  right_distrib x y z := by apply LowerTri.ext_eq <;> simp <;> ring
  zero_mul x := by apply LowerTri.ext_eq <;> simp
  mul_zero x := by apply LowerTri.ext_eq <;> simp
  mul_assoc x y z := by apply LowerTri.ext_eq <;> simp <;> ring
  one_mul x := by apply LowerTri.ext_eq <;> simp
  mul_one x := by apply LowerTri.ext_eq <;> simp
  sub_eq_add_neg x y := by apply LowerTri.ext_eq <;> simp [sub_eq_add_neg]

instance : Module K (LowerTri K) where
  one_smul x := by apply LowerTri.ext_eq <;> simp
  mul_smul r s x := by apply LowerTri.ext_eq <;> simp [mul_assoc]
  smul_zero r := by apply LowerTri.ext_eq <;> simp
  smul_add r x y := by apply LowerTri.ext_eq <;> simp [mul_add]
  add_smul r s x := by apply LowerTri.ext_eq <;> simp [add_mul]
  zero_smul x := by apply LowerTri.ext_eq <;> simp

instance : Algebra K (LowerTri K) :=
  Algebra.ofModule
    (fun r x y => by apply LowerTri.ext_eq <;> simp <;> ring)
    (fun r x y => by apply LowerTri.ext_eq <;> simp <;> ring)

end

def I_ideal (K : Type) [Field K] : Submodule K (LowerTri K) where
  carrier := {x | x.c = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' k x hx := by simp_all

def J_ideal (K : Type) [Field K] : Submodule K (LowerTri K) where
  carrier := {x | x.a = 0}
  add_mem' {x y} hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' k x hx := by simp_all

end LowerTriProof

open LowerTriProof in
theorem OMA.solution : type_of% @OMA.S_mo_248275.main := by
  intro K _
  refine ⟨LowerTri K, inferInstance, inferInstance, I_ideal K, J_ideal K, ?_⟩
  have hI_mem : ∀ x : LowerTri K, x ∈ I_ideal K ↔ x.c = 0 := fun _ => Iff.rfl
  have hJ_mem : ∀ x : LowerTri K, x ∈ J_ideal K ↔ x.a = 0 := fun _ => Iff.rfl
  have hI_two : OMA.S_mo_248275.IsTwoSided (I_ideal K) := by
    intro a x hx
    rw [hI_mem] at hx
    refine ⟨?_, ?_⟩ <;> rw [hI_mem] <;> simp [hx]
  have hJ_two : OMA.S_mo_248275.IsTwoSided (J_ideal K) := by
    intro a x hx
    rw [hJ_mem] at hx
    refine ⟨?_, ?_⟩ <;> rw [hJ_mem] <;> simp [hx]
  have hII : I_ideal K * I_ideal K = I_ideal K := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact (hI_two x y hy).1
    · intro x hx
      rw [hI_mem] at hx
      have he : (⟨1, 0, 0⟩ : LowerTri K) ∈ I_ideal K := by rw [hI_mem]
      have hmul : x * ⟨1, 0, 0⟩ = x := by apply LowerTri.ext_eq <;> simp [hx]
      rw [← hmul]
      exact Submodule.mul_mem_mul hx he
  have hJJ : J_ideal K * J_ideal K = J_ideal K := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact (hJ_two x y hy).1
    · intro x hx
      rw [hJ_mem] at hx
      have hf : (⟨0, 0, 1⟩ : LowerTri K) ∈ J_ideal K := by rw [hJ_mem]
      have hmul : ⟨0, 0, 1⟩ * x = x := by apply LowerTri.ext_eq <;> simp [hx]
      rw [← hmul]
      exact Submodule.mul_mem_mul hf hx
  have hIJ : I_ideal K * J_ideal K = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [hI_mem] at hx
    rw [hJ_mem] at hy
    rw [Submodule.mem_bot]
    apply LowerTri.ext_eq <;> simp [hx, hy]
  have hJI : J_ideal K * I_ideal K = I_ideal K ⊓ J_ideal K := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro x hx y hy
      exact ⟨(hI_two x y hy).1, (hJ_two y x hx).2⟩
    · intro x hx
      rw [Submodule.mem_inf] at hx
      rcases hx with ⟨hxI, hxJ⟩
      rw [hI_mem] at hxI
      rw [hJ_mem] at hxJ
      have hf : (⟨0, 0, 1⟩ : LowerTri K) ∈ J_ideal K := by rw [hJ_mem]
      have hmul : ⟨0, 0, 1⟩ * x = x := by apply LowerTri.ext_eq <;> simp [hxJ]
      rw [← hmul]
      exact Submodule.mul_mem_mul hf hxI
  have h_ne : I_ideal K ⊓ J_ideal K ≠ ⊥ := by
    intro hbot
    have hmem : (⟨0, 1, 0⟩ : LowerTri K) ∈ I_ideal K ⊓ J_ideal K := by
      rw [Submodule.mem_inf]
      exact ⟨by rw [hI_mem], by rw [hJ_mem]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have : (1 : K) = 0 := congrArg LowerTri.b hmem
    exact one_ne_zero this
  have h_nil : (I_ideal K ⊓ J_ideal K) * (I_ideal K ⊓ J_ideal K) = ⊥ := by
    rw [eq_bot_iff, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_inf] at hx hy
    rcases hx with ⟨hxI, hxJ⟩
    rcases hy with ⟨hyI, hyJ⟩
    rw [hI_mem] at hxI hyI
    rw [hJ_mem] at hxJ hyJ
    rw [Submodule.mem_bot]
    apply LowerTri.ext_eq <;> simp [hxI, hxJ, hyI, hyJ]
  exact ⟨hI_two, hJ_two, hII, hJJ, hIJ, hJI, h_ne, h_nil⟩

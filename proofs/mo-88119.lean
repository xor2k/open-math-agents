import OMAStatements.S_mo_88119

/-!
The FRT bialgebra of the identity braiding on a two-dimensional space has a basis indexed by
pairs of binary words of the same length. Multiplication concatenates both words, and the
coalgebra in each degree is a matrix coalgebra.
-/

open TensorProduct Coalgebra WithConv
open scoped BigOperators

namespace OMA.Mo88119

noncomputable section

private abbrev Word (n : ℕ) := List.Vector Bool n

private theorem word_zero (w : Word 0) : w = List.Vector.nil :=
  Subtype.ext (List.length_eq_zero_iff.mp w.property)

local instance : Unique (Word 0) where
  default := List.Vector.nil
  uniq := word_zero

@[simp] private theorem append_val {m n} (u : Word m) (v : Word n) :
    (u ++ v).val = u.val ++ v.val := rfl

@[simp] private theorem word_val_eq {n : ℕ} (u v : Word n) : u.val = v.val ↔ u = v :=
  ⟨Subtype.ext, congrArg Subtype.val⟩

private def wordAppend (m n : ℕ) : Word m × Word n ≃ Word (m + n) where
  toFun p := p.1 ++ p.2
  invFun w :=
    (⟨w.val.take m, by simp [w.property]⟩, ⟨w.val.drop m, by simp [w.property]⟩)
  left_inv := by
    rintro ⟨u, v⟩
    apply Prod.ext <;> apply Subtype.ext
    · change (u ++ v).val.take m = u.val
      rw [append_val]
      simpa only [u.property] using (List.take_left (l₁ := u.val) (l₂ := v.val))
    · change (u ++ v).val.drop m = v.val
      rw [append_val]
      simpa only [u.property] using (List.drop_left (l₁ := u.val) (l₂ := v.val))
  right_inv w := Subtype.ext (List.take_append_drop m w.val)

private theorem sum_append {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (f : Word (m + n) → A) :
    (∑ i : Word m, ∑ j : Word n, f (i ++ j)) = ∑ w, f w := by
  rw [← Fintype.sum_prod_type']
  exact (wordAppend m n).sum_comp f

private structure Entry where
  len : ℕ
  row : Word len
  col : Word len
  deriving DecidableEq

private theorem Entry.ext_lists {a b : Entry}
    (hr : a.row.val = b.row.val) (hc : a.col.val = b.col.val) : a = b := by
  obtain ⟨m, u, v⟩ := a
  obtain ⟨n, x, y⟩ := b
  have hn : m = n := u.property.symm.trans ((congrArg List.length hr).trans x.property)
  subst n
  cases (Subtype.ext hr : u = x)
  cases (Subtype.ext hc : v = y)
  rfl

local instance : Monoid Entry where
  one := ⟨0, List.Vector.nil, List.Vector.nil⟩
  mul a b := ⟨a.len + b.len, a.row ++ b.row, a.col ++ b.col⟩
  one_mul a := Entry.ext_lists (List.nil_append _) (List.nil_append _)
  mul_one a := Entry.ext_lists (List.append_nil _) (List.append_nil _)
  mul_assoc a b c := Entry.ext_lists (List.append_assoc _ _ _) (List.append_assoc _ _ _)

private abbrev B := MonoidAlgebra ℚ Entry
private abbrev basis := MonoidAlgebra.basis Entry ℚ

private def e {n : ℕ} (u v : Word n) : B := basis ⟨n, u, v⟩

@[simp] private theorem e_mul {m n : ℕ} (u v : Word m) (x y : Word n) :
    e u v * e x y = e (u ++ x) (v ++ y) := by
  simp [e, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single]
  rfl

private theorem e_nil : e List.Vector.nil List.Vector.nil = (1 : B) := rfl

private def pairing {α : Type*} [DecidableEq α] (a b : α) : ℚ :=
  if a = b then 1 else 0

@[simp] private theorem pairing_self {α : Type*} [DecidableEq α] (a : α) :
    pairing a a = 1 := if_pos rfl

private theorem pairing_comm {α : Type*} [DecidableEq α] (a b : α) :
    pairing a b = pairing b a := by
  simp [pairing, eq_comm]

private theorem append_eq_iff {α : Type*} {a b c d : List α}
    (h : a.length = c.length) : a ++ b = c ++ d ↔ a = c ∧ b = d :=
  ⟨fun hab => List.append_inj hab h, by rintro ⟨rfl, rfl⟩; rfl⟩

private def counitMonoid : Entry →* ℚ where
  toFun a := pairing a.row.val a.col.val
  map_one' := pairing_self []
  map_mul' a b := by
    change pairing (a.row.val ++ b.row.val) (a.col.val ++ b.col.val) =
      pairing a.row.val a.col.val * pairing b.row.val b.col.val
    simp only [pairing, append_eq_iff (a.row.property.trans a.col.property.symm)]
    split_ifs <;> simp_all

private def comulMonoid : Entry →* (B ⊗[ℚ] B) where
  toFun a := ∑ i : Word a.len, e a.row i ⊗ₜ[ℚ] e i a.col
  map_one' := by
    change (∑ i : Word 0, e List.Vector.nil i ⊗ₜ[ℚ] e i List.Vector.nil) = _
    simp [word_zero, e_nil, Algebra.TensorProduct.one_def]
  map_mul' a b := by
    change (∑ i : Word (a.len + b.len), e (a.row ++ b.row) i ⊗ₜ[ℚ] e i (a.col ++ b.col)) =
      (∑ i : Word a.len, e a.row i ⊗ₜ[ℚ] e i a.col) *
        (∑ j : Word b.len, e b.row j ⊗ₜ[ℚ] e j b.col)
    rw [Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, e_mul]
    exact (sum_append (fun i => e (a.row ++ b.row) i ⊗ₜ[ℚ] e i (a.col ++ b.col))).symm

private def epsAlg : B →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Entry counitMonoid

private def deltaAlg : B →ₐ[ℚ] (B ⊗[ℚ] B) :=
  MonoidAlgebra.lift ℚ (B ⊗[ℚ] B) Entry comulMonoid

@[simp] private theorem epsAlg_e {n : ℕ} (u v : Word n) :
    epsAlg (e u v) = pairing u.val v.val := by
  simp [epsAlg, e, MonoidAlgebra.basis_apply]
  rfl

@[simp] private theorem deltaAlg_e {n : ℕ} (u v : Word n) :
    deltaAlg (e u v) = ∑ i : Word n, e u i ⊗ₜ[ℚ] e i v := by
  simp [deltaAlg, e, MonoidAlgebra.basis_apply]
  rfl

local instance : Coalgebra ℚ B where
  comul := deltaAlg.toLinearMap
  counit := epsAlg.toLinearMap
  coassoc := by
    apply basis.ext
    rintro ⟨n, u, v⟩
    change (TensorProduct.assoc ℚ B B B) (deltaAlg.toLinearMap.rTensor B (deltaAlg (e u v))) =
      deltaAlg.toLinearMap.lTensor B (deltaAlg (e u v))
    simp only [deltaAlg_e, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, sum_tmul, tmul_sum, assoc_tmul]
    exact Finset.sum_comm
  rTensor_counit_comp_comul := by
    apply basis.ext
    rintro ⟨n, u, v⟩
    change epsAlg.toLinearMap.rTensor B (deltaAlg (e u v)) = 1 ⊗ₜ[ℚ] e u v
    simp only [deltaAlg_e, map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, epsAlg_e]
    simp [pairing, ite_tmul, word_val_eq]
  lTensor_counit_comp_comul := by
    apply basis.ext
    rintro ⟨n, u, v⟩
    change epsAlg.toLinearMap.lTensor B (deltaAlg (e u v)) = e u v ⊗ₜ[ℚ] 1
    simp only [deltaAlg_e, map_sum, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, epsAlg_e]
    simp [pairing, tmul_ite, word_val_eq]

local instance : Bialgebra ℚ B :=
  Bialgebra.mk' _ _ (map_one epsAlg) (map_mul epsAlg _ _)
    (map_one deltaAlg) (map_mul deltaAlg _ _)

@[simp] private theorem eps_e {n : ℕ} (u v : Word n) :
    counit (R := ℚ) (e u v) = pairing u.val v.val :=
  epsAlg_e u v

@[simp] private theorem delta_e {n : ℕ} (u v : Word n) :
    comul (R := ℚ) (e u v) = ∑ i : Word n, e u i ⊗ₜ[ℚ] e i v :=
  deltaAlg_e u v

private def coord {n : ℕ} (u v : Word n) : B →ₗ[ℚ] ℚ :=
  basis.coord ⟨n, u, v⟩

private theorem coord_e {m n : ℕ} (u v : Word n) (x y : Word m) :
    coord u v (e x y) = if (⟨m, x, y⟩ : Entry) = ⟨n, u, v⟩ then 1 else 0 := by
  rw [coord, Module.Basis.coord_apply, e, Module.Basis.repr_self, Finsupp.single_apply]

@[simp] private theorem coord_e_same {n : ℕ} (u v x y : Word n) :
    coord u v (e x y) = if x = u ∧ y = v then 1 else 0 := by
  rw [coord_e]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨Subtype.ext (congrArg (fun a : Entry => a.row.val) h),
      Subtype.ext (congrArg (fun a : Entry => a.col.val) h)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coord_e_other {m n : ℕ} (u v : Word n) (x y : Word m) (h : m ≠ n) :
    coord u v (e x y) = 0 := by
  rw [coord_e, if_neg (fun eq => h (congrArg Entry.len eq))]

private def coordTensor {n : ℕ} (u v x y : Word n) : B ⊗[ℚ] B →ₗ[ℚ] ℚ :=
  LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (coord u v) (coord x y)

@[simp] private theorem coordTensor_tmul {n : ℕ} (u v x y : Word n) (a b : B) :
    coordTensor u v x y (a ⊗ₜ[ℚ] b) = coord u v a * coord x y b := by
  simp [coordTensor]

private theorem coord_comul {n : ℕ} (u v x y : Word n) (g : B) :
    coordTensor u v x y (comul (R := ℚ) g) = if v = x then coord u y g else 0 := by
  have heq : coordTensor u v x y ∘ₗ (comul (R := ℚ)) =
      pairing v x • coord u y := by
    apply basis.ext
    rintro ⟨m, a, b⟩
    change coordTensor u v x y (comul (R := ℚ) (e a b)) =
      (pairing v x • coord u y) (e a b)
    by_cases h : m = n
    · subst m
      simp only [delta_e, map_sum, coordTensor_tmul, coord_e_same,
        LinearMap.smul_apply, smul_eq_mul]
      by_cases ha : a = u <;> by_cases hb : b = y
      · simp [ha, hb, pairing, mul_ite, eq_comm (a := x) (b := v)]
      · simp [hb]
      · simp [ha]
      · simp [ha]
    · simp [delta_e, coord_e_other _ _ _ _ h]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, pairing,
    ite_mul, one_mul, zero_mul] using LinearMap.congr_fun heq g

private theorem exists_other_word {n : ℕ} (hn : n ≠ 0) (u : Word n) :
    ∃ v : Word n, v ≠ u := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    let f : Word (n + 1) := List.Vector.replicate _ false
    let t : Word (n + 1) := List.Vector.replicate _ true
    by_cases h : f = u
    · refine ⟨t, fun ht => ?_⟩
      have hh := congrArg (fun w : Word (n + 1) => w.get 0) (ht.trans h.symm)
      simp [f, t] at hh
    · exact ⟨f, h⟩

-- Comparing two matrix coefficients of the coproduct forces each off-diagonal coefficient
-- to vanish. In positive degree, an intermediate word distinct from the row kills the diagonal.
private theorem group_like_only_one (g : B) (hg₀ : g ≠ 0)
    (hg : comul (R := ℚ) g = g ⊗ₜ[ℚ] g) : g = 1 := by
  have key {n : ℕ} (u v x y : Word n) :
      (if v = x then coord u y g else 0) = coord u v g * coord x y g := by
    simpa only [coord_comul, coordTensor_tmul] using congrArg (coordTensor u v x y) hg
  have offDiagonal {n : ℕ} (u v : Word n) (h : u ≠ v) : coord u v g = 0 := by
    have h' := key u v u v
    rw [if_neg (Ne.symm h)] at h'
    exact (mul_eq_zero.mp h'.symm).elim id id
  have positive {n : ℕ} (u v : Word n) (hn : n ≠ 0) : coord u v g = 0 := by
    by_cases h : u = v
    · subst v
      obtain ⟨w, hw⟩ := exists_other_word hn u
      simpa [offDiagonal w u hw] using key u w w u
    · exact offDiagonal u v h
  let c := coord List.Vector.nil List.Vector.nil g
  have hc : g = c • (1 : B) := by
    apply basis.repr.injective
    ext a
    obtain ⟨n, u, v⟩ := a
    change coord u v g = coord u v (c • (1 : B))
    rw [map_smul, ← e_nil]
    cases n with
    | zero => simp [word_zero u, word_zero v, c]
    | succ n => simp [positive _ _ (Nat.succ_ne_zero n),
        coord_e_other _ _ _ _ (Ne.symm (Nat.succ_ne_zero n))]
  have hc₀ : c ≠ 0 := fun h => hg₀ (by simp [hc, h])
  have hc₂ : c = c * c := by
    simpa [c] using
      (key List.Vector.nil List.Vector.nil List.Vector.nil List.Vector.nil)
  have hc₁ : c = 1 := mul_left_cancel₀ hc₀ (hc₂.symm.trans (mul_one c).symm)
  simpa [hc₁] using hc

private def augMonoid : Entry →* ℚ where
  toFun a := if a.len = 0 then 1 else 0
  map_one' := rfl
  map_mul' a b := by
    change (if a.len + b.len = 0 then (1 : ℚ) else 0) =
      (if a.len = 0 then 1 else 0) * (if b.len = 0 then 1 else 0)
    simp only [Nat.add_eq_zero_iff]
    split_ifs <;> simp_all

private def aug : B →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ Entry augMonoid

@[simp] private theorem aug_e {n : ℕ} (u v : Word n) :
    aug (e u v) = if n = 0 then 1 else 0 := by
  simp [aug, e, MonoidAlgebra.basis_apply]
  rfl

-- Projection to degree zero kills every term of the antipode identity in degree one.
private theorem no_antipode (S : B →ₗ[ℚ] B)
    (h : LinearMap.mul' ℚ B ∘ₗ S.rTensor B ∘ₗ comul =
      Algebra.linearMap ℚ B ∘ₗ counit) : False := by
  let u : Word 1 := List.Vector.replicate 1 false
  have h' := congrArg aug (LinearMap.congr_fun h (e u u))
  change aug ((LinearMap.mul' ℚ B) (S.rTensor B (comul (R := ℚ) (e u u)))) =
    aug (algebraMap ℚ B (counit (R := ℚ) (e u u))) at h'
  rw [eps_e, pairing_self, map_one, map_one] at h'
  simp [delta_e] at h'

-- The form compares the concatenated column with the concatenated row in opposite block order.
private def r : B ⊗[ℚ] B →ₗ[ℚ] ℚ :=
  (basis.tensorProduct basis).constr ℚ fun (a, b) =>
    pairing (b.row.val ++ a.row.val) (a.col.val ++ b.col.val)

private def rInv : B ⊗[ℚ] B →ₗ[ℚ] ℚ :=
  (basis.tensorProduct basis).constr ℚ fun (a, b) =>
    pairing (a.row.val ++ b.row.val) (b.col.val ++ a.col.val)

@[simp] private theorem r_e {m n : ℕ} (u v : Word m) (x y : Word n) :
    r (e u v ⊗ₜ[ℚ] e x y) = pairing (x.val ++ u.val) (v.val ++ y.val) := by
  change r (basis ⟨m, u, v⟩ ⊗ₜ[ℚ] basis ⟨n, x, y⟩) = _
  rw [← Module.Basis.tensorProduct_apply]
  exact Module.Basis.constr_basis _ _ _ _

@[simp] private theorem rInv_e {m n : ℕ} (u v : Word m) (x y : Word n) :
    rInv (e u v ⊗ₜ[ℚ] e x y) = pairing (u.val ++ x.val) (y.val ++ v.val) := by
  change rInv (basis ⟨m, u, v⟩ ⊗ₜ[ℚ] basis ⟨n, x, y⟩) = _
  rw [← Module.Basis.tensorProduct_apply]
  exact Module.Basis.constr_basis _ _ _ _

private def entryRepr {n : ℕ} (u v : Word n) : Coalgebra.Repr ℚ (e u v) (Word n) where
  index := Finset.univ
  left i := e u i
  right i := e i v
  eq := (delta_e u v).symm

private theorem conv_two {A : Type*} [Ring A] [Algebra ℚ A] {m n : ℕ}
    (f g : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] A)) (u v : Word m) (x y : Word n) :
    (f * g).ofConv (e u v ⊗ₜ[ℚ] e x y) =
      ∑ i : Word m, ∑ j : Word n, f.ofConv (e u i ⊗ₜ[ℚ] e x j) *
        g.ofConv (e i v ⊗ₜ[ℚ] e j y) := by
  rw [((entryRepr u v).tmul (entryRepr x y)).convMul_apply f g]
  simp [entryRepr, Fintype.sum_prod_type]

private theorem conv_three {A : Type*} [Ring A] [Algebra ℚ A] {m n p : ℕ}
    (f g : WithConv (((B ⊗[ℚ] B) ⊗[ℚ] B) →ₗ[ℚ] A))
    (u v : Word m) (x y : Word n) (s t : Word p) :
    (f * g).ofConv ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
      ∑ i : Word m, ∑ j : Word n, ∑ l : Word p,
        f.ofConv ((e u i ⊗ₜ[ℚ] e x j) ⊗ₜ[ℚ] e s l) *
        g.ofConv ((e i v ⊗ₜ[ℚ] e j y) ⊗ₜ[ℚ] e l t) := by
  rw [(((entryRepr u v).tmul (entryRepr x y)).tmul (entryRepr s t)).convMul_apply f g]
  simp [entryRepr, Fintype.sum_prod_type]

private theorem sum_matching {A : Type*} [AddCommMonoid A] {m n : ℕ}
    (w : Word (m + n)) (f : Word (m + n) → A) :
    (∑ i : Word m, ∑ j : Word n, if w.val = i.val ++ j.val then f (i ++ j) else 0) =
      f w := by
  simp only [← append_val, word_val_eq]
  exact (sum_append (fun z => if w = z then f z else 0)).trans (by simp)

private theorem sum_pairing_comp {m n : ℕ} (w : Word (m + n)) (l : List Bool) :
    (∑ i : Word m, ∑ j : Word n,
      pairing w.val (i.val ++ j.val) * pairing (i.val ++ j.val) l) =
      pairing w.val l := by
  simp only [pairing, ite_mul, one_mul, zero_mul]
  have h := sum_matching (m := m) (n := n) w (fun z => pairing z.val l)
  simp only [append_val, pairing] at h
  exact h

private theorem pairing_append {m n : ℕ} (u v : Word m) (x y : Word n) :
    pairing (u.val ++ x.val) (v.val ++ y.val) = pairing u.val v.val * pairing x.val y.val := by
  simp only [pairing, append_eq_iff (u.property.trans v.property.symm)]
  split_ifs <;> simp_all

-- Cutting the equality of concatenations at the prescribed length determines the middle word.
private theorem pairing_glue {p : ℕ} (a b c d : List Bool) (hp : a.length = b.length + p) :
    (∑ w : Word p, pairing a (b ++ w.val) * pairing (w.val ++ c) d) =
      pairing (a ++ c) (b ++ d) := by
  by_cases h : a ++ c = b ++ d
  · have htake : a.take b.length = b := by
      have hh := congrArg (List.take b.length) h
      rw [List.take_append_of_le_length (by omega), List.take_left] at hh
      exact hh
    let w : Word p := ⟨a.drop b.length, by simp [hp]⟩
    have hw : b ++ w.val = a := by
      change b ++ a.drop b.length = a
      exact congrArg (· ++ a.drop b.length) htake.symm |>.trans (List.take_append_drop _ _)
    have hw' : w.val ++ c = d := by
      apply List.append_cancel_left (as := b)
      simpa only [← List.append_assoc, hw] using h
    rw [Finset.sum_eq_single w]
    · simp [hw, hw', h, pairing]
    · intro i _ hi
      have hn : a ≠ b ++ i.val := by
        intro he
        exact hi (Subtype.ext (List.append_cancel_left (he.symm.trans hw.symm)))
      simp [hn, pairing]
    · simp
  · simp only [pairing, if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    split_ifs with h₁ h₂
    · exact (h (by rw [h₁, List.append_assoc, h₂])).elim
    all_goals simp

private theorem r_mul_rInv : toConv r * toConv rInv = 1 := by
  apply WithConv.ext
  apply (basis.tensorProduct basis).ext
  rintro ⟨⟨m, u, v⟩, ⟨n, x, y⟩⟩
  simp only [Module.Basis.tensorProduct_apply]
  change (toConv r * toConv rInv).ofConv (e u v ⊗ₜ[ℚ] e x y) =
    (1 : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] ℚ)).ofConv (e u v ⊗ₜ[ℚ] e x y)
  rw [conv_two, LinearMap.convOne_apply]
  simp only [r_e, rInv_e]
  let w : Word (m + n) :=
    ⟨x.val ++ u.val, by simp only [List.length_append, x.property, u.property, Nat.add_comm]⟩
  calc
    _ = pairing (x.val ++ u.val) (y.val ++ v.val) := sum_pairing_comp w _
    _ = _ := by
      rw [pairing_append]
      simp [TensorProduct.counit_tmul, smul_eq_mul]

private theorem rInv_mul_r : toConv rInv * toConv r = 1 := by
  apply WithConv.ext
  apply (basis.tensorProduct basis).ext
  rintro ⟨⟨m, u, v⟩, ⟨n, x, y⟩⟩
  simp only [Module.Basis.tensorProduct_apply]
  change (toConv rInv * toConv r).ofConv (e u v ⊗ₜ[ℚ] e x y) =
    (1 : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] ℚ)).ofConv (e u v ⊗ₜ[ℚ] e x y)
  rw [conv_two, LinearMap.convOne_apply, Finset.sum_comm]
  simp only [r_e, rInv_e]
  let w : Word (n + m) :=
    ⟨u.val ++ x.val, by simp only [List.length_append, u.property, x.property, Nat.add_comm]⟩
  calc
    _ = pairing (u.val ++ x.val) (v.val ++ y.val) := sum_pairing_comp w _
    _ = _ := by
      rw [pairing_append]
      simp [TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

private def liftScalar (f : B ⊗[ℚ] B →ₗ[ℚ] ℚ) : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] B) :=
  toConv (Algebra.linearMap ℚ B ∘ₗ f)

private def mulB : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] B) := toConv (LinearMap.mul' ℚ B)

private def mulOpB : WithConv ((B ⊗[ℚ] B) →ₗ[ℚ] B) :=
  toConv (LinearMap.mul' ℚ B ∘ₗ (TensorProduct.comm ℚ B B).toLinearMap)

private theorem quasi_comm : mulOpB * liftScalar r = liftScalar r * mulB := by
  apply WithConv.ext
  apply (basis.tensorProduct basis).ext
  rintro ⟨⟨m, u, v⟩, ⟨n, x, y⟩⟩
  simp only [Module.Basis.tensorProduct_apply]
  change (mulOpB * liftScalar r).ofConv (e u v ⊗ₜ[ℚ] e x y) =
    (liftScalar r * mulB).ofConv (e u v ⊗ₜ[ℚ] e x y)
  rw [conv_two, conv_two]
  simp only [mulOpB, mulB, liftScalar, WithConv.ofConv_toConv, LinearMap.comp_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.mul'_apply, e_mul, r_e,
    Algebra.linearMap_apply, pairing, apply_ite (algebraMap ℚ B), map_one, map_zero,
    mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul]
  let w : Word (n + m) :=
    ⟨v.val ++ y.val, by simp only [List.length_append, v.property, y.property, Nat.add_comm]⟩
  let z : Word (m + n) :=
    ⟨x.val ++ u.val, by simp only [List.length_append, x.property, u.property, Nat.add_comm]⟩
  calc
    _ = e (x ++ u) w := by
      rw [Finset.sum_comm]
      simpa only [w, eq_comm (a := v.val ++ y.val)] using
        sum_matching w (e (x ++ u))
    _ = e z (v ++ y) := congrArg basis (Entry.ext_lists rfl rfl)
    _ = _ := (sum_matching z (fun a => e a (v ++ y))).symm

private theorem quasi_comm_with_inverse : mulOpB = liftScalar r * mulB * liftScalar rInv := by
  have hInv : liftScalar r * liftScalar rInv = 1 := by
    apply WithConv.ext
    have h := (LinearMap.algHom_comp_convMul_distrib (Algebra.ofId ℚ B)
      (toConv r) (toConv rInv)).symm
    rw [r_mul_rInv] at h
    simp only [LinearMap.convOne_def, WithConv.ofConv_toConv, Algebra.linearMap_self] at h
    exact h
  calc
    mulOpB = (mulOpB * liftScalar r) * liftScalar rInv := by rw [mul_assoc, hInv, mul_one]
    _ = _ := by rw [quasi_comm]

open OMA.S_mo_88119 (IsCoquasitriangular r12 r13 r23)

private theorem r12_e {m n p : ℕ} (u v : Word m) (x y : Word n) (s t : Word p) :
    r12 r ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
      pairing (x.val ++ u.val) (v.val ++ y.val) * pairing s.val t.val := by
  simp [r12]

private theorem r23_e {m n p : ℕ} (u v : Word m) (x y : Word n) (s t : Word p) :
    r23 r ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
      pairing u.val v.val * pairing (s.val ++ x.val) (y.val ++ t.val) := by
  simp [r23]

private theorem r13_e {m n p : ℕ} (u v : Word m) (x y : Word n) (s t : Word p) :
    r13 r ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
      pairing x.val y.val * pairing (s.val ++ u.val) (v.val ++ t.val) := by
  simp [r13, r23_e]

private theorem sum_weighted {n : ℕ} (u : Word n) (f : Word n → ℚ) :
    (∑ i, pairing u.val i.val * f i) = f u := by
  simp [pairing, word_val_eq, ite_mul]

private theorem sum_weighted' {n : ℕ} (u : Word n) (f : Word n → ℚ) :
    (∑ i, pairing i.val u.val * f i) = f u := by
  simp [pairing, word_val_eq, ite_mul]

private theorem r_first :
    toConv (r ∘ₗ TensorProduct.map (LinearMap.mul' ℚ B) LinearMap.id) =
      toConv (r13 r) * toConv (r23 r) := by
  apply WithConv.ext
  apply ((basis.tensorProduct basis).tensorProduct basis).ext
  rintro ⟨⟨⟨m, u, v⟩, ⟨n, x, y⟩⟩, ⟨p, s, t⟩⟩
  simp only [Module.Basis.tensorProduct_apply]
  change (r ∘ₗ TensorProduct.map (LinearMap.mul' ℚ B) LinearMap.id)
      ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
    (toConv (r13 r) * toConv (r23 r)).ofConv ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t)
  rw [conv_three]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.mul'_apply, e_mul, r_e, append_val, r13_e, r23_e]
  symm
  calc
    _ = ∑ i : Word m, pairing i.val v.val *
        ∑ j : Word n, pairing x.val j.val *
          ∑ l : Word p, pairing (s.val ++ u.val) (i.val ++ l.val) *
            pairing (l.val ++ j.val) (y.val ++ t.val) := by
          simp only [Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ l : Word p, pairing (s.val ++ u.val) (v.val ++ l.val) *
        pairing (l.val ++ x.val) (y.val ++ t.val) := by
          rw [sum_weighted']
          exact sum_weighted x _
    _ = _ := by
      simpa only [List.append_assoc] using
        pairing_glue (s.val ++ u.val) v.val x.val (y.val ++ t.val)
          (by simp [s.property, u.property, v.property, Nat.add_comm])

private theorem r_second :
    toConv (r ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℚ B) ∘ₗ
      (TensorProduct.assoc ℚ B B B).toLinearMap) =
      toConv (r13 r) * toConv (r12 r) := by
  apply WithConv.ext
  apply ((basis.tensorProduct basis).tensorProduct basis).ext
  rintro ⟨⟨⟨m, u, v⟩, ⟨n, x, y⟩⟩, ⟨p, s, t⟩⟩
  simp only [Module.Basis.tensorProduct_apply]
  change (r ∘ₗ TensorProduct.map LinearMap.id (LinearMap.mul' ℚ B) ∘ₗ
        (TensorProduct.assoc ℚ B B B).toLinearMap) ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t) =
    (toConv (r13 r) * toConv (r12 r)).ofConv ((e u v ⊗ₜ[ℚ] e x y) ⊗ₜ[ℚ] e s t)
  rw [conv_three]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.mul'_apply, e_mul, r_e, append_val, r13_e, r12_e]
  symm
  calc
    _ = ∑ i : Word m, ∑ j : Word n, pairing x.val j.val *
          ∑ l : Word p, pairing l.val t.val *
            (pairing (s.val ++ u.val) (i.val ++ l.val) *
              pairing (j.val ++ i.val) (v.val ++ y.val)) := by
          simp only [Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
    _ = ∑ i : Word m, pairing (s.val ++ u.val) (i.val ++ t.val) *
        pairing (x.val ++ i.val) (v.val ++ y.val) := by
          simp only [sum_weighted', sum_weighted]
    _ = _ := by
      have h := pairing_glue (v.val ++ y.val) x.val t.val (s.val ++ u.val)
        (p := m) (by simp [v.property, y.property, x.property, Nat.add_comm])
      rw [pairing_comm ((v.val ++ y.val) ++ t.val)] at h
      simpa only [pairing_comm (v.val ++ y.val), pairing_comm (a := s.val ++ u.val),
        mul_comm, List.append_assoc] using h

private theorem isCoquasitriangular_r : IsCoquasitriangular ℚ B r :=
  ⟨rInv, r_mul_rInv, rInv_mul_r, quasi_comm_with_inverse, r_first, r_second⟩

private theorem counterexample : ¬ (type_of% @OMA.S_mo_88119.main) := by
  intro h
  obtain ⟨S, hS, _⟩ := h ℚ B r isCoquasitriangular_r
    (fun g hg₀ hg => by rw [group_like_only_one g hg₀ hg]; exact isUnit_one)
  exact no_antipode S hS

end

end OMA.Mo88119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88119.main) := OMA.Mo88119.counterexample

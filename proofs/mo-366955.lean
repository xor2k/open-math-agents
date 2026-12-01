import OMAStatements.S_mo_366955
import Mathlib

namespace OMA.Mo366955

open S_mo_366955
open CategoryTheory

noncomputable section

/-- The nonzero paths, with the arrows ordered `a < b < c < d`. -/
private inductive Path
  | u | v | a | b | c | d | ab | ad | bc | cd | abc | bcd | abcd
  deriving DecidableEq

private instance : Fintype Path :=
  Fintype.ofList [.u, .v, .a, .b, .c, .d, .ab, .ad, .bc, .cd, .abc, .bcd, .abcd]
    (by intro p; cases p <;> decide)

private def src : Path → Bool
  | .u | .a | .c | .ab | .ad | .cd | .abc | .abcd => false
  | _ => true

private def dst : Path → Bool
  | .u | .b | .d | .ab | .ad | .cd | .bcd | .abcd => false
  | _ => true

private def vertex : Bool → Path
  | false => .u
  | true => .v

private def length : Path → ℕ
  | .u | .v => 0
  | .a | .b | .c | .d => 1
  | .ab | .ad | .bc | .cd => 2
  | .abc | .bcd => 3
  | .abcd => 4

private def lastArrow : Path → Option (Fin 4)
  | .u | .v => none
  | .a => some 0
  | .b | .ab => some 1
  | .c | .bc | .abc => some 2
  | _ => some 3

private def arrow : Fin 4 → Path := ![.a, .b, .c, .d]

private def prod : Path → Path → Option Path
  | .u, q => if src q = false then some q else none
  | .v, q => if src q = true then some q else none
  | p, .u => if dst p = false then some p else none
  | p, .v => if dst p = true then some p else none
  | .a, .b => some .ab
  | .a, .d => some .ad
  | .b, .c => some .bc
  | .c, .d => some .cd
  | .a, .bc | .ab, .c => some .abc
  | .b, .cd | .bc, .d => some .bcd
  | .a, .bcd | .ab, .cd | .abc, .d => some .abcd
  | _, _ => none

private def rev : Path → Path
  | .u => .u
  | .v => .v
  | .a => .d
  | .b => .c
  | .c => .b
  | .d => .a
  | .ab => .cd
  | .ad => .ad
  | .bc => .bc
  | .cd => .ab
  | .abc => .bcd
  | .bcd => .abc
  | .abcd => .abcd

private theorem prod_assoc : ∀ p q r : Path,
    (prod p q).bind (prod · r) = (prod q r).bind (prod p) := by decide

private theorem prod_length : ∀ p q r : Path, prod p q = some r →
    length r = length p + length q := by decide

private theorem prod_dst : ∀ p q r : Path, prod p q = some r → dst r = dst q := by decide

private theorem prod_lastArrow : ∀ (p q r : Path) (i : Fin 4), prod p q = some r →
    lastArrow q = some i → lastArrow r = some i := by decide

private theorem prod_rev : ∀ p q : Path, (prod p q).map rev = prod (rev q) (rev p) := by decide

private abbrev A (k : Type) [Zero k] := Path →₀ k

variable {k : Type} [Field k]

private def b (p : Path) : A k := Finsupp.single p (1 : k)

private def ob (p : Option Path) : A k := p.elim 0 b

private def mulB : A k →ₗ[k] A k →ₗ[k] A k :=
  Finsupp.linearCombination k fun p => Finsupp.linearCombination k fun q => ob (prod p q)

private instance : Mul (A k) := ⟨fun x y => mulB x y⟩

private instance : One (A k) := ⟨b (k := k) .u + b .v⟩

private theorem basis_induction {P : A k → Prop} (x : A k) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : k) x, P x → P (c • x)) (hb : ∀ p, P (b p)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact ha x y hx hy
  | single p c => rw [← Finsupp.smul_single_one]; exact hs c _ (hb p)

@[simp] private theorem b_mul_b (p q : Path) : b p * b q = (ob (prod p q) : A k) := by
  change mulB (b p) (b q) = _
  simp [mulB, b]

@[simp] private theorem b_at (p q : Path) : (b p : A k) q = if p = q then 1 else 0 := by
  simp [b, Finsupp.single_apply]

@[simp] private theorem amul_add (x y z : A k) : x * (y + z) = x * y + x * z :=
  map_add (mulB x) y z

@[simp] private theorem aadd_mul (x y z : A k) : (x + y) * z = x * z + y * z := by
  change mulB (x + y) z = _
  rw [map_add]; rfl

@[simp] private theorem amul_zero (x : A k) : x * 0 = 0 := map_zero (mulB x)

@[simp] private theorem azero_mul (x : A k) : (0 : A k) * x = 0 := by
  change mulB 0 x = 0
  rw [map_zero]; rfl

@[simp] private theorem amul_smul (c : k) (x y : A k) : x * (c • y) = c • (x * y) :=
  map_smul (mulB x) c y

@[simp] private theorem asmul_mul (c : k) (x y : A k) : (c • x) * y = c • (x * y) := by
  change mulB (c • x) y = _
  rw [map_smul]; rfl

private theorem ob_mul_b (p : Option Path) (q : Path) :
    (ob p : A k) * b q = ob (p.bind (prod · q)) := by
  cases p <;> simp [ob]

private theorem b_mul_ob (p : Path) (q : Option Path) :
    (b p : A k) * ob q = ob (q.bind (prod p)) := by
  cases q <;> simp [ob]

private theorem amul_assoc (x y z : A k) : (x * y) * z = x * (y * z) := by
  induction x using basis_induction generalizing y z with
  | h0 => simp
  | ha x x' hx hx' => simp [hx, hx']
  | hs c x hx => simp [hx]
  | hb p =>
    induction y using basis_induction generalizing z with
    | h0 => simp
    | ha y y' hy hy' => simp [hy, hy']
    | hs c y hy => simp [hy]
    | hb q =>
      induction z using basis_induction with
      | h0 => simp
      | ha z z' hz hz' => simp only [amul_add, hz, hz']
      | hs c z hz => simp only [amul_smul, hz]
      | hb r => simp only [b_mul_b, ob_mul_b, b_mul_ob, prod_assoc]

private theorem aone_mul (x : A k) : 1 * x = x := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]
  | hb p =>
    change (b .u + b .v) * b p = _
    cases p <;> simp [prod, src, ob]

private theorem amul_one (x : A k) : x * 1 = x := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]
  | hb p =>
    change b p * (b .u + b .v) = _
    cases p <;> simp [prod, src, dst, ob]

private instance : Ring (A k) where
  __ := (inferInstance : AddCommGroup (Path →₀ k))
  mul := (· * ·)
  one := 1
  mul_assoc := amul_assoc
  one_mul := aone_mul
  mul_one := amul_one
  left_distrib := amul_add
  right_distrib := aadd_mul
  zero_mul := azero_mul
  mul_zero := amul_zero

private instance : Algebra k (A k) :=
  Algebra.ofModule asmul_mul amul_smul

private def onPaths (f : Path → Option Path) : A k →ₗ[k] A k :=
  Finsupp.linearCombination k fun p => ob (f p)

@[simp] private theorem onPaths_b (f : Path → Option Path) (p : Path) :
    onPaths f (b p : A k) = ob (f p) := by simp [onPaths, b]

private def cut (s : Path → Bool) : A k →ₗ[k] A k :=
  onPaths fun p => if s p then some p else none

@[simp] private theorem cut_at (s : Path → Bool) (x : A k) (p : Path) :
    cut s x p = if s p then x p else 0 := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => cases h : s p <;> simp [h, hx, hy]
  | hs c x hx => cases h : s p <;> simp [h, hx]
  | hb q =>
    obtain rfl | h := eq_or_ne q p
    · cases h : s q <;> simp [cut, ob, h]
    · cases hq : s q <;> simp [cut, ob, h, hq]

private def Supported (s : Path → Bool) (x : A k) : Prop :=
  ∀ p, s p = false → x p = 0

private theorem cut_eq_self {s : Path → Bool} {x : A k} (h : Supported s x) : cut s x = x := by
  ext p
  cases hp : s p <;> simp [hp, h p]

private theorem supported_induction {s : Path → Bool} {P : A k → Prop} (x : A k)
    (hx : Supported s x) (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : k) x, P x → P (c • x)) (hb : ∀ p, s p = true → P (b p)) : P x := by
  rw [← cut_eq_self hx]
  clear hx
  induction x using basis_induction with
  | h0 => simpa only [map_zero] using h0
  | ha x y hx hy => simpa only [map_add] using ha _ _ hx hy
  | hs c x hx => simpa only [map_smul] using hs c _ hx
  | hb p => cases h : s p <;> simp [cut, ob, h, h0, hb]

private theorem supported_mul {s t u : Path → Bool} {x y : A k}
    (hx : Supported s x) (hy : Supported t y)
    (hm : ∀ p q r, prod p q = some r → s p = true → t q = true → u r = true) :
    Supported u (x * y) := by
  apply supported_induction x hx
  · intro p hp; simp
  · intro x x' h h' p hp; simp [h p hp, h' p hp]
  · intro c x h p hp; simp [h p hp]
  · intro p hp
    apply supported_induction y hy
    · intro r hr; simp
    · intro y y' h h' r hr; simp [h r hr, h' r hr]
    · intro c y h r hr; simp [h r hr]
    · intro q hq r hr
      rw [b_mul_b]
      cases h : prod p q with
      | none => simp [ob]
      | some w =>
        have hne : w ≠ r := fun he => by simpa [he, hr] using hm p q w h hp hq
        simp [ob, b_at, hne]

private def LeftClosed (s : Path → Bool) : Prop :=
  ∀ p q r, prod p q = some r → s q = true → s r = true

private def block (s : Path → Bool) (hs : LeftClosed s) : Ideal (A k) where
  carrier := {x | Supported s x}
  zero_mem' := by intro p hp; simp
  add_mem' := by intro x y hx hy p hp; simp [hx p hp, hy p hp]
  smul_mem' a x hx := supported_mul (x := a) (y := x) (s := fun _ => true)
    (fun _ h => Bool.noConfusion h) hx
    (fun p q r h _ hq => hs p q r h hq)

private theorem block_mem {s : Path → Bool} {hs : LeftClosed s} (x : A k) :
    x ∈ (block s hs : Ideal (A k)) ↔ Supported s x := Iff.rfl

private def degree (n : ℕ) : Ideal (A k) :=
  block (fun p => decide (n ≤ length p)) (by
    intro p q r h hq
    have := prod_length p q r h
    simp only [decide_eq_true_eq] at hq ⊢
    omega)

private abbrev R : Ideal (A k) := degree 1

private theorem degree_mem {n : ℕ} (x : A k) :
    x ∈ (degree n : Ideal (A k)) ↔ ∀ p, length p < n → x p = 0 := by
  change (∀ p, decide (n ≤ length p) = false → x p = 0) ↔ _
  simp

private theorem degree_mul_le (m n : ℕ) :
    (degree m : Ideal (A k)) * degree n ≤ degree (m + n) := by
  refine Ideal.mul_le.mpr fun x hx y hy => supported_mul hx hy ?_
  intro p q r h hp hq
  have := prod_length p q r h
  simp only [decide_eq_true_eq] at hp hq ⊢
  omega

private theorem degree_zero : (degree 0 : Ideal (A k)) = ⊤ := by
  ext x; simp [degree_mem]

private instance : (R : Ideal (A k)).IsTwoSided where
  mul_mem_of_left := by
    intro x y hx
    have h := degree_mul_le (k := k) 1 0
    exact h (Ideal.mul_mem_mul hx (show y ∈ (degree 0 : Ideal (A k)) by simp [degree_zero]))

private theorem rad_pow_le (n : ℕ) : (R : Ideal (A k)) ^ n ≤ degree n := by
  induction n with
  | zero => simp [degree_zero]
  | succ n ih =>
    rw [Submodule.pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (degree_mul_le n 1)

private theorem rad_pow_five : (R : Ideal (A k)) ^ 5 = ⊥ := by
  refine bot_unique ((rad_pow_le 5).trans ?_)
  intro x hx
  apply (Submodule.mem_bot (A k)).mpr
  ext p
  exact (degree_mem x).mp hx p (by cases p <;> decide)

private theorem mem_R (x : A k) : x ∈ (R : Ideal (A k)) ↔ x .u = 0 ∧ x .v = 0 := by
  rw [degree_mem]
  refine ⟨fun h => ⟨h .u (by decide), h .v (by decide)⟩, ?_⟩
  rintro ⟨hu, hv⟩ p hp
  cases p <;> first | exact hu | exact hv | contradiction

private theorem nilpotent_of_mem_R {x : A k} (hx : x ∈ (R : Ideal (A k))) : IsNilpotent x := by
  refine ⟨5, (Submodule.mem_bot (A k)).mp ?_⟩
  rw [← rad_pow_five (k := k)]
  exact Ideal.pow_mem_pow hx 5

/-- The maximal-left-ideal argument in mo-438166.R1.H2 extends to ideals of nilpotent elements. -/
private theorem R_le_jacobson : (R : Ideal (A k)) ≤ Ring.jacobson (A k) := by
  apply le_sInf
  intro L hL x hx
  by_contra hn
  have hlt : L < L ⊔ R := lt_of_le_of_ne le_sup_left (fun h => hn (h ▸ (le_sup_right : (R : Ideal (A k)) ≤ L ⊔ R) hx))
  have htop : L ⊔ R = ⊤ := hL.2 _ hlt
  obtain ⟨l, hl, y, hy, he⟩ := Submodule.mem_sup.mp (htop.symm ▸ (Submodule.mem_top :
    (1 : A k) ∈ (⊤ : Ideal (A k))))
  have hl' : l = 1 - y := eq_sub_iff_add_eq.mpr he
  exact hL.1 (Ideal.eq_top_of_isUnit_mem L hl (hl' ▸ (nilpotent_of_mem_R hy).isUnit_one_sub))

private def reverse : A k →ₗ[k] A k := onPaths (some ∘ rev)

@[simp] private theorem reverse_b (p : Path) : reverse (b p : A k) = b (rev p) := by
  simp [reverse, ob]

private theorem rev_rev (p : Path) : rev (rev p) = p := by cases p <;> rfl

private theorem reverse_reverse (x : A k) : reverse (reverse x) = x := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]
  | hb p => simp [rev_rev]

private theorem reverse_mul (x y : A k) : reverse (x * y) = reverse y * reverse x := by
  induction x using basis_induction generalizing y with
  | h0 => simp
  | ha x x' hx hx' => simp [hx, hx']
  | hs c x hx => simp [hx]
  | hb p =>
    induction y using basis_induction with
    | h0 => simp
    | ha y y' hy hy' => simp [hy, hy']
    | hs c y hy => simp [hy]
    | hb q =>
      simp only [b_mul_b, reverse_b, ← prod_rev]
      cases prod p q <;> simp [ob]

private theorem reverse_one : reverse (1 : A k) = 1 := by
  change reverse (b .u + b .v : A k) = b .u + b .v
  simp [rev]

private def duality : A k ≃ₐ[k] (A k)ᵐᵒᵖ where
  toFun x := MulOpposite.op (reverse x)
  invFun x := reverse x.unop
  left_inv := reverse_reverse
  right_inv x := by simp [reverse_reverse]
  map_add' x y := by simp
  map_mul' x y := by simp [reverse_mul, MulOpposite.op_mul]
  commutes' c := by
    change MulOpposite.op (reverse (c • (1 : A k))) = MulOpposite.op (c • 1)
    simp [reverse_one]

@[simp] private theorem ob_at (t : Option Path) (p : Path) :
    (ob t : A k) p = if t = some p then 1 else 0 := by cases t <;> simp [ob]

private theorem vertex_prod : ∀ i p q, prod p q = some (vertex i) ↔
    p = vertex i ∧ q = vertex i := by decide

private theorem vertex_mul_at (i : Bool) (x y : A k) :
    (x * y) (vertex i) = x (vertex i) * y (vertex i) := by
  induction x using basis_induction generalizing y with
  | h0 => simp
  | ha x x' hx hx' => simp [hx, hx', add_mul]
  | hs c x hx => simp [hx, mul_assoc]
  | hb p =>
    induction y using basis_induction with
    | h0 => simp
    | ha y y' hy hy' => simp [hy, hy', mul_add]
    | hs c y hy => simp [hy, mul_left_comm]
    | hb q =>
      simp only [b_mul_b, ob_at, vertex_prod, b_at]
      split_ifs <;> simp_all

private def vertexMap : A k →+* (Bool → k) where
  toFun x i := x (vertex i)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by funext i; cases i <;> simp [vertex, show (1 : A k) = b .u + b .v from rfl]
  map_mul' x y := funext fun i => vertex_mul_at i x y

private theorem vertexMap_surjective : Function.Surjective (vertexMap (k := k)) := by
  intro f
  refine ⟨f false • b .u + f true • b .v, ?_⟩
  funext i
  change (f false • b .u + f true • b .v : A k) (vertex i) = f i
  cases i <;> simp [vertex]

private theorem ker_vertexMap : RingHom.ker (vertexMap (k := k)) = R := by
  ext x
  rw [RingHom.mem_ker, mem_R]
  refine ⟨fun h => ⟨congrFun h false, congrFun h true⟩, ?_⟩
  rintro ⟨hu, hv⟩
  funext i
  cases i
  · exact hu
  · exact hv

private theorem primitive_vertex (i : Bool) : IsPrimitiveIdempotent (b (vertex i) : A k) := by
  refine ⟨?_, ?_, ?_⟩
  · cases i <;> simp [IsIdempotentElem, vertex, prod, src, ob]
  · intro h
    have := congrArg (fun x : A k => x (vertex i)) h
    simp at this
  · intro x y hx hy hxy hyx he
    have hxe : x * b (vertex i) = x := by rw [he, mul_add, hx.eq, hxy, add_zero]
    have hye : y * b (vertex i) = y := by rw [he, mul_add, hyx, hy.eq, zero_add]
    have hother (z : A k) (hz : z * b (vertex i) = z) : z (vertex (!i)) = 0 := by
      have h := congrArg (fun w : A k => w (vertex (!i))) hz
      rw [vertex_mul_at] at h
      cases i <;> simpa [vertex] using h.symm
    have hmem (z : A k) (hz : z * b (vertex i) = z) (hi : z (vertex i) = 0) :
        z ∈ (R : Ideal (A k)) := by
      rw [mem_R]
      have hn := hother z hz
      cases i
      · exact ⟨hi, hn⟩
      · exact ⟨hn, hi⟩
    have hz : x (vertex i) * y (vertex i) = 0 := by
      rw [← vertex_mul_at, hxy, Finsupp.zero_apply]
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (hx.eq_zero_of_isNilpotent (nilpotent_of_mem_R (hmem x hxe h)))
    · exact Or.inr (hy.eq_zero_of_isNilpotent (nilpotent_of_mem_R (hmem y hye h)))

private theorem simple_duality : HasSimplePreservingDuality k (A k) := by
  refine ⟨duality, 2, ![b .u, b .v], reverse_reverse, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact primitive_vertex false
    · exact primitive_vertex true
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | contradiction | simp [prod, src, ob]
  · rw [Fin.sum_univ_two]
    rfl
  · intro i
    fin_cases i <;> change MulOpposite.op (reverse (b _)) = MulOpposite.op (b _) <;> simp [rev]

private def loop : Bool → Path
  | false => .ab
  | true => .bc

private theorem loop_prod : ∀ i p q,
    ((prod p (loop i)).bind (prod · q)) = some (loop i) ↔ p = vertex i ∧ q = vertex i := by
  decide

private theorem loop_mul_at (i : Bool) (x y : A k) :
    (x * b (k := k) (loop i) * y : A k) (loop i) = x (vertex i) * y (vertex i) := by
  induction x using basis_induction generalizing y with
  | h0 => simp
  | ha x x' hx hx' => simp only [Finsupp.add_apply, hx, hx', add_mul]
  | hs c x hx => simp only [asmul_mul, Finsupp.smul_apply, hx, smul_eq_mul, mul_assoc]
  | hb p =>
    induction y using basis_induction with
    | h0 => simp
    | ha y y' hy hy' =>
      rw [amul_add, Finsupp.add_apply, hy, hy', Finsupp.add_apply, mul_add]
    | hs c y hy => rw [amul_smul, Finsupp.smul_apply, hy, Finsupp.smul_apply]; ring
    | hb q =>
      simp only [b_mul_b, ob_mul_b, ob_at, loop_prod, b_at]
      split_ifs <;> simp_all

/-- A nonzero idempotent ideal has a nonzero vertex coefficient, detected by the loop there. -/
private theorem nonzero_loop_sandwich (J : Ideal (A k)) (hJJ : J * J = J) (hJ : J ≠ ⊥) :
    ∃ (x : A k) (i : Bool), x ∈ J ∧ (b (loop i) : A k) ∈ (R : Ideal (A k)) ∧
      x * b (loop i) * x ≠ 0 := by
  have hnot : ¬J ≤ R := by
    intro h
    have hp : ∀ n : ℕ, J ^ (n + 1) = J := by
      intro n
      induction n with
      | zero => exact Submodule.pow_one _
      | succ n ih => rw [Submodule.pow_succ, ih, hJJ]
    have hle : J ≤ ⊥ := by
      rw [← hp 4, ← rad_pow_five]
      exact Ideal.pow_right_mono h 5
    exact hJ (bot_unique hle)
  obtain ⟨x, hx, hr⟩ := SetLike.not_le_iff_exists.mp hnot
  rw [mem_R] at hr
  have hi : ∃ i : Bool, x (vertex i) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hr ⟨hn false, hn true⟩
  obtain ⟨i, hi⟩ := hi
  refine ⟨x, i, hx, ?_, ?_⟩
  · cases i <;> simp [loop, mem_R]
  · intro he
    have h := congrArg (fun z : A k => z (loop i)) he
    rw [loop_mul_at, Finsupp.zero_apply] at h
    exact (mul_ne_zero hi hi) h

private theorem quotient_heredity_bot (I J : Ideal (A k)) [I.IsTwoSided] (hI : I = ⊥)
    (h : IsHeredityIdeal (Ideal.map (Ideal.Quotient.mk I) J)) : J = ⊥ := by
  subst I
  let f := Ideal.Quotient.mk (⊥ : Ideal (A k))
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hfi : Function.Injective f := fun _ _ he => congrArg (RingEquiv.quotientBot (A k)) he
  have hk : RingHom.ker f = ⊥ := Ideal.mk_ker
  have hJJ : J * J = J := by
    have hm : Ideal.map f (J * J) = Ideal.map f J * Ideal.map f J := by
      apply le_antisymm
      · apply Ideal.map_le_iff_le_comap.mpr
        exact Ideal.mul_le.mpr fun x hx y hy => by
          change f (x * y) ∈ Ideal.map f J * Ideal.map f J
          rw [map_mul]
          exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f hx) (Ideal.mem_map_of_mem f hy)
      · refine Ideal.mul_le.mpr fun x hx y hy => ?_
        obtain ⟨x', hx', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective f hf hx
        obtain ⟨y', hy', rfl⟩ := Ideal.mem_image_of_mem_map_of_surjective f hf hy
        rw [← map_mul]
        exact Ideal.mem_map_of_mem f (Ideal.mul_mem_mul hx' hy')
    have he : Ideal.map f (J * J) = Ideal.map f J := hm.trans h.2.1
    have hc := congrArg (Ideal.comap f) he
    simpa only [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, hk, sup_bot_eq] using hc
  by_contra hj
  obtain ⟨x, i, hx, hl, hne⟩ := nonzero_loop_sandwich J hJJ hj
  let : RingHomSurjective f := ⟨hf⟩
  have hl' : f (b (loop i)) ∈ Ring.jacobson _ := Ring.le_comap_jacobson f (R_le_jacobson hl)
  have hx' : f x ∈ Ideal.map f J := Ideal.mem_map_of_mem f hx
  have hm := Ideal.mul_mem_mul (Ideal.mul_mem_mul hx' hl') hx'
  have hm' : f x * f (b (loop i)) * f x ∈ (⊥ : Ideal (A k ⧸ (⊥ : Ideal (A k)))) := h.2.2.1 ▸ hm
  apply hne
  apply hfi
  rw [map_mul, map_mul, map_zero]
  exact (Submodule.mem_bot _).mp hm'

private theorem not_quasi_hereditary : ¬ IsQuasiHereditary (A k) := by
  rintro ⟨m, J, hJ, hfirst, hlast, _, hstep⟩
  have hall (i : Fin (m + 1)) : J i = ⊥ := by
    induction i using Fin.induction with
    | zero => exact hfirst
    | succ i ih =>
      let := hJ i.castSucc
      exact quotient_heredity_bot _ _ ih (hstep i)
  have htop : (⊤ : Ideal (A k)) = ⊥ := hlast.symm.trans (hall (Fin.last m))
  have hz : (b .u : A k) = 0 := (Submodule.mem_bot (A k)).mp (htop ▸ Submodule.mem_top)
  exact (primitive_vertex (k := k) false).2.1 hz

section ProjectiveDimension

variable {S : Type} [Ring S]

private abbrev PD (S : Type) [Ring S] (M : Type) [AddCommGroup M] [Module S M] (n : ℕ) :=
  HasProjectiveDimensionLE (ModuleCat.of S M) n

private theorem pd_up {M : Type} [AddCommGroup M] [Module S M] {m n : ℕ} (hmn : m ≤ n)
    (h : PD S M m) : PD S M n :=
  hasProjectiveDimensionLT_of_ge _ (m + 1) (n + 1) (by omega)

private theorem pd_equiv {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (e : M ≃ₗ[S] N) {n : ℕ} (h : PD S M n) : PD S N n :=
  hasProjectiveDimensionLT_of_iso e.toModuleIso (n + 1)

private theorem pd_retract {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    (i : M →ₗ[S] N) (r : N →ₗ[S] M) (hr : r.comp i = .id) {n : ℕ} (h : PD S N n) : PD S M n := by
  let rt : Retract (ModuleCat.of S M) (ModuleCat.of S N) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩
  exact rt.hasProjectiveDimensionLT (n + 1)

private theorem pd_prod {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]
    {n : ℕ} (hM : PD S M n) (hN : PD S N n) : PD S (M × N) n :=
  hasProjectiveDimensionLT_of_iso (ModuleCat.biprodIsoProd (ModuleCat.of S M) (ModuleCat.of S N)) (n + 1)

private theorem pd_projective (M : Type) [AddCommGroup M] [Module S M] [Module.Projective S M] (n : ℕ) :
    PD S M n :=
  pd_up (Nat.zero_le n) ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of S M)).mp inferInstance)

private def exactComplex {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module S L] [Module S M] [Module S N] (f : L →ₗ[S] M) (g : M →ₗ[S] N)
    (ex : Function.Exact f g) : ShortComplex (ModuleCat S) :=
  ShortComplex.moduleCatMk f g (LinearMap.ext fun x => (ex (f x)).2 ⟨x, rfl⟩)

private theorem exactComplex_shortExact {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module S L] [Module S M] [Module S N] (f : L →ₗ[S] M) (g : M →ₗ[S] N)
    (ex : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (exactComplex f g ex).ShortExact := ModuleCat.shortComplex_shortExact _ ex hf hg

private theorem pd_coker {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module S L] [Module S M] [Module S N] [Module.Projective S M]
    (f : L →ₗ[S] M) (g : M →ₗ[S] N) (ex : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g) {n : ℕ} (h : PD S L n) : PD S N (n + 1) := by
  exact ((exactComplex_shortExact f g ex hf hg).hasProjectiveDimensionLT_X₃_iff n
    (show Projective (ModuleCat.of S M) from inferInstance)).2 h

private theorem pd_extension {L M N : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module S L] [Module S M] [Module S N] (f : L →ₗ[S] M) (g : M →ₗ[S] N)
    (ex : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    {n : ℕ} (hL : PD S L n) (hN : PD S N n) : PD S M n :=
  (exactComplex_shortExact f g ex hf hg).hasProjectiveDimensionLT_X₂ (n + 1) hL hN

private theorem exact_finsupp (ι : Type) {L M N : Type}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N] [Module S L] [Module S M] [Module S N]
    (f : L →ₗ[S] M) (g : M →ₗ[S] N) (ex : Function.Exact f g) (hf : Function.Injective f) :
    Function.Exact (Finsupp.mapRange.linearMap (α := ι) f) (Finsupp.mapRange.linearMap (α := ι) g) := by
  rw [LinearMap.exact_iff, Finsupp.ker_mapRange, Finsupp.range_mapRange_linearMap f
    (LinearMap.ker_eq_bot.mpr hf), (LinearMap.exact_iff.mp ex)]

private theorem pd_finsupp (ι : Type) (n : ℕ) (M : ModuleCat S) (h : HasProjectiveDimensionLE M n) :
    PD S (ι →₀ M) n := by
  classical
  have projective_finsupp (N : ModuleCat S) [Module.Projective S N] : Module.Projective S (ι →₀ N) :=
    Module.Projective.of_equiv (finsuppLequivDFinsupp S).symm
  induction n generalizing M with
  | zero =>
    let : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr h
    let : Module.Projective S (ι →₀ M) := projective_finsupp M
    exact pd_projective _ 0
  | succ n ih =>
    let C := M.projectiveShortComplex
    have H : C.ShortExact := M.shortExact_projectiveShortComplex
    have hker : HasProjectiveDimensionLE C.X₁ n :=
      (H.hasProjectiveDimensionLT_X₃_iff n (inferInstanceAs (Projective M.projectiveShortComplex.X₂))).mp h
    have ex : Function.Exact C.f.hom C.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp H.exact
    let : Module.Projective S (ι →₀ C.X₂) := projective_finsupp M.projectiveShortComplex.X₂
    exact pd_coker _ _ (exact_finsupp ι C.f.hom C.g.hom ex H.moduleCat_injective_f)
      (Finsupp.mapRange_injective _ (map_zero _) H.moduleCat_injective_f)
      (Finsupp.mapRange_surjective _ (map_zero _) H.moduleCat_surjective_g) (ih C.X₁ hker)

end ProjectiveDimension


private def endMask (s : Finset (Fin 4)) (p : Path) : Bool :=
  (lastArrow p).elim false fun i => decide (i ∈ s)

private theorem endMask_true (s : Finset (Fin 4)) (p : Path) :
    endMask s p = true ↔ ∃ j ∈ s, lastArrow p = some j := by
  cases h : lastArrow p <;> simp [endMask, h, eq_comm]

private theorem endMask_union (s t : Finset (Fin 4)) (p : Path) :
    endMask (s ∪ t) p = (endMask s p || endMask t p) := by
  cases h : lastArrow p <;> simp [endMask, h, Finset.mem_union]

private def tails (s : Finset (Fin 4)) : Ideal (A k) :=
  block (endMask s) (by
    intro p q r hp hq
    obtain ⟨i, hi, hqi⟩ := (endMask_true s q).mp hq
    exact (endMask_true s r).mpr ⟨i, hi, prod_lastArrow p q r i hp hqi⟩)

private theorem tails_mono {s t : Finset (Fin 4)} (h : s ⊆ t) : (tails s : Ideal (A k)) ≤ tails t := by
  intro x hx p hp
  apply hx p
  cases he : endMask s p with
  | false => rfl
  | true =>
    obtain ⟨i, hi, hi'⟩ := (endMask_true s p).mp he
    exact Bool.noConfusion (hp.symm.trans ((endMask_true t p).mpr ⟨i, h hi, hi'⟩))

private theorem R_eq_tails : (R : Ideal (A k)) = tails Finset.univ := by
  have hm : (fun p => decide (1 ≤ length p)) = endMask Finset.univ := by
    funext p
    cases p <;> decide
  unfold R degree tails
  congr

private theorem endMask_disjoint {s t : Finset (Fin 4)} (h : Disjoint s t) (p : Path)
    (hp : endMask s p = true) : endMask t p = false := by
  cases hq : endMask t p with
  | false => rfl
  | true =>
    obtain ⟨i, hi, hi'⟩ := (endMask_true s p).mp hp
    obtain ⟨j, hj, hj'⟩ := (endMask_true t p).mp hq
    have hij := Option.some.inj (hi'.symm.trans hj')
    exact (Finset.disjoint_left.mp h hi (hij ▸ hj)).elim

private def sumTails (s t : Finset (Fin 4)) :
    (↥(tails (k := k) s) × ↥(tails (k := k) t)) →ₗ[A k] (tails (s ∪ t) : Ideal (A k)) :=
  (((tails s : Ideal (A k)).subtype).coprod ((tails t : Ideal (A k)).subtype)).codRestrict _
    (fun x => (tails (s ∪ t) : Ideal (A k)).add_mem
      (tails_mono Finset.subset_union_left x.1.property) (tails_mono Finset.subset_union_right x.2.property))

private theorem sumTails_at {s t : Finset (Fin 4)}
    (x : ↥(tails (k := k) s) × ↥(tails (k := k) t)) (p : Path) :
    (sumTails s t x : A k) p = (x.1 : A k) p + (x.2 : A k) p := rfl

private def tailsUnionEquiv (s t : Finset (Fin 4)) (h : Disjoint s t) :
    (↥(tails (k := k) s) × ↥(tails (k := k) t)) ≃ₗ[A k] (tails (s ∪ t) : Ideal (A k)) := by
  refine LinearEquiv.ofBijective (sumTails s t) ⟨?_, ?_⟩
  · have hk (x : ↥(tails (k := k) s) × ↥(tails (k := k) t)) (hx : sumTails s t x = 0) : x = 0 := by
      have hp (p : Path) : (x.1 : A k) p + (x.2 : A k) p = 0 := by
        have he := congrArg (fun z : ↥(tails (k := k) (s ∪ t)) => (z : A k) p) hx
        simpa only [sumTails_at, Submodule.coe_zero, Finsupp.zero_apply] using he
      apply Prod.ext
      · apply Subtype.ext
        ext p
        change (x.1 : A k) p = 0
        cases hs : endMask s p with
        | false => exact x.1.property p hs
        | true => simpa [x.2.property p (endMask_disjoint h p hs)] using hp p
      · apply Subtype.ext
        ext p
        change (x.2 : A k) p = 0
        cases ht : endMask t p with
        | false => exact x.2.property p ht
        | true => simpa [x.1.property p (endMask_disjoint h.symm p ht)] using hp p
    intro x y he
    apply sub_eq_zero.mp
    apply hk
    rw [map_sub, he, sub_self]
  · intro x
    have hcut (r : Finset (Fin 4)) : cut (endMask r) (x : A k) ∈ (tails r : Ideal (A k)) := by
      intro p hp
      simp [hp]
    refine ⟨(⟨cut (endMask s) x, hcut s⟩, ⟨cut (endMask t) x, hcut t⟩), ?_⟩
    apply Subtype.ext
    ext p
    rw [sumTails_at]
    change cut (endMask s) (x : A k) p + cut (endMask t) (x : A k) p = (x : A k) p
    cases hs : endMask s p with
    | true => simp [hs, endMask_disjoint h p hs]
    | false =>
      cases ht : endMask t p with
      | true => simp [hs, ht]
      | false =>
        have hz := x.property p (by simp [endMask_union, hs, ht])
        simp [hs, ht, hz]

private theorem pd_tails (s : Finset (Fin 4)) (n : ℕ)
    (h : ∀ i ∈ s, PD (A k) (tails {i} : Ideal (A k)) n) : PD (A k) (tails s : Ideal (A k)) n := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : Subsingleton (tails ∅ : Ideal (A k)) := by
      refine ⟨fun x y => ?_⟩
      apply Subtype.ext
      ext p
      have hp : endMask ∅ p = false := by cases he : lastArrow p <;> simp [endMask, he]
      exact (x.property p hp).trans (y.property p hp).symm
    let : Module.Projective (A k) (tails ∅ : Ideal (A k)) :=
      Module.Projective.of_split (0 : (tails ∅ : Ideal (A k)) →ₗ[A k] A k) 0 (Subsingleton.elim _ _)
    exact pd_projective _ n
  | @insert i t hi ih =>
    have he : insert i t = {i} ∪ t := by ext j; simp
    rw [he]
    exact pd_equiv (tailsUnionEquiv {i} t (by simpa using hi))
      (pd_prod (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

private def vMask (i : Bool) (p : Path) : Bool := decide (dst p = i)

private def vertexBlock (i : Bool) : Ideal (A k) :=
  block (vMask i) (by intro p q r h hq; simpa [vMask, prod_dst p q r h] using hq)

private theorem right_onPaths (q : Path) (x : A k) : x * b q = onPaths (prod · q) x := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]
  | hb p => simp

private theorem prod_vertex : ∀ p i, prod p (vertex i) = if vMask i p then some p else none := by
  decide

private theorem right_vertex (i : Bool) (x : A k) : x * b (vertex i) = cut (vMask i) x := by
  rw [right_onPaths]
  unfold cut
  simp only [prod_vertex]

private def rightLinear (p : Path) : A k →ₗ[A k] A k where
  toFun x := x * b p
  map_add' := fun _ _ => add_mul _ _ _
  map_smul' c x := by
    rw [RingHom.id_apply, smul_eq_mul, smul_eq_mul]
    exact amul_assoc c x (b (k := k) p)

private def vertexProj (i : Bool) : A k →ₗ[A k] (vertexBlock i : Ideal (A k)) :=
  (rightLinear (vertex i)).codRestrict _ (fun x => by
    intro p hp
    change (x * b (vertex i) : A k) p = 0
    simp [right_vertex, hp])

private instance (i : Bool) : Module.Projective (A k) (vertexBlock i : Ideal (A k)) := by
  apply Module.Projective.of_split (vertexBlock i : Ideal (A k)).subtype (vertexProj i)
  ext x : 1
  apply Subtype.ext
  change (x : A k) * b (vertex i) = (x : A k)
  rw [right_vertex]
  exact cut_eq_self x.property

/-- Erase the final arrow when it is the specified one. -/
private def erase : Fin 4 → Path → Option Path
  | 0, .a => some .u
  | 1, .b => some .v
  | 1, .ab => some .a
  | 2, .c => some .u
  | 2, .bc => some .b
  | 2, .abc => some .ab
  | 3, .d => some .v
  | 3, .ad => some .a
  | 3, .cd => some .c
  | 3, .bcd => some .bc
  | 3, .abcd => some .abc
  | _, _ => none

private def appendable (i : Fin 4) (p : Path) : Bool := (prod p (arrow i)).isSome

private theorem erase_append : ∀ i p, (prod p (arrow i)).bind (erase i) =
    if appendable i p then some p else none := by decide

private theorem append_erase : ∀ i p, (erase i p).bind (prod · (arrow i)) =
    if endMask {i} p then some p else none := by decide

private theorem append_cut_path : ∀ i p,
    (if appendable i p then some p else none).bind (prod · (arrow i)) = prod p (arrow i) := by decide

private theorem vertex_arrow : ∀ i, prod (vertex (src (arrow i))) (arrow i) = some (arrow i) := by
  decide

private theorem onPaths_comp (f g : Path → Option Path) (x : A k) :
    onPaths g (onPaths f x) = onPaths (fun p => (f p).bind g) x := by
  induction x using basis_induction with
  | h0 => simp
  | ha x y hx hy => simp [hx, hy]
  | hs c x hx => simp [hx]
  | hb p => cases h : f p <;> simp [h, ob]

private theorem erase_append_linear (i : Fin 4) (x : A k) :
    onPaths (erase i) (x * b (arrow i)) = cut (appendable i) x := by
  rw [right_onPaths, onPaths_comp]
  simp only [erase_append, cut]

private theorem append_erase_linear (i : Fin 4) (x : A k) :
    onPaths (erase i) x * b (arrow i) = cut (endMask {i}) x := by
  rw [right_onPaths, onPaths_comp]
  simp only [append_erase, cut]

private theorem append_cut_linear (i : Fin 4) (x : A k) :
    cut (appendable i) x * b (arrow i) = x * b (arrow i) := by
  rw [right_onPaths, cut, onPaths_comp, right_onPaths]
  simp only [append_cut_path]

private theorem append_in_tails (i : Fin 4) (x : A k) :
    x * b (arrow i) ∈ (tails {i} : Ideal (A k)) := by
  apply supported_mul (s := fun _ => true) (t := fun p => decide (p = arrow i))
  · intro p hp; contradiction
  · intro p hp
    have hp' : p ≠ arrow i := by simpa using hp
    simp [Ne.symm hp']
  · intro p q r hp _ hq
    have hq' : q = arrow i := by simpa using hq
    subst q
    exact (endMask_true {i} r).mpr ⟨i, Finset.mem_singleton_self _,
      prod_lastArrow p (arrow i) r i hp (by fin_cases i <;> rfl)⟩

private def appendMap (i : Fin 4) :
    (vertexBlock (src (arrow i)) : Ideal (A k)) →ₗ[A k] (tails {i} : Ideal (A k)) where
  toFun x := ⟨(x : A k) * b (k := k) (arrow i), append_in_tails (k := k) i (x : A k)⟩
  map_add' x y := Subtype.ext (add_mul (x : A k) (y : A k) (b (k := k) (arrow i)))
  map_smul' c x := Subtype.ext ((rightLinear (k := k) (arrow i)).map_smul' c (x : A k))

private theorem appendMap_surj (i : Fin 4) : Function.Surjective (appendMap (k := k) i) := by
  intro x
  refine ⟨vertexProj (src (arrow i)) (onPaths (erase i) (x : A k)), ?_⟩
  apply Subtype.ext
  change (onPaths (erase i) (x : A k) * b (vertex (src (arrow i)))) * b (arrow i) = (x : A k)
  rw [amul_assoc, b_mul_b, vertex_arrow]
  change onPaths (erase i) (x : A k) * b (arrow i) = (x : A k)
  rw [append_erase_linear]
  exact cut_eq_self x.property

private def relations (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun j => i < j ∧ dst (arrow j) = src (arrow i)

private theorem relations_mask : ∀ i p,
    endMask (relations i) p = (vMask (src (arrow i)) p && !appendable i p) := by decide

private theorem relations_le (i : Fin 4) :
    (tails (relations i) : Ideal (A k)) ≤ vertexBlock (src (arrow i)) := by
  intro x hx p hp
  exact hx p (by simp [relations_mask, hp])

private theorem appendMap_exact (i : Fin 4) : Function.Exact
    (Submodule.inclusion (relations_le (k := k) i)) (appendMap i) := by
  intro x
  have he : appendMap i x = 0 ↔ (x : A k) * b (arrow i) = 0 := Subtype.ext_iff
  rw [he]
  constructor
  · intro hx
    have hcut : cut (appendable i) (x : A k) = 0 := by rw [← erase_append_linear, hx, map_zero]
    have hs : (x : A k) ∈ (tails (relations i) : Ideal (A k)) := by
      intro p hp
      rw [relations_mask] at hp
      cases hd : vMask (src (arrow i)) p with
      | false => exact x.property p hd
      | true =>
        have ha : appendable i p = true := by simpa [hd] using hp
        have hz := congrArg (fun z : A k => z p) hcut
        simpa [ha] using hz
    exact ⟨⟨x, hs⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    change (y : A k) * b (arrow i) = 0
    rw [← append_cut_linear]
    suffices h : cut (appendable i) (y : A k) = 0 by rw [h, azero_mul]
    ext p
    cases ha : appendable i p with
    | false => simp [ha]
    | true =>
      have hp : endMask (relations i) p = false := by simp [relations_mask, ha]
      simpa [ha] using y.property p hp

/-- Appending an arrow gives a projective presentation whose kernel uses only larger last arrows. -/
private theorem pd_tail (n : ℕ) (i : Fin 4) (h : 4 - i.val ≤ n) :
    PD (A k) (tails {i} : Ideal (A k)) n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    apply pd_coker _ _ (appendMap_exact i) (Submodule.inclusion_injective _) (appendMap_surj i)
    apply pd_tails
    intro j hj
    have hij : i < j := ((Finset.mem_filter.mp hj).2).1
    exact ih j (by have := Fin.lt_def.mp hij; omega)

private theorem pd_R : PD (A k) (R : Ideal (A k)) 4 := by
  rw [R_eq_tails]
  exact pd_tails _ 4 fun i _ => pd_tail 4 i (Nat.sub_le _ _)


private abbrev Q (k : Type) [Field k] := A k ⧸ (R : Ideal (A k))

private theorem pd_Q : PD (A k) (Q k) 5 :=
  pd_coker (R : Ideal (A k)).subtype (R : Ideal (A k)).mkQ
    (LinearMap.exact_subtype_mkQ _) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _) pd_R

private theorem semisimple_Q : IsSemisimpleRing (Q k) := by
  let e : Q k ≃+* (Bool → k) :=
    (Ideal.quotEquivOfEq (ker_vertexMap (k := k)).symm).trans
      ((vertexMap (k := k)).quotientKerEquivOfSurjective vertexMap_surjective)
  exact e.symm.toRingHom.isSemisimpleRing_of_surjective e.symm.surjective

private theorem pd_of_annihilated (M : Type) [AddCommGroup M] [Module (A k) M]
    (h : Module.IsTorsionBySet (A k) M ((R : Ideal (A k)) : Set (A k))) : PD (A k) M 5 := by
  let : IsSemisimpleRing (Q k) := semisimple_Q
  let : Module (Q k) M := h.module
  let : IsScalarTower (A k) (Q k) M := h.isScalarTower
  let f : (M →₀ Q k) →ₗ[Q k] M := Finsupp.linearCombination (Q k) id
  obtain ⟨g, hg⟩ := IsSemisimpleModule.lifting_property f
    (Finsupp.linearCombination_id_surjective (Q k) M) (LinearMap.id : M →ₗ[Q k] M)
  apply pd_retract (g.restrictScalars (A k)) (f.restrictScalars (A k)) ?_
    (pd_finsupp M 5 (ModuleCat.of (A k) (Q k)) pd_Q)
  ext x : 1
  exact LinearMap.congr_fun hg x

private def layer (M : Type) [AddCommGroup M] [Module (A k) M] (n : ℕ) : Submodule (A k) M :=
  (R : Ideal (A k)) ^ n • ⊤

private theorem layer_succ_le (M : Type) [AddCommGroup M] [Module (A k) M] (n : ℕ) :
    layer (k := k) M (n + 1) ≤ layer (k := k) M n :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))

private theorem layer_step (M : Type) [AddCommGroup M] [Module (A k) M] (n : ℕ)
    (h : PD (A k) (layer (k := k) M (n + 1)) 5) : PD (A k) (layer (k := k) M n) 5 := by
  let f := Submodule.inclusion (layer_succ_le (k := k) M n)
  let U := LinearMap.range f
  refine pd_extension f U.mkQ (LinearMap.exact_map_mkQ_range f)
    (Submodule.inclusion_injective _) U.mkQ_surjective h ?_
  apply pd_of_annihilated
  apply (Module.isTorsionBySet_quotient_iff U _).mpr
  intro x r hr
  change ∃ v, f v = r • x
  refine ⟨⟨r • (x : M), ?_⟩, rfl⟩
  change r • (x : M) ∈ (R : Ideal (A k)) ^ (n + 1) • (⊤ : Submodule (A k) M)
  rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul]
  exact Submodule.smul_mem_smul hr x.property

/-- The filtration by powers of the positive-length ideal has quotients over the semisimple ring. -/
private theorem finite_gldim : HasFiniteGlobalDimension (A k) := by
  refine ⟨5, fun M => ?_⟩
  have he : layer (k := k) M 5 = ⊥ := by simp [layer, rad_pow_five]
  have hz : Subsingleton (layer (k := k) M 5) := he ▸ inferInstanceAs (Subsingleton (⊥ : Submodule (A k) M))
  let : Module.Projective (A k) (layer (k := k) M 5) :=
    Module.Projective.of_split (0 : layer (k := k) M 5 →ₗ[A k] A k) 0 (Subsingleton.elim _ _)
  have h5 : PD (A k) (layer (k := k) M 5) 5 := pd_projective _ _
  have h0 := layer_step (k := k) M 0 (layer_step (k := k) M 1 (layer_step (k := k) M 2 (layer_step (k := k) M 3 (layer_step (k := k) M 4 h5))))
  have ht : layer (k := k) M 0 = ⊤ := by simp [layer, Submodule.pow_zero]
  rw [ht] at h0
  exact pd_equiv Submodule.topEquiv h0

private theorem witness (k : Type) [Field k] :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra k B), Module.Finite k B ∧
      HasSimplePreservingDuality k B ∧ HasFiniteGlobalDimension B ∧ ¬ IsQuasiHereditary B :=
  ⟨A k, inferInstance, inferInstance, inferInstance, simple_duality, finite_gldim, not_quasi_hereditary⟩

end
end OMA.Mo366955

theorem OMA.solution : type_of% @OMA.S_mo_366955.main := OMA.Mo366955.witness

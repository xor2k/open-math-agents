import OMAStatements.S_mo_279254
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Algebra.MvPolynomial.Cardinal

namespace CremonaProof

open OMA.S_mo_279254 MvPolynomial
noncomputable section

variable {k : Type*} [Field k] {d : ℕ}

abbrev P (k : Type*) [Field k] (d : ℕ) := MvPolynomial (Fin d) k
abbrev F (k : Type*) [Field k] (d : ℕ) := FractionRing (P k d)
abbrev inc (k : Type*) [Field k] (d : ℕ) := IsScalarTower.toAlgHom k (P k d) (F k d)

lemma inc_inj : Function.Injective (inc k d) :=
  IsFractionRing.injective (P k d) (F k d)

lemma nz (i : Fin d) : coordGen k i ≠ 0 :=
  (map_ne_zero_iff (inc k d) inc_inj).mpr (X_ne_zero i)

lemma pow_ne (i : Fin d) {m : ℕ} (hm : m ≠ 0) : coordGen k i ^ m ≠ 1 := by
  intro h
  have hp : (X i : P k d) ^ m = 1 := inc_inj (by
    rw [map_pow, map_one]
    exact h)
  have he := congrArg (eval (0 : Fin d → k)) hp
  simp [hm] at he

lemma hom_ext {f g : F k d →ₐ[k] F k d}
    (h : ∀ i, f (coordGen k i) = g (coordGen k i)) : f = g := by
  have he : f.comp (inc k d) = g.comp (inc k d) := MvPolynomial.algHom_ext h
  have hr : f.toRingHom = g.toRingHom :=
    IsFractionRing.ringHom_ext (A := P k d) (fun p => AlgHom.congr_fun he p)
  exact AlgHom.ext fun x => RingHom.congr_fun hr x

lemma aut_ext {f g : CremonaGroup k d}
    (h : ∀ i, f (coordGen k i) = g (coordGen k i)) : f = g :=
  AlgEquiv.ext fun x => AlgHom.congr_fun (hom_ext (f := f.toAlgHom) (g := g.toAlgHom) h) x

-- The same fraction a / b gives u in the original coordinates and v at z.
def Represents (z : Fin d → F k d) (u v : F k d) : Prop :=
  ∃ a b : P k d, aeval z b ≠ 0 ∧ u * inc k d b = inc k d a ∧ v * aeval z b = aeval z a

def Undo (y z : Fin d → F k d) : Prop :=
  ∀ i, Represents z (y i) (coordGen k i)

variable {y z : Fin d → F k d}

-- Clearing denominators transfers a polynomial relation at y back to the generators.
lemma regular (h : Undo y z) : Function.Injective (aeval y : P k d →ₐ[k] F k d) := by
  have aux (p : P k d) : Represents z (aeval y p) (inc k d p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      refine ⟨C c, 1, by simp, ?_, ?_⟩ <;>
        simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq =>
      obtain ⟨a,b,hb,h₁,h₂⟩ := hp
      obtain ⟨c,e,he,h₃,h₄⟩ := hq
      refine ⟨a * e + c * b, b * e, by rw [map_mul]; exact mul_ne_zero hb he, ?_, ?_⟩
      · simp only [map_add, map_mul, ← h₁, ← h₃]
        ring
      · simp only [map_add, map_mul, ← h₂, ← h₄]
        ring
    | mul_X p i hp =>
      obtain ⟨a,b,hb,h₁,h₂⟩ := hp
      obtain ⟨c,e,he,h₃,h₄⟩ := h i
      refine ⟨a * c, b * e, by rw [map_mul]; exact mul_ne_zero hb he, ?_, ?_⟩
      · simp only [map_mul, aeval_X, ← h₁, ← h₃]
        ring
      · change inc k d (X i) * aeval z e = aeval z c at h₄
        simp only [map_mul, ← h₂, ← h₄]
        ring
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨a,b,hb,h₁,h₂⟩ := aux p
  have ha : a = 0 := inc_inj (by rw [← h₁, hp, zero_mul, map_zero])
  rw [ha, map_zero] at h₂
  exact inc_inj ((mul_eq_zero.mp h₂).resolve_right hb |>.trans (map_zero _).symm)

def substHom (h : Undo y z) : F k d →ₐ[k] F k d :=
  IsFractionRing.liftAlgHom (regular h)

lemma subst_inc (h : Undo y z) (p : P k d) : substHom h (inc k d p) = aeval y p := by
  unfold substHom IsFractionRing.liftAlgHom IsLocalization.liftAlgHom
  exact IsLocalization.lift_eq _ p

lemma subst_X (h : Undo y z) (i : Fin d) : substHom h (coordGen k i) = y i :=
  (subst_inc h (X i)).trans (aeval_X _ _)

lemma cancel (h : Undo y z) (g : Undo z y) :
    (substHom g).comp (substHom h) = AlgHom.id k _ := by
  apply hom_ext
  intro i
  change substHom g (substHom h (coordGen k i)) = coordGen k i
  obtain ⟨a,b,hb,he,hf⟩ := h i
  apply mul_right_cancel₀ hb
  rw [subst_X, hf, ← subst_inc g b, ← map_mul, he, subst_inc]

def auto (h : Undo y z) (g : Undo z y) : CremonaGroup k d :=
  AlgEquiv.ofAlgHom (substHom h) (substHom g) (cancel g h) (cancel h g)

lemma auto_X (h : Undo y z) (g : Undo z y) (i : Fin d) :
    auto h g (coordGen k i) = y i := subst_X h i

lemma inc_X (i : Fin d) : inc k d (X i) = coordGen k i := rfl

lemma inversion (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ∃ σ : CremonaGroup k d, σ ≠ 1 ∧ σ * σ = 1 ∧
      ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹ := by
  let v : Fin d → F k d := fun i => (coordGen k i)⁻¹
  have h : Undo v v := by
    intro i
    refine ⟨1, X i, ?_, ?_, ?_⟩ <;> simp [v, inc_X]
  let σ := auto h h
  have hs : ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹ := auto_X h h
  refine ⟨σ, ?_, ?_, hs⟩
  · intro he
    let i : Fin d := ⟨0, hd⟩
    have hi := hs i
    rw [he] at hi
    change coordGen k i = (coordGen k i)⁻¹ at hi
    apply pow_ne (k := k) i (m := 2) (by decide)
    rw [sq]
    exact (congrArg (· * coordGen k i) hi).trans (inv_mul_cancel₀ (nz i))
  · apply aut_ext
    intro i
    change σ (σ (coordGen k i)) = coordGen k i
    rw [hs, map_inv₀, hs, inv_inv]

lemma shear (k : Type*) [Field k] (i j : Fin d) (hji : j ≠ i) :
    ∃ α : CremonaGroup k d, α (coordGen k i) = coordGen k i * coordGen k j ∧
      α (coordGen k j) = coordGen k j := by
  let u := fun l => if l = i then coordGen k i * coordGen k j else coordGen k l
  let v := fun l => if l = i then coordGen k i / coordGen k j else coordGen k l
  have h : Undo u v := by
    intro l
    by_cases hl : l = i
    · subst l
      refine ⟨X i * X j, 1, ?_, ?_, ?_⟩ <;> simp [u, v, hji]
    · refine ⟨X l, 1, ?_, ?_, ?_⟩ <;> simp [inc_X, u, v, hl]
  have g : Undo v u := by
    intro l
    by_cases hl : l = i
    · subst l
      refine ⟨X i, X j, ?_, ?_, ?_⟩ <;> simp [inc_X, u, v, hji]
    · refine ⟨X l, 1, ?_, ?_, ?_⟩ <;> simp [inc_X, u, v, hl]
  exact ⟨auto h g, by simp [auto_X, u], by simp [auto_X, u, hji]⟩

lemma shears (k : Type*) [Field k] (i j : Fin d) (hji : j ≠ i) :
    ∃ α β : CremonaGroup k d, (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α := by
  obtain ⟨α, ha, ha'⟩ := shear k i j hji
  obtain ⟨β, hb, hb'⟩ := shear k j i hji.symm
  refine ⟨α, β, ?_, ?_⟩
  · intro m hm he
    have hp (n : ℕ) : (α ^ n) (coordGen k i) = coordGen k i * coordGen k j ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change α ((α ^ n) (coordGen k i)) = _
        rw [ih, map_mul, map_pow, ha, ha', mul_assoc, ← pow_succ']
    have hx := hp m
    rw [he] at hx
    apply pow_ne (k := k) j hm
    apply mul_left_cancel₀ (nz (k := k) i)
    rw [mul_one]
    exact hx.symm
  · intro he
    have hx := DFunLike.congr_fun he (coordGen k i)
    change α (β (coordGen k i)) = β (α (coordGen k i)) at hx
    rw [hb', ha, map_mul, hb', hb, ← mul_assoc] at hx
    have heq : coordGen k i = 1 :=
      mul_left_cancel₀ (mul_ne_zero (nz i) (nz j)) (hx.symm.trans (mul_one _).symm)
    exact pow_ne (k := k) i (m := 1) (by decide) (by rw [pow_one, heq])

def shift (i : Fin d) (t : F k d) (l : Fin d) :=
  if l = i then coordGen k i + t else coordGen k l

lemma translations {A : Type*} [AddCommGroup A] (i : Fin d) (q : A →+ P k d)
    (hq : Function.Injective q)
    (fix : ∀ (t : F k d) (a : A), aeval (shift i t) (q a) = inc k d (q a)) :
    ∃ φ : Multiplicative A →* CremonaGroup k d, Function.Injective φ := by
  let v (a : A) := shift i (inc k d (q a))
  have undo (a : A) : Undo (v a) (v (-a)) := by
    intro l
    by_cases hl : l = i
    · subst l
      refine ⟨X i + q a, 1, by simp, ?_, ?_⟩
      · simp [v, shift]
      · rw [map_one, mul_one, map_add, aeval_X, fix]
        simp [v, shift]
    · refine ⟨X l, 1, ?_, ?_, ?_⟩ <;> simp [v, shift, hl, inc_X]
  have rev (a : A) : Undo (v (-a)) (v a) := by simpa using undo (-a)
  let T (a : A) := auto (undo a) (rev a)
  have tx (a : A) (l : Fin d) : T a (coordGen k l) = v a l := auto_X _ _ _
  have tq (a b : A) : T a (inc k d (q b)) = inc k d (q b) :=
    (subst_inc (undo a) (q b)).trans (fix _ b)
  let φ : Multiplicative A →* CremonaGroup k d :=
    { toFun := fun a => T a.toAdd
      map_one' := by
        apply aut_ext
        intro l
        change T 0 (coordGen k l) = coordGen k l
        rw [tx]
        by_cases hl : l = i <;> simp [v, shift, hl]
      map_mul' := by
        intro a b
        apply aut_ext
        intro l
        change T (a.toAdd + b.toAdd) (coordGen k l) =
          T a.toAdd (T b.toAdd (coordGen k l))
        rw [tx, tx]
        by_cases hl : l = i
        · subst l
          simp only [v, shift, if_true, map_add, tx, tq, add_assoc]
        · simp [v, shift, hl, tx] }
  refine ⟨φ, ?_⟩
  intro a b hab
  have he : T a.toAdd (coordGen k i) = T b.toAdd (coordGen k i) :=
    DFunLike.congr_fun hab _
  rw [tx, tx] at he
  simp only [v, shift, if_true, add_right_inj] at he
  exact Multiplicative.toAdd.injective (hq (inc_inj he))

lemma poly_trans (k : Type*) [Field k] (i j : Fin d) (hji : j ≠ i) :
    ∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d, Function.Injective φ := by
  let q : Polynomial k →ₐ[k] P k d := Polynomial.aeval (X j)
  refine translations i q.toLinearMap.toAddMonoidHom ?_ ?_
  · change Function.Injective q
    let r : P k d →ₐ[k] Polynomial k := aeval (fun _ => Polynomial.X)
    have h : r.comp q = AlgHom.id k _ := by
      apply Polynomial.algHom_ext
      simp [r, q]
    intro a b hab
    have e : (r.comp q) a = (r.comp q) b := congrArg r hab
    rw [h] at e
    exact e
  · intro t a
    have h : (aeval (shift i t)).comp q = (inc k d).comp q := by
      apply Polynomial.algHom_ext
      simp [q, shift, hji]
    exact AlgHom.congr_fun h a

lemma constants (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ∃ ι : k → CremonaGroup k d, Function.Injective ι := by
  let i : Fin d := ⟨0, hd⟩
  obtain ⟨φ, hφ⟩ := translations i (C : k →+* P k d).toAddMonoidHom
    (C_injective (Fin d) k) (by
      intro t a
      change aeval (shift i t) (C a) = inc k d (C a)
      simp [← MvPolynomial.algebraMap_eq])
  exact ⟨fun a => φ (Multiplicative.ofAdd a), hφ.comp Multiplicative.ofAdd.injective⟩

lemma countable_aut (k : Type*) [Field k] (d : ℕ) [Countable k] :
    Countable (CremonaGroup k d) := by
  have : Countable (F k d) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_fractionRing]
    refine MvPolynomial.cardinalMk_le_max_lift.trans ?_
    simp [Cardinal.mk_le_aleph0]
  exact Function.Injective.countable (f := fun σ : CremonaGroup k d => fun i => σ (coordGen k i))
    (fun _ _ h => aut_ext (congrFun h))

lemma orders (φ : Multiplicative (Polynomial k) →* CremonaGroup k d)
    (hφ : Function.Injective φ) :
    (∀ p : ℕ, CharP k p → ∀ f : Multiplicative (Polynomial k), φ f ^ p = 1) ∧
    (CharZero k →
      ∀ f : Multiplicative (Polynomial k), f ≠ 1 → ∀ m : ℕ, m ≠ 0 → φ f ^ m ≠ 1) := by
  constructor
  · intro p hp f
    have hfp : f ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
      have hp0 : (p : Polynomial k) = 0 := by
        rw [← Polynomial.C_eq_natCast, (CharP.cast_eq_zero_iff k p p).mpr dvd_rfl, map_zero]
      rw [hp0, zero_mul]
    rw [← map_pow, hfp, map_one]
  · intro hk f hf m hm he
    rw [← map_pow] at he
    have hfm : f ^ m = 1 := hφ (he.trans (map_one φ).symm)
    have hadd : m • f.toAdd = 0 := by simpa using congrArg Multiplicative.toAdd hfm
    rw [nsmul_eq_mul] at hadd
    have hm0 : (m : Polynomial k) ≠ 0 := by
      rw [← Polynomial.C_eq_natCast, ne_eq, map_eq_zero_iff _ Polynomial.C_injective]
      exact Nat.cast_ne_zero.mpr hm
    exact hf (Multiplicative.toAdd.injective ((mul_eq_zero.mp hadd).resolve_left hm0))

lemma infinite_aut (φ : Multiplicative (Polynomial k) →* CremonaGroup k d)
    (hφ : Function.Injective φ) : Infinite (CremonaGroup k d) := by
  have : Infinite (Multiplicative (Polynomial k)) :=
    Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd ((Polynomial.X : Polynomial k) ^ n))
      fun a b h => by
        have h1 := congrArg (fun x => Polynomial.natDegree (Multiplicative.toAdd x)) h
        simpa using h1
  exact Infinite.of_injective φ hφ

end
end CremonaProof

open CremonaProof in
theorem OMA.solution : type_of% @OMA.S_mo_279254.main := by
  refine ⟨inversion, ?_, ?_⟩
  · intro k _ d hd
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, hd⟩
    have hji : j ≠ i := by simp [i, j, Fin.ext_iff]
    obtain ⟨φ, hφ⟩ := poly_trans k i j hji
    exact ⟨⟨φ, hφ, orders φ hφ⟩, infinite_aut φ hφ, shears k i j hji⟩
  · intro k _ d
    refine ⟨fun _ => countable_aut k d, constants k d, ?_⟩
    intro hd hn hc
    obtain ⟨ι, hi⟩ := constants k d hd
    exact hn hi.countable

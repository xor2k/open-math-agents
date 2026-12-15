import OMAStatements.S_mo_162710
import Mathlib.Tactic

open OMA.S_mo_162710

namespace CoxeterProof

private lemma reducePow {R : Type} [Monoid R] {n : ℕ} {ζ : R}
    (hζ : ζ ^ n = 1) (m : ℕ) : ζ ^ m = ζ ^ (m % n) := by
  conv_lhs => rw [← Nat.div_add_mod m n]
  rw [pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma vandermonde {K : Type} [Field K] (n : ℕ) (ζ : K) (μ : Fin n → ℕ) :
    weylCoxeterMat n ζ μ = Matrix.vandermonde (fun i => ζ ^ μ i) := by
  ext i j
  rw [Matrix.vandermonde_apply, ← pow_mul, mul_comm]
  rfl

private lemma denom (n : ℕ) (K : Type) [Field K] (ζ : K)
    (hn : 1 ≤ n) (hζ : IsPrimitiveNthRoot n ζ) : weylCoxeterDenom n ζ ≠ 0 := by
  rw [weylCoxeterDenom, vandermonde, Matrix.det_vandermonde_ne_zero_iff]
  have hz : ζ ≠ 0 := by
    intro he
    have h := hζ.1
    rw [he, zero_pow (by omega : n ≠ 0)] at h
    exact zero_ne_one h
  have sep (a b : ℕ) (hab : a < b) (hb : b < n) (he : ζ ^ a = ζ ^ b) : False := by
    apply hζ.2 (b - a) (by omega) (by omega)
    apply mul_right_cancel₀ (pow_ne_zero a hz)
    rw [← pow_add, Nat.sub_add_cancel hab.le, one_mul, he]
  intro i j he
  simp only [rhoWeight] at he
  apply Fin.ext
  rcases lt_trichotomy (n - 1 - i.val) (n - 1 - j.val) with h | h | h
  · exact (sep _ _ h (by omega) he).elim
  · omega
  · exact (sep _ _ h (by omega) he.symm).elim

private lemma character (n : ℕ) (K : Type) [Field K] (ζ : K) (μ : Fin n → ℕ)
    (hn : 1 ≤ n) (hζ : IsPrimitiveNthRoot n ζ) :
    (¬ Function.Injective (fun i => μ i % n) → weylCoxeterChar n ζ μ = 0) ∧
    (Function.Injective (fun i => μ i % n) →
      ∃ π : Equiv.Perm (Fin n),
        (∀ i : Fin n, rhoWeight n (π i) = μ i % n) ∧
        weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K)) ∧
    (weylCoxeterChar n ζ μ = 0 ∨ weylCoxeterChar n ζ μ = 1 ∨ weylCoxeterChar n ζ μ = -1) := by
  have hm : weylCoxeterMat n ζ μ = weylCoxeterMat n ζ (fun i => μ i % n) := by
    rw [vandermonde, vandermonde]
    exact congrArg Matrix.vandermonde (funext fun i => reducePow hζ.1 (μ i))
  by_cases hinj : Function.Injective (fun i => μ i % n)
  · let f : Fin n → Fin n := fun i => ⟨μ i % n, Nat.mod_lt _ hn⟩
    have hf : Function.Injective f := fun _ _ h => hinj (congrArg Fin.val h)
    let π : Equiv.Perm (Fin n) :=
      (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)).trans Fin.revPerm
    have hr (i : Fin n) : rhoWeight n (π i) = μ i % n := by
      change n - 1 - (f i).rev.val = (f i).val
      rw [Fin.val_rev]
      omega
    have hs : weylCoxeterMat n ζ μ = (weylCoxeterMat n ζ (rhoWeight n)).submatrix π id := by
      rw [hm]
      ext i j
      simp only [Matrix.submatrix_apply, id_eq, weylCoxeterMat, hr]
    have hc : weylCoxeterChar n ζ μ = ((Equiv.Perm.sign π : ℤ) : K) := by
      rw [weylCoxeterChar, hs, Matrix.det_permute, ← weylCoxeterDenom,
        mul_div_cancel_right₀ _ (denom n K ζ hn hζ)]
    refine ⟨fun h => (h hinj).elim, fun _ => ⟨π, hr, hc⟩, Or.inr ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [hc, h]
  · have hc : weylCoxeterChar n ζ μ = 0 := by
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, he, hne⟩ := hinj
      rw [weylCoxeterChar, hm, Matrix.det_zero_of_row_eq hne, zero_div]
      funext k
      simp only [weylCoxeterMat, he]
    exact ⟨fun _ => hc, fun h => (hinj h).elim, Or.inl hc⟩

private lemma shift (n : ℕ) (R : Type) [CommRing R] (ζ : R) (k : Fin n)
    (hn : 1 ≤ n) (hζ : ζ ^ n = 1) :
    (coxeterShiftMat R n).mulVec (fourierVec n ζ k) = (ζ ^ k.val) • (fourierVec n ζ k) := by
  funext i
  let j : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  simp only [Matrix.mulVec, dotProduct, coxeterShiftMat, fourierVec, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp only [j, if_true, one_mul]
    rw [← pow_add, show k.val + i.val * k.val = (i.val + 1) * k.val by ring,
      pow_mul, pow_mul, reducePow hζ (i.val + 1)]
  · intro l _ hl
    have h : (i.val + 1) % n ≠ l.val := fun he => hl (Fin.ext he.symm)
    simp [h]
  · simp

private lemma conjugate (F : Type) [Field F] (a : F) (ha : a ≠ 0) :
    ∃ g g_inv : Matrix (Fin 2) (Fin 2) F,
      g * g_inv = 1 ∧ g_inv * g = 1 ∧ g * unip2 (1 : F) * g_inv = unip2 a := by
  refine ⟨!![a, 0; 0, 1], !![a⁻¹, 0; 0, 1], ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [unip2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ha]

private lemma parity (K : Type) [Field K] (hne : (-1 : K) ≠ 1) (d : ℕ) :
    weylCoxeterChar 2 (-1 : K) (fun i => if i.val = 0 then d + 1 else 0) =
      if d % 2 = 0 then 1 else 0 := by
  have hd : (1 : K) - -1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd' : (1 : K) + 1 ≠ 0 := by simpa using hd
  have hp := reducePow (show (-1 : K) ^ 2 = 1 by simp) d
  simp [weylCoxeterChar, weylCoxeterDenom, weylCoxeterMat, rhoWeight,
    Matrix.det_fin_two, pow_succ, hp]
  rcases show d % 2 = 0 ∨ d % 2 = 1 by omega with h | h <;> simp [h, hd']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma split3 :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 3),
        g.det = 1 ∧ g * unip2 (1 : ZMod 3) = unip2 (2 : ZMod 3) * g := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma gl :
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 3, p1ActionF2 (A * B) p = p1ActionF2 A (p1ActionF2 B p)) ∧
    (∀ σ : Equiv.Perm (Fin 3),
        ∃! A : Matrix (Fin 2) (Fin 2) (ZMod 2), A.det ≠ 0 ∧ ∀ p : Fin 3, p1ActionF2 A p = σ p) ∧
    (∀ i j : Fin 3, charInner (irrepGL2F2 i) (irrepGL2F2 j) = if i = j then 6 else 0) ∧
    (∑ i : Fin 3, (irrepGL2F2 i 1) ^ 2 = 6) ∧
    (∀ σ : Equiv.Perm (Fin 3), (∀ p : Fin 3, σ p = p1ActionF2 (unip2 (1 : ZMod 2)) p) →
        ∀ i : Fin 3, irrepGL2F2 i σ = 0 ∨ irrepGL2F2 i σ = 1 ∨ irrepGL2F2 i σ = -1) := by
  unfold ExistsUnique
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma pgl :
    (∀ A B : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 → B.det ≠ 0 →
        ∀ p : Fin 4, p1ActionF3 (A * B) p = p1ActionF3 A (p1ActionF3 B p)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 →
        ((∀ p : Fin 4, p1ActionF3 A p = p) ↔ A = 1 ∨ A = -1)) ∧
    (∀ σ : Equiv.Perm (Fin 4),
        ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 3), A.det ≠ 0 ∧ ∀ p : Fin 4, p1ActionF3 A p = σ p) ∧
    (∀ i j : Fin 5, charInner (irrepPGL2F3 i) (irrepPGL2F3 j) = if i = j then 24 else 0) ∧
    (∑ i : Fin 5, (irrepPGL2F3 i 1) ^ 2 = 24) ∧
    (∀ σ : Equiv.Perm (Fin 4), (∀ p : Fin 4, σ p = p1ActionF3 (unip2 (1 : ZMod 3)) p) →
        ∀ i : Fin 5, irrepPGL2F3 i σ = 0 ∨ irrepPGL2F3 i σ = 1 ∨ irrepPGL2F3 i σ = -1) := by
  decide +kernel

private def rep (k : Fin 5) : alt5 :=
  ![1, ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide⟩,
    ⟨cycle5, by decide⟩, ⟨cycle5 * cycle5, by decide⟩] k

private def idx (x : alt5) : Fin 5 :=
  if x = 1 then 0 else if x * x = 1 then 1 else if x * x * x = 1 then 2
  else if ∃ g : alt5, g * rep 3 * g⁻¹ = x then 3 else 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma classify :
    ∀ x : alt5, ∃ g : alt5, g * rep (idx x) * g⁻¹ = x := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma realClass :
    ∀ k : Fin 5, ∃ g : alt5, g * rep k * g⁻¹ = (rep k)⁻¹ := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma sizes :
    ∀ k : Fin 5, (Finset.univ.filter fun x : alt5 => idx x = k).card =
      ![1, 15, 20, 12, 12] k := by
  decide +kernel

private lemma smallSquare (z : ℤ) (h : z ^ 2 ≤ 3) : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
  have hz : -1 ≤ z ∧ z ≤ 1 := by constructor <;> nlinarith
  have cases : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num

private lemma impossible (b c d e : ℤ)
    (h : 1 * 3 ^ 2 + 15 * b ^ 2 + 20 * c ^ 2 + 12 * d ^ 2 + 12 * e ^ 2 = 60) : False := by
  have hb := sq_nonneg b
  have hc := sq_nonneg c
  have hd := sq_nonneg d
  have he := sq_nonneg e
  have hb' := smallSquare b (by omega)
  have hc' := smallSquare c (by omega)
  have hd' := smallSquare d (by omega)
  have he' := smallSquare e (by omega)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma alternating :
    (cycle5 ∈ alt5 ∧ cycle5 * cycle5 ∈ alt5) ∧
    (¬ ∃ g : Equiv.Perm (Fin 5), g ∈ alt5 ∧ g * cycle5 * g⁻¹ = cycle5 * cycle5) ∧
    (¬ ∃ χ : alt5 → ℤ, IsClassFun alt5 χ ∧ χ 1 = 3 ∧ charInner χ χ = 60) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨χ, hχ, h1, hn⟩
  have val (x : alt5) : χ x * χ x⁻¹ = χ (rep (idx x)) ^ 2 := by
    obtain ⟨g, hg⟩ := classify x
    obtain ⟨u, hu⟩ := realClass (idx x)
    have h : χ x = χ (rep (idx x)) := (congrArg χ hg).symm.trans (hχ g _)
    have hi : x⁻¹ = g * (rep (idx x))⁻¹ * g⁻¹ := by
      exact (congrArg Inv.inv hg).symm.trans (by group)
    rw [h, hi, hχ, ← hu, hχ, sq]
  have hs : charInner χ χ =
      ∑ k : Fin 5, ((Finset.univ.filter fun x : alt5 => idx x = k).card : ℤ) *
        χ (rep k) ^ 2 := by
    unfold charInner
    simp_rw [val]
    rw [← Finset.sum_fiberwise_of_maps_to' (g := idx) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun k => χ (rep k) ^ 2)]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hs, Fin.sum_univ_five] at hn
  simp only [sizes, show rep 0 = 1 from rfl, h1] at hn
  exact impossible (χ (rep 1)) (χ (rep 2)) (χ (rep 3)) (χ (rep 4)) hn

end CoxeterProof

open CoxeterProof

theorem OMA.solution : type_of% @OMA.S_mo_162710.main :=
  ⟨denom, character, shift, conjugate, split3, gl, pgl, parity, alternating⟩

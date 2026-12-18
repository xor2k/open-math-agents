import OMAStatements.S_mo_394943
import Mathlib

open OMA.S_mo_394943

namespace BarProof

noncomputable section

local instance fld (F : FieldObj) : Field F.K := by
  classical
  letI : Add F.K := ⟨F.add⟩
  letI : Mul F.K := ⟨F.mul⟩
  letI : Neg F.K := ⟨F.neg⟩
  letI : Zero F.K := ⟨F.zero⟩
  letI : One F.K := ⟨F.one⟩
  letI : Inv F.K := ⟨fun x => if x = F.zero then F.zero else F.inv x⟩
  exact Field.ofMinimalAxioms F.K F.add_assoc F.zero_add F.add_left_neg
    F.mul_assoc F.mul_comm F.one_mul
    (fun x hx => by
      change F.mul x (if x = F.zero then F.zero else F.inv x) = F.one
      change x ≠ F.zero at hx
      rw [if_neg hx, F.mul_inv_cancel x hx])
    (if_pos rfl) F.left_distrib ⟨_, _, F.zero_ne_one⟩

lemma cast_eq (F : FieldObj) (n : ℕ) : fieldNatCast F n = (n : F.K) := by
  induction n with
  | zero => rw [fieldNatCast, Nat.cast_zero]; rfl
  | succ n ih => rw [fieldNatCast, ih, Nat.cast_succ]; rfl

lemma sum_eq (F : FieldObj) (n : ℕ) (f : Fin n → F.K) :
    fieldSum F n f = ∑ i, f i := by
  induction n with
  | zero => simp [fieldSum]; rfl
  | succ n ih => rw [fieldSum, ih, Fin.sum_univ_castSucc]; rfl

lemma prod_eq (F : FieldObj) (n : ℕ) (f : Fin n → F.K) :
    fieldProd F n f = ∏ i, f i := by
  induction n with
  | zero => simp [fieldProd]; rfl
  | succ n ih => rw [fieldProd, ih, Fin.prod_univ_castSucc]; rfl

def pack (K : Type) [Field K] : FieldObj where
  K := K
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

lemma pack_cast (K : Type) [Field K] (n : ℕ) :
    fieldNatCast (pack K) n = (n : K) := by
  induction n with
  | zero => rw [fieldNatCast, Nat.cast_zero]; rfl
  | succ n ih => rw [fieldNatCast, ih, Nat.cast_succ]; rfl

lemma prime {p : ℕ} (h : IsPrime p) : p.Prime :=
  Nat.prime_iff.mpr ⟨by have := h.1; omega, by
    rw [Nat.isUnit_iff]; have := h.1; omega, fun _ _ => h.2 _ _⟩

lemma witness {p : ℕ} (h : p.Prime) : IsPrime p :=
  ⟨h.two_le, fun _ _ => h.dvd_mul.mp⟩

variable {G : GroupObj} {F : FieldObj} {p n : ℕ}

lemma normalized (z : BarZero G F) {m : ℕ} (v : Fin m → G.G) (j : Fin m)
    (hj : v j = G.one) : z.coords m v = 0 := by
  obtain ⟨r,c,f,h,e⟩ := z.finite_rank m
  rw [e, sum_eq]
  apply Finset.sum_eq_zero
  intro i _
  rw [prod_eq]
  change c i * _ = 0
  have H : f i j (v j) = 0 := (congrArg (f i j) hj).trans (h i j)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) H, mul_zero]

lemma beta_eq (z : BarZero G F) (x : G.G) :
    betaMap z x = z.coords 0 Fin.elim0 + z.coords 1 (fun _ => x) := rfl

lemma injective (z w : BarZero G F) (hz : IsBarZeroCocycle z)
    (hw : IsBarZeroCocycle w) (h : ∀ x, betaMap z x = betaMap w x) :
    ∀ m v, z.coords m v = w.coords m v := by
  have E := h G.one
  rw [beta_eq, beta_eq, normalized z (m := 1) _ 0 rfl, normalized w (m := 1) _ 0 rfl,
    add_zero, add_zero] at E
  intro m
  induction m with
  | zero =>
    intro v
    rw [show v = Fin.elim0 from funext fun i => i.elim0]
    exact E
  | succ m ih =>
    intro v
    cases m with
    | zero =>
      have B := h (v 0)
      rw [beta_eq, beta_eq, E] at B
      have V : (fun _ : Fin 1 => v 0) = v := funext fun i => congrArg v (Fin.ext (by simp))
      rw [V] at B
      exact add_left_cancel B
    | succ k =>
      let u : Fin (k+1) → G.G := fun i => v i.succ
      have V : tupleSplit u 0 (v 0) (v (0 : Fin (k+1)).succ) = v := by
        funext i
        by_cases h : i.val = 0
        · simp [tupleSplit, show i = 0 from Fin.ext h]
        by_cases h' : i.val = 1
        · simp [tupleSplit, show i = (0 : Fin (k+1)).succ from Fin.ext h']
        simp [tupleSplit, h, h', u]
        exact congrArg v (Fin.ext (by simp; omega))
      rw [← V, hz, hw, ih, ih, ih]

def power (G : GroupObj) (x : G.G) : ℕ → G.G
  | 0 => G.one
  | k+1 => G.mul x (power G x k)

def kills (z : BarZero G F) (m : ℕ) (x : G.G) : Prop :=
  ∀ v : Fin (m+1) → G.G, v 0 = x → z.coords (m+1) v = 0

lemma first_add {z : BarZero G F} (hz : IsBarZeroCocycle z) {m : ℕ}
    (v : Fin (m+1) → G.G) {x : G.G} (hx : kills z (m+1) x) (y : G.G) :
    z.coords _ (tupleUpdate v 0 (G.mul x y)) =
    z.coords _ (tupleUpdate v 0 x) + z.coords _ (tupleUpdate v 0 y) := by
  have E := hz _ 0 v x y
  rw [hx _ (by simp [tupleSplit])] at E
  change (0 : F.K) = _ - _ - _ at E
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp E.symm)).trans (add_comm _ _)

lemma first_power {z : BarZero G F} (hz : IsBarZeroCocycle z) {m : ℕ}
    (v : Fin (m+1) → G.G) {x : G.G} (hx : kills z (m+1) x) (k : ℕ) :
    z.coords _ (tupleUpdate v 0 (power G x k)) =
    (k : F.K) * z.coords _ (tupleUpdate v 0 x) := by
  induction k with
  | zero =>
    rw [power, normalized z _ 0 (by simp [tupleUpdate]), Nat.cast_zero, zero_mul]
  | succ k ih =>
    rw [power, first_add hz v hx, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

lemma update_self {m : ℕ} (v : Fin (m+1) → G.G) :
    tupleUpdate v 0 (v 0) = v := by
  funext i
  simp only [tupleUpdate]
  split <;> simp_all

lemma periodic {q : ℕ} (hq : (q : F.K) ≠ 0) (e : ∀ x, power G x q = G.one)
    (z : BarZero G F) (hz : IsBarZeroCocycle z) (x : G.G) :
    betaMap z x = betaMap z G.one := by
  have K (d m : ℕ) (hm : z.bound < m+1+d) (a : G.G) : kills z m a := by
    induction d generalizing m with
    | zero => exact fun v _ => z.vanish_above _ (by omega) v
    | succ d ih =>
      intro v hv
      have E := first_power hz v (ih (m+1) (by omega)) q
      rw [e, normalized z _ 0 (by simp [tupleUpdate]), ← hv, update_self] at E
      exact (mul_eq_zero.mp E.symm).resolve_left hq
  rw [beta_eq, beta_eq, K z.bound 0 (by omega) x _ rfl, normalized z (m := 1) _ 0 rfl]

lemma cyclic_power (hp : 2 ≤ p) (x : Fin (p^n)) (k : ℕ) :
    (power (zModGroup p n hp) x k : Fin (p^n)).val = (k*x.val) % p^n := by
  induction k with
  | zero => simp [power, zModGroup]
  | succ k ih =>
    change (x.val + (power (zModGroup p n hp) x k : Fin (p^n)).val) % _ = _
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

lemma padic_ext {x y : PadicInt p} (h : ∀ i, (x.coeff i).val = (y.coeff i).val) :
    x = y := by
  cases x
  cases y
  congr
  exact funext fun i => Fin.ext (h i)

lemma padic_power (hp : 2 ≤ p) (x : PadicInt p) (k i : ℕ) :
    ((power (padicGroup p hp) x k : PadicInt p).coeff i).val =
    (k * (x.coeff i).val) % p^(i+1) := by
  induction k with
  | zero => simp [power, padicGroup]
  | succ k ih =>
    change ((x.coeff i).val +
      ((power (padicGroup p hp) x k : PadicInt p).coeff i).val) % _ = _
    rw [ih, Nat.add_mod_mod, Nat.succ_mul, Nat.add_comm]

lemma root (hp : 2 ≤ p) (x : PadicInt p) {d : ℕ} (h : (x.coeff (d+1)).val = 0) :
    ∃ y : PadicInt p, (y.coeff d).val = 0 ∧ power (padicGroup p hp) y p = x := by
  have pos : 0 < p := by omega
  have rem (i : ℕ) : (x.coeff i).val % p = (x.coeff 0).val := by
    induction i with
    | zero =>
      exact Nat.mod_eq_of_lt (by simpa using (x.coeff 0).isLt)
    | succ i ih =>
      rw [← Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero i)), x.compat, ih]
  have H (i : ℕ) : p * ((x.coeff i).val / p) = (x.coeff i).val := by
    apply Nat.mul_div_cancel'
    apply Nat.dvd_of_mod_eq_zero
    rw [rem, ← rem (d+1), h, Nat.zero_mod]
  let y : PadicInt p := {
    coeff := fun i => ⟨(x.coeff (i+1)).val / p, by
      rw [Nat.div_lt_iff_lt_mul pos, ← pow_succ]
      exact (x.coeff (i+1)).isLt⟩
    compat := fun i => by
      apply Nat.eq_of_mul_eq_mul_left pos
      change p * ((x.coeff (i+2)).val / p % p^(i+1)) = p * ((x.coeff (i+1)).val / p)
      rw [← Nat.mul_mod_mul_left, H, H, ← pow_succ', x.compat]
  }
  refine ⟨y, show (x.coeff (d+1)).val / p = 0 by rw [h, Nat.zero_div], ?_⟩
  apply padic_ext
  intro i
  rw [padic_power]
  change p * ((x.coeff (i+1)).val / p) % _ = _
  rw [H, x.compat]

lemma invariant {z : BarZero G F} (hz : IsBarZeroCocycle z) (x y : G.G)
    (h : kills z 0 (G.mul x (G.inv y))) (h' : kills z 1 (G.mul x (G.inv y))) :
    betaMap z x = betaMap z y := by
  have E := first_add hz (fun _ : Fin 1 => y) h' y
  have U (b : G.G) : tupleUpdate (fun _ : Fin 1 => y) 0 b = fun _ => b := by
    funext i
    simp [tupleUpdate, show i = 0 from Fin.ext (by simp)]
  rw [U, U, U, G.mul_assoc, G.mul_left_inv, G.mul_one, h (fun _ => G.mul x (G.inv y)) rfl] at E
  exact congrArg (z.coords 0 Fin.elim0 + ·) (E.trans (zero_add _))

lemma local_image {hp : 2 ≤ p} (hc : (p : F.K) = 0)
    (z : BarZero (padicGroup p hp) F) (hz : IsBarZeroCocycle z) :
    IsLocallyConstant p F (betaMap z) := by
  have K (d m : ℕ) (hm : z.bound < m+1+d) (a : PadicInt p)
      (ha : (a.coeff d).val = 0) : kills z m a := by
    induction d generalizing m a with
    | zero => exact fun v _ => z.vanish_above _ (by omega) v
    | succ d ih =>
      obtain ⟨b,hb,rfl⟩ := root hp a ha
      intro v hv
      have E := first_power hz v (ih (m+1) (by omega) b hb) p
      rw [hc, zero_mul, ← hv, update_self] at E
      exact E
  let A := padicGroup p hp
  refine ⟨z.bound, ?_⟩
  intro x y he
  let a : PadicInt p := A.mul x (A.inv y)
  have ha : (a.coeff z.bound).val = 0 := by
    change ((x.coeff z.bound).val + ((p^(z.bound+1) - (y.coeff z.bound).val)
      % p^(z.bound+1))) % p^(z.bound+1) = 0
    rw [he, Nat.add_mod_mod, Nat.add_sub_of_le (y.coeff z.bound).isLt.le, Nat.mod_self]
  exact invariant hz x y (K z.bound 0 (by omega) a ha) (K z.bound 1 (by omega) a ha)

def embed (hp : 2 ≤ p) (k : ℕ) : PadicInt p where
  coeff := fun i => ⟨k % p^(i+1), Nat.mod_lt _ (Nat.pow_pos (by omega))⟩
  compat := fun i => Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))

lemma nonlocal (hp : 2 ≤ p) (F : FieldObj) :
    ∃ f : PadicInt p → F.K, ¬ IsLocallyConstant p F f := by
  classical
  refine ⟨fun x => if x = embed hp 0 then 0 else 1, ?_⟩
  rintro ⟨i,h⟩
  have ne : embed hp (p^(i+1)) ≠ embed hp 0 := by
    intro e
    have H := congrArg (fun x : PadicInt p => (x.coeff (i+1)).val) e
    have lt : p^(i+1) < p^(i+2) := Nat.pow_lt_pow_right hp (by omega)
    have pos : 0 < p^(i+1) := Nat.pow_pos (by omega)
    change p^(i+1) % p^(i+2) = 0 % p^(i+2) at H
    rw [Nat.mod_eq_of_lt lt, Nat.zero_mod] at H
    exact pos.ne' H
  have E := h (embed hp (p^(i+1))) (embed hp 0) (by apply Fin.ext; simp [embed])
  simp [ne] at E

lemma finite_rank {q m : ℕ} (π : G.G → Fin q) (f : (Fin m → Fin q) → F.K)
    (hn : ∀ v j, v j = π G.one → f v = 0) :
    IsFiniteRankTensor G F m (fun v => f (fun j => π (v j))) := by
  classical
  let e := (Fintype.equivFin (Fin m → Fin q)).symm
  let δ (a b : Fin q) : F.K := if b = a ∧ b ≠ π G.one then 1 else 0
  refine ⟨_, fun i => f (e i), fun i j x => δ (e i j) (π x), ?_, ?_⟩
  · intro i j
    change δ _ _ = 0
    simp [δ]
  intro v
  let u := fun j => π (v j)
  rw [sum_eq]
  simp_rw [prod_eq]
  change f u = ∑ i, f (e i) * ∏ j, δ (e i j) (u j)
  rw [Finset.sum_eq_single (e.symm u)]
  · rw [e.apply_symm_apply]
    by_cases h : ∃ j, u j = π G.one
    · obtain ⟨j,hj⟩ := h
      rw [hn _ j hj, zero_mul]
    push Not at h
    simp [δ, h]
  · intro i _ hi
    have ne : u ≠ e i := by
      intro h
      apply hi
      rw [h, e.symm_apply_apply]
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    have hδ : δ (e i j) (u j) = 0 := by simp [δ, hj]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hδ, mul_zero]
  · simp

lemma split_skip {α : Type} {m : ℕ} (v : Fin m → α) (j : Fin m)
    (x y : α) (i : Fin m) :
    tupleSplit v j x y (j.succ.succAbove i) = tupleUpdate v j x i := by
  by_cases h : i.val < j.val
  · have L : i.castSucc < j.succ := by change i.val < j.val + 1; omega
    have ne : i ≠ j := by omega
    simp [Fin.succAbove_of_castSucc_lt _ _ L, tupleSplit, h, tupleUpdate, ne]
  by_cases he : i = j
  · subst i
    simp [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ, tupleSplit, tupleUpdate]
  have L : j.succ ≤ i.castSucc := by change j.val + 1 ≤ i.val; omega
  have H : ¬ i.val + 1 < j.val := by omega
  have H' : i.val + 1 ≠ j.val := by omega
  have H'' : i.val ≠ j.val := by omega
  simp [Fin.succAbove_of_le_castSucc _ _ L, tupleSplit, H, H', H'', tupleUpdate, he]

variable {R : Type} [CommRing R]

lemma prod_update {m : ℕ} (v : Fin m → G.G) (j : Fin m) (x : G.G) (f : G.G → R) :
    (∏ i, f (tupleUpdate v j x i)) = f x * ∏ i ∈ Finset.univ.erase j, f (v i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [tupleUpdate]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [tupleUpdate, (Finset.mem_erase.mp hi).1]

lemma prod_split {m : ℕ} (v : Fin m → G.G) (j : Fin m) (x y : G.G) (f : G.G → R)
    (hf : f (G.mul x y) = f x * f y + f x + f y) :
    (∏ i, f (tupleSplit v j x y i)) =
    (∏ i, f (tupleUpdate v j (G.mul x y) i)) -
    (∏ i, f (tupleUpdate v j x i)) - ∏ i, f (tupleUpdate v j y i) := by
  have H : tupleSplit v j x y j.succ = y := by simp [tupleSplit]
  rw [Fin.prod_univ_succAbove _ j.succ, H]
  simp_rw [split_skip, prod_update, hf]
  ring

lemma realize {q : ℕ} (π : G.G → Fin q) (t : Fin q → R) (L : R →+ F.K)
    (ht : t (π G.one) = 1)
    (hm : ∀ x y, t (π (G.mul x y)) = t (π x) * t (π y))
    (a : R) (ha : a^q = 0) (hd : ∀ i, a ∣ t i - 1) :
    ∃ z : BarZero G F, IsBarZeroCocycle z ∧ ∀ x, betaMap z x = L (t (π x)) := by
  let f := fun x => t (π x) - 1
  let z : BarZero G F := {
    bound := q
    coords := fun _ v => L (∏ i, f (v i))
    finite_rank := fun m => by
      apply finite_rank π (fun v => L (∏ i, (t (v i) - 1)))
      intro v j hj
      have H : t (v j) - 1 = 0 := by rw [hj, ht, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) H, map_zero]
    vanish_above := fun m h v => by
      have D : (∏ _i : Fin m, a) ∣ ∏ i, f (v i) :=
        Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hd _
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_eq_zero_of_le h.le ha, zero_dvd_iff] at D
      rw [D, map_zero]
      rfl
  }
  refine ⟨z, ?_, ?_⟩
  · intro m j v x y
    have H : f (G.mul x y) = f x * f y + f x + f y := by
      unfold f
      rw [hm]
      ring
    change L (∏ i, f (tupleSplit v j x y i)) =
      L (∏ i, f (tupleUpdate v j (G.mul x y) i)) -
      L (∏ i, f (tupleUpdate v j x i)) - L (∏ i, f (tupleUpdate v j y i))
    rw [prod_split v j x y f H, map_sub, map_sub]
  · intro x
    change L (∏ i : Fin 0, f (Fin.elim0 i)) + L (∏ _ : Fin 1, f x) = _
    simp [f, map_sub]

open scoped Fin.CommRing

lemma through_cyclic (hp : IsPrime p) (hc : (p : F.K) = 0)
    [NeZero (p^n)] (π : G.G → Fin (p^n)) (h0 : π G.one = 0)
    (hadd : ∀ x y, π (G.mul x y) = π x + π y) (φ : Fin (p^n) → F.K) :
    ∃ z : BarZero G F, IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ (π x) := by
  let t : Fin (p^n) → (AddMonoidAlgebra F.K (Fin (p^n))) := fun i => AddMonoidAlgebra.single i 1
  let L : (AddMonoidAlgebra F.K (Fin (p^n))) →+ F.K := {
    toFun := fun a => ∑ i, a.coeff i * φ i
    map_zero' := by simp
    map_add' := by
      intro a b
      simp [AddMonoidAlgebra.coeff_add, add_mul, Finset.sum_add_distrib]
  }
  have eval (i : Fin (p^n)) : L (t i) = φ i := by
    change (∑ j, (AddMonoidAlgebra.single i (1 : F.K)).coeff j * φ j) = _
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have T : t 0 = 1 := rfl
  have P (i j) : t (i+j) = t i * t j := by
    simp [t, AddMonoidAlgebra.single_mul_single]
  have E (k : ℕ) : t 1 ^ k = t (Nat.cast k) := by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, T]
    | succ k ih => rw [pow_succ, ih, Nat.cast_succ, P]
  let : Fact p.Prime := ⟨prime hp⟩
  have Z : (p : (AddMonoidAlgebra F.K (Fin (p^n)))) = 0 := by
    change AddMonoidAlgebra.single (0 : Fin (p^n)) (p : F.K) = 0
    rw [hc]
    simp
  let : CharP (AddMonoidAlgebra F.K (Fin (p^n))) p := (CharP.charP_iff_prime_eq_zero (prime hp)).mpr Z
  have nil : (t 1 - 1) ^ (p^n) = 0 := by
    rw [sub_pow_char_pow, E, Fin.natCast_self, T, one_pow, sub_self]
  have dvd (i : Fin (p^n)) : t 1 - 1 ∣ t i - 1 := by
    have H := sub_one_dvd_pow_sub_one (t 1) i.val
    rw [E, Fin.cast_val_eq_self] at H
    exact H
  obtain ⟨z,hz,h⟩ := realize π t L (h0 ▸ T) (fun x y => by rw [hadd, P]) _ nil dvd
  exact ⟨z,hz,fun x => (h x).trans (eval _)⟩

lemma fields (hp : IsPrime p) :
    (∃ F : FieldObj, fieldNatCast F p = F.zero) ∧
    (∃ F : FieldObj, fieldNatCast F p ≠ F.zero) := by
  let : Fact p.Prime := ⟨prime hp⟩
  constructor
  · refine ⟨pack (ZMod p), ?_⟩
    rw [pack_cast]
    exact CharP.cast_eq_zero (ZMod p) p
  · refine ⟨pack ℚ, ?_⟩
    rw [pack_cast]
    change (p : ℚ) ≠ 0
    exact Nat.cast_ne_zero.mpr (prime hp).ne_zero

lemma finite_surj (hp : IsPrime p) (hc : fieldNatCast F p = F.zero)
    (φ : (zModGroup p n hp.1).G → F.K) :
    ∃ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x := by
  rw [cast_eq] at hc
  let : NeZero (p^n) := ⟨pow_ne_zero _ (prime hp).ne_zero⟩
  exact through_cyclic (G := zModGroup p n hp.1) (F := F) (n := n) hp hc
    (fun x => x) rfl (fun _ _ => rfl) φ

lemma finite_const (hp : IsPrime p) (hn : 1 ≤ n) (hc : fieldNatCast F p ≠ F.zero) :
    (∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
      ∀ g, betaMap z g = betaMap z (zModGroup p n hp.1).one) ∧
    (∃ φ : (zModGroup p n hp.1).G → F.K,
      ∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
        ¬ (∀ g, betaMap z g = φ g)) := by
  classical
  rw [cast_eq] at hc
  have H : ((p^n : ℕ) : F.K) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hc
  let B := zModGroup p n hp.1
  have P (x : B.G) : power B x (p^n) = B.one := by
    apply Fin.ext
    exact (cyclic_power hp.1 x (p^n)).trans (Nat.mul_mod_right _ _)
  refine ⟨periodic H P, fun g => if g = B.one then 0 else 1, ?_⟩
  intro z hz h
  let a : B.G := (⟨1, one_lt_pow₀ (prime hp).one_lt (by omega)⟩ : Fin (p^n))
  have ne : a ≠ B.one := fun e => Nat.one_ne_zero (congrArg (Fin.val (n := p^n)) e)
  have E := periodic H P z hz a
  rw [h, h] at E
  simp [ne] at E

lemma local_surj (hp : IsPrime p) (hc : fieldNatCast F p = F.zero)
    (φ : PadicInt p → F.K) :
    (∃ z : BarZero (padicGroup p hp.1) F,
      IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) ↔ IsLocallyConstant p F φ := by
  rw [cast_eq] at hc
  constructor
  · rintro ⟨z,hz,h⟩
    rw [← funext h]
    exact local_image hc z hz
  · rintro ⟨i,h⟩
    let : NeZero (p^(i+1)) := ⟨pow_ne_zero _ (prime hp).ne_zero⟩
    obtain ⟨z,hz,H⟩ := through_cyclic (G := padicGroup p hp.1) (F := F) (n := i+1)
      hp hc (fun x : PadicInt p => x.coeff i) rfl (fun _ _ => rfl)
      (fun a => φ (embed hp.1 a.val))
    refine ⟨z,hz,fun x => (H x).trans (h _ _ ?_)⟩
    exact Fin.ext (Nat.mod_eq_of_lt (x.coeff i).isLt)

end

end BarProof

open BarProof

theorem OMA.solution : type_of% @OMA.S_mo_394943.main := by
  refine ⟨⟨witness (by decide), witness (by decide), witness (by decide)⟩,
    fun _ hp => fields hp, fun _ _ z w => injective z w,
    fun _ hp _ _ _ hc φ => finite_surj hp hc φ,
    fun _ hp _ hn _ hc => finite_const hp hn hc, ?_⟩
  intro p hp F hc
  refine ⟨local_surj hp hc, ?_⟩
  obtain ⟨φ,hφ⟩ := nonlocal hp.1 F
  exact ⟨φ, fun z hz h => hφ ((local_surj hp hc φ).mp ⟨z,hz,h⟩)⟩

import OMAStatements.S_mo_323669
import Mathlib

open scoped BigOperators

namespace OMA.Mo323669Aux

open OMA.S_mo_323669

private theorem congruence (n p m M : ℕ) (_hp : Nat.Prime p) (hm : 1 ≤ m)
    (_hM : m ≤ M) (W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M)))
    (hw : IsPrimitiveSubmodule W) :
    (∀ g : Matrix (Fin n) (Fin n) (ZMod (p ^ M)), InCongruenceSubgroup n p m M g →
      ∀ v ∈ W, g.mulVec v ∈ W) ↔
    (∀ v : Fin n → ZMod (p ^ M), (p ^ m : ZMod (p ^ M)) • v ∈ W) := by
  constructor
  · intro h x
    obtain ⟨v, hv, i, u, hu⟩ := hw
    let A : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
      fun j k => if k = i then x j * (↑u⁻¹ : ZMod (p ^ M)) else 0
    have hAv : A.mulVec v = x := by
      ext j
      simp [Matrix.mulVec, dotProduct, A, ite_mul, ← hu, mul_assoc]
    have hn : IsNilpotent ((p ^ m : ZMod (p ^ M)) • A) := by
      refine ⟨M, ?_⟩
      rw [smul_pow, ← pow_mul]
      have hd : p ^ M ∣ p ^ (m * M) := pow_dvd_pow _ (by simpa using Nat.mul_le_mul_right M hm)
      have hz : (p : ZMod (p ^ M)) ^ (m * M) = 0 := by
        exact_mod_cast (CharP.cast_eq_zero_iff (ZMod (p ^ M)) (p ^ M) _).2 hd
      rw [hz, zero_smul]
    have hg : InCongruenceSubgroup n p m M (1 + (p ^ m : ZMod (p ^ M)) • A) :=
      ⟨(Matrix.isUnit_iff_isUnit_det _).mp hn.isUnit_one_add, A, rfl⟩
    have hh := W.sub_mem (h _ hg _ hv) hv
    rwa [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hAv, add_sub_cancel_left] at hh
  · rintro h g ⟨_, A, rfl⟩ v hv
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact W.add_mem hv (h _)

private abbrev R (p m : ℕ) := ZMod (p ^ m)

private def red {p m k : ℕ} (h : k ≤ m) : R p m →+* R p k :=
  ZMod.castHom (pow_dvd_pow p h) _

private theorem red_surj {p m k : ℕ} (hp : Nat.Prime p) (h : k ≤ m) :
    Function.Surjective (red (p := p) h) := by
  let : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro x
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
  exact ⟨b, map_natCast _ _⟩

private theorem red_zero {p m k : ℕ} (hp : Nat.Prime p) (h : k ≤ m) (x : R p m) :
    red h x = 0 ↔ x ∈ Ideal.span {(p : R p m) ^ k} := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, CharP.cast_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩
    simp [Ideal.mem_span_singleton, Nat.cast_mul]
  · intro hx
    have hz : red h (↑b : R p m) = 0 := by
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
      rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero, zero_mul]
    rwa [map_natCast, CharP.cast_eq_zero_iff] at hz

private theorem ideals {p m : ℕ} (hp : Nat.Prime p) (I : Ideal (R p m)) :
    ∃ k : Fin (m + 1), I = Ideal.span {(p : R p m) ^ (k : ℕ)} := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ℤ →+* R p m := Int.castRingHom _
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
    exact ⟨b, by simp [f]⟩
  let J := I.comap f
  let z := Submodule.IsPrincipal.generator J
  have hJ : Ideal.span {z} = J := Submodule.IsPrincipal.span_singleton_generator J
  have hd : z ∣ (p ^ m : ℕ) := by
    apply Ideal.mem_span_singleton.mp
    rw [hJ]
    change f (↑(p ^ m) : ℤ) ∈ I
    rw [show f (↑(p ^ m) : ℤ) = 0 by
      exact (Int.cast_natCast _).trans (CharP.cast_eq_zero (R p m) (p ^ m))]
    exact I.zero_mem
  have hd' : z.natAbs ∣ p ^ m := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨k, hk, hkz⟩ := (Nat.dvd_prime_pow hp).mp hd'
  have hJ' : Ideal.span {(↑(p ^ k : ℕ) : ℤ)} = J := by
    rw [← hJ, ← hkz]
    apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
    · exact Int.dvd_natAbs.mpr dvd_rfl
    · exact Int.natAbs_dvd.mpr dvd_rfl
  refine ⟨⟨k, by omega⟩, ?_⟩
  rw [← Ideal.map_comap_of_surjective f hf I]
  change Ideal.map f J = _
  rw [← hJ', Ideal.map_span, Set.image_singleton]
  simp [f]

private theorem red_nonunit {p m : ℕ} (hp : Nat.Prime p) (h : 1 ≤ m) (x : R p m) :
    ¬ IsUnit x ↔ red h x = 0 := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, CharP.cast_eq_zero_iff, pow_one, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega : 0 < m), Nat.coprime_comm,
    hp.coprime_iff_not_dvd, not_not]

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def pair {S : Type*} (i : Fin 2) (x y : S) : Fin 2 → S :=
  fun j => if j = i then x else y

@[simp] private theorem pair_first {S : Type*} (i : Fin 2) (x y : S) :
    pair i x y i = x := by simp [pair]

@[simp] private theorem pair_second {S : Type*} (i : Fin 2) (x y : S) :
    pair i x y (other i) = y := by fin_cases i <;> simp [pair, other]

private theorem coord_ext {S : Type*} (i : Fin 2) {v w : Fin 2 → S}
    (h₁ : v i = w i) (h₂ : v (other i) = w (other i)) : v = w := by
  funext j
  fin_cases i <;> fin_cases j <;> simp_all [other]

private def HasUnit {p m : ℕ} (W : Submodule (R p m) (Fin 2 → R p m)) (i : Fin 2) :=
  ∃ v ∈ W, IsUnit (v i)

private def chart {p m k : ℕ} (i : Fin 2) (h : k ≤ m) (a : R p k) :
    Submodule (R p m) (Fin 2 → R p m) where
  carrier := {v | red h (v (other i)) = a * red h (v i)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change red h (x (other i)) = _ at hx
    change red h (y (other i)) = _ at hy
    simp [Pi.add_apply, map_add, hx, hy, mul_add]
  smul_mem' c x hx := by
    change red h (x (other i)) = _ at hx
    simp [Pi.smul_apply, smul_eq_mul, hx, mul_left_comm]

private theorem chart_unit {p m k : ℕ} (hp : Nat.Prime p) (i : Fin 2)
    (h : k ≤ m) (a : R p k) : HasUnit (chart i h a) i := by
  obtain ⟨b, hb⟩ := red_surj hp h a
  exact ⟨pair i 1 b, by change red h _ = a * red h _; simp [hb], by simp⟩

private def axis {p m : ℕ} (i : Fin 2) (W : Submodule (R p m) (Fin 2 → R p m)) :
    Ideal (R p m) where
  carrier := {x | pair i 0 x ∈ W}
  zero_mem' := by
    change pair i 0 0 ∈ W
    rw [show pair i (0 : R p m) 0 = 0 by apply coord_ext i <;> simp]
    exact W.zero_mem
  add_mem' {x y} hx hy := by
    change pair i 0 (x + y) ∈ W
    rw [show pair i 0 (x + y) = pair i 0 x + pair i 0 y by
      apply coord_ext i <;> simp]
    exact W.add_mem hx hy
  smul_mem' c x hx := by
    change pair i 0 (c • x) ∈ W
    rw [show pair i 0 (c • x) = c • pair i 0 x by apply coord_ext i <;> simp]
    exact W.smul_mem c hx

private theorem chart_exists {p m : ℕ} (hp : Nat.Prime p) (i : Fin 2)
    (W : Submodule (R p m) (Fin 2 → R p m)) (hw : HasUnit W i) :
    ∃ (k : Fin (m + 1)) (a : R p k), W = chart i (by omega : (k : ℕ) ≤ m) a := by
  obtain ⟨v, hv, u, hu⟩ := hw
  let w : Fin 2 → R p m := (↑u⁻¹ : R p m) • v
  have hw : w ∈ W := W.smul_mem _ hv
  have hw₁ : w i = 1 := by simp [w, ← hu]
  obtain ⟨k, hk⟩ := ideals hp (axis i W)
  have hkm : (k : ℕ) ≤ m := by omega
  refine ⟨k, red hkm (w (other i)), ?_⟩
  ext x
  have he : x - x i • w = pair i 0 (x (other i) - x i * w (other i)) := by
    apply coord_ext i <;> simp [hw₁]
  have hmem : x ∈ W ↔ x - x i • w ∈ W := by
    constructor
    · exact fun hx => W.sub_mem hx (W.smul_mem _ hw)
    · intro hx
      simpa using W.add_mem hx (W.smul_mem (x i) hw)
  rw [hmem, he]
  change x (other i) - x i * w (other i) ∈ axis i W ↔
    red hkm (x (other i)) = red hkm (w (other i)) * red hkm (x i)
  rw [hk, ← red_zero hp hkm, map_sub, map_mul, sub_eq_zero, mul_comm]

private theorem chart_unique {p m : ℕ} (hp : Nat.Prime p) (i : Fin 2)
    (x y : Σ k : Fin (m + 1), R p k)
    (hxy : chart i (by have := x.1.isLt; omega : (x.1 : ℕ) ≤ m) x.2 =
      chart i (by have := y.1.isLt; omega : (y.1 : ℕ) ≤ m) y.2) : x = y := by
  obtain ⟨k, a⟩ := x
  obtain ⟨l, b⟩ := y
  have hkm : (k : ℕ) ≤ m := by omega
  have hlm : (l : ℕ) ≤ m := by omega
  change chart i hkm a = chart i hlm b at hxy
  have hk (j : ℕ) : red hkm (↑p ^ j : R p m) = 0 ↔
      red hlm (↑p ^ j : R p m) = 0 := by
    have hh := SetLike.ext_iff.mp hxy (pair i 0 (↑p ^ j : R p m))
    change (red hkm _ = a * red hkm _) ↔ (red hlm _ = b * red hlm _) at hh
    simpa using hh
  have hkl : k = l := by
    apply Fin.ext
    have hh (t : Fin (m + 1)) (ht : (t : ℕ) ≤ m) (j : ℕ) :
        red ht (↑p ^ j : R p m) = 0 ↔ (t : ℕ) ≤ j := by
      rw [map_pow, map_natCast, ← Nat.cast_pow, CharP.cast_eq_zero_iff,
        pow_dvd_pow_iff hp.ne_zero (by simpa using hp.ne_one)]
    exact le_antisymm ((hh k hkm l).mp ((hk l).mpr ((hh l hlm l).mpr le_rfl)))
      ((hh l hlm k).mp ((hk k).mp ((hh k hkm k).mpr le_rfl)))
  subst l
  obtain ⟨c, hc⟩ := red_surj hp hkm a
  have ha : pair i 1 c ∈ chart i hkm a := by
    change red hkm _ = a * red hkm _
    simp [hc]
  rw [hxy] at ha
  change red hkm _ = b * red hkm _ at ha
  have hab : a = b := by simpa [hc] using ha
  subst b
  rfl

private theorem red_comp {p m k l : ℕ} (hp : Nat.Prime p) (h : k ≤ m)
    (h' : l ≤ k) (x : R p m) : red h' (red h x) = red (h'.trans h) x := by
  let : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective x
  simp only [map_natCast]

private theorem chart_no_other {p m k : ℕ} (hp : Nat.Prime p) (i : Fin 2)
    (h : k ≤ m) (hk : 1 ≤ k) (a : R p k) :
    (¬ HasUnit (chart i h a) (other i)) ↔ red hk a = 0 := by
  constructor
  · intro hn
    obtain ⟨b, hb⟩ := red_surj hp h a
    have hv : pair i 1 b ∈ chart i h a := by
      change red h _ = a * red h _
      simp [hb]
    have hbu : ¬ IsUnit b := fun u => hn ⟨_, hv, by simpa using u⟩
    rw [← hb, red_comp hp]
    exact (red_nonunit hp _ b).mp hbu
  · rintro ha ⟨v, hv, hu⟩
    change red h (v (other i)) = a * red h (v i) at hv
    have hz : red (hk.trans h) (v (other i)) = 0 := by
      rw [← red_comp hp h hk, hv, map_mul, ha, zero_mul]
    exact (red_nonunit hp _ _).mpr hz hu

private theorem card_red_zero (p k : ℕ) (hp : Nat.Prime p) :
    Nat.card {a : R p (k + 1) // red (by omega : 1 ≤ k + 1) a = 0} = p ^ k := by
  let : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : Fin (p ^ k) → {a : R p (k + 1) // red (by omega : 1 ≤ k + 1) a = 0} :=
    fun j => ⟨↑(p * (j : ℕ)), by
      rw [map_natCast, CharP.cast_eq_zero_iff, pow_one]
      exact dvd_mul_right _ _⟩
  have hlt (j : Fin (p ^ k)) : p * (j : ℕ) < p ^ (k + 1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left j.isLt hp.pos
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have hh := congrArg (fun x => (Subtype.val x).val) hab
      change (↑(p * (a : ℕ)) : R p (k + 1)).val =
        (↑(p * (b : ℕ)) : R p (k + 1)).val at hh
      rw [ZMod.val_natCast_of_lt (hlt a), ZMod.val_natCast_of_lt (hlt b)] at hh
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp.pos hh)
    · intro ⟨x, hx⟩
      have hb : (x.val : R p (k + 1)) = x := ZMod.natCast_zmod_val x
      have hx' := hx
      rw [← hb, map_natCast, CharP.cast_eq_zero_iff, pow_one] at hx'
      obtain ⟨c, hc⟩ := hx'
      have hcp : p * c < p * p ^ k := by
        rw [← hc, ← pow_succ']
        exact ZMod.val_lt x
      refine ⟨⟨c, Nat.lt_of_mul_lt_mul_left hcp⟩, Subtype.ext ?_⟩
      change (↑(p * c) : R p (k + 1)) = x
      rw [← hc, hb]
  simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm

private abbrev First (p m : ℕ) := Σ k : Fin (m + 1), R p k

private abbrev Second (p m : ℕ) :=
  Σ k : Fin m, {a : R p ((k : ℕ) + 1) // red (by omega : 1 ≤ (k : ℕ) + 1) a = 0}

private theorem split_count (p m : ℕ) (hp : Nat.Prime p) :
    fixedPointCount p m = Nat.card (First p m ⊕ Second p m) := by
  classical
  let P := {W : Submodule (R p m) (Fin 2 → R p m) // IsPrimitiveSubmodule W}
  let f₁ (x : First p m) : P :=
    let h : (x.1 : ℕ) ≤ m := by have := x.1.isLt; omega
    ⟨chart 0 h x.2, by
      obtain ⟨v, hv, hu⟩ := chart_unit hp 0 h x.2
      exact ⟨v, hv, 0, hu⟩⟩
  let f₂ (x : Second p m) : P :=
    let h : (x.1 : ℕ) + 1 ≤ m := x.1.isLt
    ⟨chart 1 h x.2.1, by
      obtain ⟨v, hv, hu⟩ := chart_unit hp 1 h x.2.1
      exact ⟨v, hv, 1, hu⟩⟩
  have h₁ (x : First p m) : HasUnit (f₁ x).1 0 :=
    chart_unit hp 0 _ _
  have h₂ (x : Second p m) : ¬ HasUnit (f₂ x).1 0 :=
    (chart_no_other hp 1 _ _ x.2.1).mpr x.2.2
  let f : First p m ⊕ Second p m → P := Sum.elim f₁ f₂
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl (chart_unique hp 0 a b (congrArg Subtype.val hab))
      · change f₁ a = f₂ b at hab
        exact (h₂ b (hab ▸ h₁ a)).elim
      · change f₂ a = f₁ b at hab
        exact (h₂ a (hab.symm ▸ h₁ b)).elim
      · obtain ⟨k, a⟩ := a
        obtain ⟨l, b⟩ := b
        let ka : Fin (m + 1) := ⟨(k : ℕ) + 1, by omega⟩
        let lb : Fin (m + 1) := ⟨(l : ℕ) + 1, by omega⟩
        have h := chart_unique hp 1 (⟨ka, a.1⟩ : First p m) ⟨lb, b.1⟩
          (congrArg Subtype.val hab)
        have hkl : k = l := by
          have he := congrArg (fun z : First p m => (z.1 : ℕ)) h
          change (k : ℕ) + 1 = (l : ℕ) + 1 at he
          exact Fin.ext (by omega)
        subst l
        have hab' : a.1 = b.1 := eq_of_heq (Sigma.mk.inj h).2
        have : a = b := Subtype.ext hab'
        subst b
        rfl
    · intro ⟨W, hW⟩
      by_cases h : HasUnit W 0
      · obtain ⟨k, a, rfl⟩ := chart_exists hp 0 W h
        exact ⟨Sum.inl ⟨k, a⟩, rfl⟩
      · have ho : HasUnit W 1 := by
          obtain ⟨v, hv, i, hi⟩ := hW
          fin_cases i
          · exact (h ⟨v, hv, hi⟩).elim
          · exact ⟨v, hv, hi⟩
        obtain ⟨k, a, rfl⟩ := chart_exists hp 1 W ho
        obtain ⟨j, hj⟩ : ∃ j : ℕ, (k : ℕ) = j + 1 := by
          cases he : (k : ℕ) with
          | zero =>
            exfalso
            apply h
            have hh : ∀ v, v ∈ chart 1 (by omega : (k : ℕ) ≤ m) a := by
              intro v
              change red _ _ = a * red _ _
              have : Subsingleton (R p k) := by
                change Subsingleton (ZMod (p ^ (k : ℕ)))
                rw [he, pow_zero]
                infer_instance
              exact Subsingleton.elim _ _
            exact ⟨fun _ => 1, hh _, isUnit_one⟩
          | succ j => exact ⟨j, rfl⟩
        let j' : Fin m := ⟨j, by omega⟩
        obtain ⟨t, ht⟩ := k
        change t = j + 1 at hj
        subst t
        have ha : red (by omega : 1 ≤ j + 1) a = 0 :=
          (chart_no_other hp 1 _ _ a).mp h
        exact ⟨Sum.inr ⟨j', ⟨a, ha⟩⟩, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

private theorem count_formula (p m : ℕ) (hp : Nat.Prime p) :
    fixedPointCount p m = p ^ m + 2 * ∑ k ∈ Finset.range m, p ^ k := by
  let (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [split_count p m hp, Nat.card_sum, Nat.card_sigma, Nat.card_sigma]
  simp only [Nat.card_zmod, card_red_zero _ _ hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => p ^ k),
    Fin.sum_univ_eq_sum_range (fun k => p ^ k), Finset.sum_range_succ]
  omega

private theorem estimates (p m : ℕ) (hp : Nat.Prime p) (hm : 1 ≤ m) :
    fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k ∧
    (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 ∧
    p ^ m < fixedPointCount p m ∧ fixedPointCount p m ≤ 3 * p ^ m := by
  let S := ∑ k ∈ Finset.range m, p ^ k
  have hp₂ := hp.two_le
  have hp₁ : p - 1 + 1 = p := by omega
  have hg : (p - 1) * S + 1 = p ^ m := by
    simpa only [hp₁, mul_comm (p - 1)] using geom_sum_mul_add (p - 1) m
  have hf : fixedPointCount p m = p ^ m + 2 * S := count_formula p m hp
  have hf' : fixedPointCount p m = 1 + (p + 1) * S := by
    rw [hf, ← hg]
    have h : p - 1 + 2 = p + 1 := by omega
    rw [← h]
    ring
  refine ⟨by simpa only [Finset.mul_sum, S] using hf', ?_, ?_, ?_⟩
  · have h : (p - 1) * fixedPointCount p m + 2 = (p + 1) * p ^ m := by
      rw [hf', ← hg]
      nlinarith only [hp₁]
    rw [add_mul, one_mul] at h
    rw [pow_succ, mul_comm (p ^ m) p]
    omega
  · have hs : 0 < S := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      unfold S
      rw [Finset.sum_range_succ]
      have := pow_pos hp.pos j
      omega
    omega
  · have hle : S ≤ (p - 1) * S := by
      simpa using Nat.mul_le_mul_right S (show 1 ≤ p - 1 by omega)
    omega

end OMA.Mo323669Aux

open OMA.Mo323669Aux

theorem OMA.solution : type_of% @OMA.S_mo_323669.main := by
  constructor
  · intro n p m M hp _ hm hM W hw
    exact congruence n p m M hp hm hM W hw
  · constructor
    · exact estimates
    · intro m hm
      have h := (estimates 2 m Nat.prime_two hm).2.1
      rw [pow_succ] at h
      simpa only [Nat.reduceSub, one_mul, show ∀ a : ℕ, a * 2 + a = 3 * a by
        intro a
        omega] using h

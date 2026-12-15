import OMAStatements.S_mo_370354
import Mathlib

namespace OMA.S_mo_370354.Proof

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma counts :
    f4PosRoots.length = 24 ∧ e6PosRoots.length = 36 ∧
    e7PosRoots.length = 63 ∧ e8PosRoots.length = 120 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dual4 :
    ∀ i j : Fin 4, dotVec (f4Omegas i)
    (fun t => 2 * f4Simple j t / dotVec (f4Simple j) (f4Simple j)) = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dual6 :
    ∀ i j : Fin 6, dotVec (e6Omegas i)
    (e6Simple j) = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dual7 :
    ∀ i j : Fin 7, dotVec (e7Omegas i)
    (e7Simple j) = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma dual8 :
    ∀ i j : Fin 8, dotVec (e8Omegas i)
    (e8Simple j) = if i = j then 1 else 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma idx4 :
    ∀ i : Fin 4, dynkinIdxSU f4PosRoots f4Omegas 52 (fundWt i) =
    (![18, 882, 126, 6] : Fin 4 → ℚ) i := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma idx6 :
    ∀ i : Fin 6, dynkinIdxSU e6PosRoots e6Omegas 78 (fundWt i) =
    (![6, 24, 150, 1800, 150, 6] : Fin 6 → ℚ) i := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma idx7 :
    ∀ i : Fin 7, dynkinIdxSU e7PosRoots e7Omegas 133 (fundWt i) =
    (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) i := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma idx8 :
    ∀ i : Fin 8, dynkinIdxSU e8PosRoots e8Omegas 248 (fundWt i) =
    (![1500, 85500, 5292000, 8345660400, 141605100, 1778400, 14700, 60] : Fin 8 → ℚ) i := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma twice :
    dynkinIdxSU e7PosRoots e7Omegas 133 (fun j => if j = 6 then 2 else 0) = 660 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma roots :
    ∀ a ∈ e7PosRoots, ∀ i : Fin 7, 0 ≤ dotVec (e7Omegas i) a := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private lemma gram :
    ∀ i j : Fin 7, 0 ≤ dotVec (e7Omegas i) (e7Omegas j) := by decide +kernel

open MvPolynomial

private lemma const_zero {r : ℕ} {d v : Fin r → ℤ} {I : MvPolynomial (Fin r) ℤ → ℤ}
    (h : isDynkinDerivation d v I) (z : ℤ) : I (C z) = 0 := by
  have h1 := h.2.1 1 1
  simp only [mul_one, map_one, one_mul] at h1
  have ho : I 1 = 0 := by omega
  have hz := h.1 0 0
  rw [zero_add] at hz
  let f : MvPolynomial (Fin r) ℤ →+ ℤ := ⟨⟨I, by omega⟩, h.1⟩
  have he := map_zsmul f z (1 : MvPolynomial (Fin r) ℤ)
  rw [zsmul_eq_mul, mul_one, ← map_intCast (C : ℤ →+* MvPolynomial (Fin r) ℤ)] at he
  simpa [f, ho] using he

private lemma divides {r : ℕ} (d v : Fin r → ℤ) (I : MvPolynomial (Fin r) ℤ → ℤ)
    (g : ℤ) (h : isDynkinDerivation d v I) (hv : ∀ i, g ∣ v i)
    (p : MvPolynomial (Fin r) ℤ) : g ∣ I p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [const_zero h]; exact dvd_zero _
  | add p q hp hq => rw [h.1]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [h.2.1, h.2.2]
    exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right (hv i) _)

private def d : Fin 6 → ℤ := ![27, 78, 351, 2925, 351, 27]
private def v : Fin 6 → ℤ := ![6, 24, 150, 1800, 150, 6]
private def u : Fin 6 → ℤ := ![6, 12, 150, 900, 0, 0]
private def s : Fin 6 → Fin 6 := ![5, 1, 4, 3, 2, 0]

private lemma self_dual (I : MvPolynomial (Fin 6) ℤ → ℤ)
    (h : isDynkinDerivation d v I) (p : MvPolynomial (Fin 6) ℤ)
    (hp : dualE6 p = p) : (12 : ℤ) ∣ I p := by
  let D := mkDerivation ℤ (fun i : Fin 6 => (C (u i) : MvPolynomial (Fin 6) ℤ))
  let J := fun q => eval d (D q)
  have hj : isDynkinDerivation d u J := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simp only [J, map_add]
    · intro x y
      simp only [J, D.leibniz, smul_eq_mul, map_add, map_mul, add_comm]
    · intro i
      simp only [J, D, mkDerivation_X, eval_C]
  have hev (q : MvPolynomial (Fin 6) ℤ) : eval d (dualE6 q) = eval d q := by
    change eval d (rename s q) = _
    rw [eval_rename, show d ∘ s = d from by funext i; fin_cases i <;> rfl]
  have he (q : MvPolynomial (Fin 6) ℤ) : I q = J q + J (dualE6 q) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [show dualE6 (C a) = C a from rename_C s a, const_zero h, const_zero hj, add_zero]
    | add x y hx hy =>
      rw [map_add, h.1, hj.1, hj.1, hx, hy]
      ring
    | mul_X x i hx =>
      have hu : ∀ i, v i = u i + u (s i) := by decide
      rw [map_mul, h.2.1, hj.2.1, hj.2.1, hev, hev,
          show dualE6 (X i) = X (s i) from rename_X s i, h.2.2, hj.2.2, hj.2.2, hx, hu]
      ring
  obtain ⟨k, hk⟩ := divides d u J 6 hj (by decide) p
  exact ⟨k, by rw [he, hp, hk]; ring⟩

private abbrev W := Fin 7 → ℕ
private abbrev V := Fin 8 → ℚ
private abbrev idx := dynkinIdxSU e7PosRoots e7Omegas 133

private def wt (n : W) : V :=
  fun t => ((List.finRange 7).map fun i => (n i : ℚ) * e7Omegas i t).sum

private def rho : V := fun t => ((List.finRange 7).map fun i => e7Omegas i t).sum

private def Bounds (a b : ℚ) := 0 ≤ a ∧ a ≤ b

private lemma fixed {a : ℚ} (h : 0 ≤ a) : Bounds a a := ⟨h, le_rfl⟩

private lemma Bounds.add {a b c d : ℚ} (h : Bounds a b) (k : Bounds c d) :
    Bounds (a + c) (b + d) :=
  ⟨add_nonneg h.1 k.1, add_le_add h.2 k.2⟩

private lemma Bounds.mul {a b c d : ℚ} (h : Bounds a b) (k : Bounds c d) :
    Bounds (a * c) (b * d) :=
  ⟨mul_nonneg h.1 k.1, mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

private lemma Bounds.div {a b c : ℚ} (h : Bounds a b) (k : 0 ≤ c) :
    Bounds (a / c) (b / c) :=
  ⟨div_nonneg h.1 k, div_le_div_of_nonneg_right h.2 k⟩

private lemma prod_bounds (L : List V) (f g : V → ℚ)
    (h : ∀ a ∈ L, Bounds (f a) (g a)) :
    Bounds (L.map f).prod (L.map g).prod := by
  induction L with
  | nil => exact fixed zero_le_one
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

private lemma dot_comm (x y : V) : dotVec x y = dotVec y x := by
  simp only [dotVec, mul_comm]

private lemma dot_lin (x y z : V) (c : ℚ) :
    dotVec (fun t => c * x t + y t) z = c * dotVec x z + dotVec y z := by
  unfold dotVec
  generalize List.finRange 8 = L
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma wt_bounds {n m : W} (h : ∀ i, n i ≤ m i) {x y : V}
    (k : ∀ i, Bounds (dotVec (e7Omegas i) x) (dotVec (e7Omegas i) y)) :
    Bounds (dotVec (wt n) x) (dotVec (wt m) y) := by
  unfold wt
  generalize List.finRange 7 = L
  induction L with
  | nil => simp [Bounds, dotVec]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dot_lin, dot_lin]
    have hi : Bounds (n i) (m i) := ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (h i)⟩
    exact (hi.mul (k i)).add ih

private lemma rho_nonneg {x : V} (k : ∀ i, 0 ≤ dotVec (e7Omegas i) x) :
    0 ≤ dotVec rho x := by
  have he : rho = wt (fun _ => 1) := by
    funext t
    unfold wt rho
    simp
  rw [he]
  exact (wt_bounds (n := fun _ => 1) (fun _ => le_rfl) (fun i => fixed (k i))).1

private lemma dot_shift (x y z : V) (c : ℚ) :
    dotVec (fun t => x t + c * y t) z = c * dotVec y z + dotVec x z := by
  simpa only [add_comm] using dot_lin y x z c

private lemma mono_idx {n m : W} (h : ∀ i, n i ≤ m i) : idx n ≤ idx m := by
  have hw : Bounds (weylDim e7PosRoots e7Omegas n) (weylDim e7PosRoots e7Omegas m) := by
    apply prod_bounds
    intro a ha
    change Bounds (dotVec (fun t => wt n t + rho t) a / dotVec rho a)
      (dotVec (fun t => wt m t + rho t) a / dotVec rho a)
    have hr := rho_nonneg (roots a ha)
    have he (x : V) : dotVec (fun t => x t + rho t) a = dotVec rho a + dotVec x a := by
      simpa only [one_mul] using dot_shift x rho a 1
    rw [he, he]
    exact ((fixed hr).add (wt_bounds h (fun i => fixed (roots a ha i)))).div hr
  have hc : Bounds (dotVec (wt n) (fun t => wt n t + 2 * rho t))
      (dotVec (wt m) (fun t => wt m t + 2 * rho t)) := by
    apply wt_bounds h
    intro i
    rw [dot_comm (e7Omegas i), dot_comm (e7Omegas i), dot_shift, dot_shift]
    exact (fixed (mul_nonneg (by norm_num) (rho_nonneg (fun j => gram j i)))).add
      (wt_bounds h (fun j => fixed (gram j i)))
  exact ((hw.div (c := 133) (by norm_num)).mul hc).2

private lemma idx_zero : idx 0 = 0 := by
  simp [idx, dynkinIdxSU, dotVec]

private lemma basis_le {n : W} {i : Fin 7} (hi : 1 ≤ n i) :
    idx (fundWt i) ≤ idx n := by
  apply mono_idx
  intro j
  unfold fundWt
  split
  · subst j; exact hi
  · exact Nat.zero_le _

private lemma ge12 (n : W) (hn : n ≠ 0) : 12 ≤ idx n := by
  by_contra hl
  apply hn
  funext i
  change n i = 0
  by_contra hi
  apply hl
  refine le_trans ?_ (basis_le (i := i) (by omega))
  unfold idx
  rw [idx7]
  exact (by decide : ∀ j : Fin 7,
    (12 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) j) i

private lemma ge36 (n : W) (hn : n ≠ 0) (hp : (n 1 + n 4 + n 6) % 2 = 0) :
    36 ≤ idx n := by
  by_contra hl
  have hz (i : Fin 7) (hi : i ≠ 6) : n i = 0 := by
    by_contra hpos
    apply hl
    refine le_trans ?_ (basis_le (i := i) (by omega))
    unfold idx
    rw [idx7]
    exact (by decide : ∀ j : Fin 7, j ≠ 6 →
      (36 : ℚ) ≤ (![36, 360, 4680, 297000, 17160, 648, 12] : Fin 7 → ℚ) j) i hi
  have h6 : n 6 ≠ 0 := by
    intro he
    apply hn
    funext i
    by_cases hi : i = 6
    · subst i; exact he
    · exact hz i hi
  rw [hz 1 (by decide), hz 4 (by decide)] at hp
  apply hl
  refine le_trans ?_ (mono_idx (n := fun j => if j = 6 then 2 else 0) ?_)
  · unfold idx
    rw [twice]
    norm_num
  · intro j
    split
    · subst j; omega
    · exact Nat.zero_le _

private def Gap (x : ℚ) : Prop := x = 0 ∨ 12 ≤ x

private lemma Gap.add {x y : ℚ} (hx : Gap x) (hy : Gap y) : Gap (x + y) := by
  rcases hx with rfl | hx
  · rwa [zero_add]
  rcases hy with rfl | hy
  · exact Or.inr (by linarith)
  · exact Or.inr (by linarith)

private lemma sum_gap (L : List W) (f : W → ℚ) (h : ∀ n ∈ L, Gap (f n)) :
    Gap (L.map f).sum := by
  induction L with
  | nil => exact Or.inl rfl
  | cons n l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (h n List.mem_cons_self).add (ih fun m hm => h m (List.mem_cons_of_mem _ hm))

private lemma ordinary (L : List W) : Gap (L.map idx).sum := by
  apply sum_gap
  intro n _
  by_cases hn : n = 0
  · subst n; exact Or.inl idx_zero
  · exact Or.inr (ge12 n hn)

private lemma exclude (k : ℤ) {x : ℚ} (hx : Gap x) (he : ((6 : ℤ) : ℚ) = k * x) :
    False := by
  push_cast at he
  rcases hx with rfl | hx
  · norm_num at he
  by_cases hk : k ≤ 0
  · have hk' : (k : ℚ) ≤ 0 := by exact_mod_cast hk
    have := mul_nonpos_of_nonpos_of_nonneg hk' (show 0 ≤ x by linarith)
    linarith
  · have hk' : (1 : ℚ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have := mul_le_mul_of_nonneg_right hk' (show 0 ≤ x by linarith)
    linarith

private lemma not_six : ¬ isClassicalE7 6 := by
  rintro (⟨k, L, he⟩ | ⟨k, A, B, ho, he⟩)
  · exact exclude k (ordinary L) he
  · have ha : Gap (A.map (fun n => idx n / 2)).sum := by
      apply sum_gap
      intro n hn
      by_cases h : n = 0
      · subst n; exact Or.inl (by rw [idx_zero, zero_div])
      · exact Or.inr (by linarith [ge36 n h (ho n hn)])
    exact exclude k (ha.add (ordinary B)) he

private lemma classical_mul (m : ℤ) (hm : 2 ≤ |m|) : isClassicalE7 (6 * m) := by
  have hn : 2 ≤ m.natAbs := by
    rw [← Int.natCast_natAbs] at hm
    omega
  have hab : ∃ a b : ℕ, m.natAbs = 3 * a + 2 * b := by
    by_cases h : m.natAbs % 2 = 0
    · exact ⟨0, m.natAbs / 2, by omega⟩
    · exact ⟨1, (m.natAbs - 3) / 2, by omega⟩
  obtain ⟨a, b, hab⟩ := hab
  right
  refine ⟨m.sign, List.replicate a (fundWt 0), List.replicate b (fundWt 6), ?_, ?_⟩
  · intro n hn'
    rw [(List.mem_replicate.mp hn').2]
    decide
  · have h0 : idx (fundWt 0) = 36 := idx7 0
    have h6 : idx (fundWt 6) = 12 := idx7 6
    have hs : (m.sign : ℚ) * (3 * (a : ℚ) + 2 * (b : ℚ)) = m := by
      have hh := Int.sign_mul_natAbs m
      rw [hab] at hh
      exact_mod_cast hh
    rw [List.map_replicate, List.map_replicate, List.sum_replicate, List.sum_replicate,
      nsmul_eq_mul, nsmul_eq_mul]
    change ((6 * m : ℤ) : ℚ) = (m.sign : ℚ) * (a * (idx (fundWt 0) / 2) + b * idx (fundWt 6))
    rw [h0, h6]
    push_cast
    linear_combination -6 * hs

private lemma virtual_six : isVirtuallyClassicalE7 6 := by
  let H := AddSubgroup.closure {x : ℤ | isClassicalE7 x}
  have h18 : (18 : ℤ) ∈ H := AddSubgroup.subset_closure (classical_mul 3 (by decide))
  have h12 : (12 : ℤ) ∈ H := AddSubgroup.subset_closure (classical_mul 2 (by decide))
  exact H.sub_mem h18 h12

private lemma virtual_mul (c : ℤ) (hc : 6 ∣ c) : isVirtuallyClassicalE7 c := by
  obtain ⟨k, rfl⟩ := hc
  let H := AddSubgroup.closure {x : ℤ | isClassicalE7 x}
  change (6 : ℤ) * k ∈ H
  have hz := H.zsmul_mem (show (6 : ℤ) ∈ H from virtual_six) k
  simpa only [zsmul_eq_mul, Int.cast_id, mul_comm] using hz

end OMA.S_mo_370354.Proof

open OMA.S_mo_370354.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_370354.main := by
  exact ⟨⟨counts, dual4, dual6, dual7, dual8, idx4, idx6, idx7, twice, idx8⟩,
    ⟨divides, self_dual⟩, ⟨ge12, ge36⟩,
    ⟨⟨virtual_six, not_six⟩, virtual_mul, classical_mul⟩⟩

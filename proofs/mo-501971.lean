import OMAStatements.S_mo_501971
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_501971.Proof

private lemma fold_sum {α : Type} (l : List α) (f : α → Int) (z : Int) :
    l.foldl (fun s j => s + f j) z = z + (l.map f).sum := by
  induction l generalizing z with
  | nil => simp
  | cons j l ih => simp [ih, add_assoc]

private lemma fold_fin {N : Nat} (f : Fin N → Int) :
    (List.finRange N).foldl (fun s j => s + f j) 0 = ∑ j, f j := by
  rw [fold_sum, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

private lemma w_nonneg {N : Nat} (r a : Fin N → Nat) (R p q : Nat) (j : Fin N) :
    0 ≤ wTerm r a R p q j := by
  unfold wTerm
  positivity

private lemma w_pos {N : Nat} {r a : Fin N → Nat} {R p q : Nat} {j : Fin N}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a j) : 0 < wTerm r a R p q j := by
  unfold wTerm
  positivity

private lemma pair_sum {α : Type} [Fintype α] (x u v : α → Int) :
    (∑ j, ∑ k, (x j - x k) * (v j * u k - u j * v k)) =
      2 * ((∑ j, x j * v j) * (∑ j, u j) -
        (∑ j, x j * u j) * (∑ j, v j)) := by
  have hex (j k : α) : (x j - x k) * (v j * u k - u j * v k) =
      (x j * v j * u k - x j * u j * v k) +
        (u j * (x k * v k) - v j * (x k * u k)) := by ring
  simp only [hex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

private lemma cross_le {N : Nat} (r a : Fin N → Nat) (R p₁ q₁ p₂ q₂ : Nat)
    {j k : Fin N} (hR : r j ≤ R) (hkj : r k ≤ r j)
    (hpq : p₁ * q₂ ≤ p₂ * q₁) :
    wTerm r a R p₂ q₂ k * wTerm r a R p₁ q₁ j ≤
      wTerm r a R p₂ q₂ j * wTerm r a R p₁ q₁ k := by
  let d := r j - r k
  have h₁ : 2 * r j = 2 * r k + 2 * d := by dsimp [d]; omega
  have h₂ : 2 * (R - r k) = 2 * (R - r j) + 2 * d := by dsimp [d]; omega
  let B : Int := (a j : Int) * (a k : Int) *
    ((p₁ : Int) * p₂) ^ (2 * r k) * ((q₁ : Int) * q₂) ^ (2 * (R - r j))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hc : (p₁ : Int) * q₂ ≤ (p₂ : Int) * q₁ := by exact_mod_cast hpq
  calc
    _ = B * ((p₁ : Int) * q₂) ^ (2 * d) := by
      simp only [B, wTerm, h₁, h₂, pow_add, mul_pow]
      ring
    _ ≤ B * ((p₂ : Int) * q₁) ^ (2 * d) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc _) hB
    _ = _ := by
      simp only [B, wTerm, h₁, h₂, pow_add, mul_pow]
      ring

private lemma monomial_le (p q D : Int) (R m r : Nat)
    (hp : 0 ≤ p) (hD : 1 ≤ D) (hpD : p * D ≤ q) (hm : m < r) (hr : r ≤ R) :
    D * (p ^ (2 * r) * q ^ (2 * (R - r))) ≤ p ^ (2 * m) * q ^ (2 * (R - m)) := by
  let k := 2 * (r - m) - 1
  have h₁ : 2 * r = 2 * m + (k + 1) := by dsimp [k]; omega
  have h₂ : 2 * (R - m) = 2 * (R - r) + (k + 1) := by dsimp [k]; omega
  have hpq : p ≤ q := le_trans (by simpa using mul_le_mul_of_nonneg_left hD hp) hpD
  have hq : 0 ≤ q := hp.trans hpq
  have hd : D * p ^ (k + 1) ≤ q ^ (k + 1) := by
    rw [pow_succ, pow_succ]
    calc
      D * (p ^ k * p) = p ^ k * (p * D) := by ring
      _ ≤ q ^ k * q :=
        mul_le_mul (pow_le_pow_left₀ hp hpq _) hpD (by positivity) (by positivity)
  rw [h₁, h₂]
  simp only [pow_add]
  calc
    _ = (p ^ (2 * m) * q ^ (2 * (R - r))) * (D * p ^ k * p) := by ring
    _ ≤ (p ^ (2 * m) * q ^ (2 * (R - r))) * (q ^ k * q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_succ, mul_assoc] using hd
    _ = _ := by ring

end OMA.S_mo_501971.Proof

open OMA.S_mo_501971 OMA.S_mo_501971.Proof

theorem OMA.solution : type_of% @OMA.S_mo_501971.main := by
  constructor
  · intro N R r a hr ha
    simp only [knNormSq, knMomentNum, knSecondNum, fold_fin]
    let w := wTerm r a R
    let x (j : Fin N) : Int := r j
    have wn (p q : Nat) (j : Fin N) : 0 ≤ w p q j := w_nonneg r a R p q j
    have wz (p q : Nat) (j : Fin N) (h : a j = 0) : w p q j = 0 := by
      simp [w, wTerm, h]
    have wp (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
        0 < ∑ j, w p q j := by
      obtain ⟨j, hj⟩ := ha
      exact (w_pos hp hq hj).trans_le
        (Finset.single_le_sum (fun k _ => wn p q k) (Finset.mem_univ j))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q hp hq
      let F (j k : Fin N) := (x j - x k) ^ 2 * w p q j * w p q k
      have hF (j k : Fin N) : 0 ≤ F j k := by
        dsimp [F]
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (wn p q j)) (wn p q k)
      have hinner (j : Fin N) : 0 ≤ ∑ k, F j k :=
        Finset.sum_nonneg fun k _ => hF j k
      have hid : (∑ j, ∑ k, F j k) =
          2 * ((∑ j, x j * x j * w p q j) * (∑ j, w p q j) -
            (∑ j, x j * w p q j) * (∑ j, x j * w p q j)) := by
        convert pair_sum x (w p q) (fun j => x j * w p q j) using 1
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
            dsimp [F]
            ring
        · simp only [mul_assoc]
      have hsum : 0 ≤ ∑ j, ∑ k, F j k :=
        Finset.sum_nonneg fun j _ => hinner j
      refine ⟨wp p q hp hq, ?_, ?_⟩
      · change (∑ j, x j * w p q j) * (∑ j, x j * w p q j) ≤
          (∑ j, x j * x j * w p q j) * (∑ j, w p q j)
        omega
      · change ((∑ j, x j * w p q j) * (∑ j, x j * w p q j) =
          (∑ j, x j * x j * w p q j) * (∑ j, w p q j)) ↔ _
        have hz : (∑ j, ∑ k, F j k) = 0 ↔
            ∀ j k : Fin N, F j k = 0 := by
          simp [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hinner j),
            Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hF _ k)]
        constructor
        · intro he j k hj hk
          have h := hz.mp (by omega) j k
          have hj' : w p q j ≠ 0 := (w_pos hp hq hj).ne'
          have hk' : w p q k ≠ 0 := (w_pos hp hq hk).ne'
          have hd : x j - x k = 0 := by
            simpa [F, pow_two, mul_eq_zero, hj', hk'] using h
          dsimp [x] at hd
          omega
        · intro he
          have hz' : (∑ j, ∑ k, F j k) = 0 := hz.mpr fun j k => by
            by_cases hj : a j = 0
            · simp [F, wz p q j hj]
            by_cases hk : a k = 0
            · simp [F, wz p q k hk]
            · have h : x j = x k := by
                dsimp [x]
                rw [he j k (Nat.pos_of_ne_zero hj) (Nat.pos_of_ne_zero hk)]
              simp [F, h]
          omega
    · intro p₁ q₁ p₂ q₂ _ _ _ _ h
      have hid := pair_sum x (w p₁ q₁) (w p₂ q₂)
      have hs : 0 ≤ ∑ j, ∑ k, (x j - x k) *
          (w p₂ q₂ j * w p₁ q₁ k - w p₁ q₁ j * w p₂ q₂ k) := by
        apply Finset.sum_nonneg
        intro j _
        apply Finset.sum_nonneg
        intro k _
        rcases le_total (r k) (r j) with hjk | hkj
        · have hw := cross_le r a R p₁ q₁ p₂ q₂ (hr j) hjk h
          rw [mul_comm (w p₁ q₁ j) (w p₂ q₂ k)]
          exact mul_nonneg (by dsimp [x]; omega) (sub_nonneg.mpr hw)
        · have hw := cross_le r a R p₁ q₁ p₂ q₂ (hr k) hkj h
          rw [mul_comm (w p₁ q₁ j) (w p₂ q₂ k)]
          exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [x]; omega) (sub_nonpos.mpr hw)
      change (∑ j, x j * w p₁ q₁ j) * (∑ j, w p₂ q₂ j) ≤
        (∑ j, x j * w p₂ q₂ j) * (∑ j, w p₁ q₁ j)
      omega
    · intro r₀ h p q _ _
      have he : (∑ j, x j * w p q j) = (r₀ : Int) * (∑ j, w p q j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : a j = 0
        · simp [wz p q j hj]
        · simp [x, h j (Nat.pos_of_ne_zero hj)]
      refine ⟨he, ?_⟩
      change -(∑ j, x j * w p q j) = -(r₀ : Int) * (∑ j, w p q j)
      rw [he]
      ring
    · intro m hm hmex
      constructor
      · intro p q _ _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : a j = 0
        · change (m : Int) * w p q j ≤ x j * w p q j
          simp [wz p q j hj]
        · exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast hm j (Nat.pos_of_ne_zero hj)) (wn p q j)
      · intro e₁ e₂ he₁ _
        let C : Int := ∑ j : Fin N, (R : Int) * (a j : Int)
        have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => by positivity
        let D := e₂ * C.toNat + 1
        have hD : 0 < D := Nat.succ_pos _
        have hDc : (D : Int) = (e₂ : Int) * C + 1 := by
          simp [D, Int.toNat_of_nonneg hC]
        refine ⟨D, hD, ?_⟩
        intro p q hp hq hpD
        let B : Int := (p : Int) ^ (2 * m) * (q : Int) ^ (2 * (R - m))
        have hB : 0 ≤ B := by dsimp [B]; positivity
        have hBnorm : B ≤ ∑ j, w p q j := by
          obtain ⟨j, hj, hjm⟩ := hmex
          refine le_trans ?_
            (Finset.single_le_sum (fun k _ => wn p q k) (Finset.mem_univ j))
          have ha' : (1 : Int) ≤ (a j : Int) := by exact_mod_cast hj
          simpa [w, wTerm, hjm, B, mul_assoc] using
            mul_le_mul_of_nonneg_right ha' hB
        let L (j : Fin N) := (x j - (m : Int)) * w p q j
        have hL : (∑ j, L j) = (∑ j, x j * w p q j) - (m : Int) * (∑ j, w p q j) := by
          simp only [L, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        have hbound : (D : Int) * (∑ j, L j) ≤ C * B := by
          rw [Finset.mul_sum]
          change (∑ j, (D : Int) * L j) ≤ (∑ j : Fin N, (R : Int) * (a j : Int)) * B
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro j _
          by_cases hj : a j = 0
          · simp [L, wz p q j hj, hj]
          by_cases hjm : m < r j
          · have hw : (D : Int) * w p q j ≤ (a j : Int) * B := by
              have hb := monomial_le (p : Int) (q : Int) (D : Int) R m (r j)
                (by positivity) (by exact_mod_cast hD)
                (by exact_mod_cast hpD.le) hjm (hr j)
              simpa [w, wTerm, B, mul_left_comm, mul_assoc] using
                mul_le_mul_of_nonneg_left hb (Int.natCast_nonneg (a j))
            have hx : x j - (m : Int) ≤ (R : Int) := by
              have := hr j
              dsimp [x]
              omega
            calc
              _ = (x j - (m : Int)) * ((D : Int) * w p q j) := by dsimp [L]; ring
              _ ≤ (R : Int) * ((a j : Int) * B) :=
                mul_le_mul hx hw (mul_nonneg (by positivity) (wn p q j)) (by positivity)
              _ = _ := by ring
          · have h' : r j = m := by
              have := hm j (Nat.pos_of_ne_zero hj)
              omega
            simp only [L, x, h', sub_self, zero_mul, mul_zero]
            positivity
        let Z : Int := ∑ j, w p q j
        have hZ : 0 < Z := wp p q hp hq
        have hDZ : (e₂ : Int) * (C * B) < (D : Int) * Z := by
          calc
            _ = ((e₂ : Int) * C) * B := by ring
            _ ≤ ((e₂ : Int) * C) * Z :=
              mul_le_mul_of_nonneg_left hBnorm (mul_nonneg (by positivity) hC)
            _ < (D : Int) * Z :=
              mul_lt_mul_of_pos_right (by rw [hDc]; omega) hZ
        have hlt : (e₂ : Int) * (∑ j, L j) < Z := by
          apply lt_of_mul_lt_mul_left _ (show (0 : Int) ≤ (D : Int) by positivity)
          calc
            _ = (e₂ : Int) * ((D : Int) * (∑ j, L j)) := by ring
            _ ≤ (e₂ : Int) * (C * B) := mul_le_mul_of_nonneg_left hbound (by positivity)
            _ < _ := hDZ
        have hε : (1 : Int) ≤ (e₁ : Int) := by exact_mod_cast he₁
        have hZZ : Z ≤ (e₁ : Int) * Z := by
          simpa using mul_le_mul_of_nonneg_right hε hZ.le
        exact (hL ▸ hlt).trans_le hZZ
  · intro M n I vol S H hadd hmul hvol
    have hfact : 0 < factNat n := by
      induction n with
      | zero => simp [factNat]
      | succ k ih => simpa only [factNat] using Nat.mul_pos (Nat.succ_pos k) ih
    have hconst (c : Int) : I (fun _ => c) = c * vol := by
      simpa [hvol] using hmul c (fun _ => 1)
    let T (x : M) := vol * S x - I S
    have hmean : I T = 0 := by
      have h : T = (fun x => vol * S x + -I S) := by
        funext x
        dsimp [T]
        ring
      rw [h, hadd, hmul, hconst]
      ring
    have hshift (c : Int) : futakiNum I vol S (fun x => H x + c) = futakiNum I vol S H := by
      change I (fun x => (H x + c) * T x) = I (fun x => H x * T x)
      simp only [add_mul, hadd, hmul, hmean, mul_zero, add_zero]
    refine ⟨hfact, hmean, hshift, ?_, ?_⟩
    · intro cRe cIm Fval hF
      have hre : futakiNum I vol S (fun _ => cRe) = 0 := by
        change I (fun x => cRe * T x) = 0
        rw [hmul, hmean, mul_zero]
      rw [hre, hshift, hF]
    · intro s₀ hS
      have hIS : I S = s₀ * vol := by rw [show S = fun _ => s₀ from funext hS, hconst]
      have hz : (fun x => H x * T x) = (fun _ => (0 : Int)) := by
        funext x
        simp only [T, hS x, hIS]
        ring
      change I (fun x => H x * T x) = 0
      rw [hz, hconst, zero_mul]

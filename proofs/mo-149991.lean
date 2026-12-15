import OMAStatements.S_mo_149991

namespace OMA.S_mo_149991.Sol

private theorem sumUpTo_mod_congr (p : Nat) {F G : Nat → Nat} (n : Nat)
    (h : ∀ k, k ≤ n → F k % p = G k % p) : sumUpTo F n % p = sumUpTo G n % p := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [sumUpTo]
    rw [Nat.add_mod, ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl _),
      ← Nat.add_mod]

private theorem sumUpTo_zero_tail (F : Nat → Nat) (a : Nat) :
    ∀ r, (∀ i, 1 ≤ i → i ≤ r → F (a + i) = 0) → sumUpTo F (a + r) = sumUpTo F a
  | 0, _ => by simp
  | r + 1, h => by
    have h1 := sumUpTo_zero_tail F a r (fun i hi hir => h i hi (Nat.le_succ_of_le hir))
    have h2 := h (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) (Nat.le_refl _)
    change sumUpTo F (a + r) + F (a + (r + 1)) = sumUpTo F a
    rw [h2, Nat.add_zero, h1]

private theorem sumUpTo_mul_filter (p : Nat) (hp : 0 < p) (F : Nat → Nat) :
    ∀ m, (∀ k, k ≤ p * m → k % p ≠ 0 → F k = 0) →
      sumUpTo F (p * m) = sumUpTo (fun j => F (p * j)) m
  | 0, _ => by simp [sumUpTo]
  | m + 1, h => by
    have ih := sumUpTo_mul_filter p hp F m (fun k hk hmod =>
      h k (Nat.le_trans hk (Nat.mul_le_mul_left p (Nat.le_succ m))) hmod)
    have hstep : p * (m + 1) = (p * m + (p - 1)) + 1 := by
      rw [Nat.mul_succ]
      omega
    rw [hstep]
    simp only [sumUpTo]
    have htail : sumUpTo F (p * m + (p - 1)) = sumUpTo F (p * m) := by
      apply sumUpTo_zero_tail
      intro i hi hir
      apply h (p * m + i)
      · omega
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (show i < p by omega)]
        omega
    rw [htail, ih, ← hstep]

private theorem mulSeries_hasseQ (p : Nat) (f : Nat → Nat) (n : Nat) :
    mulSeries p (hasseQ p) f n = f n % p := by
  have hzero : sumUpTo (fun k => hasseQ p k * f (n - k)) (0 + n) =
      sumUpTo (fun k => hasseQ p k * f (n - k)) 0 := by
    apply sumUpTo_zero_tail
    intro i hi _
    simp [hasseQ, show i ≠ 0 by omega]
  rw [Nat.zero_add] at hzero
  rw [mulSeries, hzero]
  simp only [sumUpTo, hasseQ, ↓reduceIte, Nat.sub_zero, Nat.mod_mul_mod, Nat.one_mul]

private theorem up_mulSeries_hasseQ (p : Nat) (f : Nat → Nat) (n : Nat) :
    Up p (mulSeries p (hasseQ p) f) n = Up p f n := by
  simp only [Up, mulSeries_hasseQ, Nat.mod_mod]

private theorem up_mulSeries_vp (p : Nat) (hp : 0 < p) (f g : Nat → Nat) (n : Nat) :
    Up p (mulSeries p f (Vp p g)) n = mulSeries p (Up p f) g n := by
  simp only [Up, mulSeries, Nat.mod_mod]
  have hfilt : sumUpTo (fun k => f k * Vp p g (p * n - k)) (p * n) =
      sumUpTo (fun j => f (p * j) * Vp p g (p * n - p * j)) n := by
    apply sumUpTo_mul_filter p hp
    intro k hk hmod
    have hsub : (p * n - k) % p ≠ 0 := by
      intro h0
      have hd : p ∣ p * n - k := Nat.dvd_of_mod_eq_zero h0
      apply hmod
      apply Nat.mod_eq_zero_of_dvd
      apply (Nat.dvd_add_right hd).mp
      rw [Nat.sub_add_cancel hk]
      exact Nat.dvd_mul_right p n
    simp [Vp, hsub]
  rw [hfilt]
  apply sumUpTo_mod_congr
  intro j _
  rw [← Nat.mul_sub_left_distrib]
  simp only [Vp, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ hp,
    Nat.mul_mod_mod, Nat.mod_mul_mod]

private theorem sumUpToZ_split2 (F : Nat → Int) :
    ∀ m, sumUpToZ F (m + 2) = F 0 + F 1 + sumUpToZ (fun k => F (k + 2)) m
  | 0 => rfl
  | m + 1 => by
    change sumUpToZ F (m + 2) + F (m + 3) =
      F 0 + F 1 + (sumUpToZ (fun k => F (k + 2)) m + F (m + 3))
    rw [sumUpToZ_split2 F m, Int.add_assoc]

private def mkQ (A H : Nat → Int) (u : Int) : Nat → Int
  | 0 => u * H 1
  | m + 1 => u * (H (m + 2) - sumUpToZ (fun j => A (j + 2) * mkQ A H u (m - j)) m)
termination_by n => n
decreasing_by omega

private theorem local_div (p : Nat) (A H : Nat → Int)
    (hA0 : A 0 % (p : Int) = 0)
    (hA1 : ∃ u : Int, (u * A 1) % (p : Int) = 1 % (p : Int)) :
    (∃ Q : Nat → Int, ∀ n : Nat, mulSeriesZ p A Q n = H n % (p : Int)) ↔
    H 0 % (p : Int) = 0 := by
  have hz (x : Int) : (A 0 * x) % (p : Int) = 0 := by
    rw [Int.mul_emod, hA0, Int.zero_mul, Int.zero_emod]
  constructor
  · rintro ⟨Q, hQ⟩
    exact (hQ 0).symm.trans (hz (Q 0))
  · intro hH0
    rcases hA1 with ⟨u, hu⟩
    have hunit (x : Int) : (A 1 * (u * x)) % (p : Int) = x % (p : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm (A 1) u, Int.mul_emod, hu, ← Int.mul_emod,
        Int.one_mul]
    have hpair (x y : Int) :
        (A 0 * x + A 1 * (u * y)) % (p : Int) = y % (p : Int) := by
      rw [Int.add_emod, hz, Int.zero_add, Int.emod_emod, hunit]
    refine ⟨mkQ A H u, ?_⟩
    intro n
    match n with
    | 0 => exact (hz _).trans hH0.symm
    | 1 =>
      change (A 0 * mkQ A H u 1 + A 1 * mkQ A H u 0) % (p : Int) = H 1 % (p : Int)
      rw [mkQ.eq_1, hpair]
    | m + 2 =>
      rw [mulSeriesZ, sumUpToZ_split2]
      have hsub : ∀ k, m + 2 - (k + 2) = m - k := fun k => by omega
      simp only [hsub, Nat.sub_zero, show m + 2 - 1 = m + 1 by omega]
      rw [mkQ.eq_2 A H u m, Int.add_emod, hpair, ← Int.add_emod, Int.sub_add_cancel]

end OMA.S_mo_149991.Sol

open OMA.S_mo_149991 OMA.S_mo_149991.Sol

theorem OMA.solution : type_of% @OMA.S_mo_149991.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp f n
    refine ⟨?_, mulSeries_hasseQ p f n, up_mulSeries_hasseQ p f n, ?_, ?_⟩
    · simp only [Up, Vp, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ hp, Nat.mod_mod]
    · simp only [thetaOp, Vp]
      split
      · rename_i h
        rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
      · simp
    · simp only [Up, thetaOp, Nat.mod_mod]
      rw [Nat.mul_assoc, Nat.mul_mod_right]
  · exact up_mulSeries_vp
  · intro p _ f df n
    rw [up_mulSeries_hasseQ]
  · intro p _ A H hA0 hA1
    exact local_div p A H hA0 hA1

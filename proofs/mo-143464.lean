import OMAStatements.S_mo_143464
import Mathlib

open OMA.S_mo_143464
open scoped BigOperators

namespace OMA.Mo143464

private theorem coord_le_budget {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i)
    {x : Fin n → ℕ} {T : ℝ} (hx : (∑ i, v i * (x i : ℝ)) ≤ T) (i : Fin n) :
    (x i : ℝ) ≤ T / v i := by
  apply (le_div_iff₀ (hv i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => v j * (x j : ℝ))
    (fun j _ => mul_nonneg (hv j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans hx

private theorem finiteFiber {n : ℕ} (w : Fin n → ℕ) {v : Fin n → ℝ}
    (hv : ∀ i, 0 < v i) (D : ℕ) (T : ℝ) :
    Finite {x : Fin n → ℕ // Feasible w v D T x} := by
  let f (x : {x : Fin n → ℕ // Feasible w v D T x}) (i : Fin n) :
      Fin (⌊T / v i⌋₊ + 1) :=
    ⟨x.1 i, Nat.lt_succ_of_le (Nat.le_floor (coord_le_budget hv x.2.2 i))⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i)))

private theorem discrete {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) ∧
        (∀ E : ℕ, count w v E T = count w v D T → D ≤ E) ∧
        ∃ x : Fin (d + 2) → ℕ, Feasible w v D T x ∧ x (Fin.last (d+1)) = 0 := by
  classical
  let B := ∑ i, w i * ⌊T / v i⌋₊
  have hb (E : ℕ) (x : Fin (d + 2) → ℕ) (hx : Feasible w v E T x) : E ≤ B := by
    rw [← hx.1]
    exact Finset.sum_le_sum (fun i _ =>
      Nat.mul_le_mul_left _ (Nat.le_floor (coord_le_budget hv hx.2 i)))
  have hz (E : ℕ) (hE : B < E) : count w v E T = 0 := by
    have : IsEmpty {x : Fin (d + 2) → ℕ // Feasible w v E T x} :=
      ⟨fun x => (Nat.not_le_of_lt hE) (hb E x.1 x.2)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  have hmax : ∃ D : ℕ, ∀ E : ℕ, count w v E T ≤ count w v D T := by
    have hn : (Finset.range (B + 1)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
    obtain ⟨D, _, hD⟩ := Finset.exists_max_image _ (fun E => count w v E T) hn
    refine ⟨D, fun E => ?_⟩
    by_cases hE : E ≤ B
    · exact hD E (Finset.mem_range.mpr (Nat.lt_succ_of_le hE))
    · rw [hz E (Nat.lt_of_not_ge hE)]
      exact Nat.zero_le _
  let D := Nat.find hmax
  have hD : ∀ E : ℕ, count w v E T ≤ count w v D T := Nat.find_spec hmax
  have hmin (E : ℕ) (hE : count w v E T = count w v D T) : D ≤ E :=
    Nat.find_min' hmax (fun F => hE ▸ hD F)
  refine ⟨D, hD, hmin, ?_⟩
  by_contra hn
  let j := Fin.last (d + 1)
  have hj (x : {x : Fin (d + 2) → ℕ // Feasible w v D T x}) :
      0 < x.1 j := Nat.pos_of_ne_zero (fun he => hn ⟨x.1, x.2, he⟩)
  have hzero : (0 : ℕ) < count w v 0 T := by
    letI := finiteFiber w hv 0 T
    letI : Nonempty {x : Fin (d + 2) → ℕ // Feasible w v 0 T x} :=
      ⟨⟨fun _ => 0, by simpa [Feasible] using hT⟩⟩
    exact Nat.card_pos
  letI := finiteFiber w hv D T
  have hpos : (0 : ℕ) < count w v D T := hzero.trans_le (hD 0)
  have hx : Nonempty {x : Fin (d + 2) → ℕ // Feasible w v D T x} := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) (Nat.card_eq_zero.mpr (Or.inl h))
  have hq : w j ≤ D := by
    obtain ⟨x⟩ := hx
    have h := Finset.single_le_sum (f := fun i => w i * x.1 i)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [x.2.1] at h
    exact (by simpa using Nat.mul_le_mul_left (w j) (hj x) :
      w j ≤ w j * x.1 j).trans h
  let E := D - w j
  letI := finiteFiber w hv E T
  let f (x : {x : Fin (d + 2) → ℕ // Feasible w v D T x}) :
      {x : Fin (d + 2) → ℕ // Feasible w v E T x} := by
    let y := Function.update x.1 j (x.1 j - 1)
    have hle (i : Fin (d + 2)) : y i ≤ x.1 i := by
      by_cases hi : i = j
      · subst i
        simp [y]
      · simp [y, Function.update_of_ne hi]
    refine ⟨y, ?_, ?_⟩
    · have hsum : (∑ i, w i * y i) + w j = D := by
        have hxy (i) (hi : i ∈ Finset.univ.erase j) : w i * y i = w i * x.1 i := by
          simp [y, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        rw [Finset.sum_congr rfl hxy, add_assoc]
        have hj' : y j + 1 = x.1 j := by simp [y, Nat.sub_add_cancel (hj x)]
        have hmul : w j * y j + w j = w j * x.1 j := by
          simpa only [Nat.mul_add, Nat.mul_one] using congrArg (w j * ·) hj'
        rw [hmul, Finset.sum_erase_add]
        · exact x.2.1
        · exact Finset.mem_univ _
      dsimp [E]
      omega
    · exact (Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle i)) (hv i).le)).trans x.2.2
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    have h := congrFun (congrArg Subtype.val hab) i
    change Function.update a.1 j (a.1 j - 1) i =
      Function.update b.1 j (b.1 j - 1) i at h
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self] at h
      have ha := hj a
      have hb' := hj b
      omega
    · simpa only [Function.update_of_ne hi] using h
  have hc : count w v D T ≤ count w v E T := Nat.card_le_card_of_injective f hf
  have := hmin E (le_antisymm (hD E) hc)
  have hq' := hw j
  dsimp [E] at this
  omega


open MeasureTheory Set
open scoped Pointwise ENNReal

private def region {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (s t : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ 0 ≤ lastCoordinate w s y ∧
    (∑ i, v i.castSucc * y i) + v (Fin.last (d+1)) * lastCoordinate w s y ≤ t}

private theorem last_pos {d : ℕ} {w : Fin (d + 2) → ℕ} (hw : ∀ i, 0 < w i) :
    0 < (w (Fin.last (d + 1)) : ℝ) := by exact_mod_cast hw _

private theorem prefix_degree {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hw : ∀ i, 0 < w i) {s : ℝ} {y : Fin (d + 1) → ℝ} :
    (∑ i, (w i.castSucc : ℝ) * y i) +
      (w (Fin.last (d + 1)) : ℝ) * lastCoordinate w s y = s := by
  unfold lastCoordinate
  rw [mul_comm _ (_ / _), div_mul_cancel₀ _ (last_pos hw).ne']
  ring

private theorem mul_smul_sum {ι : Type*} [Fintype ι] (a y : ι → ℝ) (r : ℝ) :
    (∑ i, a i * (r • y) i) = r * ∑ i, a i * y i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Pi.smul_apply, mul_left_comm]

private theorem last_smul {d : ℕ} (w : Fin (d + 2) → ℕ) (r s : ℝ)
    (y : Fin (d + 1) → ℝ) :
    lastCoordinate w (r * s) (r • y) = r * lastCoordinate w s y := by
  unfold lastCoordinate
  rw [mul_smul_sum, ← mul_sub, mul_div_assoc]

private theorem region_smul {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    r • region w v s t = region w v (r * s) (r * t) := by
  have hm (y : Fin (d + 1) → ℝ) :
      r • y ∈ region w v (r * s) (r * t) ↔ y ∈ region w v s t := by
    change ((∀ i, 0 ≤ (r • y) i) ∧ _ ∧ _) ↔ _
    change ((∀ i, 0 ≤ (r • y) i) ∧ 0 ≤ lastCoordinate w (r * s) (r • y) ∧
      (∑ i, v i.castSucc * (r • y) i) +
        v (Fin.last (d+1)) * lastCoordinate w (r * s) (r • y) ≤ r * t) ↔ _
    rw [last_smul, mul_smul_sum]
    simp only [region, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm (v _) r, ← mul_add]
    simp only [mul_nonneg_iff_of_pos_left hr, mul_le_mul_iff_right₀ hr]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hm x).mpr hx
  · intro hy
    have he : r • (r⁻¹ • y) = y := by simp [smul_smul, hr.ne']
    exact ⟨r⁻¹ • y, (hm _).mp (by rwa [he]), he⟩

private theorem vol_smul {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (S : Set (Fin m → ℝ)) :
    (volume (r • S)).toReal = r ^ m * (volume S).toReal := by
  rw [Measure.addHaar_smul_of_nonneg volume hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]
  simp

private theorem region_normalize {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (s : ℝ) {T : ℝ} (hT : 0 < T) :
    (volume (region w v s T)).toReal / (w (Fin.last (d+1)) : ℝ) =
      T^(d+1) * profile w v (s / T) := by
  have hs : T * (s / T) = s := by field_simp
  have he := region_smul w v hT (s / T) 1
  rw [hs, mul_one] at he
  rw [← he, vol_smul hT.le]
  unfold profile
  rw [← MeasureTheory.volume_pi]
  exact mul_div_assoc _ _ _

private theorem region_coord {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hv : ∀ i, 0 < v i) {s t : ℝ} {y : Fin (d + 1) → ℝ} (hy : y ∈ region w v s t)
    (i : Fin (d + 1)) : y i ≤ t / v i.castSucc := by
  apply (le_div_iff₀ (hv i.castSucc)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => v j.castSucc * y j)
      (fun j _ => mul_nonneg (hv _).le (hy.1 j)) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_right (mul_nonneg (hv _).le hy.2.1)).trans hy.2.2)

private theorem region_contained {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hv : ∀ i, 0 < v i) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    region w v s t ⊆ Icc (fun _ => 0) (fun _ => t * ∑ i, (v i)⁻¹) := by
  intro y hy
  exact ⟨hy.1, fun i => (region_coord hv hy i).trans (by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hv j).le)
        (Finset.mem_univ i.castSucc)) ht)⟩

private theorem region_lt_top {d : ℕ} {w : Fin (d + 2) → ℕ} {v : Fin (d + 2) → ℝ}
    (hv : ∀ i, 0 < v i) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    volume (region w v s t) < ∞ :=
  (measure_mono (region_contained hv s ht)).trans_lt (isCompact_Icc.measure_lt_top)

private theorem profile_nonneg {d : ℕ} (w : Fin (d + 2) → ℕ)
    (v : Fin (d + 2) → ℝ) (s : ℝ) : 0 ≤ profile w v s :=
  div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)

private theorem profile_le_power {d : ℕ} {w : Fin (d + 2) → ℕ} (hw : ∀ i, 0 < w i)
    {v : Fin (d + 2) → ℝ} {s : ℝ} (hs : 0 ≤ s) : profile w v s ≤ s ^ (d+1) := by
  have hr : region w v s 1 ⊆ Icc (fun _ => 0) (fun _ => s) := by
    intro y hy
    refine ⟨hy.1, fun i => ?_⟩
    have hwi : (1 : ℝ) ≤ w i.castSucc := by exact_mod_cast hw i.castSucc
    have hmul := mul_le_mul_of_nonneg_right hwi (hy.1 i)
    rw [one_mul] at hmul
    exact hmul.trans <| (Finset.single_le_sum (f := fun j => (w j.castSucc : ℝ) * y j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hy.1 j)) (Finset.mem_univ i)).trans (by
        have h := prefix_degree hw (s := s) (y := y)
        linarith [mul_nonneg (last_pos hw).le hy.2.1])
  have hbox : (volume (Icc (fun _ : Fin (d+1) => (0 : ℝ)) (fun _ => s))).toReal =
      s ^ (d+1) := by
    rw [Real.volume_Icc_pi_toReal (fun _ => hs)]
    simp
  unfold profile
  rw [← MeasureTheory.volume_pi]
  change (volume (region w v s 1)).toReal / _ ≤ _
  apply (div_le_iff₀ (last_pos hw)).mpr
  have h1 : (1 : ℝ) ≤ w (Fin.last (d+1)) := by exact_mod_cast hw _
  calc
    (volume (region w v s 1)).toReal ≤ _ :=
      ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne (measure_mono hr)
    _ = s ^ (d+1) := hbox
    _ ≤ _ := le_mul_of_one_le_right (pow_nonneg hs _) h1

private theorem region_empty_of_lt {d : ℕ} {w : Fin (d + 2) → ℕ} (hw : ∀ i, 0 < w i)
    {v : Fin (d + 2) → ℝ} (hv : ∀ i, 0 < v i) {s : ℝ}
    (hs : (∑ i, (w i : ℝ) / v i) < s) : region w v s 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  let x : Fin (d + 2) → ℝ := Fin.snoc y (lastCoordinate w s y)
  have he : (∑ i, (w i : ℝ) * x i) = s := by
    rw [Fin.sum_univ_castSucc]
    simpa [x] using prefix_degree hw (s := s) (y := y)
  have hcost (i : Fin (d + 2)) : v i * x i ≤ 1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [x, Fin.snoc_last]
      exact (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
        mul_nonneg (hv _).le (hy.1 j))).trans hy.2.2
    · simp only [x, Fin.snoc_castSucc]
      have h := region_coord hv hy j
      rw [le_div_iff₀ (hv j.castSucc), mul_comm] at h
      simpa using h
  have hb : (∑ i, (w i : ℝ) * x i) ≤ ∑ i, (w i : ℝ) / v i := by
    apply Finset.sum_le_sum
    intro i _
    have hi : x i ≤ 1 / v i := (le_div_iff₀ (hv i)).mpr (by simpa [mul_comm] using hcost i)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (w i))
  rw [he] at hb
  exact hs.not_ge hb

private theorem profile_contract {d : ℕ} {w : Fin (d + 2) → ℕ}
    {v : Fin (d + 2) → ℝ} (hv : ∀ i, 0 < v i) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hrs : r ≤ s) :
    (r / s) ^ (d+1) * profile w v s ≤ profile w v r := by
  rcases hr.eq_or_lt with h | h
  · subst r
    simp [profile_nonneg]
  have hρ : 0 < r / s := div_pos h hs
  have he := region_smul w v hρ s 1
  rw [div_mul_cancel₀ _ hs.ne', mul_one] at he
  have hsub : (r / s) • region w v s 1 ⊆ region w v r 1 := by
    rw [he]
    intro y hy
    exact ⟨hy.1, hy.2.1, hy.2.2.trans ((div_le_iff₀ hs).mpr (by simpa using hrs))⟩
  have hvol := ENNReal.toReal_mono (region_lt_top hv r zero_le_one).ne (measure_mono hsub)
  rw [vol_smul hρ.le] at hvol
  unfold profile
  simp only [← MeasureTheory.volume_pi]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hvol (Nat.cast_nonneg _)


private theorem profile_rounding {d : ℕ} {w : Fin (d + 2) → ℕ} (hw : ∀ i, 0 < w i)
    {v : Fin (d + 2) → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ), 0 < T → ∀ (s : ℝ), 0 ≤ s →
      profile w v s - profile w v ((⌊T*s⌋₊ : ℝ)/T) ≤ K/T := by
  let B : ℝ := ∑ i, (w i : ℝ) / v i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (hv i).le
  let K : ℝ := (d+1 : ℝ) * B^d
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K, hK, fun T hT s hs => ?_⟩
  let r : ℝ := (⌊T*s⌋₊ : ℝ)/T
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) hT.le
  have hrs : r ≤ s := (div_le_iff₀ hT).mpr (by
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hT.le hs))
  change profile w v s - profile w v r ≤ K/T
  by_cases hbs : B < s
  · have he := region_empty_of_lt hw hv hbs
    have hz : profile w v s = 0 := by
      unfold profile
      rw [← MeasureTheory.volume_pi]
      change (volume (region w v s 1)).toReal / _ = _
      simp [he]
    rw [hz]
    exact (by linarith [profile_nonneg w v r] : 0 - profile w v r ≤ 0).trans
      (div_nonneg hK hT.le)
  by_cases hsz : s = 0
  · have hrz : r = 0 := by linarith
    rw [hsz, hrz, sub_self]
    exact div_nonneg hK hT.le
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hsz)
  have hc := profile_contract (w := w) hv hr hs' hrs
  have hρ : (r/s)^(d+1) ≤ 1 := pow_le_one₀ (div_nonneg hr hs)
    ((div_le_iff₀ hs').mpr (by simpa using hrs))
  have hpow : profile w v s - profile w v r ≤ s^(d+1) - r^(d+1) := by
    calc
      _ ≤ (1-(r/s)^(d+1)) * profile w v s := by linarith
      _ ≤ (1-(r/s)^(d+1)) * s^(d+1) :=
        mul_le_mul_of_nonneg_left (profile_le_power hw hs) (sub_nonneg.mpr hρ)
      _ = _ := by
        rw [sub_mul, one_mul, ← mul_pow, div_mul_cancel₀ _ hs'.ne']
  have hdiff : s-r ≤ 1/T := by
    apply (le_div_iff₀ hT).mpr
    have h := Nat.lt_floor_add_one (T*s)
    have he : r*T = (⌊T*s⌋₊ : ℝ) := div_mul_cancel₀ _ hT.ne'
    rw [sub_mul, he]
    nlinarith
  refine hpow.trans ?_
  have h := abs_pow_sub_pow_le (a := s) (b := r) (n := d+1)
  rw [abs_of_nonneg hs, abs_of_nonneg hr, max_eq_left hrs, Nat.add_sub_cancel,
    abs_of_nonneg (sub_nonneg.mpr hrs), abs_of_nonneg (sub_nonneg.mpr (by gcongr))] at h
  refine h.trans ?_
  calc
    _ ≤ (1/T) * (d+1 : ℝ) * B^d := by
      push_cast
      gcongr
      exact le_of_not_gt hbs
    _ = _ := by unfold K; ring

private theorem analytic_of_estimate {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hw : ∀ i, 0 < w i) {v : Fin (d + 2) → ℝ} (hv : ∀ i, 0 < v i)
    {A : ℝ} (hA : 0 < A)
    (hest : ∀ (T : ℝ), 1 ≤ T → ∀ (D : ℕ),
      |(count w v D T : ℝ) - T^(d+1) * profile w v ((D : ℝ)/T)| ≤ A*T^d) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∀ D : ℕ, |(count w v D T : ℝ) - T^(d+1) * profile w v ((D : ℝ)/T)| ≤ C*T^d) ∧
      (∀ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) →
        sSup (profile w v '' Set.Ici 0) - profile w v ((D : ℝ)/T) ≤ C/T) := by
  obtain ⟨K, hK, hround⟩ := profile_rounding hw hv
  let C := K + 2*A
  have hC : A ≤ C := by dsimp [C]; linarith
  refine ⟨C, hA.trans_le hC, fun T hT => ⟨fun D => (hest T hT D).trans
    (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) _)), ?_⟩⟩
  intro D hD
  have ht : 0 < T := zero_lt_one.trans_le hT
  apply (sub_le_iff_le_add).mpr
  have hnonempty : (profile w v '' Set.Ici 0).Nonempty :=
    ⟨profile w v 0, 0, Set.mem_Ici.mpr le_rfl, rfl⟩
  apply csSup_le hnonempty
  rintro _ ⟨s, hs, rfl⟩
  let E := ⌊T*s⌋₊
  have hR := hround T ht s hs
  have hu := (abs_le.mp (hest T hT D)).2
  have hl := (abs_le.mp (hest T hT E)).1
  have hm : (count w v E T : ℝ) ≤ count w v D T := by exact_mod_cast hD E
  have hp : T^(d+1) * (profile w v ((E : ℝ)/T) - profile w v ((D : ℝ)/T)) ≤
      (2*A/T) * T^(d+1) := by
    have heq : (2*A/T) * T^(d+1) = 2*A*T^d := by
      rw [pow_succ, mul_comm (T^d) T, ← mul_assoc, div_mul_cancel₀ _ ht.ne']
    rw [heq, mul_sub]
    linarith only [hu, hl, hm]
  have he : profile w v ((E : ℝ)/T) - profile w v ((D : ℝ)/T) ≤ 2*A/T :=
    le_of_mul_le_mul_left (by simpa only [mul_comm] using hp) (pow_pos ht _)
  have hs' : profile w v s - profile w v ((E : ℝ)/T) ≤ K/T := hR
  dsimp [C]
  rw [add_div]
  linarith

private theorem gcd_int_cast {ι : Type*} (S : Finset ι) (w : ι → ℕ) :
    S.gcd (fun i => (w i : ℤ)) = ((S.gcd w : ℕ) : ℤ) := by
  induction S using Finset.cons_induction_on with
  | empty => simp
  | cons i S hi ih =>
    rw [Finset.gcd_cons, Finset.gcd_cons, ih, ← Int.coe_gcd, Int.gcd_natCast_natCast]
    rfl

private def residueHom {m q : ℕ} (a : Fin m → ℕ) :
    (Fin m → ZMod q) →+ ZMod q where
  toFun x := ∑ i, (a i : ZMod q) * x i
  map_zero' := by simp
  map_add' x y := by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem residue_surjective {d : ℕ} (w : Fin (d + 2) → ℕ)
    (hg : Finset.univ.gcd w = 1) :
    Function.Surjective (residueHom (q := w (Fin.last (d+1))) (fun i => w i.castSucc)) := by
  let q := w (Fin.last (d+1))
  let a : Fin (d+1) → ℕ := fun i => w i.castSucc
  obtain ⟨g, hg'⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i => (w i : ℤ))
  rw [gcd_int_cast, hg] at hg'
  have h := congrArg (fun z : ℤ => (z : ZMod q)) hg'
  push_cast at h
  rw [Fin.sum_univ_castSucc] at h
  have hz : (w (Fin.last (d+1)) : ZMod q) = 0 := ZMod.natCast_self q
  rw [hz, zero_mul, add_zero] at h
  intro t
  refine ⟨fun i => (g i.castSucc : ZMod q) * t, ?_⟩
  change (∑ i, (a i : ZMod q) * ((g i.castSucc : ZMod q) * t)) = t
  simp only [← mul_assoc, ← Finset.sum_mul]
  change ((∑ i : Fin (d+1), (w i.castSucc : ZMod q) * (g i.castSucc : ZMod q)) * t) = t
  rw [← h, one_mul]

private theorem residue_card {d q : ℕ} [NeZero q] (a : Fin (d+1) → ℕ)
    (hf : Function.Surjective (residueHom (q := q) a)) (t : ZMod q) :
    Nat.card {r : Fin (d+1) → ZMod q // residueHom a r = t} = q^d := by
  classical
  let f := residueHom (q := q) a
  let c := Nat.card {r : Fin (d+1) → ZMod q // f r = t}
  have he (z : ZMod q) : Nat.card {r : Fin (d+1) → ZMod q // f r = z} = c := by
    simpa [c, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf t)
  have hc := Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at hc
  simp only [he, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hc
  rw [Nat.card_pi] at hc
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hc
  rw [pow_succ'] at hc
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) hc

private def residueOfNat {m q : ℕ} (x : Fin m → ℕ) : Fin m → ZMod q :=
  fun i => x i

private theorem projected_count {d : ℕ} {w : Fin (d + 2) → ℕ}
    (hw : ∀ i, 0 < w i) (v : Fin (d + 2) → ℝ) (D : ℕ) (T : ℝ) :
    count w v D T = Nat.card {y : Fin (d+1) → ℕ //
      (fun i => (y i : ℝ)) ∈ region w v D T ∧
      residueHom (q := w (Fin.last (d+1))) (fun i => w i.castSucc) (residueOfNat y) = (D : ZMod _)} := by
  let q := w (Fin.last (d+1))
  let a : Fin (d+1) → ℕ := fun i => w i.castSucc
  let A (y : Fin (d+1) → ℕ) : ℕ := ∑ i, a i * y i
  have hq : 0 < q := hw _
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hA (y : Fin (d+1) → ℕ) : (A y : ℝ) = ∑ i, (a i : ℝ) * (y i : ℝ) := by
    simp [A]
  have hmod (y : Fin (d+1) → ℕ) :
      residueHom (q := q) a (residueOfNat y) = (D : ZMod q) ↔ A y ≡ D [MOD q] := by
    change (∑ i, (a i : ZMod q) * (y i : ZMod q)) = _ ↔ _
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [A]
  have hl (y : Fin (d+1) → ℕ) :
      lastCoordinate w D (fun i => (y i : ℝ)) = ((D : ℝ) - (A y : ℝ)) / (q : ℝ) := by
    unfold lastCoordinate
    rw [hA]
  let S := {y : Fin (d+1) → ℕ // (fun i => (y i : ℝ)) ∈ region w v D T ∧
    residueHom (q := q) a (residueOfNat y) = (D : ZMod q)}
  change Nat.card {x : Fin (d+2) → ℕ // Feasible w v D T x} = Nat.card S
  apply Nat.card_congr
  let f (x : {x : Fin (d+2) → ℕ // Feasible w v D T x}) : S := by
    let y : Fin (d+1) → ℕ := fun i => x.1 i.castSucc
    have heq : A y + q * x.1 (Fin.last (d+1)) = D := by
      have h := x.2.1
      rwa [Fin.sum_univ_castSucc] at h
    have hlast : lastCoordinate w D (fun i => (y i : ℝ)) = (x.1 (Fin.last (d+1)) : ℝ) := by
      rw [hl, div_eq_iff hqR.ne']
      have h : (A y : ℝ) + (q : ℝ) * (x.1 (Fin.last (d+1)) : ℝ) = D := by exact_mod_cast heq
      linarith [mul_comm (q : ℝ) (x.1 (Fin.last (d+1)) : ℝ)]
    have hc := x.2.2
    rw [Fin.sum_univ_castSucc] at hc
    refine ⟨y, ⟨fun i => Nat.cast_nonneg _, ?_, ?_⟩, (hmod y).mpr ?_⟩
    · simpa only [hlast] using (Nat.cast_nonneg (x.1 (Fin.last (d+1))) : _ ≤ (_ : ℝ))
    · simpa only [hlast] using hc
    · apply (Nat.modEq_iff_dvd' (a := A y) (b := D) (n := q) (by omega)).mpr
      exact ⟨x.1 (Fin.last (d+1)), by omega⟩
  apply Equiv.ofBijective f
  constructor
  · intro x x' h
    have hh := congrArg Subtype.val h
    change (fun i : Fin (d+1) => x.1 i.castSucc) =
      (fun i : Fin (d+1) => x'.1 i.castSucc) at hh
    apply Subtype.ext
    funext j
    refine Fin.lastCases ?_ (fun i => congrFun hh i) j
    have he := x.2.1
    have he' := x'.2.1
    rw [Fin.sum_univ_castSucc] at he he'
    change A (fun i => x.1 i.castSucc) + q * x.1 (Fin.last (d+1)) = D at he
    change A (fun i => x'.1 i.castSucc) + q * x'.1 (Fin.last (d+1)) = D at he'
    rw [hh] at he
    exact Nat.eq_of_mul_eq_mul_left hq (by omega)
  · intro y
    have hnon := y.2.1.2.1
    rw [hl] at hnon
    have hn : A y.1 ≤ D := by
      have hh := (le_div_iff₀ hqR).mp hnon
      rw [zero_mul, sub_nonneg] at hh
      exact_mod_cast hh
    obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd' hn).mp ((hmod y.1).mp y.2.2)
    have heq : A y.1 + q*z = D := by omega
    let x : Fin (d+2) → ℕ := Fin.snoc y.1 z
    have hd : (∑ i, w i * x i) = D := by
      rw [Fin.sum_univ_castSucc]
      simpa [x, A, a, q] using heq
    have hlast : lastCoordinate w D (fun i => (y.1 i : ℝ)) = (z : ℝ) := by
      rw [hl, div_eq_iff hqR.ne']
      have h : (A y.1 : ℝ) + (q : ℝ) * (z : ℝ) = D := by exact_mod_cast heq
      linarith [mul_comm (q : ℝ) (z : ℝ)]
    have hc := y.2.1.2.2
    rw [hlast] at hc
    have ht : (∑ i, v i * (x i : ℝ)) ≤ T := by
      rw [Fin.sum_univ_castSucc]
      simpa [x] using hc
    refine ⟨⟨x, hd, ht⟩, Subtype.ext (funext fun i => ?_)⟩
    change x i.castSucc = y.1 i
    simp [x]

private def dot {m : ℕ} (a x : Fin m → ℝ) : ℝ := ∑ i, a i * x i

private def corner {m N : ℕ} (q : ℕ) (z : Fin m → Fin N) : Fin m → ℝ :=
  fun i => (q : ℝ) * ((z i).val : ℝ)

private def cell {m N : ℕ} (q : ℕ) (z : Fin m → Fin N) : Set (Fin m → ℝ) :=
  Set.pi Set.univ (fun i => Ico (corner q z i) (corner q z i + q))

private theorem cell_mem {m N q : ℕ} {z : Fin m → Fin N} {x : Fin m → ℝ} :
    x ∈ cell q z ↔ ∀ i, corner q z i ≤ x i ∧ x i < corner q z i + q := by
  simp [cell, Set.mem_pi]

private theorem cell_disjoint {m N q : ℕ} (hq : 0 < q) :
    Pairwise (fun z y => Disjoint (cell (m := m) (N := N) q z) (cell q y)) := by
  intro z y h
  apply Set.disjoint_left.mpr
  intro x hx hy
  apply h
  funext i
  apply Fin.ext
  have hx' := cell_mem.mp hx i
  have hy' := cell_mem.mp hy i
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have he (i j : Fin N) (hi : (i.val : ℝ) * q ≤ x ‹Fin m›)
      (hj : x ‹Fin m› < (j.val : ℝ) * q + q) : i ≤ j := by
    by_contra! hji
    have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hji
    have hh' := mul_le_mul_of_nonneg_right hh hqr.le
    linarith only [hi, hj, hh']
  exact le_antisymm
    (he (z i) (y i) (by simpa [corner, mul_comm] using hx'.1)
      (by simpa [corner, mul_comm] using hy'.2))
    (he (y i) (z i) (by simpa [corner, mul_comm] using hy'.1)
      (by simpa [corner, mul_comm] using hx'.2))

private theorem cell_volume {m N q : ℕ} (z : Fin m → Fin N) :
    volume (cell q z) = ENNReal.ofReal ((q : ℝ)^m) := by
  rw [cell, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow (Nat.cast_nonneg q)]

private theorem cell_cover {m N q : ℕ} (hq : 0 < q) {x : Fin m → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < (q : ℝ) * N) :
    ∃ z : Fin m → Fin N, x ∈ cell q z := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let z (i : Fin m) : Fin N := ⟨⌊x i / (q : ℝ)⌋₊,
    (Nat.floor_lt (div_nonneg (hx i).1 hqr.le)).mpr
      ((div_lt_iff₀ hqr).mpr (by simpa [mul_comm] using (hx i).2))⟩
  refine ⟨z, cell_mem.mpr fun i => ?_⟩
  have h₁ := (le_div_iff₀ hqr).mp (Nat.floor_le (div_nonneg (hx i).1 hqr.le))
  have h₂ := (div_lt_iff₀ hqr).mp (Nat.lt_floor_add_one (x i / (q : ℝ)))
  exact ⟨by simpa [z, corner, mul_comm] using h₁, by simpa [z, corner, add_mul, mul_add, mul_comm] using h₂⟩

private theorem dot_corner_error {m N q : ℕ} (a : Fin m → ℝ) (z : Fin m → Fin N)
    {x : Fin m → ℝ} (hx : x ∈ cell q z) :
    |dot a x - dot a (corner q z)| ≤ (q : ℝ) * ∑ i, |a i| := by
  unfold dot
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm (q : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi := cell_mem.mp hx i
  rw [abs_of_nonneg (sub_nonneg.mpr hi.1)]
  linarith only [hi.2]

private theorem slab_bound {d q : ℕ} (hq : 0 < q) (a : Fin (d+1) → ℝ)
    {j : Fin (d+1)} (hj : a j ≠ 0) :
    ∃ M : ℕ, ∀ (N : ℕ) (b : ℝ),
      Nat.card {z : Fin (d+1) → Fin N //
        |dot a (corner q z) - b| ≤ (q : ℝ) * ∑ i, |a i|} ≤ M * N^d := by
  classical
  let A : ℝ := (q : ℝ) * a j
  let R : ℝ := ((q : ℝ) * ∑ i, |a i|) / |A|
  have hA : 0 < |A| := abs_pos.mpr (mul_ne_zero (by exact_mod_cast hq.ne') hj)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let M := ⌊2*R + 1⌋₊ + 1
  refine ⟨M, fun N b => ?_⟩
  let S := {z : Fin (d+1) → Fin N // |dot a (corner q z) - b| ≤ (q : ℝ) * ∑ i, |a i|}
  let c (z : Fin (d+1) → Fin N) : ℝ :=
    (b - ∑ i ∈ Finset.univ.erase j, a i * corner q z i) / A
  let L (z : Fin (d+1) → Fin N) : ℤ := ⌊c z - R⌋
  have hz (z : S) : |((z.1 j).val : ℝ) - c z.1| ≤ R := by
    apply (le_div_iff₀ hA).mpr
    rw [← abs_mul]
    have he : (((z.1 j).val : ℝ) - c z.1) * A = dot a (corner q z.1) - b := by
      have hsum : dot a (corner q z.1) =
          (∑ i ∈ Finset.univ.erase j, a i * corner q z.1 i) + a j * corner q z.1 j :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
      rw [hsum]
      dsimp [c, corner]
      rw [sub_mul, div_mul_cancel₀ _ (abs_pos.mp hA)]
      dsimp [A]
      ring
    rw [he]
    exact z.2
  have hrange (z : S) :
      0 ≤ ((z.1 j).val : ℤ) - L z.1 ∧ ((z.1 j).val : ℤ) - L z.1 < M := by
    have h := abs_le.mp (hz z)
    have hL := Int.floor_le (c z.1 - R)
    have hL' := Int.lt_floor_add_one (c z.1 - R)
    have hM : 2*R+1 < (M : ℝ) := by
      simpa [M] using Nat.lt_floor_add_one (2*R+1)
    constructor
    · exact_mod_cast (show (0 : ℝ) ≤ ((z.1 j).val : ℝ) - (L z.1 : ℝ) by
        dsimp [L]; linarith)
    · exact_mod_cast (show ((z.1 j).val : ℝ) - (L z.1 : ℝ) < (M : ℝ) by
        dsimp [L]; linarith)
  let f (z : S) : Fin M × (Fin d → Fin N) :=
    (⟨(((z.1 j).val : ℤ) - L z.1).toNat, by
      have hh := hrange z
      omega⟩,
      fun i => z.1 (j.succAbove i))
  have hf : Function.Injective f := by
    intro x y he
    have ht (i : Fin (d+1)) (hi : i ≠ j) : x.1 i = y.1 i := by
      obtain ⟨k, hk⟩ := (finSuccAboveEquiv j).surjective ⟨i, hi⟩
      have hk' : j.succAbove k = i := congrArg Subtype.val hk
      rw [← hk']
      exact congrFun (congrArg Prod.snd he) k
    have hc : c x.1 = c y.1 := by
      unfold c
      congr 2
      apply Finset.sum_congr rfl
      intro i hi
      simp only [corner, ht i (Finset.ne_of_mem_erase hi)]
    have hL : L x.1 = L y.1 := congrArg Int.floor (congrArg (· - R) hc)
    have hp := congrArg (fun z : Fin M × (Fin d → Fin N) => z.1.val) he
    change (((x.1 j).val : ℤ) - L x.1).toNat =
      (((y.1 j).val : ℤ) - L y.1).toNat at hp
    apply Subtype.ext
    funext i
    by_cases hi : i = j
    · subst i
      apply Fin.ext
      have hx := (hrange x).1
      have hy := (hrange y).1
      omega
    · exact ht i hi
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using Nat.card_le_card_of_injective f hf

private theorem mixed_slab {m N q : ℕ} {a : Fin m → ℝ} {b : ℝ}
    {z : Fin m → Fin N} {x y : Fin m → ℝ} (hx : x ∈ cell q z) (hy : y ∈ cell q z)
    (hx' : dot a x ≤ b) (hy' : b < dot a y) :
    (∃ j, a j ≠ 0) ∧ |dot a (corner q z) - b| ≤ (q : ℝ) * ∑ i, |a i| := by
  constructor
  · by_contra! h
    simp [dot, h] at hx' hy'
    linarith
  · have h₁ := (abs_le.mp (dot_corner_error a z hx)).1
    have h₂ := (abs_le.mp (dot_corner_error a z hy)).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private def representative {m N q : ℕ} (z : Fin m → Fin N) (r : Fin m → ZMod q) :
    Fin m → ℕ := fun i => q * (z i).val + (r i).val

private theorem representative_cell {m N q : ℕ} [NeZero q]
    (z : Fin m → Fin N) (r : Fin m → ZMod q) :
    (fun i => (representative z r i : ℝ)) ∈ cell q z := by
  apply cell_mem.mpr
  intro i
  have hr : ((r i).val : ℝ) < q := by exact_mod_cast (r i).val_lt
  simp only [representative, corner, Nat.cast_add, Nat.cast_mul]
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), add_lt_add_right hr _⟩

private theorem representative_residue {m N q : ℕ} [NeZero q]
    (z : Fin m → Fin N) (r : Fin m → ZMod q) :
    residueOfNat (representative z r) = r := by
  funext i
  simp [residueOfNat, representative, ZMod.natCast_self, ZMod.natCast_zmod_val]

private def cellFiber {m N q : ℕ} (P : Set (Fin m → ℝ)) (a : Fin m → ℕ)
    (t : ZMod q) (z : Fin m → Fin N) :=
  {r : Fin m → ZMod q // residueHom a r = t ∧ (fun i => (representative z r i : ℝ)) ∈ P}

private theorem grid_count {m N q : ℕ} [NeZero q] (P : Set (Fin m → ℝ))
    (hP : ∀ x ∈ P, ∀ i, x i < (q : ℝ) * N)
    (a : Fin m → ℕ) (t : ZMod q) :
    Nat.card {x : Fin m → ℕ // (fun i => (x i : ℝ)) ∈ P ∧ residueHom a (residueOfNat x) = t} =
      ∑ z : Fin m → Fin N, Nat.card (cellFiber P a t z) := by
  classical
  letI (z : Fin m → Fin N) : Finite (cellFiber P a t z) := by
    unfold cellFiber
    infer_instance
  rw [← Nat.card_sigma]
  let S := {x : Fin m → ℕ // (fun i => (x i : ℝ)) ∈ P ∧ residueHom a (residueOfNat x) = t}
  let f (z : Σ z : Fin m → Fin N, cellFiber P a t z) : S :=
    ⟨representative z.1 z.2.1, z.2.2.2, by rw [representative_residue]; exact z.2.2.1⟩
  apply Nat.card_congr
  symm
  apply Equiv.ofBijective f
  constructor
  · intro ⟨z, r⟩ ⟨z', r'⟩ he
    have hrep : representative z r.1 = representative z' r'.1 := congrArg Subtype.val he
    have hz : z = z' := by
      by_contra hn
      have h₁ := representative_cell z r.1
      have h₂ := representative_cell z' r'.1
      rw [← hrep] at h₂
      exact Set.disjoint_left.mp (cell_disjoint (NeZero.pos q) hn) h₁ h₂
    subst z'
    have hr : r.1 = r'.1 := by
      have hh := congrArg (residueOfNat (q := q)) hrep
      simpa only [representative_residue] using hh
    cases Subtype.ext hr
    rfl
  · intro x
    let z (i : Fin m) : Fin N := ⟨x.1 i / q, (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr (by
      have h := hP _ x.2.1 i
      rw [mul_comm] at h
      exact_mod_cast h)⟩
    let r := residueOfNat (q := q) x.1
    have he : representative z r = x.1 := by
      funext i
      change q * (x.1 i / q) + ((x.1 i : ZMod q)).val = x.1 i
      rw [ZMod.val_natCast, add_comm, Nat.mod_add_div]
    refine ⟨⟨z, r, x.2.2, ?_⟩, Subtype.ext he⟩
    rw [he]
    exact x.2.1

private theorem grid_volume {m N q : ℕ} [NeZero q] (P : Set (Fin m → ℝ))
    (hP : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i < (q : ℝ) * N) (hm : MeasurableSet P) :
    (volume P).toReal = ∑ z : Fin m → Fin N, (volume (P ∩ cell q z)).toReal := by
  have he : P = ⋃ z : Fin m → Fin N, P ∩ cell q z := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := cell_cover (NeZero.pos q) (hP x hx)
      exact Set.mem_iUnion.mpr ⟨z, hx, hz⟩
    · intro hx
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
      exact hz.1
  have hdis : Pairwise (fun z y : Fin m → Fin N =>
      Disjoint (P ∩ cell q z) (P ∩ cell q y)) := fun z y h =>
    (cell_disjoint (NeZero.pos q) h).mono inter_subset_right inter_subset_right
  have hmes (z : Fin m → Fin N) : MeasurableSet (P ∩ cell q z) :=
    hm.inter (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico)
  calc
    (volume P).toReal = (∑ z, volume (P ∩ cell q z)).toReal := by
      conv_lhs => rw [he, measure_iUnion hdis hmes, tsum_fintype]
    _ = _ := ENNReal.toReal_sum (fun z hz => ?_)
  clear hz
  apply ne_of_lt
  calc
    volume (P ∩ cell q z) ≤ volume (cell q z) := measure_mono inter_subset_right
    _ < ∞ := by rw [cell_volume]; exact ENNReal.ofReal_lt_top

private def halfspaceRegion {m : ℕ} (a : Fin 2 → Fin m → ℝ) (b : Fin 2 → ℝ) :
    Set (Fin m → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∀ k, dot (a k) x ≤ b k}

private theorem halfspace_measurable {m : ℕ} (a : Fin 2 → Fin m → ℝ) (b : Fin 2 → ℝ) :
    MeasurableSet (halfspaceRegion a b) := by
  have hc : IsClosed (halfspaceRegion a b) := by
    have he : halfspaceRegion a b =
        (⋂ i, {x : Fin m → ℝ | 0 ≤ x i}) ∩ (⋂ k, {x | dot (a k) x ≤ b k}) := by
      ext x
      simp [halfspaceRegion]
    rw [he]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · apply isClosed_iInter
      intro k
      apply isClosed_le _ continuous_const
      unfold dot
      exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i))
  exact hc.measurableSet

private theorem grid_estimate {d q : ℕ} [NeZero q] (a : Fin (d+1) → ℕ)
    (ha : Function.Surjective (residueHom (q := q) a))
    (u : Fin 2 → Fin (d+1) → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (b : Fin 2 → ℝ) (t : ZMod q),
      (∀ x ∈ halfspaceRegion u b, ∀ i, x i < (q : ℝ)*N) →
      |(Nat.card {x : Fin (d+1) → ℕ //
          (fun i => (x i : ℝ)) ∈ halfspaceRegion u b ∧ residueHom a (residueOfNat x) = t} : ℝ) -
        (volume (halfspaceRegion u b)).toReal / (q : ℝ)| ≤ B * (N : ℝ)^d := by
  classical
  have hs (k : Fin 2) : ∃ M : ℕ, ∀ (N : ℕ) (b : ℝ),
      Nat.card {z : Fin (d+1) → Fin N // (∃ j, u k j ≠ 0) ∧
        |dot (u k) (corner q z) - b| ≤ (q : ℝ) * ∑ i, |u k i|} ≤ M * N^d := by
    by_cases h : ∃ j, u k j ≠ 0
    · obtain ⟨j, hj⟩ := h
      obtain ⟨M, hM⟩ := slab_bound (NeZero.pos q) (u k) hj
      refine ⟨M, fun N b => ?_⟩
      simpa [(show ∃ j, u k j ≠ 0 from ⟨j, hj⟩)] using hM N b
    · exact ⟨0, fun N b => by simp [h]⟩
  choose M hM using hs
  let Q : ℝ := (q : ℝ)^d
  have hQ : 0 ≤ Q := by positivity
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine ⟨(∑ k, (M k : ℝ)) * Q, mul_nonneg (by positivity) hQ, fun N b t hb => ?_⟩
  let P := halfspaceRegion u b
  let J := Fin (d+1) → Fin N
  let F (z : J) : ℝ := (Nat.card (cellFiber P a t z) : ℝ)
  let V (z : J) : ℝ := (volume (P ∩ cell q z)).toReal / (q : ℝ)
  let bad (k : Fin 2) (z : J) : Prop := (∃ j, u k j ≠ 0) ∧
    |dot (u k) (corner q z) - b k| ≤ (q : ℝ) * ∑ i, |u k i|
  have hcell (z : J) : (volume (cell q z)).toReal / (q : ℝ) = Q := by
    rw [cell_volume, ENNReal.toReal_ofReal (pow_nonneg hq.le _), pow_succ,
      mul_div_cancel_right₀ _ hq.ne']
  have hf (z : J) : F z ≤ Q := by
    have hh := Nat.card_le_card_of_injective
      (fun r : cellFiber P a t z => (⟨r.1, r.2.1⟩ :
        {r : Fin (d+1) → ZMod q // residueHom a r = t}))
      (fun x y h => Subtype.ext (show x.1 = y.1 from congrArg
        (fun r : {r : Fin (d+1) → ZMod q // residueHom a r = t} => r.1) h))
    rw [residue_card a ha] at hh
    dsimp [F, Q]
    exact_mod_cast hh
  have hv (z : J) : V z ≤ Q := by
    rw [← hcell z]
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (by
      rw [cell_volume]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)) hq.le
  have he (z : J) : |F z - V z| ≤ ∑ k : Fin 2, if bad k z then Q else 0 := by
    by_cases hm : ∃ k, bad k z
    · obtain ⟨k, hk⟩ := hm
      apply le_trans _ (Finset.single_le_sum (f := fun i => if bad i z then Q else 0)
        (fun i _ => by split <;> positivity) (Finset.mem_univ k))
      rw [if_pos hk]
      have hF : 0 ≤ F z := Nat.cast_nonneg _
      have hV : 0 ≤ V z := div_nonneg ENNReal.toReal_nonneg hq.le
      exact abs_le.mpr ⟨by linarith [hv z], by linarith [hf z]⟩
    · push_neg at hm
      simp only [if_neg (hm _), Finset.sum_const_zero]
      by_cases hfull : cell q z ⊆ P
      · have hV : V z = Q := by
          unfold V
          rw [Set.inter_eq_right.mpr hfull, hcell]
        have hF : F z = Q := by
          have hh : Nat.card (cellFiber P a t z) =
              Nat.card {r : Fin (d+1) → ZMod q // residueHom a r = t} :=
            Nat.card_congr
              { toFun := fun r => ⟨r.1, r.2.1⟩
                invFun := fun r => ⟨r.1, r.2, hfull (representative_cell z r.1)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [residue_card a ha] at hh
          dsimp [F, Q]
          exact_mod_cast hh
        simp [hF, hV]
      · have hdis : Disjoint P (cell q z) := by
          apply Set.disjoint_left.mpr
          intro x hx hx'
          obtain ⟨y, hy, hyp⟩ := Set.not_subset.mp hfull
          have hy0 (i) : 0 ≤ y i :=
            (mul_nonneg hq.le (Nat.cast_nonneg _)).trans (cell_mem.mp hy i).1
          have hp : ¬ ∀ k, dot (u k) y ≤ b k := fun he => hyp ⟨hy0, he⟩
          push_neg at hp
          obtain ⟨k, hk⟩ := hp
          exact hm k (mixed_slab hx' hy (hx.2 k) hk)
        have hV : V z = 0 := by simp [V, Set.disjoint_iff_inter_eq_empty.mp hdis]
        have hF : F z = 0 := by
          have hEmpty : IsEmpty (cellFiber P a t z) :=
            ⟨fun r => Set.disjoint_left.mp hdis r.2.2 (representative_cell z r.1)⟩
          unfold F
          rw [Nat.card_eq_zero.mpr (Or.inl hEmpty), Nat.cast_zero]
        simp [hF, hV]
  rw [grid_count (halfspaceRegion u b) hb a t, Nat.cast_sum,
    grid_volume P (fun x hx i => ⟨hx.1 i, hb x hx i⟩) (halfspace_measurable u b), Finset.sum_div]
  change |(∑ z, F z) - (∑ z, V z)| ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun z _ => he z).trans ?_)
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  have hh : (∑ z : J, if bad k z then Q else 0) =
      (Nat.card {z : J // bad k z} : ℝ) * Q := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hh]
  have hbound : (Nat.card {z : J // bad k z} : ℝ) ≤ (M k : ℝ) * (N : ℝ)^d := by
    exact_mod_cast hM k N (b k)
  calc
    _ ≤ ((M k : ℝ) * (N : ℝ)^d) * Q := mul_le_mul_of_nonneg_right hbound hQ
    _ = _ := by ring

private theorem uniform_estimate {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (hg : Finset.univ.gcd w = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 1 ≤ T → ∀ D : ℕ,
      |(count w v D T : ℝ) - T^(d+1) * profile w v ((D : ℝ)/T)| ≤ C*T^d := by
  let q := w (Fin.last (d+1))
  let a : Fin (d+1) → ℕ := fun i => w i.castSucc
  let c := v (Fin.last (d+1))
  letI : NeZero q := ⟨(hw _).ne'⟩
  let u : Fin 2 → Fin (d+1) → ℝ :=
    ![fun i => (a i : ℝ), fun i => (q : ℝ) * v i.castSucc - c * (a i : ℝ)]
  obtain ⟨B, hB, hgrid⟩ := grid_estimate a (residue_surjective w hg) u
  let K : ℝ := ∑ i, (v i)⁻¹
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hv i).le
  let C := (B+1)*(K+1)^d
  have hC : 0 < C := mul_pos (by linarith) (pow_pos (by linarith) _)
  refine ⟨C, hC, fun T hT D => ?_⟩
  have ht : 0 < T := zero_lt_one.trans_le hT
  let b : Fin 2 → ℝ := ![(D : ℝ), (q : ℝ)*T - c*(D : ℝ)]
  have he : region w v D T = halfspaceRegion u b := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ (0 ≤ lastCoordinate w D x) ∧
        (∑ i, v i.castSucc * x i) + c * lastCoordinate w D x ≤ T) ↔
      ((∀ i, 0 ≤ x i) ∧ ∀ k, dot (u k) x ≤ b k)
    rw [and_congr_right_iff]
    intro _
    have hq : (0 : ℝ) < q := last_pos hw
    have hlast : lastCoordinate w D x * (q : ℝ) =
        (D : ℝ) - ∑ i, (a i : ℝ) * x i := div_mul_cancel₀ _ hq.ne'
    have hpos : 0 ≤ lastCoordinate w D x ↔ dot (u 0) x ≤ b 0 := by
      change 0 ≤ lastCoordinate w D x ↔ (∑ i, (a i : ℝ) * x i) ≤ (D : ℝ)
      have hh := (mul_le_mul_iff_left₀ hq : 0 * (q : ℝ) ≤
        lastCoordinate w D x * (q : ℝ) ↔ 0 ≤ lastCoordinate w D x)
      rw [zero_mul, hlast, sub_nonneg] at hh
      exact hh.symm
    have hcost : (∑ i, v i.castSucc * x i) + c * lastCoordinate w D x ≤ T ↔
        dot (u 1) x ≤ b 1 := by
      change _ ↔ (∑ i, ((q : ℝ) * v i.castSucc - c * (a i : ℝ)) * x i) ≤
        (q : ℝ)*T - c*(D : ℝ)
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← mul_le_mul_iff_left₀ hq, add_mul, mul_assoc, hlast, mul_sub]
      constructor <;> intro hh <;> linarith
    constructor
    · rintro ⟨hx, hx'⟩ k
      fin_cases k
      · exact hpos.mp hx
      · exact hcost.mp hx'
    · intro hx
      exact ⟨hpos.mpr (hx 0), hcost.mpr (hx 1)⟩
  let N := ⌊T*K⌋₊ + 1
  have hN : (N : ℝ) ≤ (K+1)*T := by
    have hh := Nat.floor_le (mul_nonneg ht.le hK)
    dsimp [N]
    push_cast
    linarith
  have hbox (x : Fin (d+1) → ℝ) (hx : x ∈ halfspaceRegion u b) (i : Fin (d+1)) :
      x i < (q : ℝ) * (N : ℝ) := by
    have hd : x i ≤ T*K := (region_contained hv D ht.le (he.symm ▸ hx)).2 i
    have hlt : T*K < (N : ℝ) := by simpa [N] using Nat.lt_floor_add_one (T*K)
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    exact hd.trans_lt (hlt.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hq))
  have hh := hgrid N b (D : ZMod q) hbox
  have hcount := projected_count hw v D T
  rw [← he, ← hcount, region_normalize w v (D : ℝ) ht] at hh
  refine hh.trans ?_
  calc
    B * (N : ℝ)^d ≤ (B+1) * ((K+1)*T)^d := by
      gcongr
      linarith
    _ = C*T^d := by unfold C; rw [mul_pow, mul_assoc]

end OMA.Mo143464

theorem OMA.solution : type_of% @OMA.S_mo_143464.main := by
  intro d w v hw hv hg
  refine ⟨OMA.Mo143464.discrete w v hw hv, ?_⟩
  obtain ⟨C, hC, hest⟩ := OMA.Mo143464.uniform_estimate w v hw hv hg
  exact OMA.Mo143464.analytic_of_estimate hw hv hC hest

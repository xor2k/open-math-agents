import OMAStatements.S_oeis_a045999

namespace OMA.A045999
open S_oeis_a045999

private abbrev Bit := ZMod 2
private abbrev Stream := ℕ → Bit

private def bit (b : Bool) : Bit := if b then 1 else 0

private theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  change Fin 2 at x
  fin_cases x <;> (first | exact Or.inl rfl | exact Or.inr rfl)

private theorem add_self_bit (x : Bit) : x + x = 0 := by
  rcases bit_cases x with rfl | rfl <;> decide

private def delta (f : Stream) : Stream := fun i => f i + f (i + 1)

private def pad (f : Stream) : Stream
  | 0 => 0
  | i + 1 => f i

/-- Encode alternating run symbols with their parities. Stream index zero refers to
the leftmost run of the original word, so the encoding reads the stream backwards.
A zero stream entry denotes an odd run. -/
private def pack (d : Bool) : ℕ → Stream → List Bool
  | 0, _ => []
  | n + 1, f => d :: decide (f n = 0) :: pack (!d) n f

private def lastSymbol (d : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then d else !d

private theorem lastSymbol_succ (d : Bool) (n : ℕ) :
    lastSymbol d (n + 1) = lastSymbol (!d) n := by
  unfold lastSymbol
  by_cases h : n % 2 = 0
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (n + 1) % 2 = 0 := by omega
    simp [h, h']

private theorem pack_length (d : Bool) (n : ℕ) (f : Stream) :
    (pack d n f).length = 2 * n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [pack, ih]; omega

private theorem scan_pair (d : Bool) (x y : Bit) (r : List Bool) :
    scanRuns d (decide (y = bit d)) (decide (x = 0) :: (!d) :: r) =
      d :: decide (x + y = 0) :: scanRuns (!d) (decide (x = bit (!d))) r := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    cases d <;> simp [bit, scanRuns, add_self_bit]

/-- One scan takes adjacent sums of the parity bits. At the left end a new run
appears exactly when the last symbol differs from its parity bit in the encoding. -/
private theorem scan_pack (d : Bool) (n : ℕ) (f : Stream) :
    scanRuns d (decide (f (n + 1) = bit d)) (decide (f n = 0) :: pack (!d) n f) =
      if f 0 = bit (lastSymbol d n) then pack d (n + 2) (pad (delta f))
      else pack d (n + 1) (delta f) := by
  induction n generalizing d with
  | zero =>
    rcases bit_cases (f 0) with h₀ | h₀ <;>
      rcases bit_cases (f 1) with h₁ | h₁ <;> cases d <;>
      simp [h₀, h₁, bit, lastSymbol, pack, delta, pad, scanRuns, add_self_bit]
  | succ n ih =>
    change scanRuns d (decide (f (n + 2) = bit d))
        (decide (f (n + 1) = 0) :: (!d) :: decide (f n = 0) :: pack (!(!d)) n f) = _
    rw [scan_pair, ih (!d), lastSymbol_succ]
    split_ifs <;> rfl

/-- The bit just beyond the (m) encoded runs is a fixed boundary value of one. -/
private def Valid (m : ℕ) (f : Stream) : Prop :=
  f m = 1 ∧ ∀ i, m < i → f i = 0

private theorem valid_delta {m : ℕ} {f : Stream} (h : Valid m f) :
    Valid m (delta f) := by
  constructor
  · simp [delta, h.1, h.2 (m + 1) (by omega)]
  · intro i hi
    simp [delta, h.2 i hi, h.2 (i + 1) (by omega)]

private theorem valid_pad {m : ℕ} {f : Stream} (h : Valid m f) :
    Valid (m + 1) (pad f) := by
  constructor
  · exact h.1
  · intro i hi
    cases i with
    | zero => omega
    | succ i => exact h.2 i (by omega)

private def At (t m : ℕ) (f : Stream) : Prop :=
  (word (t + 1)).reverse = pack true m f ∧ Valid m f

private theorem at_length {t m : ℕ} {f : Stream} (h : At t m f) :
    (word (t + 1)).length = 2 * m := by
  simpa [pack_length] using congrArg List.length h.1

private theorem at_step {t m : ℕ} {f : Stream} (hm : 0 < m) (h : At t m f) :
    if f 0 = bit (lastSymbol true (m - 1)) then At (t + 1) (m + 1) (pad (delta f))
    else At (t + 1) m (delta f) := by
  cases m with
  | zero => omega
  | succ n =>
    have hw : (word (t + 1 + 1)).reverse =
        scanRuns true true (decide (f n = 0) :: pack false n f) := by
      rw [word, describe, h.1]
      simp [pack]
    have hs := scan_pack true n f
    rw [show f (n + 1) = bit true from h.2.1] at hs
    have he : (word (t + 1 + 1)).reverse =
        if f 0 = bit (lastSymbol true n) then pack true (n + 2) (pad (delta f))
        else pack true (n + 1) (delta f) := hw.trans hs
    change if f 0 = bit (lastSymbol true n) then At (t + 1) (n + 2) (pad (delta f))
      else At (t + 1) (n + 1) (delta f)
    split_ifs with hc
    · exact ⟨by simpa [hc] using he, valid_pad (valid_delta h.2)⟩
    · exact ⟨by simpa [hc] using he, valid_delta h.2⟩

private theorem at_odd_hold {t n : ℕ} {f : Stream} (h : At t (2*n+1) f)
    (h₀ : f 0 = 0) : At (t+1) (2*n+1) (delta f) := by
  simpa [h₀, lastSymbol, bit] using at_step (by omega) h

private theorem at_odd_grow {t n : ℕ} {f : Stream} (h : At t (2*n+1) f)
    (h₀ : f 0 = 1) : At (t+1) (2*n+2) (pad (delta f)) := by
  simpa [h₀, lastSymbol, bit] using at_step (by omega) h

private theorem at_even_grow {t n : ℕ} {f : Stream} (h : At t (2*n+2) f)
    (h₀ : f 0 = 0) : At (t+1) (2*n+3) (pad (delta f)) := by
  have he : (2*n+2-1) % 2 = 1 := by omega
  simpa [h₀, lastSymbol, bit, he, Nat.add_assoc] using at_step (by omega) h


private def diff : ℕ → Stream → Stream
  | 0, f => f
  | n + 1, f => delta (diff n f)

private theorem diff_add (a b : ℕ) (f : Stream) :
    diff (a+b) f = diff b (diff a f) := by
  induction b with
  | zero => rfl
  | succ b ih => change delta (diff (a + b) f) = delta (diff b (diff a f))
                 rw [ih]

private theorem diff_pow_two (a : ℕ) (f : Stream) (i : ℕ) :
    diff (2^a) f i = f i + f (i+2^a) := by
  induction a generalizing f i with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, Nat.mul_two, diff_add, ih, ih, ih]
    rw [Nat.add_assoc]
    calc
      _ = f i + (f (i + 2^a) + f (i + 2^a)) + f (i + (2^a + 2^a)) := by abel
      _ = _ := by simp [add_self_bit]

private def stretch (f : Stream) : Stream := fun i => f (i/2)

private theorem diff_stretch (r : ℕ) (f : Stream) :
    diff (2*r) (stretch f) = stretch (diff r f) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, diff_add, ih]
    funext i
    have h := diff_pow_two 1 (stretch (diff r f)) i
    change diff 2 (stretch (diff r f)) i =
      stretch (delta (diff r f)) i
    rw [pow_one] at h
    rw [h]
    simp only [stretch, delta]
    rw [show (i + 2) / 2 = i / 2 + 1 by omega]

private theorem diff_prefix {f : Stream} {k : ℕ}
    (hz : ∀ i, i < k → f i = 0) (ho : f k = 1) (t i : ℕ) (hi : i+t ≤ k) :
    diff t f i = if i+t = k then 1 else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [diff, Nat.add_zero] at *
    split_ifs with h
    · simpa [h] using ho
    · exact hz _ (by omega)
  | succ t ih =>
    simp only [diff, delta]
    rw [ih i (by omega), ih (i+1) (by omega)]
    have hn : i + t ≠ k := by omega
    simp only [hn, if_false, zero_add]
    rw [show i + 1 + t = i + (t + 1) by omega]

/-- Each adjacent sum moves the first nonzero entry one place towards index zero.
The first nonzero pair therefore gives the duration of the odd block. The next
even block lasts one step, and the two newly added bits start a new zero pair. -/
private theorem odd_stage {t n r : ℕ} {f : Stream}
    (h : At t (2*n+1) (stretch f))
    (hz : ∀ i, i < r → f i = 0) (ho : f r = 1) :
    (∀ s, s < 2*r+1 → (word (t+s+1)).length = 2*(2*n+1)) ∧
      (word (t+(2*r+1)+1)).length = 2*(2*n+2) ∧
      At (t+(2*r+2)) (2*n+3) (pad (pad (diff (2*r+2) (stretch f)))) := by
  have hp := diff_prefix (f := stretch f) (k := 2*r)
    (fun i hi => hz _ (by omega)) (by simpa [stretch] using ho)
  have stay (s : ℕ) (hs : s ≤ 2*r) : At (t+s) (2*n+1) (diff s (stretch f)) := by
    induction s with
    | zero => simpa [diff] using h
    | succ s ih =>
      have hh := ih (by omega)
      have he : diff s (stretch f) 0 = 0 := by
        rw [hp s 0 (by omega), if_neg (by omega)]
      simpa only [Nat.add_succ, diff] using at_odd_hold hh he
  have h₁ := stay (2*r) le_rfl
  have hg : diff (2*r) (stretch f) 0 = 1 := by
    simpa using hp (2*r) 0 (by omega)
  have h₂ := at_odd_grow h₁ hg
  have h₃ := at_even_grow h₂ (rfl : pad (delta (diff (2*r) (stretch f))) 0 = 0)
  refine ⟨fun s hs => at_length (stay s (by omega)), ?_, ?_⟩
  · simpa only [Nat.add_assoc] using at_length h₂
  · have hpad : pad (delta (pad (delta (diff (2*r) (stretch f))))) =
          pad (pad (diff (2*r+2) (stretch f))) := by
      funext i
      rcases i with _ | _ | i
      · rfl
      · simp only [pad, delta, zero_add]
        rw [diff_stretch]
        simp [stretch, add_self_bit]
      · rfl
    rw [← hpad]
    simpa only [Nat.add_assoc] using h₃

private abbrev Bilateral := ℤ → Bit

private def shift (j : ℤ) : Module.End Bit Bilateral where
  toFun f i := f (i+j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lap : Module.End Bit Bilateral := shift (-1) + shift 1

private theorem lap_apply (f : Bilateral) (i : ℤ) :
    lap f i = f (i-1) + f (i+1) := rfl

private theorem lap_pow_two (a : ℕ) (f : Bilateral) (i : ℤ) :
    (lap^(2^a : ℕ)) f i = f (i-(2^a : ℕ)) + f (i+(2^a : ℕ)) := by
  induction a generalizing f i with
  | zero => simpa using lap_apply f i
  | succ a ih =>
    rw [pow_succ, Nat.mul_two, pow_add]
    change (lap^(2^a : ℕ)) ((lap^(2^a : ℕ)) f) i = _
    rw [ih, ih, ih]
    simp only [Nat.cast_add]
    rw [show i - (↑(2^a : ℕ) : ℤ) + ↑(2^a : ℕ) = i by omega,
        show i + (↑(2^a : ℕ) : ℤ) - ↑(2^a : ℕ) = i by omega]
    rw [show i - (↑(2^a : ℕ) : ℤ) - ↑(2^a : ℕ) = i - (↑(2^a : ℕ) + ↑(2^a : ℕ)) by omega,
        show i + (↑(2^a : ℕ) : ℤ) + ↑(2^a : ℕ) = i + (↑(2^a : ℕ) + ↑(2^a : ℕ)) by omega]
    let u := f (i - (↑(2^a : ℕ) + ↑(2^a : ℕ)))
    let v := f (i + (↑(2^a : ℕ) + ↑(2^a : ℕ)))
    change u + f i + (f i + v) = u + v
    rw [add_assoc u (f i), ← add_assoc (f i) (f i), add_self_bit, zero_add]

/-- The coefficients of `(X + X⁻¹)^n` over the field of two elements. -/
private def wave (n : ℕ) : Bilateral :=
  (lap^n) (fun i => if i = 0 then 1 else 0)

private theorem wave_zero (i : ℤ) : wave 0 i = if i = 0 then 1 else 0 := rfl

private theorem wave_succ (n : ℕ) (i : ℤ) :
    wave (n+1) i = wave n (i-1) + wave n (i+1) := by
  rw [wave, pow_succ']
  rfl

private theorem wave_symm (n : ℕ) (i : ℤ) : wave n (-i) = wave n i := by
  induction n generalizing i with
  | zero => simp [wave_zero]
  | succ n ih =>
    rw [wave_succ, wave_succ, show -i-1 = -(i+1) by omega,
        show -i+1 = -(i-1) by omega, ih, ih, add_comm]

private theorem wave_center (n : ℕ) : wave (n+1) 0 = 0 := by
  rw [wave_succ]
  change wave n (-1) + wave n 1 = 0
  rw [wave_symm, add_self_bit]

private theorem wave_outside (n : ℕ) (i : ℤ) (h : (n : ℤ) < i) :
    wave n i = 0 := by
  induction n generalizing i with
  | zero => simp [wave_zero, show i ≠ 0 by omega]
  | succ n ih => rw [wave_succ, ih _ (by omega), ih _ (by omega), zero_add]

private theorem wave_top (n : ℕ) : wave n n = 1 := by
  induction n with
  | zero => simp [wave_zero]
  | succ n ih =>
    rw [wave_succ, wave_outside n ((↑(n+1) : ℤ) + 1) (by omega), add_zero]
    simpa using ih

private theorem wave_double_add (n : ℕ) (i : ℤ) :
    wave (2*(n+1)) i = wave (2*n) (i-2) + wave (2*n) (i+2) := by
  rw [Nat.mul_succ, add_comm (2*n) 2, wave, pow_add]
  exact lap_pow_two 1 (wave (2*n)) i

private theorem wave_double (n : ℕ) (i : ℤ) :
    wave (2*n) (2*i) = wave n i := by
  induction n generalizing i with
  | zero => simp [wave_zero]
  | succ n ih =>
    rw [wave_double_add, wave_succ,
      show 2*i-2 = 2*(i-1) by omega, show 2*i+2 = 2*(i+1) by omega, ih, ih]

private theorem wave_double_odd (n : ℕ) (i : ℤ) :
    wave (2*n) (2*i+1) = 0 := by
  induction n generalizing i with
  | zero => simp [wave_zero, show 2*i+1 ≠ 0 by omega]
  | succ n ih =>
    rw [wave_double_add, show 2*i+1-2 = 2*(i-1)+1 by omega,
        show 2*i+1+2 = 2*(i+1)+1 by omega, ih, ih, zero_add]


private def TwoPower (q : ℕ) : Prop := ∃ a : ℕ, q = 2^a

private theorem twoPower_double (n : ℕ) (hn : 0 < n) :
    TwoPower (2*n) ↔ TwoPower n := by
  constructor
  · rintro ⟨a, ha⟩
    cases a with
    | zero => simp at ha
    | succ a =>
      exact ⟨a, by rw [pow_succ] at ha; omega⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a+1, by rw [pow_succ]; omega⟩

private theorem twoPower_odd (n : ℕ) (hn : 0 < n) : ¬TwoPower (2*n+1) := by
  rintro ⟨a, ha⟩
  cases a with
  | zero => simp at ha; omega
  | succ a => rw [pow_succ] at ha; omega

private theorem wave_one (n : ℕ) (hn : 0 < n) :
    wave n 1 = 1 ↔ TwoPower (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain h | h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    · let k := n/2
      change n = 2*k at h
      rw [h]
      have hz := wave_double_odd k 0
      change wave (2*k) 1 = 0 at hz
      rw [hz]
      simp [twoPower_odd k (by omega)]
    · let k := n/2
      change n = 2*k+1 at h
      by_cases hk : k = 0
      · have h₁ : n = 1 := by omega
        rw [h₁]
        have hw : wave 1 1 = 1 := wave_top 1
        simp only [hw, true_iff]
        exact ⟨1, rfl⟩
      · have hr := ih k (by omega) (by omega)
        rw [h, wave_succ]
        change wave (2*k) 0 + wave (2*k) 2 = 1 ↔ TwoPower (2*k+1+1)
        have h₀ : wave (2*k) 0 = wave k 0 := wave_double k 0
        have h₂ : wave (2*k) 2 = wave k 1 := wave_double k 1
        have hc : wave k 0 = 0 := by
          obtain ⟨v, hv⟩ : ∃ v, k = v+1 := ⟨k-1, by omega⟩
          rw [hv, wave_center]
        rw [h₀, h₂, hc, zero_add, hr, show 2*k+1+1 = 2*(k+1) by omega,
          twoPower_double (k+1) (by omega)]

private def band (q l : ℕ) : Bilateral :=
  ∑ j ∈ Finset.range q, wave (l+j)

private theorem band_apply (q l : ℕ) (i : ℤ) :
    band q l i = ∑ j ∈ Finset.range q, wave (l+j) i := by
  simp [band, Finset.sum_apply]

private theorem band_shift (q l a : ℕ) :
    band q (l+a) = (lap^a) (band q l) := by
  unfold band
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show l+a+j = a+(l+j) by omega]
  simp only [wave, pow_add, Module.End.mul_apply]

private theorem band_next (q l : ℕ) (i : ℤ) :
    band q (l+1) i = band q l (i-1) + band q l (i+1) := by
  rw [band_shift, pow_one, lap_apply]

private theorem band_split (q l : ℕ) (i : ℤ) :
    band (2*q) l i = band q l i + band q (l+q) i := by
  simp only [band_apply, two_mul, Finset.sum_range_add, Nat.add_assoc]

private theorem band_symm (q l : ℕ) (i : ℤ) : band q l (-i) = band q l i := by
  simp only [band_apply, wave_symm]

private theorem band_center (q l : ℕ) (hl : 0 < l) : band q l 0 = 0 := by
  rw [band_apply]
  apply Finset.sum_eq_zero
  intro j _
  have h : l+j = l+j-1+1 := by omega
  rw [h, wave_center]

private theorem band_outside (q l : ℕ) (i : ℤ) (hi : (l : ℤ)+q-1 < i) :
    band q l i = 0 := by
  rw [band_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  exact wave_outside (l+j) i (by omega)

private theorem band_top (q l : ℕ) (hq : 0 < q) :
    band q l (↑(l+q-1) : ℤ) = 1 := by
  rw [band_apply, Finset.sum_eq_single_of_mem (q-1) (Finset.mem_range.mpr (by omega))]
  · rw [show l+(q-1) = l+q-1 by omega, wave_top]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    apply wave_outside
    omega

private theorem band_shift_power (q l a : ℕ) (i : ℤ) :
    band q (l+2^a) i = band q l (i-(2^a : ℕ)) + band q l (i+(2^a : ℕ)) := by
  rw [band_shift, lap_pow_two]

/-- At the exceptional index the two translates of the band have disjoint
supports, with the closest positive nonzero coefficient at index `q + 1`. -/
private theorem band_gap (a : ℕ) (q : ℕ) (hq : q = 2^a) :
    (∀ i : ℤ, 0 ≤ i → i ≤ q → band q (2*q) i = 0) ∧
      band q (2*q) (↑q+1) = 1 := by
  have hh (i : ℤ) : band q (2*q) i = band q 0 (i-↑(2*q)) + band q 0 (i+↑(2*q)) := by
    have hh := band_shift_power q 0 (a+1) i
    rw [pow_succ, ← hq, zero_add, mul_comm q 2] at hh
    exact hh
  have hp : 0 < q := hq ▸ pow_pos (by decide) _
  constructor
  · intro i hi hj
    rw [hh, ← band_symm q 0 (i-↑(2*q))]
    rw [band_outside q 0 _ (by omega), band_outside q 0 _ (by omega), zero_add]
  · rw [hh, ← band_symm q 0 (↑q+1-↑(2*q))]
    rw [show -(↑q+1-↑(2*q)) = (↑(0+q-1) : ℤ) by omega, band_top q 0 hp]
    rw [band_outside q 0 _ (by omega), add_zero]

/-- In the interior of a stage the band contains exactly one power whose
coefficient at index one is nonzero. -/
private theorem band_normal_one (a N : ℕ) :
    let q := 2^a
    3*q/2 ≤ N → N+1 < 3*q → band q (N+1-q) 1 = 1 := by
  intro q hlo hhi
  have hq : 0 < q := pow_pos (by decide : 0 < (2 : ℕ)) _
  let p := if N+1 < 2*q then q else 2*q
  have hNp : N+2-q ≤ p ∧ p ≤ N+1 := by
    dsimp [p]
    split_ifs <;> omega
  have hp : TwoPower p := by
    dsimp [p]
    split_ifs with hn
    · exact ⟨a, rfl⟩
    · exact (twoPower_double q hq).2 ⟨a, rfl⟩
  have unique (v : ℕ) (hv₁ : N+2-q ≤ v) (hv₂ : v ≤ N+1) (hv : TwoPower v) : v = p := by
    rcases hv with ⟨b, rfl⟩
    rcases lt_trichotomy b a with hb | rfl | hb
    · have hb' : 2^(b+1) ≤ q := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hb'
      omega
    · dsimp [p]
      split_ifs <;> omega
    · rcases eq_or_lt_of_le (show a+1 ≤ b by omega) with rfl | hb'
      · have h : 2^(a+1) = 2*q := by simp [q, pow_succ, mul_comm]
        rw [h] at hv₂ ⊢
        simp [p, show ¬(N+1<2*q) by omega]
      · have hb'' : 2^(a+2) ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_add] at hb''
        change q*4 ≤ 2^b at hb''
        omega
  let j := p - (N+2-q)
  have hl : 0 < N+1-q := by omega
  have hj : j < q := by dsimp [j]; omega
  rw [band_apply, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · apply (wave_one _ (by omega)).2
    rw [show N+1-q+j+1 = p by dsimp [j]; omega]
    exact hp
  · intro i hi hne
    rw [Finset.mem_range] at hi
    rcases bit_cases (wave (N+1-q+i) 1) with hz | ho
    · exact hz
    · by_contra
      have he := unique (N+1-q+i+1) (by omega) (by omega) ((wave_one _ (by omega)).1 ho)
      apply hne
      dsimp [j]
      omega


private def profile (q n : ℕ) : Stream := fun j => band q (n+1-q) j

private theorem profile_center {q n : ℕ} (hq : q ≤ n) : profile q n 0 = 0 :=
  band_center _ _ (by omega)

private theorem profile_valid {q n : ℕ} (hq : 0 < q) (hn : q ≤ n) :
    Valid (2*n+1) (stretch (profile q n)) := by
  constructor
  · unfold stretch profile
    rw [show (2*n+1)/2 = n by omega]
    have ht := band_top q (n+1-q) hq
    rw [show n+1-q+q-1 = n by omega] at ht
    exact ht
  · intro i hi
    unfold stretch profile
    apply band_outside
    omega

private theorem profile_normal_update {q n : ℕ} (hq : q ≤ n) :
    pad (pad (diff 4 (stretch (profile q n)))) = stretch (profile q (n+1)) := by
  funext i
  rcases i with _ | _ | i
  · exact (profile_center (by omega)).symm
  · exact (profile_center (by omega)).symm
  · change diff (2*2) (stretch (profile q n)) i =
      profile q (n+1) ((i+2)/2)
    rw [diff_stretch]
    simp only [stretch]
    have hd := diff_pow_two 1 (profile q n) (i/2)
    rw [pow_one] at hd
    rw [hd]
    unfold profile
    rw [show n+1+1-q = (n+1-q)+1 by omega, band_next]
    congr 1 <;> congr 1 <;> omega

private theorem band_slide (a : ℕ) {q : ℕ} (hq : q = 2^a) (i : ℤ) (hi : 0 ≤ i) :
    band q q i = band q (2*q) (i+q) := by
  have h₁ := band_shift_power q 0 a i
  rw [← hq, zero_add] at h₁
  have h₂ := band_shift_power q 0 (a+1) (i+q)
  rw [pow_succ, ← hq, zero_add, mul_comm q 2] at h₂
  rw [h₁, h₂, band_outside q 0 (i+q) (by omega),
    band_outside q 0 (i+↑q+↑(2*q)) (by omega), add_zero, add_zero]
  congr 1
  omega

/-- The extra differences at the exceptional index shift a second band into
place alongside the first, doubling the number of consecutive powers. -/
private theorem band_special_next (a : ℕ) {q : ℕ} (hq : q = 2^a) (i : ℤ) (hi : 0 ≤ i) :
    band (2*q) (q+1) (i+1) =
      (band q (2*q) i + band q (2*q) (i+q)) +
        (band q (2*q) (i+2) + band q (2*q) (i+2+q)) := by
  rw [band_split, show q+1+q = 2*q+1 by omega, band_next, band_next]
  rw [show i+1-1 = i by omega, show i+1+1 = i+2 by omega]
  rw [band_slide a hq i hi, band_slide a hq (i+2) (by omega)]
  abel

private theorem profile_special_update (a : ℕ) {q n : ℕ} (hq : q = 2^a)
    (hn : n+1 = 3*q) :
    pad (pad (diff (2*(q+1)+2) (stretch (profile q n)))) =
      stretch (profile (2*q) (n+1)) := by
  have hp : 0 < q := hq ▸ pow_pos (by decide) _
  funext i
  rcases i with _ | _ | i
  · exact (profile_center (by omega)).symm
  · exact (profile_center (by omega)).symm
  · change diff (2*(q+1)+2) (stretch (profile q n)) i =
      profile (2*q) (n+1) ((i+2)/2)
    rw [show 2*(q+1)+2 = 2*(q+2) by omega, diff_stretch]
    simp only [stretch]
    rw [diff_add]
    have hd (f : Stream) (k : ℕ) : diff 2 f k = f k + f (k+2) := by
      simpa only [pow_one] using diff_pow_two 1 f k
    rw [hd]
    have he (k : ℕ) : diff q (profile q n) k =
        profile q n k + profile q n (k+q) := by
      rw [hq]
      exact diff_pow_two a _ _
    rw [he, he]
    unfold profile
    rw [show n+1-q = 2*q by omega, show n+1+1-2*q = q+1 by omega]
    rw [show (i+2)/2 = i/2+1 by omega]
    push_cast
    exact (band_special_next a hq (↑(i/2) : ℤ) (by omega)).symm

private theorem duration_positive (m : ℕ) : 0 < duration m := by
  unfold duration
  split_ifs <;> omega

private theorem duration_one : duration 1 = 2 := by
  simp [duration]

private theorem duration_even (n : ℕ) : duration (2*n+2) = 1 := by
  have he : Even (2*n+2) := Nat.even_iff.2 (by omega)
  simp [duration, he, show 2*n+2 ≠ 1 by omega]

open scoped Classical in
private theorem duration_odd (n : ℕ) (hn : 0 < n) :
    duration (2*n+1) =
      if ∃ a : ℕ, n+1 = 3*2^a then 3+2*((n+1)/3) else 3 := by
  classical
  have he : ¬Even (2*n+1) := by rw [Nat.even_iff]; omega
  have hne : 2*n+1 ≠ 1 := by omega
  simp only [duration, hne, if_false, he]
  have h : (3 ∣ 2*n+1+1 ∧ ∃ a : ℕ, (2*n+1+1)/3 = 2^a) ↔
      ∃ a : ℕ, n+1 = 3*2^a := by
    constructor
    · rintro ⟨⟨k,hk⟩,a,ha⟩
      have heq : k = 2^a := by omega
      have hk₂ : k = 2*(k/2) := by omega
      have hh : TwoPower (k/2) := (twoPower_double _ (by
        have := pow_pos (show 0 < (2:ℕ) by decide) a
        omega)).1 (hk₂ ▸ (show TwoPower k from ⟨a,heq⟩))
      obtain ⟨b,hb⟩ := hh
      exact ⟨b, by omega⟩
    · rintro ⟨a,ha⟩
      have hk : 2*n+1+1 = 3*(2*2^a) := by omega
      refine ⟨⟨_,hk⟩, a+1, ?_⟩
      rw [pow_succ]
      omega
  by_cases hp : ∃ a : ℕ, n+1 = 3*2^a
  · rw [if_pos hp, if_pos (h.mpr hp)]
    obtain ⟨a,ha⟩ := hp
    omega
  · rw [if_neg hp, if_neg (fun h' => hp (h.mp h'))]

private theorem normal_no_exception (a n : ℕ)
    (hlo : 3*2^a/2 ≤ n) (hhi : n+1 < 3*2^a) :
    ¬ ∃ b : ℕ, n+1 = 3*2^b := by
  rintro ⟨b,hb⟩
  by_cases h : b < a
  · have h' : 2^(b+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at h'
    omega
  · have h' : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
    omega


/-- An odd block begins with equal parity bits in consecutive pairs. The pair profile
is a sum of consecutive powers of the symmetric adjacent-shift operator. -/
private def Stage (n t : ℕ) : Prop :=
  ∃ a : ℕ, 3*2^a/2 ≤ n ∧ n < 3*2^a ∧
    At t (2*n+1) (stretch (profile (2^a) n))

private theorem stage_step {n t : ℕ} (h : Stage n t) :
    (∀ s, s < duration (2*n+1) → (word (t+s+1)).length = 2*(2*n+1)) ∧
    (word (t+duration (2*n+1)+1)).length = 2*(2*n+2) ∧
    Stage (n+1) (t+duration (2*n+1)+1) := by
  classical
  obtain ⟨a,hlo,hhi,ha⟩ := h
  let q : ℕ := 2^a
  change 3*q/2 ≤ n at hlo
  change n < 3*q at hhi
  change At t (2*n+1) (stretch (profile q n)) at ha
  have hp : 0 < q := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hqn : q ≤ n := by omega
  have hn : 0 < n := by omega
  by_cases hex : n+1 = 3*q
  · have hd : duration (2*n+1) = 2*(q+1)+1 := by
      rw [duration_odd n hn, if_pos ⟨a,hex⟩]
      omega
    have hz (i : ℕ) (hi : i < q+1) : profile q n i = 0 := by
      unfold profile
      rw [show n+1-q = 2*q by omega]
      exact (band_gap a q rfl).1 i (by omega) (by omega)
    have ho : profile q n (q+1) = 1 := by
      unfold profile
      rw [show n+1-q = 2*q by omega, Nat.cast_add, Nat.cast_one]
      exact (band_gap a q rfl).2
    obtain ⟨h₁,h₂,h₃⟩ := odd_stage ha hz ho
    rw [hd]
    refine ⟨h₁, h₂, a+1, ?_, ?_, ?_⟩
    · rw [pow_succ]
      change 3*(q*2)/2 ≤ n+1
      omega
    · rw [pow_succ]
      change n+1 < 3*(q*2)
      omega
    · rw [profile_special_update a rfl hex] at h₃
      rw [pow_succ]
      change At (t+(2*(q+1)+1)+1) (2*(n+1)+1) (stretch (profile (q*2) (n+1)))
      rw [Nat.mul_comm q 2]
      convert h₃ using 1 <;> omega
  · have hh : n+1 < 3*q := by omega
    have hd : duration (2*n+1) = 3 := by
      rw [duration_odd n hn, if_neg (normal_no_exception a n hlo hh)]
    have hz (i : ℕ) (hi : i < 1) : profile q n i = 0 := by
      rw [show i = 0 by omega]
      exact profile_center hqn
    have ho : profile q n 1 = 1 := band_normal_one a n hlo hh
    obtain ⟨h₁,h₂,h₃⟩ := odd_stage ha hz ho
    rw [hd]
    refine ⟨h₁, h₂, a, by omega, hh, ?_⟩
    change At (t+3+1) (2*(n+1)+1) (stretch (profile q (n+1)))
    have h₄ : At (t+4) (2*n+3)
        (pad (pad (diff 4 (stretch (profile q n))))) := h₃
    rw [profile_normal_update hqn] at h₄
    convert h₄ using 1
    omega

private noncomputable def boundary : ℕ → ℕ
  | 0 => 0
  | n+1 => boundary n + duration (n+1)

private theorem boundary_strict : StrictMono boundary := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.lt_add_of_pos_right (duration_positive (n+1))

private theorem boundary_ge (n : ℕ) : n ≤ boundary n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : boundary n < boundary (n+1) := boundary_strict (Nat.lt_succ_self n)
    change n+1 ≤ boundary (n+1)
    omega

private theorem boundary_advance (n : ℕ) :
    boundary (2*(n+1)) = boundary (2*n) + duration (2*n+1) + 1 := by
  rw [Nat.mul_succ]
  change boundary (2*n) + duration (2*n+1) + duration (2*n+2) = _
  rw [duration_even]

private theorem initial_stage : Stage 1 (boundary 2) := by
  have hb : boundary 2 = 3 := by
    change 0 + duration 1 + duration 2 = 3
    rw [duration_one, show duration 2 = 1 from duration_even 0]
  rw [hb]
  refine ⟨0, by decide, by decide, ?_, ?_⟩
  · decide
  · exact profile_valid (by decide) (by decide)

private theorem every_stage (n : ℕ) (hn : 1 ≤ n) : Stage n (boundary (2*n)) := by
  induction n, hn using Nat.le_induction with
  | base => exact initial_stage
  | succ n hn ih =>
    rw [boundary_advance]
    exact (stage_step ih).2.2

private theorem block_length (k t : ℕ) (h₀ : boundary k ≤ t)
    (h₁ : t < boundary (k+1)) :
    (word (t+1)).length = 2*(k+1) := by
  obtain hk | hk : k = 2*(k/2) ∨ k = 2*(k/2)+1 := by omega
  · generalize he : k/2 = n at hk
    subst k
    cases n with
    | zero =>
      have ht : t < 2 := by
        change t < 0 + duration 1 at h₁
        rw [duration_one] at h₁
        omega
      interval_cases t <;> decide
    | succ n =>
      have hh := (stage_step (every_stage (n+1) (by omega))).1
      let s := t-boundary (2*(n+1))
      have hs : s < duration (2*(n+1)+1) := by
        change t < boundary (2*(n+1)) + duration (2*(n+1)+1) at h₁
        dsimp [s]
        omega
      have heq : boundary (2*(n+1))+s = t := by dsimp [s]; omega
      simpa only [heq] using hh s hs
  · generalize he : k/2 = n at hk
    subst k
    have heq : t = boundary (2*n) + duration (2*n+1) := by
      change boundary (2*n) + duration (2*n+1) ≤ t at h₀
      change t < boundary (2*n+2) at h₁
      have hb := boundary_advance n
      rw [Nat.mul_succ] at hb
      omega
    cases n with
    | zero =>
      change t = 0 + duration 1 at heq
      rw [duration_one] at heq
      rw [heq]
      decide
    | succ n =>
      rw [heq]
      exact (stage_step (every_stage (n+1) (by omega))).2.1

private theorem boundary_cover (t : ℕ) :
    ∃ k, boundary k ≤ t ∧ t < boundary (k+1) := by
  let p : ℕ → Prop := fun k => t < boundary (k+1)
  have hp : ∃ k, p k := ⟨t, lt_of_lt_of_le (Nat.lt_succ_self t) (boundary_ge (t+1))⟩
  classical
  refine ⟨Nat.find hp, ?_, Nat.find_spec hp⟩
  by_contra! h
  cases he : Nat.find hp with
  | zero => simp [he, boundary] at h
  | succ k =>
    have hpk : p k := by simpa only [he] using h
    have hle := Nat.find_min' hp hpk
    omega

private theorem result : type_of% @OMA.S_oeis_a045999.main := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t u htu
    change (word (t+1)).length ≤ (word (u+1)).length
    obtain ⟨k,hk₀,hk₁⟩ := boundary_cover t
    obtain ⟨l,hl₀,hl₁⟩ := boundary_cover u
    rw [block_length k t hk₀ hk₁, block_length l u hl₀ hl₁]
    have hkl : k ≤ l := by
      by_contra! h
      have hb := boundary_strict.monotone (show l+1 ≤ k by omega)
      omega
    omega
  · intro t
    obtain ⟨k,h₀,h₁⟩ := boundary_cover t
    exact ⟨k+1, by omega, block_length k t h₀ h₁⟩
  · intro m hm
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    refine ⟨boundary k, fun t => ?_⟩
    change (word (t+1)).length = 2*(k+1) ↔ boundary k ≤ t ∧ t < boundary (k+1)
    constructor
    · intro he
      obtain ⟨l,h₀,h₁⟩ := boundary_cover t
      have hl := block_length l t h₀ h₁
      have hkl : l = k := by omega
      simpa only [hkl] using And.intro h₀ h₁
    · rintro ⟨h₀,h₁⟩
      exact block_length k t h₀ h₁

end OMA.A045999

theorem OMA.solution : type_of% @OMA.S_oeis_a045999.main :=
  A045999.result

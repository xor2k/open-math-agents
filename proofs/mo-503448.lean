import OMAStatements.S_mo_503448
import Mathlib.Tactic.Ring

namespace OMA.S_mo_503448.Sol

variable {p : Nat} {x y : ZP} {v w : Int} {F G : FSeries}

private lemma pow_ne_zero_int (hp : 2 ≤ p) (n : Nat) :
    ((p ^ n : Nat) : Int) ≠ 0 :=
  Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by omega)))

private lemma pow_dvd_pow_int (p : Nat) {a b : Nat} (h : a ≤ b) :
    ((p ^ a : Nat) : Int) ∣ ((p ^ b : Nat) : Int) :=
  Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p h)

private lemma zpEq_zero_iff : zpEq p x zpZero ↔ x.1 = 0 := by
  simp [zpEq, zpZero]

private lemma zpEq_sub_zero_iff : zpEq p (zpSub p x y) zpZero ↔ zpEq p x y := by
  rw [zpEq_zero_iff]
  simp only [zpSub, zpAdd, zpNeg, zpEq, Int.neg_mul, ← sub_eq_add_neg, sub_eq_zero]

private lemma zpEq_sub_zero_right (p : Nat) (x : ZP) :
    zpEq p (zpSub p x zpZero) x := by
  simp [zpEq, zpSub, zpAdd, zpNeg, zpZero]

private lemma zpEq_sub_add_right (p : Nat) (a b : ZP) :
    zpEq p (zpSub p (zpAdd p a b) b) a := by
  simp only [zpEq, zpSub, zpAdd, zpNeg, Nat.pow_add, Nat.cast_mul]
  ring

private lemma val_witness (h : PadicValGe p x v) :
    ∃ m : Nat, v + (x.2 : Int) ≤ (m : Int) ∧ ((p ^ m : Nat) : Int) ∣ x.1 := by
  rcases h with h | h
  · exact ⟨(v + x.2).toNat, Int.self_le_toNat _, by rw [h]; exact dvd_zero _⟩
  · exact h

private lemma val_mono (hvw : w ≤ v) (h : PadicValGe p x v) : PadicValGe p x w := by
  obtain ⟨m, hm, hd⟩ := val_witness h
  exact Or.inr ⟨m, by omega, hd⟩

private lemma val_default (p : Nat) (x : ZP) : PadicValGe p x (-(x.2 : Int)) :=
  Or.inr ⟨0, by omega, by simp⟩

private lemma val_neg (h : PadicValGe p x v) : PadicValGe p (zpNeg x) v := by
  obtain ⟨m, hm, hd⟩ := val_witness h
  exact Or.inr ⟨m, hm, Int.dvd_neg.mpr hd⟩

private lemma val_add (hx : PadicValGe p x v) (hy : PadicValGe p y v) :
    PadicValGe p (zpAdd p x y) v := by
  obtain ⟨a, ha, da⟩ := val_witness hx
  obtain ⟨b, hb, db⟩ := val_witness hy
  refine Or.inr ⟨min (a + y.2) (b + x.2), by simp [zpAdd]; omega, ?_⟩
  apply Int.dvd_add
  · apply Int.dvd_trans (pow_dvd_pow_int p (Nat.min_le_left _ _))
    rw [Nat.pow_add, Nat.cast_mul]
    exact Int.mul_dvd_mul_right _ da
  · apply Int.dvd_trans (pow_dvd_pow_int p (Nat.min_le_right _ _))
    rw [Nat.pow_add, Nat.cast_mul]
    exact Int.mul_dvd_mul_right _ db

private lemma val_mul (hx : PadicValGe p x v) (hy : PadicValGe p y w) :
    PadicValGe p (zpMul x y) (v + w) := by
  obtain ⟨a, ha, da⟩ := val_witness hx
  obtain ⟨b, hb, db⟩ := val_witness hy
  refine Or.inr ⟨a + b, by simp [zpMul]; omega, ?_⟩
  simp only [zpMul, Nat.pow_add, Nat.cast_mul]
  exact Int.mul_dvd_mul da db

private lemma val_one_le (hp : 2 ≤ p) {e : Nat} (h : PadicValGe p (1, e) v) :
    v + (e : Int) ≤ 0 := by
  obtain ⟨m, hm, hd⟩ := val_witness h
  change v + (e : Int) ≤ (m : Int) at hm
  have hd' : p ^ m ∣ 1 := Int.ofNat_dvd.mp (show ((p ^ m : Nat) : Int) ∣ ((1 : Nat) : Int) from hd)
  have hle : p ^ m ≤ 1 := Nat.le_of_dvd (by decide) hd'
  by_cases hpos : 1 ≤ m
  · have hge : p ^ 1 ≤ p ^ m := Nat.pow_le_pow_right (by omega) hpos
    rw [Nat.pow_one] at hge
    omega
  · omega

private lemma sum_closed {P : ZP → Prop} (h0 : P zpZero)
    (ha : ∀ {a b}, P a → P b → P (zpAdd p a b)) (g : Nat → ZP) (r : Nat)
    (h : ∀ i < r, P (g i)) : P (zpSum p g r) := by
  induction r with
  | zero => exact h0
  | succ r ih => exact ha (ih fun i hi => h i (by omega)) (h r (by omega))

private lemma lower_bound {P : Nat → Int → Prop}
    (mono : ∀ i {a b}, a ≤ b → P i b → P i a)
    (each : ∀ i, ∃ a, P i a) (tail : ∃ N, ∀ i, N ≤ i → P i 0) :
    ∃ M, ∀ i, P i M := by
  have pref : ∀ r : Nat, ∃ M, ∀ i < r, P i M := by
    intro r
    induction r with
    | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ r ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨a, ha⟩ := each r
      refine ⟨min M a, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact mono i (min_le_left _ _) (hM i hlt)
      · exact mono i (min_le_right _ _) ha
  obtain ⟨N, hN⟩ := tail
  obtain ⟨M, hM⟩ := pref N
  refine ⟨min M 0, fun i => ?_⟩
  by_cases hi : i < N
  · exact mono i (min_le_left _ _) (hM i hi)
  · exact mono i (min_le_right _ _) (hN i (by omega))

private lemma tate_bound (hF : IsTate p F) : ∃ M, ∀ i, PadicValGe p (F i) M :=
  lower_bound (P := fun i a => PadicValGe p (F i) a)
    (fun _ _ _ h => val_mono h) (fun i => ⟨_, val_default p (F i)⟩) (hF 0)

private lemma tate_closed (hF : IsTate p F) (hG : IsTate p G) :
    IsTate p (fsAdd p F G) ∧ IsTate p (fsNeg F) ∧ IsTate p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B
    obtain ⟨N, hN⟩ := hF B
    obtain ⟨L, hL⟩ := hG B
    exact ⟨N + L, fun n hn => val_add (hN n (by omega)) (hL n (by omega))⟩
  · intro B
    obtain ⟨N, hN⟩ := hF B
    exact ⟨N, fun n hn => val_neg (hN n hn)⟩
  · intro B
    obtain ⟨a, ha⟩ := tate_bound hF
    obtain ⟨b, hb⟩ := tate_bound hG
    obtain ⟨N, hN⟩ := hF (B - b)
    obtain ⟨L, hL⟩ := hG (B - a)
    refine ⟨N + L, fun n hn => ?_⟩
    unfold fsMul
    refine sum_closed (P := fun x => PadicValGe p x B) (Or.inl rfl) val_add _ _ ?_
    intro i hi
    by_cases h : N ≤ i
    · exact val_mono (by omega) (val_mul (hN i h) (hb (n - i)))
    · exact val_mono (by omega) (val_mul (ha i) (hL (n - i) (by omega)))

private def Weighted (p k n : Nat) (B : Int) (x : ZP) : Prop :=
  ∃ v : Int, PadicValGe p x v ∧ B ≤ (k : Int) * v + (n : Int)

variable {k n : Nat} {B : Int}

private lemma weighted_add (hx : Weighted p k n B x) (hy : Weighted p k n B y) :
    Weighted p k n B (zpAdd p x y) := by
  obtain ⟨a, ha, h1⟩ := hx
  obtain ⟨b, hb, h2⟩ := hy
  rcases le_total a b with h | h
  · exact ⟨a, val_add ha (val_mono h hb), h1⟩
  · exact ⟨b, val_add (val_mono h ha) hb, h2⟩

private lemma weighted_mul {a b : Int} {i j : Nat}
    (hx : Weighted p k i a x) (hy : Weighted p k j b y)
    (hij : i + j = n) (hab : B ≤ a + b) : Weighted p k n B (zpMul x y) := by
  obtain ⟨u, hu, h1⟩ := hx
  obtain ⟨t, ht, h2⟩ := hy
  refine ⟨u + t, val_mul hu ht, ?_⟩
  rw [Int.mul_add]
  omega

private lemma weight_large (hk : 1 ≤ k) (B : Int) (n : Nat) :
    B ≤ (k : Int) * max B 0 + (n : Int) := by
  have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ k by omega) (le_max_right B 0)
  rw [Int.one_mul] at h
  omega

private lemma disk_bound (hF : IsOpenDisk p F) (hk : 1 ≤ k) :
    ∃ M, ∀ i, Weighted p k i M (F i) := by
  refine lower_bound (P := fun i a => Weighted p k i a (F i)) ?_ ?_ (hF k hk 0)
  · rintro i a b hab ⟨u, hu, hb⟩
    exact ⟨u, hu, le_trans hab hb⟩
  · intro i
    exact ⟨_, _, val_default p (F i), le_refl _⟩

private lemma disk_closed (hF : IsOpenDisk p F) (hG : IsOpenDisk p G) :
    IsOpenDisk p (fsAdd p F G) ∧ IsOpenDisk p (fsNeg F) ∧ IsOpenDisk p (fsMul p F G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk B
    obtain ⟨N, hN⟩ := hF k hk B
    obtain ⟨L, hL⟩ := hG k hk B
    refine ⟨N + L, fun n hn => ?_⟩
    exact weighted_add (k := k) (n := n) (B := B) (hN n (by omega)) (hL n (by omega))
  · intro k hk B
    obtain ⟨N, hN⟩ := hF k hk B
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨v, hv, hb⟩ := hN n hn
    exact ⟨v, val_neg hv, hb⟩
  · intro k hk B
    obtain ⟨a, ha⟩ := disk_bound hF hk
    obtain ⟨b, hb⟩ := disk_bound hG hk
    obtain ⟨N, hN⟩ := hF k hk (B - b)
    obtain ⟨L, hL⟩ := hG k hk (B - a)
    refine ⟨N + L, fun n hn => ?_⟩
    unfold fsMul
    refine sum_closed (P := Weighted p k n B)
      ⟨_, Or.inl rfl, weight_large hk B n⟩ weighted_add _ _ ?_
    intro i hi
    by_cases h : N ≤ i
    · exact weighted_mul (a := B - b) (i := i) (hN i h) (hb (n - i)) (by omega) (by omega)
    · exact weighted_mul (b := B - a) (j := n - i) (ha i) (hL (n - i) (by omega))
        (by omega) (by omega)

private lemma poly_tate (hF : IsPoly p F) : IsTate p F := by
  obtain ⟨N, hN⟩ := hF
  exact fun _ => ⟨N, fun n hn => Or.inl (zpEq_zero_iff.mp (hN n hn))⟩

private lemma tate_disk (hF : IsTate p F) : IsOpenDisk p F := by
  intro k hk B
  obtain ⟨N, hN⟩ := hF (max B 0)
  exact ⟨N, fun n hn => ⟨_, hN n hn, weight_large hk B n⟩⟩

private lemma tate_not_poly (hp : 2 ≤ p) :
    ∃ F : FSeries, IsTate p F ∧ ¬ IsPoly p F := by
  refine ⟨fun n => (((p ^ n : Nat) : Int), 0), ?_, ?_⟩
  · intro B
    refine ⟨B.toNat, fun n hn => Or.inr ⟨n, ?_, dvd_refl _⟩⟩
    change B + ((0 : Nat) : Int) ≤ (n : Int)
    omega
  · rintro ⟨N, hN⟩
    exact pow_ne_zero_int hp N (zpEq_zero_iff.mp (hN N (le_refl N)))

private lemma disk_not_tate (hp : 2 ≤ p) :
    ∃ F : FSeries, IsOpenDisk p F ∧ ¬ IsTate p F := by
  refine ⟨fun _ => (1, 0), ?_, ?_⟩
  · intro k hk B
    refine ⟨B.toNat, fun n hn => ⟨0, Or.inr ⟨0, by simp, by simp⟩, ?_⟩⟩
    omega
  · intro hT
    obtain ⟨N, hN⟩ := hT 1
    have hle := val_one_le hp (hN N (le_refl N))
    omega

private lemma not_disk (hp : 2 ≤ p) : ∃ F : FSeries, ¬ IsOpenDisk p F := by
  refine ⟨fun n => (1, n), ?_⟩
  intro hO
  obtain ⟨N, hN⟩ := hO 1 (le_refl 1) 1
  obtain ⟨v, hv, hb⟩ := hN N (le_refl N)
  have hle := val_one_le hp hv
  omega

private lemma kernel_trivial (hp : 2 ≤ p) (y : Nat → FSeries)
    (hy : ∀ n, fsEq p (shiftOp p y n) (fun _ => zpZero)) :
    ∀ n, fsEq p (y n) (fun _ => zpZero) := by
  have step : ∀ n m, zpEq p (y n m) (fsShift (y (n + 1)) m) :=
    fun n m => zpEq_sub_zero_iff.mp (hy n m)
  intro n m
  induction m generalizing n with
  | zero => exact step n 0
  | succ m ih =>
    have h : zpEq p (y n (m + 1)) (y (n + 1) m) := step n (m + 1)
    have h0 := zpEq_zero_iff.mp (ih (n + 1))
    unfold zpEq at h
    rw [h0, Int.zero_mul] at h
    exact zpEq_zero_iff.mpr ((mul_eq_zero.mp h).resolve_right (pow_ne_zero_int hp _))

private def solve (p : Nat) (z : Nat → FSeries) : Nat → Nat → ZP
  | 0, n => z n 0
  | m + 1, n => zpAdd p (z n (m + 1)) (solve p z m (n + 1))

private lemma shift_solve (p : Nat) (z : Nat → FSeries) (n : Nat) :
    fsEq p (shiftOp p (fun n m => solve p z m n) n) (z n) := by
  intro m
  cases m with
  | zero => exact zpEq_sub_zero_right p (z n 0)
  | succ m => exact zpEq_sub_add_right p (z n (m + 1)) (solve p z m (n + 1))

private lemma solve_weight {z : Nat → FSeries} {m : Nat}
    (h : ∀ i j : Nat, j ≤ m → Weighted p k n B (z i j)) (i : Nat) :
    Weighted p k n B (solve p z m i) := by
  induction m generalizing i with
  | zero => exact h i 0 (le_refl _)
  | succ m ih =>
    exact weighted_add (h i (m + 1) (le_refl _))
      (ih (fun a b hb => h a b (by omega)) (i + 1))

private lemma solve_bounded {z : Nat → FSeries} (hz : IsBoundedOpenDiskSeq p z) :
    IsBoundedOpenDiskSeq p (fun n m => solve p z m n) := by
  intro k hk
  obtain ⟨⟨M, hM⟩, hB⟩ := hz k hk
  constructor
  · refine ⟨M, fun n m => solve_weight (z := z) (m := m) (n := m) (k := k) (B := M) ?_ n⟩
    intro i j hj
    obtain ⟨v, hv, hle⟩ := hM i j
    exact ⟨v, hv, by omega⟩
  · intro B
    obtain ⟨N, hN⟩ := hB B
    refine ⟨N + (B - M).toNat, fun n m hm =>
      solve_weight (z := z) (m := m) (n := m) (k := k) (B := B) ?_ n⟩
    intro i j hj
    by_cases h : N ≤ j
    · obtain ⟨v, hv, hle⟩ := hN i j h
      exact ⟨v, hv, by omega⟩
    · obtain ⟨v, hv, hle⟩ := hM i j
      exact ⟨v, hv, by omega⟩

private lemma laurent_kernel (p : Nat) :
    ∃ y : Nat → LSeries,
      (∀ n i, PadicValGe p (y n i) 0) ∧
      (∀ n i, zpEq p (laurentShiftOp p y n i) zpZero) ∧
      ¬ zpEq p (y 0 0) zpZero := by
  let y : Nat → LSeries := fun n i => if i = -(n : Int) then (1, 0) else zpZero
  refine ⟨y, ?_, ?_, ?_⟩
  · intro n i
    dsimp only [y]
    split_ifs
    · exact Or.inr ⟨0, by simp, by simp⟩
    · exact Or.inl rfl
  · intro n i
    apply zpEq_sub_zero_iff.mpr
    have heq : lsShift (y (n + 1)) i = y n i := by
      have hiff : (i - 1 = -((n + 1 : Nat) : Int)) ↔ (i = -(n : Int)) := by omega
      simp only [lsShift, y, hiff]
    rw [heq]
    rfl
  · simp [y, zpEq, zpZero]

end OMA.S_mo_503448.Sol

open OMA.S_mo_503448.Sol

theorem OMA.solution : type_of% @OMA.S_mo_503448.main := by
  intro p hp
  exact ⟨fun _ _ hF hG => tate_closed hF hG,
    fun _ _ hF hG => disk_closed hF hG,
    fun _ hF => poly_tate hF,
    fun _ hF => tate_disk hF,
    tate_not_poly hp, disk_not_tate hp, not_disk hp, kernel_trivial hp,
    fun z => ⟨fun n m => solve p z m n, shift_solve p z⟩,
    fun z hz => ⟨fun n m => solve p z m n, solve_bounded hz, shift_solve p z⟩,
    laurent_kernel p⟩

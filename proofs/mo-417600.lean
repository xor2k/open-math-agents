import OMAStatements.S_mo_417600

namespace OMA.S_mo_417600

private theorem bar {t x : ℝ} (ht : 0 < t) (hx : |x| < 6) : pent t x 0 := by
  refine ⟨by linarith, Or.inl ?_⟩
  nlinarith [mul_pos ht (sub_pos.mpr hx), sq_nonneg t]

private theorem stem {t y : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hy : 0 ≤ y) (hy' : y < 6) : pent t 0 y := by
  refine ⟨by linarith, Or.inr ?_⟩
  rw [abs_zero, mul_zero, zero_add]
  simpa only [mul_comm t 8] using mul_lt_mul_of_pos_left (show y + t / 4 < 8 by linarith) ht

private def dot (a b : Pose) : ℝ := a.u * b.u + a.v * b.v
private def det (a b : Pose) : ℝ := a.u * b.v - a.v * b.u

private theorem dot_swap (a b : Pose) : dot b a = dot a b := by unfold dot; ring
private theorem det_swap (a b : Pose) : det b a = -det a b := by unfold det; ring

private theorem frame (a b : Pose) (X Y : ℝ) :
    b.ax X Y = b.ax a.x a.y + dot a b * a.ax X Y + det a b * a.tr X Y ∧
    b.tr X Y = b.tr a.x a.y - det a b * a.ax X Y + dot a b * a.tr X Y := by
  constructor <;> unfold Pose.ax Pose.tr dot det
  · linear_combination -(b.u * (X - a.x) + b.v * (Y - a.y)) * a.unit
  · linear_combination -(b.u * (Y - a.y) - b.v * (X - a.x)) * a.unit

private theorem pose_point (a : Pose) (s r : ℝ) :
    a.ax (a.x + s * a.u - r * a.v) (a.y + s * a.v + r * a.u) = s ∧
    a.tr (a.x + s * a.u - r * a.v) (a.y + s * a.v + r * a.u) = r := by
  constructor
  · unfold Pose.ax
    linear_combination s * a.unit
  · unfold Pose.tr
    linear_combination r * a.unit

private theorem centered (a : Pose) : a.ax a.x a.y = 0 ∧ a.tr a.x a.y = 0 := by
  simp [Pose.ax, Pose.tr]

private theorem proj_bounds (a : Pose) (X Y : ℝ)
    (h : (X - a.x)^2 + (Y - a.y)^2 < 9) :
    |a.ax X Y| < 3 ∧ |a.tr X Y| < 3 := by
  have he : (a.ax X Y)^2 + (a.tr X Y)^2 = (X - a.x)^2 + (Y - a.y)^2 := by
    unfold Pose.ax Pose.tr
    linear_combination ((X - a.x)^2 + (Y - a.y)^2) * a.unit
  constructor
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    apply sq_lt_sq.mp
    nlinarith only [he, h, sq_nonneg (a.tr X Y)]
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    apply sq_lt_sq.mp
    nlinarith only [he, h, sq_nonneg (a.ax X Y)]

private theorem scaled {c z p k : ℝ} (h : c * z = p) (hp : |p| < k * |c|) :
    |z| < k := by
  rw [← h, abs_mul, mul_comm k] at hp
  exact lt_of_mul_lt_mul_left hp (abs_nonneg c)

private theorem wide {c p : ℝ} (hc : 1 / 2 ≤ |c|) (hp : |p| < 3) :
    |p| < 6 * |c| := by linarith

private theorem bars_meet {t : ℝ} (ht : 0 < t) (a b : Pose)
    (hp : |b.ax a.x a.y| < 6 * |det a b|)
    (hq : |a.ax b.x b.y| < 6 * |det a b|) :
    ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y := by
  have hd : det a b ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hp
    exact (not_lt_of_ge (abs_nonneg _)) hp
  let r := -b.ax a.x a.y / det a b
  let X := a.x + 0 * a.u - r * a.v
  let Y := a.y + 0 * a.v + r * a.u
  have hr : det a b * r = -b.ax a.x a.y := by
    dsimp [r]
    field_simp
  have ha := pose_point a 0 r
  change a.ax X Y = 0 ∧ a.tr X Y = r at ha
  have hb : b.ax X Y = 0 := by
    rw [(frame a b X Y).1, ha.1, ha.2, hr]
    ring
  have hbr := (frame b a X Y).1
  rw [ha.1, hb, dot_swap a b, det_swap a b] at hbr
  refine ⟨X, Y, ?_, ?_⟩
  · unfold covers
    rw [ha.1, ha.2]
    exact bar ht (scaled hr (by simpa only [abs_neg] using hp))
  · unfold covers
    rw [hb]
    exact bar ht (scaled (by linarith only [hbr] : det a b * b.tr X Y = a.ax b.x b.y) hq)

private theorem stem_meets_bar {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a b : Pose)
    (hd : 1 / 2 ≤ dot a b) (hs : b.ax a.x a.y ≤ 0)
    (hp : |b.ax a.x a.y| < 3) (hq : |a.tr b.x b.y| < 3) :
    ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y := by
  have hd' : 0 < dot a b := by linarith
  have hw : 1 / 2 ≤ |dot a b| := by rwa [abs_of_pos hd']
  let s := -b.ax a.x a.y / dot a b
  let X := a.x + s * a.u - 0 * a.v
  let Y := a.y + s * a.v + 0 * a.u
  have hds : dot a b * s = -b.ax a.x a.y := by
    dsimp [s]
    field_simp [ne_of_gt hd']
  have hs₀ : 0 ≤ s := div_nonneg (neg_nonneg.mpr hs) hd'.le
  have hs₆ : s < 6 := by
    have hh := scaled hds (by simpa only [abs_neg] using wide hw hp)
    rwa [abs_of_nonneg hs₀] at hh
  have ha := pose_point a s 0
  change a.ax X Y = s ∧ a.tr X Y = 0 at ha
  have hb : b.ax X Y = 0 := by
    rw [(frame a b X Y).1, ha.1, ha.2, hds]
    ring
  have hbr := (frame b a X Y).2
  rw [ha.2, hb, dot_swap a b] at hbr
  refine ⟨X, Y, ?_, ?_⟩
  · unfold covers
    rw [ha.1, ha.2]
    exact stem ht ht' hs₀ hs₆
  · unfold covers
    rw [hb]
    exact bar ht (scaled (by linarith only [hbr] : dot a b * b.tr X Y = -a.tr b.x b.y)
      (by simpa only [abs_neg] using wide hw hq))

private theorem close_meet {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a b : Pose)
    (hd : 0 ≤ dot a b) (h : (a.x - b.x)^2 + (a.y - b.y)^2 < 9) :
    ∃ X Y, covers (pent t) a X Y ∧ covers (pent t) b X Y := by
  have hb := proj_bounds b a.x a.y h
  have ha := proj_bounds a b.x b.y (by nlinarith only [h])
  by_cases hw : 1 / 2 ≤ dot a b
  · by_cases hp : b.ax a.x a.y ≤ 0
    · exact stem_meets_bar ht ht' a b hw hp hb.1 ha.2
    · by_cases hq : a.ax b.x b.y ≤ 0
      · obtain ⟨X, Y, hB, hA⟩ :=
          stem_meets_bar ht ht' b a (by rwa [dot_swap a b]) hq ha.1 hb.2
        exact ⟨X, Y, hA, hB⟩
      · have hp' := lt_of_not_ge hp
        have hq' := lt_of_not_ge hq
        have h₁ := (frame a b b.x b.y).1
        have h₂ := (frame b a a.x a.y).1
        rw [(centered b).1] at h₁
        rw [(centered a).1, dot_swap a b, det_swap a b] at h₂
        have he : 0 < |det a b| := by
          apply abs_pos.mpr
          intro he
          rw [he, zero_mul] at h₁
          linarith only [h₁, hp', mul_nonneg hd hq'.le]
        apply bars_meet ht a b
        · rw [abs_of_pos hp']
          calc
            _ ≤ -(det a b * a.tr b.x b.y) := by
              linarith only [h₁, mul_nonneg hd hq'.le]
            _ ≤ |det a b| * |a.tr b.x b.y| := by rw [← abs_mul]; exact neg_le_abs _
            _ < 6 * |det a b| := by
              rw [mul_comm 6]
              exact mul_lt_mul_of_pos_left (by linarith [ha.2]) he
        · rw [abs_of_pos hq']
          calc
            _ ≤ det a b * b.tr a.x a.y := by
              linarith only [h₂, mul_nonneg hd hp'.le]
            _ ≤ |det a b| * |b.tr a.x a.y| := by rw [← abs_mul]; exact le_abs_self _
            _ < 6 * |det a b| := by
              rw [mul_comm 6]
              exact mul_lt_mul_of_pos_left (by linarith [hb.2]) he
  · have heq : dot a b ^ 2 + det a b ^ 2 = 1 := by
      unfold dot det
      linear_combination (b.u ^ 2 + b.v ^ 2) * a.unit + b.unit
    have hel : 1 / 2 ≤ |det a b| := by
      by_contra! hlt
      have h₁ : dot a b ^ 2 < (1 / 2 : ℝ)^2 :=
        sq_lt_sq.mpr (by simpa only [abs_of_nonneg hd, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using lt_of_not_ge hw)
      have h₂ : det a b ^ 2 < (1 / 2 : ℝ)^2 :=
        sq_lt_sq.mpr (by simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hlt)
      linarith only [heq, h₁, h₂]
    exact bars_meet ht a b (wide hel hb.1) (wide hel ha.1)

private theorem sq_bound {x c : ℝ} (hc : 0 ≤ c) (h : |x| < c) : x ^ 2 < c ^ 2 :=
  sq_lt_sq.mpr (by rwa [abs_of_nonneg hc])

private theorem sign_mul {x y : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ y)) :
    0 ≤ x * y := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · exact mul_nonneg hx hy
  · simp [hx, hy] at h
  · simp [hx, hy] at h
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge hy)

private theorem cell_close {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ⌊x / 2⌋₊ = ⌊y / 2⌋₊) : |x - y| < 2 := by
  have hx₀ := Nat.floor_le (show 0 ≤ x / 2 by positivity)
  have hy₀ := Nat.floor_le (show 0 ≤ y / 2 by positivity)
  have hx₁ := Nat.lt_floor_add_one (x / 2)
  have hy₁ := Nat.lt_floor_add_one (y / 2)
  rw [h] at hx₀ hx₁
  exact abs_lt.mpr ⟨by linarith only [hx₀, hy₁], by linarith only [hy₀, hx₁]⟩

private theorem center_fits {t : ℝ} (ht : 0 < t) {I : Type} {n : ℕ} {f : I → Pose}
    (hf : fits (pent t) n f) (i : I) :
    0 ≤ (f i).x ∧ (f i).x < n ∧ 0 ≤ (f i).y ∧ (f i).y < n := by
  apply hf.1 i
  unfold covers
  rw [(centered (f i)).1, (centered (f i)).2]
  exact bar ht (by norm_num)

private theorem count_bound {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (I : Type) [Fintype I] (f : I → Pose) (n : ℕ) (hf : fits (pent t) n f) :
    Fintype.card I ≤ 2 * n ^ 2 := by
  classical
  by_cases hn : n ≤ 2
  · have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have he : IsEmpty I := ⟨fun i => by
      let a := f i
      let X := a.x + 3 * a.u - 0 * a.v
      let Y := a.y + 3 * a.v + 0 * a.u
      have ha := pose_point a 3 0
      have hcover : covers (pent t) a X Y := by
        unfold covers
        change pent t (a.tr (a.x + 3 * a.u - 0 * a.v) (a.y + 3 * a.v + 0 * a.u))
          (a.ax (a.x + 3 * a.u - 0 * a.v) (a.y + 3 * a.v + 0 * a.u))
        rw [ha.1, ha.2]
        exact stem ht ht' (by norm_num) (by norm_num)
      obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := center_fits ht hf i
      change 0 ≤ a.x at hx₀
      change a.x < n at hx₁
      change 0 ≤ a.y at hy₀
      change a.y < n at hy₁
      obtain ⟨hX₀, hX₁, hY₀, hY₁⟩ := hf.1 i X Y hcover
      have hx : |X - a.x| < 2 :=
        abs_lt.mpr ⟨by linarith only [hx₁, hX₀, hn'], by linarith only [hx₀, hX₁, hn']⟩
      have hy : |Y - a.y| < 2 :=
        abs_lt.mpr ⟨by linarith only [hy₁, hY₀, hn'], by linarith only [hy₀, hY₁, hn']⟩
      have hsq : (X - a.x)^2 + (Y - a.y)^2 = 9 := by
        dsimp [X, Y]
        linear_combination 9 * a.unit
      nlinarith only [sq_bound (by norm_num) hx, sq_bound (by norm_num) hy, hsq]⟩
    simp
  · let k := (n + 1) / 2
    have hnk : (n : ℝ) ≤ 2 * (k : ℝ) := by
      exact_mod_cast (show n ≤ 2 * k by dsimp [k]; omega)
    let cell (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z < n) : Fin k :=
      ⟨⌊z / 2⌋₊, (Nat.floor_lt (by positivity)).mpr (by linarith only [hnk, hz₁])⟩
    let label (i : I) : (Fin k × Fin k) × (Bool × Bool) :=
      let hi := center_fits ht hf i
      ((cell (f i).x hi.1 hi.2.1, cell (f i).y hi.2.2.1 hi.2.2.2),
        (decide (0 ≤ (f i).u), decide (0 ≤ (f i).v)))
    have hinj : Function.Injective label := by
      intro i j h
      by_contra hij
      have hi := center_fits ht hf i
      have hj := center_fits ht hf j
      have hx : ⌊(f i).x / 2⌋₊ = ⌊(f j).x / 2⌋₊ :=
        congrArg (fun p : (Fin k × Fin k) × (Bool × Bool) => p.1.1.val) h
      have hy : ⌊(f i).y / 2⌋₊ = ⌊(f j).y / 2⌋₊ :=
        congrArg (fun p : (Fin k × Fin k) × (Bool × Bool) => p.1.2.val) h
      have hu : decide (0 ≤ (f i).u) = decide (0 ≤ (f j).u) :=
        congrArg (fun p : (Fin k × Fin k) × (Bool × Bool) => p.2.1) h
      have hv : decide (0 ≤ (f i).v) = decide (0 ≤ (f j).v) :=
        congrArg (fun p : (Fin k × Fin k) × (Bool × Bool) => p.2.2) h
      have hd : 0 ≤ dot (f i) (f j) := add_nonneg (sign_mul hu) (sign_mul hv)
      have hr : ((f i).x - (f j).x)^2 + ((f i).y - (f j).y)^2 < 9 := by
        nlinarith only [sq_bound (by norm_num) (cell_close hi.1 hj.1 hx),
          sq_bound (by norm_num) (cell_close hi.2.2.1 hj.2.2.1 hy)]
      obtain ⟨X, Y, hA, hB⟩ := close_meet ht ht' (f i) (f j) hd hr
      exact hf.2 i j hij X Y hA hB
    have hc := Fintype.card_le_of_injective label hinj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    calc
      Fintype.card I ≤ (k * k) * (2 * 2) := hc
      _ = (2 * k)^2 := by ring
      _ ≤ (n + 1)^2 := by gcongr; dsimp [k]; omega
      _ ≤ 2 * n^2 := by
        have h₃ : 3 ≤ n := by omega
        nlinarith only [h₃, Nat.mul_le_mul_right n h₃]

private theorem pent_box {t : ℝ} (ht : 0 < t) (ht' : t < 1) (x y : ℝ)
    (h : pent t x y) : |x| < (8 : ℝ) ∧ |y| < (8 : ℝ) := by
  obtain ⟨hz, h⟩ := h
  have hc : t ≤ 8 - t := by linarith
  have hx := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
  have hy := mul_le_mul_of_nonneg_right hc hz.le
  have h₁ := mul_nonneg ht.le (abs_nonneg x)
  have h₂ := mul_nonneg ht.le hz.le
  have h₃ : t * |x| < t * 8 := by
    rcases h with h | h <;> linarith only [h, hx, hy, h₁, h₂]
  have h₄ : t * (y + t / 4) < t * 8 := by
    rcases h with h | h <;> linarith only [h, hx, hy, h₁, h₂]
  exact ⟨lt_of_mul_lt_mul_left h₃ ht.le,
    abs_lt.mpr ⟨by linarith, by linarith [lt_of_mul_lt_mul_left h₄ ht.le]⟩⟩

private theorem index_unique {L : ℝ} (hL : 0 < L) {i j : ℕ} {X : ℝ}
    (hi : L * (i : ℝ) < X ∧ X < L * ((i : ℝ) + 1))
    (hj : L * (j : ℝ) < X ∧ X < L * ((j : ℝ) + 1)) : i = j := by
  have no_lt : ∀ {i j : ℕ}, i < j →
      X < L * ((i : ℝ) + 1) → L * (j : ℝ) < X → False := by
    intro i j hij h₁ h₂
    have hc : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i + 1 ≤ j by omega)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hc hL.le)) (h₂.trans h₁)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (no_lt hij hi.2 hj.1).elim
  · exact hij
  · exact (no_lt hij hj.2 hi.1).elim

private theorem grid_rate {P : ℝ → ℝ → Prop} (area : ℝ) (B : ℕ) (hB : 0 < B)
    (hbox : ∀ x y, P x y → |x| < B ∧ |y| < B) :
    rate P area (area / (2 * (B : ℝ))^2) := by
  intro M
  let k := M + 1
  let L : ℝ := 2 * (B : ℝ)
  let n := 2 * B * k
  have hL : 0 < L := by dsimp [L]; positivity
  have hn : (n : ℝ) = L * (k : ℝ) := by simp [n, L, Nat.cast_mul]
  have hkn : k ≤ n := by
    simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ 2 * B by omega)
  let f (i : Fin k × Fin k) : Pose :=
    ⟨L * (i.1.val : ℝ) + B, L * (i.2.val : ℝ) + B, 0, 1, by norm_num⟩
  have loc (i : Fin k × Fin k) (X Y : ℝ) (h : covers P (f i) X Y) :
      (L * (i.1.val : ℝ) < X ∧ X < L * ((i.1.val : ℝ) + 1)) ∧
      (L * (i.2.val : ℝ) < Y ∧ Y < L * ((i.2.val : ℝ) + 1)) := by
    have hh := hbox _ _ h
    simp [Pose.ax, Pose.tr, f] at hh
    have hx := abs_lt.mp hh.1
    have hy := abs_lt.mp hh.2
    have hLB : L = 2 * (B : ℝ) := rfl
    exact ⟨⟨by linarith only [hx.2], by linarith only [hx.1, hLB]⟩,
      ⟨by linarith only [hy.1], by linarith only [hy.2, hLB]⟩⟩
  have inside (i : Fin k) {X : ℝ}
      (h : L * (i.val : ℝ) < X ∧ X < L * ((i.val : ℝ) + 1)) :
      0 ≤ X ∧ X < n := by
    have hi : (i.val : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt i.isLt
    refine ⟨(mul_nonneg hL.le (by positivity)).trans h.1.le, ?_⟩
    rw [hn]
    exact h.2.trans_le (mul_le_mul_of_nonneg_left hi hL.le)
  refine ⟨n, (show M < k by omega).trans_le hkn, Fin k × Fin k, inferInstance, f, ⟨?_, ?_⟩, ?_⟩
  · intro i X Y h
    obtain ⟨hx, hy⟩ := loc i X Y h
    exact ⟨(inside i.1 hx).1, (inside i.1 hx).2, (inside i.2 hy).1, (inside i.2 hy).2⟩
  · intro i j hij X Y hi hj
    obtain ⟨hix, hiy⟩ := loc i X Y hi
    obtain ⟨hjx, hjy⟩ := loc j X Y hj
    exact hij (Prod.ext (Fin.ext (index_unique hL hix hjx)) (Fin.ext (index_unique hL hiy hjy)))
  · change area / L^2 * (n : ℝ)^2 ≤ _
    rw [hn]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    apply le_of_eq
    field_simp [ne_of_gt hL]
    <;> ring

private theorem rate_bound {t d : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hr : rate (pent t) (16 * t) d) : d ≤ 32 * t := by
  obtain ⟨n, hn, I, hI, f, hf, hd⟩ := hr 0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc : (Fintype.card I : ℝ) ≤ 2 * (n : ℝ)^2 := by
    exact_mod_cast count_bound ht ht' I f n hf
  refine le_of_mul_le_mul_right ?_ (show 0 < (n : ℝ)^2 by positivity)
  calc
    d * (n : ℝ)^2 ≤ (Fintype.card I : ℝ) * (16 * t) := hd
    _ ≤ (2 * (n : ℝ)^2) * (16 * t) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (32 * t) * (n : ℝ)^2 := by ring

end OMA.S_mo_417600

open OMA.S_mo_417600 in
theorem OMA.solution : type_of% @OMA.S_mo_417600.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht ht'
    refine ⟨count_bound ht ht', ?_, fun d => rate_bound ht ht'⟩
    have h := grid_rate (P := pent t) (16 * t) 16 (by norm_num) (by
      intro x y hxy
      obtain ⟨hx, hy⟩ := pent_box ht ht' x y hxy
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩)
    convert h using 1 <;> push_cast <;> ring
  · intro ε hε
    let t := min (1 / 2 : ℝ) (ε / 64)
    have ht : 0 < t := lt_min (by norm_num) (by positivity)
    have ht' : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨t, ht, ht', fun d hd => (rate_bound ht ht' hd).trans_lt ?_⟩
    linarith only [min_le_right (1 / 2 : ℝ) (ε / 64), hε]
  · intro P area ha hP
    obtain ⟨B, hB⟩ := hP
    have hS : 0 < (B + 1 : ℕ) := by omega
    refine ⟨area / (2 * ((B + 1 : ℕ) : ℝ))^2, by positivity, grid_rate area (B + 1) hS ?_⟩
    intro x y h
    obtain ⟨hx, hy⟩ := hB x y h
    have hcast : (B : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ B
    exact ⟨hx.trans_le hcast, hy.trans_le hcast⟩

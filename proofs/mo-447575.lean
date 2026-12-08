import OMAStatements.S_mo_447575
import Mathlib

open OMA.S_mo_447575

namespace OMA_Helpers

noncomputable section

def active (slope yes no : Expr) : Expr :=
  .branch slope .zero yes (.branch .zero slope yes no)

def valid (intercept yes no : Expr) : Expr :=
  .branch .zero intercept (.branch intercept .one yes no) no

def lowerExpr (intercept slope : Expr) : Expr :=
  .branch slope .zero (.div (.sub .one intercept) slope) (.div (.sub .zero intercept) slope)

def upperExpr (intercept slope : Expr) : Expr :=
  .branch slope .zero (.div (.sub .zero intercept) slope) (.div (.sub .one intercept) slope)

def select (first second both : Expr) : Expr :=
  active .a (active .c both (valid .f first .zero))
    (active .c (valid .b second .zero) .zero)

def program : Program :=
  let l := lowerExpr .b .a
  let m := lowerExpr .f .c
  let u := upperExpr .b .a
  let v := upperExpr .f .c
  (select l m (.branch l m m l), select u v (.branch u v u v))

def lower (b a : ℝ) : ℝ :=
  if a < 0 then (1 - b) / a else (0 - b) / a

def upper (b a : ℝ) : ℝ :=
  if a < 0 then (0 - b) / a else (1 - b) / a

def window (b a f c : ℝ) : ℝ × ℝ :=
  if a = 0 then
    if c ≠ 0 ∧ b ∈ Set.Ioo 0 1 then (lower f c, upper f c) else (0, 0)
  else if c = 0 then
    if f ∈ Set.Ioo 0 1 then (lower b a, upper b a) else (0, 0)
  else
    (max (lower b a) (lower f c), min (upper b a) (upper f c))

lemma eval_active (b a f c : ℝ) (e y n : Expr) :
    (active e y n).eval b a f c =
      if e.eval b a f c = 0 then n.eval b a f c else y.eval b a f c := by
  rcases lt_trichotomy (e.eval b a f c) 0 with h | h | h
  · simp [active, Expr.eval, h, h.ne]
  · simp [active, Expr.eval, h]
  · simp [active, Expr.eval, h, h.ne', not_lt_of_gt h]

lemma eval_valid (b a f c : ℝ) (e y n : Expr) :
    (valid e y n).eval b a f c =
      if e.eval b a f c ∈ Set.Ioo 0 1 then y.eval b a f c else n.eval b a f c := by
  by_cases h : 0 < e.eval b a f c <;> by_cases h' : e.eval b a f c < 1 <;>
    simp [valid, Expr.eval, Set.mem_Ioo, h, h']

lemma eval_lower (b a f c : ℝ) (e g : Expr) :
    (lowerExpr e g).eval b a f c = lower (e.eval b a f c) (g.eval b a f c) := rfl

lemma eval_upper (b a f c : ℝ) (e g : Expr) :
    (upperExpr e g).eval b a f c = upper (e.eval b a f c) (g.eval b a f c) := rfl

lemma eval_program (b a f c : ℝ) :
    (program.1.eval b a f c, program.2.eval b a f c) = window b a f c := by
  simp only [program, select, eval_active, eval_valid]
  simp only [eval_lower, eval_upper, Expr.eval]
  by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [window, ha, hc]
  · by_cases hb : 0 < b ∧ b < 1 <;> simp [hb]
  · by_cases hf : 0 < f ∧ f < 1 <;> simp [hf]
  · constructor
    · change (if lower b a < lower f c then lower f c else lower b a) = _
      by_cases hl : lower b a < lower f c
      · rw [if_pos hl, max_eq_right hl.le]
      · rw [if_neg hl, max_eq_left (le_of_not_gt hl)]
    · change (if upper b a < upper f c then upper b a else upper f c) = _
      by_cases hu : upper b a < upper f c
      · rw [if_pos hu, min_eq_left hu.le]
      · rw [if_neg hu, min_eq_right (le_of_not_gt hu)]

lemma slab (b a s : ℝ) (ha : a ≠ 0) :
    (b + s*a ∈ Set.Ioo 0 1 ↔ s ∈ Set.Ioo (lower b a) (upper b a)) ∧
    (b + s*a ∈ Set.Icc 0 1 ↔ s ∈ Set.Icc (lower b a) (upper b a)) := by
  rcases lt_or_gt_of_ne ha with h | h
  · simp only [lower, upper, if_pos h, Set.mem_Ioo, Set.mem_Icc,
      div_lt_iff_of_neg h, lt_div_iff_of_neg h, div_le_iff_of_neg h, le_div_iff_of_neg h]
    constructor <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · simp only [lower, upper, if_neg (not_lt_of_gt h), Set.mem_Ioo, Set.mem_Icc,
      div_lt_iff₀ h, lt_div_iff₀ h, div_le_iff₀ h, le_div_iff₀ h]
    constructor <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma window_spec (b a f c s : ℝ) (h : a ≠ 0 ∨ c ≠ 0) :
    let w := window b a f c
    ((b + s*a ∈ Set.Ioo 0 1 ∧ f + s*c ∈ Set.Ioo 0 1) ↔ s ∈ Set.Ioo w.1 w.2) ∧
    ((∃ t : ℝ, b + t*a ∈ Set.Ioo 0 1 ∧ f + t*c ∈ Set.Ioo 0 1) →
      ((b + s*a ∈ Set.Icc 0 1 ∧ f + s*c ∈ Set.Icc 0 1) ↔ s ∈ Set.Icc w.1 w.2)) := by
  dsimp only
  by_cases ha : a = 0
  · have hc : c ≠ 0 := h.resolve_left (not_not_intro ha)
    by_cases hb : b ∈ Set.Ioo (0 : ℝ) 1
    · have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
      rcases slab f c s hc with ⟨ho, hw⟩
      exact ⟨by simpa [window, ha, hc, hb] using ho,
        fun _ => by simpa [window, ha, hc, hb, hb'] using hw⟩
    · refine ⟨by simp [window, ha, hb], ?_⟩
      rintro ⟨t, ht, _⟩
      exact (hb (by simpa [ha] using ht)).elim
  · by_cases hc : c = 0
    · by_cases hf : f ∈ Set.Ioo (0 : ℝ) 1
      · have hf' : f ∈ Set.Icc (0 : ℝ) 1 := ⟨hf.1.le, hf.2.le⟩
        rcases slab b a s ha with ⟨ho, hw⟩
        exact ⟨by simpa [window, ha, hc, hf] using ho,
          fun _ => by simpa [window, ha, hc, hf, hf'] using hw⟩
      · refine ⟨by simp [window, ha, hc, hf], ?_⟩
        rintro ⟨t, _, ht⟩
        exact (hf (by simpa [hc] using ht)).elim
    · rcases slab b a s ha with ⟨ho, hw⟩
      rcases slab f c s hc with ⟨ho', hw'⟩
      simp only [window, ha, hc, if_false, ho, ho', hw, hw', Set.mem_Ioo,
        Set.mem_Icc, max_lt_iff, lt_min_iff, max_le_iff, le_min_iff]
      tauto

lemma coord_ray (q : Tile) (p d : Point) (s : ℝ) :
    coord q (ray p d s) =
      ((coord q p).1 + s * (det d q.v / det q.u q.v),
        (coord q p).2 + s * (det q.u d / det q.u q.v)) := by
  apply Prod.ext <;> simp [coord, ray, det, div_eq_mul_inv] <;> ring

lemma slopes (q : Tile) (d : Point) (hq : det q.u q.v ≠ 0) (hd : d ≠ 0) :
    det d q.v / det q.u q.v ≠ 0 ∨ det q.u d / det q.u q.v ≠ 0 := by
  by_contra! h
  have h₁ := (div_eq_zero_iff.mp h.1).resolve_right hq
  have h₂ := (div_eq_zero_iff.mp h.2).resolve_right hq
  apply hd
  apply Prod.ext
  · change d.1 = 0
    apply (mul_eq_zero.mp ?_).resolve_right hq
    calc
      d.1 * det q.u q.v = det d q.v * q.u.1 + det q.u d * q.v.1 := by unfold det; ring
      _ = 0 := by simp [h₁, h₂]
  · change d.2 = 0
    apply (mul_eq_zero.mp ?_).resolve_right hq
    calc
      d.2 * det q.u q.v = det d q.v * q.u.2 + det q.u d * q.v.2 := by unfold det; ring
      _ = 0 := by simp [h₁, h₂]

lemma cut_spec (q : Tile) (p d : Point) (hq : det q.u q.v ≠ 0) (hd : d ≠ 0)
    (s : ℝ) :
    let w := cut program q p d
    (Inside q (ray p d s) ↔ s ∈ Set.Ioo w.1 w.2) ∧
    ((∃ t : ℝ, Inside q (ray p d t)) →
      (ClosedTile q (ray p d s) ↔ s ∈ Set.Icc w.1 w.2)) := by
  simpa only [cut, eval_program, Inside, ClosedTile, coord_ray] using
    window_spec (coord q p).1 (det d q.v / det q.u q.v) (coord q p).2
      (det q.u d / det q.u q.v) s (slopes q d hq hd)

lemma affine_closed {b a x y s : ℝ}
    (hx : b + x*a ∈ Set.Icc 0 1) (hy : b + y*a ∈ Set.Icc 0 1)
    (hxs : x ≤ s) (hsy : s ≤ y) : b + s*a ∈ Set.Icc 0 1 := by
  rcases le_total 0 a with ha | ha
  · exact ⟨le_trans hx.1 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hxs ha)),
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hsy ha)) hy.2⟩
  · exact ⟨le_trans hy.1 (add_le_add le_rfl (mul_le_mul_of_nonpos_right hsy ha)),
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hxs ha)) hx.2⟩

lemma ray_closed {q : Tile} {p d : Point} {x y s : ℝ}
    (hx : ClosedTile q (ray p d x)) (hy : ClosedTile q (ray p d y))
    (hxs : x ≤ s) (hsy : s ≤ y) : ClosedTile q (ray p d s) := by
  simp only [ClosedTile, coord_ray] at hx hy ⊢
  exact ⟨affine_closed hx.1 hy.1 hxs hsy, affine_closed hx.2 hy.2 hxs hsy⟩

lemma ray_bound (p d : Point) {s x : ℝ} (hs : 0 ≤ s) (h : s ≤ |x| + 1) :
    |(ray p d s).1| + |(ray p d s).2| ≤ radius p d x := by
  change |p.1 + s*d.1| + |p.2 + s*d.2| ≤ _
  calc
    _ ≤ (|p.1| + |s*d.1|) + (|p.2| + |s*d.2|) :=
      add_le_add (abs_add_le _ _) (abs_add_le _ _)
    _ = |p.1| + |p.2| + s * (|d.1| + |d.2|) := by
      simp only [abs_mul, abs_of_nonneg hs]
      ring
    _ ≤ _ := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h (add_nonneg (abs_nonneg _) (abs_nonneg _)))

lemma near_list {α : Type*} (L : List α) (S : α → ℝ → Prop) (x : ℝ)
    (h : ∀ δ > 0, ∃ q ∈ L, ∃ s ∈ Set.Ioo x (x + δ), S q s) :
    ∃ q ∈ L, ∀ δ > 0, ∃ s ∈ Set.Ioo x (x + δ), S q s := by
  classical
  induction L with
  | nil =>
    obtain ⟨q, hq, _⟩ := h 1 zero_lt_one
    simp at hq
  | cons q L ih =>
    by_cases hq : ∀ δ > 0, ∃ s ∈ Set.Ioo x (x + δ), S q s
    · exact ⟨q, List.mem_cons_self, hq⟩
    · push Not at hq
      obtain ⟨ε, hε, hq⟩ := hq
      obtain ⟨r, hr, hnear⟩ := ih (fun δ hδ => by
        obtain ⟨r, hr, s, hs, hS⟩ := h (min ε δ) (lt_min hε hδ)
        have hse : s < x + ε := lt_of_lt_of_le hs.2
          (add_le_add le_rfl (min_le_left ε δ))
        have hsd : s < x + δ := lt_of_lt_of_le hs.2
          (add_le_add le_rfl (min_le_right ε δ))
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (hq s ⟨hs.1, hse⟩ hS).elim
        · exact ⟨r, hr, s, ⟨hs.1, hsd⟩, hS⟩)
      exact ⟨r, List.mem_cons_of_mem q hr, hnear⟩

lemma next_exists (T : Tiling) (p d : Point) (hd : d ≠ 0)
    (hEdge : NoEdgeRun T p d) {x : ℝ} (hx : 0 ≤ x) :
    ∃ q ∈ T.patch (radius p d x),
      (cut program q p d).1 ≤ x ∧ x < (cut program q p d).2 := by
  obtain ⟨q, hq, hnear⟩ :=
    near_list (T.patch (radius p d x)) (fun q s => ClosedTile q (ray p d s)) x
      (fun δ hδ => by
        have hmin : 0 < min δ 1 := lt_min hδ zero_lt_one
        obtain ⟨s, hs, hsd⟩ := exists_between (show x < x + min δ 1 by linarith)
        have hsδ : s < x + δ :=
          hsd.trans_le (add_le_add le_rfl (min_le_left δ 1))
        have hs1 : s ≤ |x| + 1 := by
          rw [abs_of_nonneg hx]
          exact hsd.le.trans (add_le_add le_rfl (min_le_right δ 1))
        obtain ⟨q, hq, hclosed⟩ := T.cover (ray p d s)
        exact ⟨q, T.complete _ q _ hq hclosed (ray_bound p d (hx.trans hs.le) hs1),
          s, ⟨hs, hsδ⟩, hclosed⟩)
  have htile := T.sound _ q hq
  have hdet := (T.shape q htile).1
  obtain ⟨y, hy, hyc⟩ := hnear 1 zero_lt_one
  have hclosed : ∀ s ∈ Set.Ioo x y, ClosedTile q (ray p d s) := by
    intro s hs
    obtain ⟨z, hz, hzc⟩ := hnear (s - x) (sub_pos.mpr hs.1)
    have hzs : z ≤ s := by linarith [hz.2]
    exact ray_closed hzc hyc hzs hs.2.le
  have hins : ∃ s ∈ Set.Ioo x y, Inside q (ray p d s) := by
    by_contra hn
    exact hEdge q htile x y hx hy.1
      (fun s hs => ⟨hclosed s hs, fun hi => hn ⟨s, hs, hi⟩⟩)
  obtain ⟨s, hs, hsi⟩ := hins
  have hu := ((cut_spec q p d hdet hd s).1.mp hsi).2
  refine ⟨q, hq, ?_, hs.1.trans hu⟩
  by_contra! hl
  obtain ⟨z, hz, hzc⟩ := hnear ((cut program q p d).1 - x) (sub_pos.mpr hl)
  have hzl := ((cut_spec q p d hdet hd z).2 ⟨s, hsi⟩ |>.mp hzc).1
  linarith [hz.2]

lemma find_spec {α : Type*} (L : List α) (test : α → Bool)
    (h : ∃ q ∈ L, test q = true) :
    ∃ q ∈ L, test q = true ∧ L.find? test = some q := by
  induction L with
  | nil =>
    obtain ⟨q, hq, _⟩ := h
    simp at hq
  | cons q L ih =>
    cases ht : test q with
    | false =>
      obtain ⟨r, hr, hrt⟩ := h
      rcases List.mem_cons.mp hr with rfl | hr
      · simp [ht] at hrt
      · obtain ⟨u, hu, hut, hf⟩ := ih ⟨r, hr, hrt⟩
        exact ⟨u, List.mem_cons_of_mem q hu, hut, by simp [List.find?, ht, hf]⟩
    | true =>
      exact ⟨q, List.mem_cons_self, ht, by simp [List.find?, ht]⟩

lemma advance_spec (T : Tiling) (p d : Point) (hd : d ≠ 0)
    (hEdge : NoEdgeRun T p d) {x : ℝ} (hx : 0 ≤ x) :
    let q := (advance program T p d x).1
    let y := (advance program T p d x).2
    q ∈ T.tiles ∧ y = (cut program q p d).2 ∧
      (cut program q p d).1 ≤ x ∧ x < y ∧
      (∀ s ∈ Set.Ioo x y, Inside q (ray p d s)) ∧
      ClosedTile q (ray p d y) ∧ ¬ Inside q (ray p d y) := by
  let L := T.patch (radius p d x)
  let test (q : Tile) := decide ((cut program q p d).1 ≤ x ∧ x < (cut program q p d).2)
  obtain ⟨q₀, hq₀, hcut₀⟩ := next_exists T p d hd hEdge hx
  obtain ⟨q, hq, htest, hfind⟩ := find_spec L test ⟨q₀, hq₀, decide_eq_true hcut₀⟩
  have ha : advance program T p d x = (q, (cut program q p d).2) := by
    show (let r := (L.find? test).getD default; (r, (cut program r p d).2)) = _
    rw [hfind]
    rfl
  have htile := T.sound _ q hq
  have hdet := (T.shape q htile).1
  have hcut : (cut program q p d).1 ≤ x ∧ x < (cut program q p d).2 :=
    of_decide_eq_true htest
  dsimp only
  rw [ha]
  have hi (s : ℝ) (hs : s ∈ Set.Ioo x (cut program q p d).2) :
      Inside q (ray p d s) :=
    (cut_spec q p d hdet hd s).1.mpr ⟨hcut.1.trans_lt hs.1, hs.2⟩
  obtain ⟨s, hs, hs'⟩ := exists_between hcut.2
  have hsI := hi s ⟨hs, hs'⟩
  have he := cut_spec q p d hdet hd (cut program q p d).2
  exact ⟨htile, rfl, hcut.1, hcut.2, hi,
    (he.2 ⟨s, hsI⟩).mpr ⟨hcut.1.trans hcut.2.le, le_rfl⟩,
    fun h => (lt_irrefl _ (he.1.mp h).2)⟩

end

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_447575.main := by
  classical
  refine ⟨program, ?_⟩
  intro T p d hd hEdge
  let t := time program T p d
  let v := visited program T p d
  have ht0 : ∀ n, 0 ≤ t n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h := advance_spec T p d hd hEdge ih
      exact ih.trans h.2.2.2.1.le
  have hstep (n : ℕ) :
      v n ∈ T.tiles ∧ t (n+1) = (cut program (v n) p d).2 ∧
        (cut program (v n) p d).1 ≤ t n ∧ t n < t (n+1) ∧
        (∀ s ∈ Set.Ioo (t n) (t (n+1)), Inside (v n) (ray p d s)) ∧
        ClosedTile (v n) (ray p d (t (n+1))) ∧
        ¬ Inside (v n) (ray p d (t (n+1))) :=
    advance_spec T p d hd hEdge (ht0 n)
  have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n => (hstep n).2.2.2.1
  have hvinj : Function.Injective v := by
    intro m n h
    have htime : t (m+1) = t (n+1) := by
      rw [(hstep m).2.1, (hstep n).2.1, h]
    have hn := hmono.injective htime
    omega
  have hcofinal : ∀ B : ℝ, ∃ n, B < t n := by
    intro B
    by_contra! hb
    let L := T.patch (radius p d B)
    have hm (n : ℕ) : v n ∈ L := by
      obtain ⟨s, hs, hsn⟩ := exists_between (hstep n).2.2.2.1
      have hs0 : 0 ≤ s := (ht0 n).trans hs.le
      have hsB : s ≤ |B| + 1 := by linarith [hb (n+1), le_abs_self B]
      obtain ⟨hq, _, _, _, hi, _⟩ := hstep n
      have h := hi s ⟨hs, hsn⟩
      have hc : ClosedTile (v n) (ray p d s) :=
        ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩
      exact T.complete _ _ _ hq hc (ray_bound p d hs0 hsB)
    let : Finite {q // q ∈ L} := L.finite_toSet.to_subtype
    let : Finite ℕ := Finite.of_injective (fun n => (⟨v n, hm n⟩ : {q // q ∈ L}))
      (fun _ _ h => hvinj (congrArg Subtype.val h))
    exact not_finite ℕ
  change StrictMono t ∧ (∀ B : ℝ, ∃ n, B < t n) ∧ _ ∧ _
  refine ⟨hmono, hcofinal, ?_, ?_⟩
  · intro n
    obtain ⟨hq, _, _, _, hi, hc, hn⟩ := hstep n
    exact ⟨v n, hq, rfl, hi, hc, hn⟩
  · intro q hq
    change (∃ s : ℝ, 0 < s ∧ Inside q (ray p d s)) ↔ ∃! n, v n = q
    constructor
    · rintro ⟨s, hs, hsi⟩
      have hex : ∃ n, s < t (n+1) := by
        obtain ⟨n, hn⟩ := hcofinal s
        exact ⟨n, hn.trans (hmono (Nat.lt_succ_self n))⟩
      let n := Nat.find hex
      have hn : s < t (n+1) := Nat.find_spec hex
      have hns : t n ≤ s := by
        by_cases h0 : n = 0
        · rw [h0]
          exact hs.le
        · have hn' : n - 1 + 1 = n := by omega
          apply le_of_not_gt
          intro hk
          have hmin : n ≤ n - 1 := Nat.find_min' hex (by rwa [hn'])
          omega
      have hdet := (T.shape q hq).1
      have hcut := (cut_spec q p d hdet hd s).1.mp hsi
      obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hn hcut.2)
      have hz1 := hz'.trans_le (min_le_left (t (n+1)) (cut program q p d).2)
      have hz2 := hz'.trans_le (min_le_right (t (n+1)) (cut program q p d).2)
      have hvi := (hstep n).2.2.2.2.1 z ⟨hns.trans_lt hz, hz1⟩
      have hqi := (cut_spec q p d hdet hd z).1.mpr ⟨hcut.1.trans hz, hz2⟩
      have hvq := T.disjoint (v n) (hstep n).1 q hq (ray p d z) hvi hqi
      exact ⟨n, hvq, fun m hm => hvinj (hm.trans hvq.symm)⟩
    · rintro ⟨n, hn, _⟩
      obtain ⟨s, hs, hs'⟩ := exists_between (hstep n).2.2.2.1
      have hi := (hstep n).2.2.2.2.1 s ⟨hs, hs'⟩
      exact ⟨s, (ht0 n).trans_lt hs, hn ▸ hi⟩

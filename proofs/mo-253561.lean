import OMAStatements.S_mo_253561
open OMA.S_mo_253561
open Filter
open scoped Topology

namespace Mo253561
lemma criterion (u : ℝ → ℝ) :
    (∃ L : ℝ, Tendsto u atTop (𝓝 L)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ Y : ℝ, ∀ y z : ℝ,
        Y ≤ y → Y ≤ z → dist (u y) (u z) < ε := by
  constructor
  · rintro ⟨L, hL⟩ ε hε
    obtain ⟨Y, hY⟩ := Metric.tendsto_atTop.mp hL (ε / 2) (by positivity)
    refine ⟨Y, fun y z hy hz => ?_⟩
    have h₁ := hY y hy
    have h₂ := hY z hz
    rw [dist_comm (u z) L] at h₂
    linarith [dist_triangle (u y) L (u z)]
  · intro h
    apply cauchy_iff_exists_le_nhds.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨Y, hY⟩ := h ε hε
    refine ⟨u '' Set.Ici Y, ?_, ?_⟩
    · change ∀ᶠ y in (atTop : Filter ℝ), u y ∈ u '' Set.Ici Y
      filter_upwards [eventually_ge_atTop Y] with y hy
      exact ⟨y, hy, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      exact hY y z hy hz

lemma err_pos (n : ℕ) : 0 < err n := by
  unfold err
  positivity

lemma err_mono {a b : ℕ} (h : a ≤ b) : err b ≤ err a := by
  unfold err
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add (by exact_mod_cast h : (a : ℝ) ≤ (b : ℝ)) le_rfl

lemma err_budget (n : ℕ) : 3 * err (3*n+2) = err n := by
  unfold err
  push_cast
  field_simp; ring

lemma value_bound (q : QCode) : |value q| ≤ (q.1 + q.2.1 : ℕ) := by
  rw [value, abs_div, abs_of_nonneg (by positivity : 0 ≤ (q.2.2 : ℝ) + 1)]
  apply (div_le_iff₀ (by positivity)).2
  push_cast
  have ha : 0 ≤ (q.1 : ℝ) := by positivity
  have hb : 0 ≤ (q.2.1 : ℝ) := by positivity
  have hd : 0 ≤ (q.2.2 : ℝ) := by positivity
  apply le_trans (abs_sub _ _)
  rw [abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith

lemma cadd {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun x => a x + b x) :=
  Primrec.nat_add.to_comp.comp ha hb

lemma csub {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun x => a x - b x) :=
  Primrec.nat_sub.to_comp.comp ha hb

lemma cmul {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun x => a x * b x) :=
  Primrec.nat_mul.to_comp.comp ha hb

lemma cmin {α : Type*} [Primcodable α] {a b : α → ℕ}
    (ha : Computable a) (hb : Computable b) : Computable (fun x => min (a x) (b x)) :=
  Primrec.nat_min.to_comp.comp ha hb

lemma acc_comp {α : Type*} [Primcodable α] {n : α → ℕ}
    (hn : Computable n) : Computable (fun x => 3 * n x + 2) :=
  cadd (cmul (Computable.const 3) hn) (Computable.const 2)

lemma divergence : ∃ f : ℝ → ℝ → ℝ, ComputableReal₂ f ∧
    ∀ x L : ℝ, ¬ Tendsto (f x) atTop (𝓝 L) := by
  refine ⟨fun _ y => y, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun t => t.2.1, Computable.fst.comp Computable.snd, ?_⟩
    intro p q n
    simpa using (err_pos n).le
  · exact ⟨fun t => t.2, Computable.snd, fun _ _ _ _ _ _ _ _ _ _ _ h => h⟩
  · intro x L h
    obtain ⟨Y, hY⟩ := (criterion id).mp ⟨L, h⟩ 1 zero_lt_one
    have hh := hY Y (Y+1) le_rfl (by linarith)
    change dist Y (Y+1) < 1 at hh
    rw [Real.dist_eq, show Y - (Y+1) = -1 by ring, abs_neg, abs_one] at hh
    exact (lt_irrefl _) hh

def capDen (p q : QCode) : ℕ := (p.2.2 + 1) * (q.2.2 + 1)

def capNum (p q : QCode) : ℕ := (p.1 - p.2.1) * (q.1 - q.2.1)

def capCode (t : QCode × QCode × ℕ) : QCode :=
  (min (capNum t.1 t.2.1) (capDen t.1 t.2.1), 0, capDen t.1 t.2.1 - 1)

lemma capCode_comp : Computable capCode := by
  let p : QCode × QCode × ℕ → QCode := Prod.fst
  let q : QCode × QCode × ℕ → QCode := fun t => t.2.1
  have hp : Computable p := Computable.fst
  have hq : Computable q := Computable.fst.comp Computable.snd
  have hden (r : QCode × QCode × ℕ → QCode) (hr : Computable r) :
      Computable (fun t => (r t).2.2 + 1) :=
    cadd (Computable.snd.comp (Computable.snd.comp hr)) (Computable.const 1)
  have hnum (r : QCode × QCode × ℕ → QCode) (hr : Computable r) :
      Computable (fun t => (r t).1 - (r t).2.1) :=
    csub (Computable.fst.comp hr) (Computable.fst.comp (Computable.snd.comp hr))
  have hd : Computable (fun t => capDen (p t) (q t)) := cmul (hden p hp) (hden q hq)
  have hn : Computable (fun t => capNum (p t) (q t)) := cmul (hnum p hp) (hnum q hq)
  exact (cmin hn hd).pair ((Computable.const 0).pair (csub hd (Computable.const 1)))

lemma cast_pos_sub (a b : ℕ) : ((a-b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · have hh : a ≤ b := by omega
    rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero, max_eq_right]
    exact sub_nonpos.mpr (by exact_mod_cast hh)

lemma positive_value (p : QCode) :
    max (value p) 0 = ((p.1-p.2.1 : ℕ) : ℝ) / ((p.2.2 : ℝ) + 1) := by
  rw [value, cast_pos_sub]
  have hd : 0 < (p.2.2 : ℝ) + 1 := by positivity
  rcases le_total (p.1 : ℝ) (p.2.1 : ℝ) with h | h
  · have hn := sub_nonpos.mpr h
    rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hn hd.le), max_eq_right hn, zero_div]
  · have hn := sub_nonneg.mpr h
    rw [max_eq_left (div_nonneg hn hd.le), max_eq_left hn]

lemma capCode_value (p q : QCode) (n : ℕ) :
    value (capCode (p,q,n)) = min 1 (max (value p) 0 * max (value q) 0) := by
  have hD : 1 ≤ capDen p q := by
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hd : 0 < (capDen p q : ℝ) := by exact_mod_cast hD
  have he : ((capDen p q - 1 : ℕ) : ℝ) + 1 = (capDen p q : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hD
  have hpq : max (value p) 0 * max (value q) 0 =
      (capNum p q : ℝ) / (capDen p q : ℝ) := by
    rw [positive_value, positive_value, div_mul_div_comm]
    unfold capNum capDen
    push_cast
    rfl
  change ((min (capNum p q) (capDen p q) : ℕ) - (0 : ℕ) : ℝ) /
    (((capDen p q - 1 : ℕ) : ℝ) + 1) = _
  rw [Nat.cast_zero, sub_zero, he, hpq, Nat.cast_min]
  rcases le_total (capNum p q : ℝ) (capDen p q : ℝ) with h | h
  · rw [min_eq_left h, min_eq_right ((div_le_iff₀ hd).2 (by simpa using h))]
  · rw [min_eq_right h, div_self hd.ne', min_eq_left ((le_div_iff₀ hd).2 (by simpa using h))]

lemma pos_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x-y| := by
  simpa using abs_max_sub_max_le_max x 0 y 0

lemma cap_lip (x y : ℝ) : |min 1 x - min 1 y| ≤ |x-y| := by
  simpa using abs_min_sub_min_le_max (1 : ℝ) x 1 y

lemma pos_le {x R : ℝ} (h : |x| ≤ R) : max x 0 ≤ R :=
  max_le (le_trans (le_abs_self x) h) (le_trans (abs_nonneg x) h)

def capFun (x y : ℝ) : ℝ := min 1 (max x 0 * max y 0)

noncomputable def stepFun (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma capFun_comp : ComputableReal₂ capFun := by
  constructor
  · refine ⟨capCode, capCode_comp, fun p q n => ?_⟩
    rw [capCode_value, ← capFun, dist_self]
    exact (err_pos n).le
  · refine ⟨fun t => 2 * t.1 * (t.2 + 1), ?_, ?_⟩
    · exact cmul (cmul (Computable.const 2) Computable.fst)
        (cadd Computable.snd (Computable.const 1))
    · intro R n x x' y y' hx hx' hy hy' hxx hyy
      let e := err (2 * R * (n + 1))
      have he : 0 ≤ e := (err_pos _).le
      have ha : |max x 0 - max x' 0| ≤ e :=
        (pos_lip _ _).trans (by simpa only [Real.dist_eq] using hxx)
      have hb : |max y 0 - max y' 0| ≤ e :=
        (pos_lip _ _).trans (by simpa only [Real.dist_eq] using hyy)
      have hbudget : 2 * (R : ℝ) * e ≤ err n := by
        dsimp [e, err]
        push_cast
        have h₁ : 0 < (n : ℝ) + 1 := by positivity
        have h₂ : 0 < 2 * (R : ℝ) * ((n : ℝ) + 1) + 1 := by positivity
        field_simp; linarith
      rw [Real.dist_eq]
      apply (cap_lip _ _).trans
      calc
        |max x 0 * max y 0 - max x' 0 * max y' 0| =
            |(max x 0 - max x' 0) * max y 0 + max x' 0 * (max y 0 - max y' 0)| := by
              congr 1
              ring
        _ ≤ |(max x 0 - max x' 0) * max y 0| +
            |max x' 0 * (max y 0 - max y' 0)| := abs_add_le _ _
        _ ≤ e * R + R * e := by
          rw [abs_mul, abs_mul, abs_of_nonneg (le_max_right y 0),
            abs_of_nonneg (le_max_right x' 0)]
          exact add_le_add
            (mul_le_mul ha (pos_le hy) (le_max_right _ _) he)
            (mul_le_mul (pos_le hx') hb (abs_nonneg _) (by positivity))
        _ ≤ err n := by linarith

lemma capFun_lim (x : ℝ) : Tendsto (capFun x) atTop (𝓝 (stepFun x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_cases hx : 0 < x
  · refine ⟨1 / x, fun y hy => ?_⟩
    have hxy : 1 ≤ x * max y 0 := by
      have h := (div_le_iff₀ hx).1 (hy.trans (le_max_left y 0))
      simpa [mul_comm] using h
    simpa [capFun, stepFun, hx, max_eq_left hx.le, min_eq_left hxy] using hε
  · refine ⟨0, fun y _ => ?_⟩
    simpa [capFun, stepFun, hx, max_eq_right (le_of_not_gt hx)] using hε

lemma stepFun_not_comp : ¬ ComputableReal stepFun := by
  rintro ⟨_, m, _, hm⟩
  let e := err (m (1,1))
  have he : 0 < e := err_pos _
  have he' : e ≤ 1 := by
    change err (m (1,1)) ≤ 1
    simpa only [err, Nat.cast_zero, zero_add, div_one] using
      (err_mono (Nat.zero_le (m (1,1))))
  have h := hm 1 1 (e/2) 0
    (by rw [abs_of_pos (by linarith : 0 < e / 2)]; linarith)
    (by norm_num)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < e / 2)]
        change e / 2 ≤ e
        linarith)
  have he'' : 0 < e / 2 := by linarith
  norm_num [stepFun, he'', Real.dist_eq, err] at h

lemma uniform_comp (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ComputableReal₂ f)
    (hT : ∃ T : ℕ × ℕ → ℕ, Computable T ∧ ∀ (R n : ℕ) (x y : ℝ),
        |x| ≤ R → (T (R,n) : ℝ) ≤ y → dist (f x y) (g x) ≤ err n) :
    ComputableReal g := by
  obtain ⟨⟨a, ha, hap⟩, ⟨m, hm, hmp⟩⟩ := hf
  obtain ⟨T, hTc, hTp⟩ := hT
  constructor
  · let k : QCode × ℕ → ℕ := fun t => 3 * t.2 + 2
    let B : QCode × ℕ → ℕ := fun t => t.1.1 + t.1.2.1
    let Y : QCode × ℕ → QCode := fun t => (T (B t, k t), 0, 0)
    have hk : Computable k := acc_comp Computable.snd
    have hB : Computable B := cadd (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
    have hY : Computable Y :=
      (hTc.comp (hB.pair hk)).pair ((Computable.const 0).pair (Computable.const 0))
    refine ⟨fun t => a (t.1, Y t, k t), ha.comp (Computable.fst.pair (hY.pair hk)), ?_⟩
    intro q n
    have hy : value (Y (q,n)) = (T (B (q,n), k (q,n)) : ℝ) := by
      simp [Y, value]
    have h₁ := hap q (Y (q,n)) (k (q,n))
    have h₂ := hTp (B (q,n)) (k (q,n)) (value q) (value (Y (q,n)))
      (value_bound q) hy.ge
    have h₃ := dist_triangle (value (a (q, Y (q,n), k (q,n))))
      (f (value q) (value (Y (q,n)))) (g (value q))
    have he := err_budget n
    change 3 * err (k (q,n)) = err n at he
    have hn := (err_pos (k (q,n))).le
    linarith
  · let k : ℕ × ℕ → ℕ := fun t => 3 * t.2 + 2
    let Y : ℕ × ℕ → ℕ := fun t => T (t.1, k t)
    let S : ℕ × ℕ → ℕ := fun t => t.1 + Y t
    have hk : Computable k := acc_comp Computable.snd
    have hY : Computable Y := hTc.comp (Computable.fst.pair hk)
    have hS : Computable S := cadd Computable.fst hY
    refine ⟨fun t => m (S t, k t), hm.comp (hS.pair hk), ?_⟩
    intro R n x x' hx hx' hxx
    let y : ℝ := Y (R,n)
    have hRS : (R : ℝ) ≤ (S (R,n) : ℝ) := by
      exact_mod_cast (Nat.le_add_right R (Y (R,n)))
    have hyS : |y| ≤ (S (R,n) : ℝ) := by
      rw [abs_of_nonneg (by dsimp [y]; positivity)]
      change (Y (R,n) : ℝ) ≤ (S (R,n) : ℝ)
      exact_mod_cast (Nat.le_add_left (Y (R,n)) R)
    have h₁ := hTp R (k (R,n)) x y hx le_rfl
    have h₂ := hTp R (k (R,n)) x' y hx' le_rfl
    have h₃ := hmp (S (R,n)) (k (R,n)) x x' y y
      (hx.trans hRS) (hx'.trans hRS) hyS hyS hxx
      (by rw [dist_self]; exact (err_pos _).le)
    have h₄ := dist_triangle (g x) (f x y) (g x')
    have h₅ := dist_triangle (f x y) (f x' y) (g x')
    rw [dist_comm (g x) (f x y)] at h₄
    have he := err_budget n
    change 3 * err (k (R,n)) = err n at he
    linarith

end Mo253561

theorem OMA.solution : type_of% @OMA.S_mo_253561.main := by
  refine ⟨fun f x => Mo253561.criterion (f x), Mo253561.divergence, ?_, ?_⟩
  · exact ⟨Mo253561.capFun, Mo253561.stepFun, Mo253561.capFun_comp,
      Mo253561.capFun_lim, Mo253561.stepFun_not_comp⟩
  · intro f g hf _ hT
    exact Mo253561.uniform_comp f g hf hT

import OMAStatements.S_mo_398104

open OMA.S_mo_398104
open Ordinal Order

namespace OMA.P398104

section core

variable {K J : Type} [Countable J] (F : K → K) (bit : J → K → Bool) (c : Ordinal.{0} → K)

theorem add_one_lt' {a l : Ordinal.{0}} (hl : IsSuccLimit l) (ha : a < l) : a + 1 < l := by
  rw [Ordinal.add_one_eq_succ]
  exact hl.succ_lt ha

/-- A limsup over the times below a + η only depends on the times a + α with α below η. -/
theorem tail_iff (a : Ordinal.{0}) {η : Ordinal.{0}} (hη : IsSuccLimit η) (p : Ordinal.{0} → Prop) :
    (∀ β < a + η, ∃ α, β < α ∧ α < a + η ∧ p α) ↔ (∀ β < η, ∃ α, β < α ∧ α < η ∧ p (a + α)) := by
  constructor
  · intro h β hβ
    obtain ⟨α, h1, h2, h3⟩ := h (a + β) ((add_lt_add_iff_left a).2 hβ)
    have ha : a ≤ α := le_trans le_self_add h1.le
    have e := Ordinal.add_sub_cancel_of_le ha
    refine ⟨α - a, ?_, ?_, ?_⟩
    · rw [← add_lt_add_iff_left a, e]
      exact h1
    · rw [← add_lt_add_iff_left a, e]
      exact h2
    · rw [e]
      exact h3
  · intro h β hβ
    have hβ' : β - a < η := by
      by_cases hab : a ≤ β
      · exact (Ordinal.sub_lt_of_le hab).2 hβ
      · have h0 : β - a = 0 := Ordinal.sub_eq_zero_iff_le.2 (not_le.1 hab).le
        rw [h0]
        exact hη.bot_lt
    obtain ⟨α, h1, h2, h3⟩ := h (β - a) hβ'
    exact ⟨a + α, lt_of_le_of_lt (Ordinal.le_add_sub β a) ((add_lt_add_iff_left a).2 h1),
      (add_lt_add_iff_left a).2 h2, h3⟩

/-- Equal configurations have equal futures. -/
theorem tail_det (hS : ∀ α, c (α + 1) = F (c α))
    (hL : ∀ l, IsSuccLimit l → ∀ j,
      (bit j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bit j (c α) = true))
    (hE : ∀ l l', IsSuccLimit l → IsSuccLimit l' → (∀ j, bit j (c l) = bit j (c l')) → c l = c l')
    (a b : Ordinal.{0}) (hab : c a = c b) (η : Ordinal.{0}) : c (a + η) = c (b + η) := by
  induction η using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, add_zero]
    exact hab
  | add_one o ih => rw [← add_assoc, ← add_assoc, hS, hS, ih]
  | limit o ho ih =>
    apply hE _ _ (isSuccLimit_add a ho) (isSuccLimit_add b ho)
    intro j
    have h1 : (bit j (c (a + o)) = true) ↔
        ∀ β < o, ∃ α, β < α ∧ α < o ∧ bit j (c (a + α)) = true :=
      (hL _ (isSuccLimit_add a ho) j).trans (tail_iff a ho _)
    have h2 : (bit j (c (b + o)) = true) ↔
        ∀ β < o, ∃ α, β < α ∧ α < o ∧ bit j (c (b + α)) = true :=
      (hL _ (isSuccLimit_add b ho) j).trans (tail_iff b ho _)
    apply Bool.eq_iff_iff.2
    rw [h1, h2]
    constructor
    · intro H β hβ
      obtain ⟨α, x1, x2, x3⟩ := H β hβ
      exact ⟨α, x1, x2, by rw [← ih α x2]; exact x3⟩
    · intro H β hβ
      obtain ⟨α, x1, x2, x3⟩ := H β hβ
      exact ⟨α, x1, x2, by rw [ih α x2]; exact x3⟩

/-- The configuration at the first uncountable time already occurs at a countable limit time,
as late as we wish. -/
theorem reflect
    (hL : ∀ l, IsSuccLimit l → ∀ j,
      (bit j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bit j (c α) = true))
    (hE : ∀ l l', IsSuccLimit l → IsSuccLimit l' → (∀ j, bit j (c l) = bit j (c l')) → c l = c l')
    (γ₀ : Ordinal.{0}) (hγ₀ : γ₀ < ω₁) :
    ∃ δ : Ordinal.{0}, γ₀ < δ ∧ δ < ω₁ ∧ IsSuccLimit δ ∧ c δ = c ω₁ ∧
      ∀ j, bit j (c ω₁) = false → ∀ α, δ ≤ α → α < ω₁ → bit j (c α) = false := by
  have hW : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
  have key : ∀ (j : J) (γ : Ordinal.{0}), ∃ w : Ordinal.{0}, w < ω₁ ∧
      (bit j (c ω₁) = true → γ < ω₁ → γ < w ∧ bit j (c w) = true) ∧
      (bit j (c ω₁) = false → ∀ α, w < α → α < ω₁ → bit j (c α) = false) := by
    intro j γ
    by_cases hb : bit j (c ω₁) = true
    · by_cases hγ : γ < ω₁
      · obtain ⟨α, h1, h2, h3⟩ := (hL _ hW j).1 hb γ hγ
        exact ⟨α, h2, fun _ _ => ⟨h1, h3⟩, fun h => by rw [hb] at h; exact Bool.noConfusion h⟩
      · exact ⟨0, hW.bot_lt, fun _ h => absurd h hγ,
          fun h => by rw [hb] at h; exact Bool.noConfusion h⟩
    · have hn : ¬ (∀ β < ω₁, ∃ α, β < α ∧ α < ω₁ ∧ bit j (c α) = true) :=
        fun H => hb ((hL _ hW j).2 H)
      push_neg at hn
      obtain ⟨β, hβ, hβ2⟩ := hn
      refine ⟨β, hβ, fun h => absurd h hb, fun _ α h1 h2 => ?_⟩
      have h3 := hβ2 α h1 h2
      simpa using h3
  choose w hw1 hw2 hw3 using key
  obtain ⟨h, hdef⟩ : ∃ h : Ordinal.{0} → Ordinal.{0},
      ∀ γ, h γ = max (γ + 1) (⨆ j : J, (w j γ + 1)) := ⟨_, fun γ => rfl⟩
  have hh : ∀ γ, γ < ω₁ → h γ < ω₁ := by
    intro γ hγ
    rw [hdef]
    exact max_lt (add_one_lt' hW hγ)
      (Ordinal.iSup_lt_omega_one fun j => add_one_lt' hW (hw1 j γ))
  have hgt : ∀ γ, γ < h γ := by
    intro γ
    rw [hdef]
    exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl) (le_max_left _ _)
  have hwlt : ∀ j γ, w j γ < h γ := by
    intro j γ
    rw [hdef]
    exact lt_of_lt_of_le (Order.lt_add_one_iff.2 le_rfl)
      (le_trans (Ordinal.le_iSup (fun j => w j γ + 1) j) (le_max_right _ _))
  obtain ⟨f, f0, fs⟩ : ∃ f : ℕ → Ordinal.{0}, f 0 = γ₀ ∧ ∀ k, f (k + 1) = h (f k) :=
    ⟨fun k => Nat.rec γ₀ (fun _ y => h y) k, rfl, fun k => rfl⟩
  have hf : ∀ k, f k < ω₁ := by
    intro k
    induction k with
    | zero =>
      rw [f0]
      exact hγ₀
    | succ k ih =>
      rw [fs]
      exact hh _ ih
  have hmono : ∀ k, f k < f (k + 1) := fun k => by
    rw [fs]
    exact hgt _
  have hwf : ∀ j k, w j (f k) < f (k + 1) := fun j k => by
    rw [fs]
    exact hwlt j (f k)
  have hle : ∀ k, f k ≤ ⨆ k, f k := Ordinal.le_iSup f
  have hlt : ∀ a, a < ⨆ k, f k → ∃ k, a < f k := fun a ha => Ordinal.lt_iSup_iff.1 ha
  have hδ1 : (⨆ k, f k) < ω₁ := Ordinal.iSup_lt_omega_one hf
  have hδlim : IsSuccLimit (⨆ k, f k) := by
    refine Ordinal.isSuccLimit_iff.2 ⟨?_, Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
    · exact (lt_of_le_of_lt zero_le (lt_of_lt_of_le (hmono 0) (hle (0 + 1)))).ne'
    · obtain ⟨k, hk⟩ := hlt a ha
      exact lt_of_le_of_lt (Order.succ_le_of_lt hk) (lt_of_lt_of_le (hmono k) (hle (k + 1)))
  have hwδ : ∀ j, w j (f 0) < ⨆ k, f k := fun j => lt_of_lt_of_le (hwf j 0) (hle (0 + 1))
  have hbits : ∀ j, bit j (c (⨆ k, f k)) = bit j (c ω₁) := by
    intro j
    by_cases hb : bit j (c ω₁) = true
    · rw [hb]
      refine (hL _ hδlim j).2 fun β hβ => ?_
      obtain ⟨k, hk⟩ := hlt β hβ
      obtain ⟨g1, g2⟩ := hw2 j (f k) hb (hf k)
      exact ⟨w j (f k), lt_trans hk g1, lt_of_lt_of_le (hwf j k) (hle (k + 1)), g2⟩
    · have hb' : bit j (c ω₁) = false := by simpa using hb
      rw [hb']
      by_contra hne
      have ht : bit j (c (⨆ k, f k)) = true := by simpa using hne
      obtain ⟨α, y1, y2, y3⟩ := (hL _ hδlim j).1 ht (w j (f 0)) (hwδ j)
      have h4 := hw3 j (f 0) hb' α y1 (lt_trans y2 hδ1)
      rw [h4] at y3
      exact Bool.noConfusion y3
  refine ⟨⨆ k, f k, ?_, hδ1, hδlim, hE _ _ hδlim hW hbits, ?_⟩
  · have h5 := lt_of_lt_of_le (hmono 0) (hle (0 + 1))
    rw [f0] at h5
    exact h5
  · intro j hb α h1 h2
    exact hw3 j (f 0) hb α (lt_of_lt_of_le (hwδ j) h1) h2

/-- A loop: if the configurations at the limit time δ and at the later time δ' agree, and no cell that
is 0 at time δ becomes 1 between them, then the run returns to this configuration forever. -/
theorem periodic (hS : ∀ α, c (α + 1) = F (c α))
    (hL : ∀ l, IsSuccLimit l → ∀ j,
      (bit j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bit j (c α) = true))
    (hE : ∀ l l', IsSuccLimit l → IsSuccLimit l' → (∀ j, bit j (c l) = bit j (c l')) → c l = c l')
    (δ δ' : Ordinal.{0}) (hδδ' : δ < δ') (hc : c δ = c δ') (hδlim : IsSuccLimit δ)
    (hpres : ∀ j, bit j (c δ) = false → ∀ α, δ ≤ α → α < δ' → bit j (c α) = false) :
    ∀ ξ : Ordinal.{0}, c (δ + (δ' - δ) * ξ) = c δ ∧
      ∀ α, δ ≤ α → α < δ + (δ' - δ) * ξ → ∀ j, bit j (c δ) = false → bit j (c α) = false := by
  have hρ : δ + (δ' - δ) = δ' := Ordinal.add_sub_cancel_of_le hδδ'.le
  have hρpos : 0 < δ' - δ := by
    rw [pos_iff_ne_zero]
    exact Ordinal.sub_ne_zero_iff_lt.2 hδδ'
  intro ξ
  induction ξ using Ordinal.limitRecOn with
  | zero =>
    rw [mul_zero, add_zero]
    exact ⟨rfl, fun α h1 h2 => absurd h1 (not_le.2 h2)⟩
  | add_one o ih =>
    rw [mul_add_one, ← add_assoc]
    refine ⟨?_, ?_⟩
    · rw [tail_det F bit c hS hL hE _ _ ih.1 (δ' - δ), hρ]
      exact hc.symm
    · intro α h1 h2 j hj
      by_cases hα : α < δ + (δ' - δ) * o
      · exact ih.2 α h1 hα j hj
      · have e1 := Ordinal.add_sub_cancel_of_le (not_lt.1 hα)
        have e2 : α - (δ + (δ' - δ) * o) < δ' - δ := (Ordinal.sub_lt_of_le (not_lt.1 hα)).2 h2
        have e3 : c α = c (δ + (α - (δ + (δ' - δ) * o))) := by
          rw [← tail_det F bit c hS hL hE _ _ ih.1 (α - (δ + (δ' - δ) * o)), e1]
        rw [e3]
        exact hpres j hj _ le_self_add (lt_of_lt_of_eq ((add_lt_add_iff_left δ).2 e2) hρ)
  | limit o ho ih =>
    have hρo : IsSuccLimit ((δ' - δ) * o) := isSuccLimit_mul_right hρpos ho
    have hlim : IsSuccLimit (δ + (δ' - δ) * o) := isSuccLimit_add δ hρo
    have hbelow : ∀ β, β < δ + (δ' - δ) * o → ∃ ζ, ζ < o ∧ β < δ + (δ' - δ) * ζ := by
      intro β hβ
      obtain ⟨d, hd, hβd⟩ := (lt_add_iff_of_isSuccLimit hρo).1 hβ
      obtain ⟨ζ, hζ, hdζ⟩ := (lt_mul_iff_of_isSuccLimit ho).1 hd
      exact ⟨ζ, hζ, lt_trans hβd ((add_lt_add_iff_left δ).2 hdζ)⟩
    have hsecond : ∀ α, δ ≤ α → α < δ + (δ' - δ) * o →
        ∀ j, bit j (c δ) = false → bit j (c α) = false := by
      intro α h1 h2 j hj
      obtain ⟨ζ, hζ, hαζ⟩ := hbelow α h2
      exact (ih ζ hζ).2 α h1 hαζ j hj
    refine ⟨hE _ _ hlim hδlim fun j => ?_, hsecond⟩
    by_cases hb : bit j (c δ) = true
    · rw [hb]
      refine (hL _ hlim j).2 fun β hβ => ?_
      obtain ⟨ζ, hζ, hβζ⟩ := hbelow β hβ
      refine ⟨δ + (δ' - δ) * ζ, hβζ,
        (add_lt_add_iff_left δ).2 ((isNormal_mul_right hρpos).strictMono hζ), ?_⟩
      rw [(ih ζ hζ).1]
      exact hb
    · have hb' : bit j (c δ) = false := by simpa using hb
      rw [hb']
      by_contra hne
      have ht : bit j (c (δ + (δ' - δ) * o)) = true := by simpa using hne
      have h0 : (0 : Ordinal.{0}) < (δ' - δ) * o := hρo.bot_lt
      have hδlt : δ < δ + (δ' - δ) * o := by
        have h6 := (add_lt_add_iff_left δ).2 h0
        rwa [add_zero] at h6
      obtain ⟨α, y1, y2, y3⟩ := (hL _ hlim j).1 ht δ hδlt
      have h7 := hsecond α y1.le y2 j hb'
      rw [h7] at y3
      exact Bool.noConfusion y3

/-- Every run repeats from a countable time on, with a countable period. -/
theorem repeats (hS : ∀ α, c (α + 1) = F (c α))
    (hL : ∀ l, IsSuccLimit l → ∀ j,
      (bit j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bit j (c α) = true))
    (hE : ∀ l l', IsSuccLimit l → IsSuccLimit l' → (∀ j, bit j (c l) = bit j (c l')) → c l = c l') :
    ∃ δ ρ : Ordinal.{0}, δ < ω₁ ∧ ρ < ω₁ ∧ 0 < ρ ∧ ∀ ξ η, c (δ + ρ * ξ + η) = c (δ + η) := by
  have hW : IsSuccLimit (ω₁ : Ordinal.{0}) := Cardinal.isSuccLimit_omega 1
  have hW0 : (0 : Ordinal.{0}) < ω₁ := hW.bot_lt
  obtain ⟨δ, -, hδ1, hδlim, hcδ, hpδ⟩ := reflect bit c hL hE 0 hW0
  obtain ⟨δ', hδδ', hδ'1, -, hcδ', -⟩ := reflect bit c hL hE δ hδ1
  have hc : c δ = c δ' := hcδ.trans hcδ'.symm
  have hpres : ∀ j, bit j (c δ) = false → ∀ α, δ ≤ α → α < δ' → bit j (c α) = false := by
    intro j hj α h1 h2
    exact hpδ j (by rw [← hcδ]; exact hj) α h1 (lt_trans h2 hδ'1)
  have hper := periodic F bit c hS hL hE δ δ' hδδ' hc hδlim hpres
  refine ⟨δ, δ' - δ, hδ1, lt_of_le_of_lt (Ordinal.sub_le_self _ _) hδ'1, ?_, fun ξ η => ?_⟩
  · rw [pos_iff_ne_zero]
    exact Ordinal.sub_ne_zero_iff_lt.2 hδδ'
  · exact tail_det F bit c hS hL hE _ _ (hper ξ).1 η

/-- Anything observed on the configurations that is eventually constant is constant from a countable
time on. -/
theorem settle {V : Type} (obs : K → V) (v : V) (hS : ∀ α, c (α + 1) = F (c α))
    (hL : ∀ l, IsSuccLimit l → ∀ j,
      (bit j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bit j (c α) = true))
    (hE : ∀ l l', IsSuccLimit l → IsSuccLimit l' → (∀ j, bit j (c l) = bit j (c l')) → c l = c l')
    (h : ∃ γ, ∀ α, γ ≤ α → obs (c α) = v) : ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → obs (c α) = v := by
  obtain ⟨δ, ρ, hδ, -, hρ, hrep⟩ := repeats F bit c hS hL hE
  obtain ⟨γ, hγ⟩ := h
  refine ⟨δ, hδ, fun α hα => ?_⟩
  have e := Ordinal.add_sub_cancel_of_le hα
  have e3 : c α = c (δ + ρ * (γ + 1) + (α - δ)) := by
    rw [hrep (γ + 1) (α - δ), e]
  rw [e3]
  apply hγ
  calc γ ≤ γ + 1 := le_self_add
    _ ≤ ρ * (γ + 1) := Ordinal.le_mul_right _ hρ
    _ ≤ δ + ρ * (γ + 1) := le_add_self
    _ ≤ δ + ρ * (γ + 1) + (α - δ) := le_self_add

end core

section ittm

variable {n : ℕ} (P : Program n) (x : ℕ → Bool)

/-- The cell with index j.2 of the tape j.1. -/
def bitOf (j : Fin 3 × ℕ) (cf : Cfg n) : Bool := cf.2.2 j.1 j.2

theorem run_hS {c : Ordinal.{0} → Cfg n} (h : IsRun P x c) : ∀ α, c (α + 1) = step P (c α) := by
  obtain ⟨-, hS, -⟩ := h
  exact hS

theorem run_hL {c : Ordinal.{0} → Cfg n} (h : IsRun P x c) : ∀ l, IsSuccLimit l → ∀ j : Fin 3 × ℕ,
    (bitOf j (c l) = true ↔ ∀ β < l, ∃ α, β < α ∧ α < l ∧ bitOf j (c α) = true) := by
  obtain ⟨-, -, hL⟩ := h
  intro l hl j
  exact (hL l hl).2.2 j.1 j.2

theorem run_hE {c : Ordinal.{0} → Cfg n} (h : IsRun P x c) : ∀ l l', IsSuccLimit l → IsSuccLimit l' →
    (∀ j : Fin 3 × ℕ, bitOf j (c l) = bitOf j (c l')) → c l = c l' := by
  obtain ⟨-, -, hL⟩ := h
  intro l l' hl hl' hb
  obtain ⟨a1, a2, -⟩ := hL l hl
  obtain ⟨b1, b2, -⟩ := hL l' hl'
  refine Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) ?_)
  funext k i
  exact hb (k, i)

/-- The truth value of a proposition. -/
noncomputable def toBool (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem toBool_iff (p : Prop) : toBool p = true ↔ p := by
  unfold toBool
  exact @decide_eq_true_iff p (Classical.propDecidable p)

/-- The run, by recursion on the ordinals. -/
noncomputable def run : Ordinal.{0} → Cfg n := fun α =>
  Ordinal.limitRecOn (motive := fun _ => Cfg n) α (init n x) (fun _ cf => step P cf)
    (fun l _ ih => (1, 0, fun k i =>
      toBool (∀ β, β < l → ∃ α, ∃ hα : α < l, β < α ∧ (ih α hα).2.2 k i = true)))

theorem run_limit (l : Ordinal.{0}) (hl : IsSuccLimit l) :
    run P x l = (1, 0, fun k i =>
      toBool (∀ β, β < l → ∃ α, ∃ _hα : α < l, β < α ∧ (run P x α).2.2 k i = true)) :=
  Ordinal.limitRecOn_limit l _ _ _ hl

theorem run_isRun : IsRun P x (run P x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Ordinal.limitRecOn_zero _ _ _
  · intro α
    exact Ordinal.limitRecOn_add_one α _ _ _
  · intro l hl
    rw [run_limit P x l hl]
    refine ⟨rfl, rfl, fun k i => ?_⟩
    refine (toBool_iff _).trans ?_
    constructor
    · intro H β hβ
      obtain ⟨α, hα, h1, h2⟩ := H β hβ
      exact ⟨α, h1, hα, h2⟩
    · intro H β hβ
      obtain ⟨α, h1, hα, h2⟩ := H β hβ
      exact ⟨α, hα, h1, h2⟩

theorem run_unique {c c' : Ordinal.{0} → Cfg n} (h : IsRun P x c) (h' : IsRun P x c') :
    ∀ α, c α = c' α := by
  obtain ⟨h0, hS, hL⟩ := h
  obtain ⟨h0', hS', hL'⟩ := h'
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => rw [h0, h0']
  | add_one o ih => rw [hS, hS', ih]
  | limit o ho ih =>
    obtain ⟨a1, a2, a3⟩ := hL o ho
    obtain ⟨b1, b2, b3⟩ := hL' o ho
    refine Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) ?_)
    funext k i
    apply Bool.eq_iff_iff.2
    rw [a3 k i, b3 k i]
    constructor
    · intro H β hβ
      obtain ⟨α, y1, y2, y3⟩ := H β hβ
      exact ⟨α, y1, y2, by rw [← ih α y2]; exact y3⟩
    · intro H β hβ
      obtain ⟨α, y1, y2, y3⟩ := H β hβ
      exact ⟨α, y1, y2, by rw [ih α y2]; exact y3⟩

end ittm

theorem part1 (n : ℕ) (P : Program n) (x : ℕ → Bool) : ∃! c : Ordinal.{0} → Cfg n, IsRun P x c :=
  ⟨run P x, run_isRun P x, fun _ h => funext fun α => run_unique P x h (run_isRun P x) α⟩

theorem part2 (n : ℕ) (P : Program n) (x : ℕ → Bool) (c : Ordinal.{0} → Cfg n) (h : IsRun P x c) :
    ∃ δ ρ : Ordinal.{0}, δ < ω₁ ∧ ρ < ω₁ ∧ 0 < ρ ∧ ∀ ξ η, c (δ + ρ * ξ + η) = c (δ + η) :=
  repeats (step P) bitOf c (run_hS P x h) (run_hL P x h) (run_hE P x h)

theorem part3 (n : ℕ) (P : Program n) (x : ℕ → Bool) (c : Ordinal.{0} → Cfg n) (h : IsRun P x c)
    (t : ℕ → Bool) (ht : ∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = t) :
    ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → (c α).2.2 2 = t :=
  settle (step P) bitOf c (fun cf : Cfg n => cf.2.2 2) t (run_hS P x h) (run_hL P x h)
    (run_hE P x h) ht

theorem part4 (A : Set (ℕ → Bool)) : EventuallySemiDecidable A ↔
    ∃ (n : ℕ) (P : Program n), ∀ x, x ∈ A ↔
      ∃ c, IsRun P x c ∧ ∃ γ, γ < ω₁ ∧ ∀ α, γ ≤ α → (c α).2.2 2 = oneTape := by
  constructor
  · rintro ⟨n, P, h⟩
    refine ⟨n, P, fun x => (h x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc, hconv⟩
      exact ⟨c, hc, part3 n P x c hc oneTape hconv⟩
    · rintro ⟨c, hc, γ, -, hγ⟩
      exact ⟨c, hc, γ, hγ⟩
  · rintro ⟨n, P, h⟩
    refine ⟨n, P, fun x => (h x).trans ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc, γ, -, hγ⟩
      exact ⟨c, hc, γ, hγ⟩
    · rintro ⟨c, hc, hconv⟩
      exact ⟨c, hc, part3 n P x c hc oneTape hconv⟩

theorem part5 : {A : Set (ℕ → Bool) | EventuallySemiDecidable A}.Countable := by
  refine Set.Countable.mono ?_ (Set.countable_range
    (fun p : (Σ n : ℕ, Program n) => {x : ℕ → Bool |
      ∃ c, IsRun p.2 x c ∧ ∃ γ, ∀ α, γ ≤ α → (c α).2.2 2 = oneTape}))
  rintro A ⟨n, P, h⟩
  exact ⟨⟨n, P⟩, Set.ext fun x => (h x).symm⟩

theorem part6 : {x : ℕ → Bool | EventuallySemiDecidable {x}}.Countable :=
  part5.preimage Set.singleton_injective

end OMA.P398104

theorem OMA.solution : type_of% @OMA.S_mo_398104.main :=
  ⟨OMA.P398104.part1, OMA.P398104.part2, OMA.P398104.part3, OMA.P398104.part4,
    OMA.P398104.part5, OMA.P398104.part6⟩

import OMAStatements.S_mo_404425

/-!
Source: https://mathoverflow.net/questions/404425
Credit: @Kay0k1

Induction on the number of rounds, stabilizing the largest coordinate in each round.
-/

namespace OMA.S_mo_404425

open Cardinal

/-- the properties of the order type of a regular uncountable cardinal that are used -/
structure Reg (α : Type) [LinearOrder α] : Prop where
  bdd : ∀ s : Set α, #s < #α → ∃ b, ∀ x ∈ s, x < b
  seg : ∀ b : α, #(Set.Iic b) < #α
  unc : ℵ₀ < #α

lemma reg_of {κ : Cardinal.{0}} (h : κ.IsRegular) (hu : ℵ₀ < κ) : Reg κ.ord.ToType := by
  have hc : #κ.ord.ToType = κ := by simp
  have h2 : Order.cof κ.ord.ToType = κ := by simp [h.cof_ord]
  refine ⟨?_, ?_, by rw [hc]; exact hu⟩
  · intro s hs
    rw [hc] at hs
    have : ¬ IsCofinal s := fun hs' => absurd hs (not_lt.2 (h2.symm.le.trans (Order.cof_le hs')))
    unfold IsCofinal at this
    push Not at this
    exact this
  · intro b
    have h1 : #(Set.Iio b) < κ := mk_Iio_toType_ord_lt b
    rw [hc, ← Set.Iio_insert]
    exact lt_of_le_of_lt (mk_insert_le) (add_lt_of_lt h.aleph0_le h1
      (lt_of_lt_of_le one_lt_aleph0 h.aleph0_le))

section
variable {α : Type} [LinearOrder α]

lemma Reg.gt (R : Reg α) (b : α) : ∃ c, b < c := by
  obtain ⟨c, hc⟩ := R.bdd _ (R.seg b)
  exact ⟨c, hc b (le_refl b)⟩

lemma Reg.small_fin (R : Reg α) (b : α) :
    #({a : Finset α | ∀ x ∈ a, x ≤ b} ×ˢ (Set.Iic b ×ˢ (Set.univ : Set ℕ)) :
      Set (Finset α × α × ℕ)) < #α := by
  have hinf : ℵ₀ ≤ #α := R.unc.le
  have h1 : #{a : Finset α | ∀ x ∈ a, x ≤ b} < #α := by
    have hle : #{a : Finset α | ∀ x ∈ a, x ≤ b} ≤ #(Finset (Set.Iic b)) := by
      classical
      refine mk_le_of_injective (f := fun a : {a : Finset α | ∀ x ∈ a, x ≤ b} =>
        (a.1.subtype (· ∈ Set.Iic b) : Finset (Set.Iic b))) ?_
      intro a a' haa
      apply Subtype.ext
      ext x
      constructor
      · intro hx
        have : (⟨x, a.2 x hx⟩ : Set.Iic b) ∈ a.1.subtype (· ∈ Set.Iic b) := by simpa using hx
        rw [show a.1.subtype (· ∈ Set.Iic b) = a'.1.subtype (· ∈ Set.Iic b) from haa] at this
        simpa using this
      · intro hx
        have : (⟨x, a'.2 x hx⟩ : Set.Iic b) ∈ a'.1.subtype (· ∈ Set.Iic b) := by simpa using hx
        rw [← show a.1.subtype (· ∈ Set.Iic b) = a'.1.subtype (· ∈ Set.Iic b) from haa] at this
        simpa using this
    refine lt_of_le_of_lt hle ?_
    rcases finite_or_infinite (Set.Iic b) with hf | hf
    · have := Fintype.ofFinite (Set.Iic b)
      exact lt_of_lt_of_le (lt_aleph0_of_finite _) hinf
    · rw [mk_finset_of_infinite]; exact R.seg b
  rw [mk_setProd, mk_setProd]
  refine mul_lt_of_lt hinf h1 (mul_lt_of_lt hinf (R.seg b) ?_)
  simpa using R.unc

variable [WellFoundedLT α]

lemma Reg.closure (R : Reg α) (p : Finset α × α × ℕ → α) {C' : Set α} (hC : Club C') :
    ∃ β ∈ C', ∀ a : Finset α, (∀ x ∈ a, x < β) → ∀ ξ < β, ∀ i : ℕ, p (a, ξ, i) < β := by
  have hstep : ∀ x : α, ∃ c ∈ C', x < c ∧
      ∀ a : Finset α, (∀ y ∈ a, y ≤ x) → ∀ ξ ≤ x, ∀ i : ℕ, p (a, ξ, i) < c := by
    intro x
    obtain ⟨b, hb⟩ := R.bdd (p '' ({a : Finset α | ∀ y ∈ a, y ≤ x} ×ˢ
      (Set.Iic x ×ˢ (Set.univ : Set ℕ)))) (lt_of_le_of_lt mk_image_le (R.small_fin x))
    obtain ⟨c, hc, hbc⟩ := hC.1 (max x b)
    refine ⟨c, hc, lt_of_le_of_lt (le_max_left _ _) hbc, ?_⟩
    intro a ha ξ hξ i
    exact lt_trans (hb _ ⟨(a, ξ, i), ⟨ha, hξ, trivial⟩, rfl⟩)
      (lt_of_le_of_lt (le_max_right _ _) hbc)
  choose g hg1 hg2 hg3 using hstep
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := R.unc
    simp at this
  obtain ⟨x0⟩ := hne
  let s : ℕ → α := fun n => g^[n + 1] x0
  have hs : ∀ n, s (n + 1) = g (s n) := fun n => by
    simp only [s]; rw [Function.iterate_succ_apply']
  have hsC : ∀ n, s n ∈ C' := fun n => by
    simp only [s]; rw [Function.iterate_succ_apply']; exact hg1 _
  have hlt : ∀ n, s n < s (n + 1) := fun n => by rw [hs]; exact hg2 _
  obtain ⟨b, hb⟩ := R.bdd (Set.range s) (lt_of_le_of_lt mk_range_le (by simpa using R.unc))
  let P : Set α := {b | ∀ n, s n < b}
  have hP : P.Nonempty := ⟨b, fun n => hb _ ⟨n, rfl⟩⟩
  let β := wellFounded_lt.min P hP
  have hβ : ∀ n, s n < β := wellFounded_lt.min_mem P hP
  have hmin : ∀ y < β, ∃ n, y < s n := by
    intro y hy
    by_contra hc
    push Not at hc
    refine wellFounded_lt.not_lt_min P (x := y) ?_ hy
    exact fun n => lt_of_lt_of_le (hlt n) (hc (n + 1))
  refine ⟨β, hC.2 β ⟨s 0, hβ 0⟩ ?_, ?_⟩
  · intro y hy
    obtain ⟨n, hn⟩ := hmin y hy
    exact ⟨s n, hsC n, hn, hβ n⟩
  · intro a ha ξ hξ i
    have hN : ∃ n, (∀ x ∈ a, x < s n) ∧ ξ < s n := by
      classical
      have hmono : StrictMono s := strictMono_nat_of_lt_succ hlt
      induction a using Finset.induction_on with
      | empty =>
        obtain ⟨n, hn⟩ := hmin ξ hξ
        exact ⟨n, by simp, hn⟩
      | insert y a _ ih =>
        obtain ⟨n, hn1, hn2⟩ := ih (fun x hx => ha x (Finset.mem_insert_of_mem hx))
        obtain ⟨m, hm⟩ := hmin y (ha y (Finset.mem_insert_self _ _))
        refine ⟨max n m, ?_, lt_of_lt_of_le hn2 (hmono.monotone (le_max_left _ _))⟩
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact lt_of_lt_of_le hm (hmono.monotone (le_max_right _ _))
        · exact lt_of_lt_of_le (hn1 x hx) (hmono.monotone (le_max_left _ _))
    obtain ⟨n, h1, h2⟩ := hN
    have := hg3 (s n) a (fun x hx => (h1 x hx).le) ξ h2.le i
    rw [← hs] at this
    exact lt_trans this (hβ _)

/-- diagonal intersection of a family indexed by finite sets, points and integers -/
def G (T : Finset α × α × ℕ → Set α) : Set α :=
  {β | ∀ a : Finset α, (∀ x ∈ a, x < β) → ∀ ξ < β, ∀ i : ℕ, β ∈ T (a, ξ, i)}

omit [WellFoundedLT α] in
lemma Reg.equiv (R : Reg α) : Nonempty (α ≃ Finset α × α × ℕ) := by
  have : Infinite α := infinite_iff.2 R.unc.le
  rw [← Cardinal.eq]
  simp only [mk_prod, lift_id, mk_finset_of_infinite, mk_nat]
  rw [mul_eq_left R.unc.le R.unc.le aleph0_ne_zero, mul_eq_self R.unc.le]

lemma Reg.G_stat (R : Reg α) {U : Set (Set α)} (hU : NormalFamily U)
    {T : Finset α × α × ℕ → Set α} (hT : ∀ q, T q ∈ U) : Stationary (G T) := by
  obtain ⟨e⟩ := R.equiv
  intro C hC
  have hC2 : Club (C ∩ {β | ∀ a : Finset α, (∀ x ∈ a, x < β) → ∀ ξ < β, ∀ i : ℕ,
      e.symm (a, ξ, i) < β}) := by
    constructor
    · intro x
      have hC' : Club (C ∩ Set.Ioi x) := by
        constructor
        · intro y
          obtain ⟨c, hc, h⟩ := hC.1 (max x y)
          exact ⟨c, ⟨hc, lt_of_le_of_lt (le_max_left _ _) h⟩, lt_of_le_of_lt (le_max_right _ _) h⟩
        · rintro y ⟨z, hz⟩ h
          refine ⟨hC.2 y ⟨z, hz⟩ fun w hw => ?_, ?_⟩
          · obtain ⟨c, hc, h'⟩ := h w hw
            exact ⟨c, hc.1, h'⟩
          · obtain ⟨c, hc, h'⟩ := h z hz
            exact lt_trans hc.2 h'.2
      obtain ⟨β, hβ, h⟩ := R.closure (fun q => e.symm q) hC'
      exact ⟨β, ⟨hβ.1, h⟩, hβ.2⟩
    · rintro x ⟨z, hz⟩ h
      refine ⟨hC.2 x ⟨z, hz⟩ fun w hw => ?_, ?_⟩
      · obtain ⟨c, hc, h'⟩ := h w hw
        exact ⟨c, hc.1, h'⟩
      · intro a ha ξ hξ i
        have hy : ∃ y < x, (∀ w ∈ a, w ≤ y) ∧ ξ ≤ y := by
          classical
          have hne : (insert ξ a).Nonempty := ⟨ξ, Finset.mem_insert_self _ _⟩
          refine ⟨(insert ξ a).max' hne, ?_, ?_, ?_⟩
          · refine (Finset.max'_lt_iff _ hne).2 ?_
            intro w hw
            rcases Finset.mem_insert.1 hw with rfl | hw
            · exact hξ
            · exact ha w hw
          · intro w hw; exact Finset.le_max' _ _ (Finset.mem_insert_of_mem hw)
          · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
        obtain ⟨y, hyx, hy1, hy2⟩ := hy
        obtain ⟨c, hc, h1, h2⟩ := h y hyx
        exact lt_trans (hc.2 a (fun w hw => lt_of_le_of_lt (hy1 w hw) h1) ξ
          (lt_of_le_of_lt hy2 h1) i) h2
  obtain ⟨β, hβ, hβC, hcl⟩ := hU (fun ζ => T (e ζ)) (fun ζ => hT _) _ hC2
  refine ⟨β, ?_, hβC⟩
  intro a ha ξ hξ i
  have := hβ _ (hcl a ha ξ hξ i)
  simpa using this

omit [WellFoundedLT α] in
lemma min_insert_top {a : Finset α} (ha : a.Nonempty) {c : α} (hc : ∀ x ∈ a, x < c) :
    (insert c a).min = a.min := by
  rw [Finset.min_insert, min_eq_right]
  obtain ⟨x, hx⟩ := ha
  exact le_trans (Finset.min_le hx) (WithTop.coe_le_coe.2 (hc x hx).le)

omit [WellFoundedLT α] in
lemma top_split {m : ℕ} {B : Finset α} (hB : B.card = m + 1) :
    ∃ (c : α) (a : Finset α), c ∉ a ∧ B = insert c a ∧ a.card = m ∧ ∀ x ∈ a, x < c := by
  have hne : B.Nonempty := by rw [← Finset.card_pos]; omega
  refine ⟨B.max' hne, B.erase (B.max' hne), Finset.notMem_erase _ _,
    (Finset.insert_erase (B.max'_mem hne)).symm, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (B.max'_mem hne), hB]; rfl
  · intro x hx
    exact lt_of_le_of_ne (B.le_max' _ (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)

omit [WellFoundedLT α] in
lemma key (R : Reg α) (m : ℕ) : ∀ (U : Set (Set α)), WinII (m + 1) U →
    ∀ f : Finset α → Set α, Regressive (m + 1) f →
    ∃ U' : Set (Set α), NormalFamily U' ∧ U ⊆ U' ∧
      ∃ T : Finset α × α × ℕ → Set α, (∀ q, T q ∈ U') ∧ Homog (m + 1) f (G T) := by
  classical
  obtain ⟨e⟩ := R.equiv
  induction m with
  | zero =>
    intro U hW f hf
    obtain ⟨U₀, hUU, hN, hM, -⟩ := hW fun ζ => {β | (e ζ).2.1 ∈ f (insert β (e ζ).1)}
    have hM' : ∀ q : Finset α × α × ℕ, {β | q.2.1 ∈ f (insert β q.1)} ∈ U₀ ∨
        {β | q.2.1 ∈ f (insert β q.1)}ᶜ ∈ U₀ := fun q => by simpa using hM (e.symm q)
    let T : Finset α × α × ℕ → Set α := fun q =>
      if {β | q.2.1 ∈ f (insert β q.1)} ∈ U₀ then {β | q.2.1 ∈ f (insert β q.1)}
      else {β | q.2.1 ∈ f (insert β q.1)}ᶜ
    have hT : ∀ q, T q ∈ U₀ := by
      intro q
      simp only [T]
      split_ifs with h
      · exact h
      · exact (hM' q).resolve_left h
    refine ⟨U₀, hN, hUU, T, hT, ?_⟩
    have hval : ∀ β ∈ G T, ∀ ξ < β, (ξ ∈ f {β} ↔ {γ | ξ ∈ f (insert γ ∅)} ∈ U₀) := by
      intro β hβ ξ hξ
      have := hβ ∅ (by simp) ξ hξ 0
      simp only [T] at this
      split_ifs at this with h
      · exact ⟨fun _ => h, fun _ => this⟩
      · exact ⟨fun h' => (this h').elim, fun h' => (h h').elim⟩
    intro B₁ B₂ h1 h2 hA1 hA2 hmin
    obtain ⟨b₁, rfl⟩ := Finset.card_eq_one.1 (by simpa using h1)
    obtain ⟨b₂, rfl⟩ := Finset.card_eq_one.1 (by simpa using h2)
    have hb1 : b₁ ∈ G T := hA1 (by simp)
    have hb2 : b₂ ∈ G T := hA2 (by simp)
    have hle : b₁ ≤ b₂ := by simpa using hmin
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]
    constructor
    · intro hξ
      have hlt : ξ < b₁ := hf {b₁} (by simp) ξ hξ b₁ (by simp)
      exact ⟨(hval b₂ hb2 ξ (lt_of_lt_of_le hlt hle)).2 ((hval b₁ hb1 ξ hlt).1 hξ), hlt⟩
    · rintro ⟨hξ, hlt⟩
      exact (hval b₁ hb1 ξ hlt).2 ((hval b₂ hb2 ξ (lt_of_lt_of_le hlt hle)).1 hξ)
  | succ m ih =>
    intro U hW f hf
    obtain ⟨U₀, hUU, hN, hM, hW'⟩ := hW fun ζ => {β | (e ζ).2.1 ∈ f (insert β (e ζ).1)}
    have hM' : ∀ q : Finset α × α × ℕ, {β | q.2.1 ∈ f (insert β q.1)} ∈ U₀ ∨
        {β | q.2.1 ∈ f (insert β q.1)}ᶜ ∈ U₀ := fun q => by simpa using hM (e.symm q)
    let T : Finset α × α × ℕ → Set α := fun q =>
      if {β | q.2.1 ∈ f (insert β q.1)} ∈ U₀ then {β | q.2.1 ∈ f (insert β q.1)}
      else {β | q.2.1 ∈ f (insert β q.1)}ᶜ
    have hT : ∀ q, T q ∈ U₀ := by
      intro q
      simp only [T]
      split_ifs with h
      · exact h
      · exact (hM' q).resolve_left h
    let g : Finset α → Set α := fun a =>
      {ξ | {γ | ξ ∈ f (insert γ a)} ∈ U₀ ∧ ∀ b ∈ a, ξ < b}
    have hg : Regressive (m + 1) g := fun a _ ξ hξ b hb => hξ.2 b hb
    obtain ⟨U', hN', hUU', T', hT', hH⟩ := ih U₀ hW' g hg
    let T'' : Finset α × α × ℕ → Set α := fun q =>
      match q.2.2 with
      | 0 => T (q.1, q.2.1, 0)
      | i + 1 => T' (q.1, q.2.1, i)
    refine ⟨U', hN', hUU.trans hUU', T'', ?_, ?_⟩
    · rintro ⟨a, ξ, i⟩
      cases i with
      | zero => exact hUU' (hT _)
      | succ i => exact hT' _
    have hsub : G T'' ⊆ G T' := fun β hβ a ha ξ hξ i => hβ a ha ξ hξ (i + 1)
    have hval : ∀ β ∈ G T'', ∀ a : Finset α, a.card = m + 1 → (∀ x ∈ a, x < β) → β ∉ a →
        f (insert β a) = g a := by
      intro β hβ a hac ha hβa
      have hane : a.Nonempty := by rw [← Finset.card_pos]; omega
      have hT0 : ∀ ξ < β, (ξ ∈ f (insert β a) ↔ {γ | ξ ∈ f (insert γ a)} ∈ U₀) := by
        intro ξ hξ
        have : β ∈ T (a, ξ, 0) := hβ a ha ξ hξ 0
        simp only [T] at this
        split_ifs at this with h
        · exact ⟨fun _ => h, fun _ => this⟩
        · exact ⟨fun h' => (this h').elim, fun h' => (h h').elim⟩
      ext ξ
      constructor
      · intro hξ
        have hr := hf (insert β a) (by rw [Finset.card_insert_of_notMem hβa, hac]) ξ hξ
        exact ⟨(hT0 ξ (hr β (Finset.mem_insert_self _ _))).1 hξ,
          fun b hb => hr b (Finset.mem_insert_of_mem hb)⟩
      · rintro ⟨hξ, hlt⟩
        obtain ⟨b, hb⟩ := hane
        exact (hT0 ξ (lt_trans (hlt b hb) (ha b hb))).2 hξ
    intro B₁ B₂ h1 h2 hA1 hA2 hmin
    obtain ⟨c₁, a₁, hc1, rfl, ha1, hl1⟩ := top_split h1
    obtain ⟨c₂, a₂, hc2, rfl, ha2, hl2⟩ := top_split h2
    have hne1 : a₁.Nonempty := by rw [← Finset.card_pos]; omega
    have hne2 : a₂.Nonempty := by rw [← Finset.card_pos]; omega
    rw [min_insert_top hne1 hl1, min_insert_top hne2 hl2] at hmin
    rw [hval c₁ (hA1 (by simp)) a₁ ha1 hl1 hc1, hval c₂ (hA2 (by simp)) a₂ ha2 hl2 hc2]
    rw [hH a₁ a₂ ha1 ha2 (fun x hx => hsub (hA1 (by
        simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx)))
      (fun x hx => hsub (hA2 (by
        simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx))) hmin]
    ext ξ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨b, hb⟩ := hne1
      exact ⟨h, lt_trans (h' b hb) (hl1 b hb), h'⟩
    · rintro ⟨h, -, h'⟩
      exact ⟨h, h'⟩

omit [WellFoundedLT α] in
lemma win_mono (r : ℕ) : ∀ {s : ℕ} {U : Set (Set α)}, r ≤ s → WinII s U → WinII r U := by
  induction r with
  | zero => intro s U _ _; trivial
  | succ r ih =>
    intro s U hrs h
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    intro A
    obtain ⟨U', h1, h2, h3, h4⟩ := h A
    exact ⟨U', h1, h2, h3, ih (by omega) h4⟩

omit [WellFoundedLT α] in
lemma Reg.tail_club (R : Reg α) (b : α) : Club (Set.Ioi b) := by
  constructor
  · intro x
    obtain ⟨c, hc⟩ := R.gt (max b x)
    exact ⟨c, lt_of_le_of_lt (le_max_left _ _) hc, lt_of_le_of_lt (le_max_right _ _) hc⟩
  · rintro x ⟨y, hy⟩ h
    obtain ⟨c, hc, h'⟩ := h y hy
    exact lt_trans hc h'.2

omit [WellFoundedLT α] in
lemma Reg.stat_card (R : Reg α) {S : Set α} (hS : Stationary S) : #S = #α := by
  refine le_antisymm (mk_set_le S) (not_lt.1 fun h => ?_)
  obtain ⟨b, hb⟩ := R.bdd S h
  obtain ⟨x, hx, hbx⟩ := hS _ (R.tail_club b)
  exact absurd (hb x hx) (not_lt.2 (le_of_lt hbx))

omit [WellFoundedLT α] in
lemma Reg.big_unb (R : Reg α) {S : Set α} (hS : #S = #α) (b : α) : ∃ c ∈ S, b < c := by
  by_contra h
  push Not at h
  have : #S ≤ #(Set.Iic b) := mk_le_mk_of_subset fun x hx => h x hx
  exact absurd (R.seg b) (not_lt.2 (hS ▸ this))

/-- forget the largest coordinate -/
noncomputable def drop (f : Finset α → Set α) : Finset α → Set α := fun a =>
  if h : a.Nonempty then f (a.erase (a.max' h)) else ∅

omit [WellFoundedLT α] in
lemma drop_insert (f : Finset α → Set α) {a : Finset α} {c : α} (hc : ∀ x ∈ a, x < c) :
    drop f (insert c a) = f a := by
  have hca : c ∉ a := fun h => lt_irrefl _ (hc c h)
  have hne : (insert c a).Nonempty := ⟨c, Finset.mem_insert_self _ _⟩
  have hmax : (insert c a).max' hne = c := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact le_rfl
      · exact (hc y hy).le
    · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  rw [drop, dif_pos hne, hmax, Finset.erase_insert hca]

omit [WellFoundedLT α] in
lemma drop_reg {m : ℕ} (hm : 1 ≤ m) {f : Finset α → Set α} (hf : Regressive m f) :
    Regressive (m + 1) (drop f) := by
  intro B hB ξ hξ b hb
  obtain ⟨c, a, hca, rfl, hac, hl⟩ := top_split hB
  rw [drop_insert f hl] at hξ
  have hr := hf a hac ξ hξ
  rcases Finset.mem_insert.1 hb with rfl | hb
  · have hne : a.Nonempty := by rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hne
    exact lt_trans (hr x hx) (hl x hx)
  · exact hr b hb

omit [WellFoundedLT α] in
lemma drop_homog {m : ℕ} (hm : 1 ≤ m) {f : Finset α → Set α} {A A' : Set α}
    (h : Homog (m + 1) (drop f) A) (hA : A' ⊆ A)
    (hc : ∀ B : Finset α, (B : Set α) ⊆ A' → ∃ c ∈ A, ∀ x ∈ B, x < c) : Homog m f A' := by
  intro B₁ B₂ h1 h2 hA1 hA2 hmin
  obtain ⟨c, hcA, hcB⟩ := hc (B₁ ∪ B₂) (by
    rw [Finset.coe_union]; exact Set.union_subset hA1 hA2)
  have hl1 : ∀ x ∈ B₁, x < c := fun x hx => hcB x (Finset.mem_union_left _ hx)
  have hl2 : ∀ x ∈ B₂, x < c := fun x hx => hcB x (Finset.mem_union_right _ hx)
  have hne1 : B₁.Nonempty := by rw [← Finset.card_pos]; omega
  have hne2 : B₂.Nonempty := by rw [← Finset.card_pos]; omega
  have := h (insert c B₁) (insert c B₂)
    (by rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hl1 c h)), h1])
    (by rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hl2 c h)), h2])
    (by rw [Finset.coe_insert]; exact Set.insert_subset hcA (hA1.trans hA))
    (by rw [Finset.coe_insert]; exact Set.insert_subset hcA (hA2.trans hA))
    (by rw [min_insert_top hne1 hl1, min_insert_top hne2 hl2]; exact hmin)
  rw [drop_insert f hl1, drop_insert f hl2] at this
  rw [this]
  ext ξ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨h, -, h'⟩
    exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    obtain ⟨b, hb⟩ := hne1
    exact ⟨h, lt_trans (h' b hb) (hl1 b hb), h'⟩

omit [WellFoundedLT α] in
lemma Reg.unb_fin (R : Reg α) {A : Set α} (h : ∀ b, ∃ c ∈ A, b < c) (B : Finset α) :
    ∃ c ∈ A, ∀ x ∈ B, x < c := by
  obtain ⟨b, hb⟩ := R.bdd (B : Set α)
    (lt_of_lt_of_le (lt_aleph0_iff_set_finite.2 B.finite_toSet) R.unc.le)
  obtain ⟨c, hc, hbc⟩ := h b
  exact ⟨c, hc, fun x hx => lt_trans (hb x hx) hbc⟩

end

end OMA.S_mo_404425

open OMA.S_mo_404425 in
theorem OMA.solution : type_of% @OMA.S_mo_404425.main := by
  intro κ hreg hunc
  have R := reg_of hreg hunc
  refine ⟨?_, ?_, ?_⟩
  · intro n hW m hm hmn f hf
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨U', hN, _, T, hT, hH⟩ := key R m ∅ (win_mono (m + 1) hmn hW) f hf
    exact ⟨G T, R.G_stat hN hT, hH⟩
  · intro m _
    constructor
    · intro h f hf
      obtain ⟨A, hA, hH⟩ := h f hf
      exact ⟨A, R.stat_card hA, hH⟩
    · intro h f hf
      obtain ⟨A, hA, hH⟩ := h f hf
      have hinf : A.Infinite := by
        rw [← Set.infinite_coe_iff, Cardinal.infinite_iff, hA]; exact R.unc.le
      obtain ⟨F, hF, hFc⟩ := hinf.exists_subset_card_eq (m + 1)
      exact ⟨F, hFc, fun B₁ B₂ h1 h2 hA1 hA2 hm => hH B₁ B₂ h1 h2 (hA1.trans hF) (hA2.trans hF) hm⟩
  · intro m hm
    refine ⟨?_, ?_, ?_⟩
    · intro h f hf
      obtain ⟨A, hA, hH⟩ := h (drop f) (drop_reg hm hf)
      exact ⟨A, hA, drop_homog hm hH le_rfl fun B _ =>
        R.unb_fin (R.big_unb (R.stat_card hA)) B⟩
    · intro h f hf
      obtain ⟨A, hA, hH⟩ := h (drop f) (drop_reg hm hf)
      exact ⟨A, hA, drop_homog hm hH le_rfl fun B _ => R.unb_fin (R.big_unb hA) B⟩
    · intro h f hf
      obtain ⟨A, hA, hH⟩ := h (drop f) (drop_reg hm hf)
      obtain ⟨c, a, hca, rfl, hac, hl⟩ := top_split hA
      refine ⟨a, hac, drop_homog hm hH ?_ ?_⟩
      · rw [Finset.coe_insert]; exact Set.subset_insert _ _
      · intro B hB
        exact ⟨c, by simp, fun x hx => hl x (hB hx)⟩

import OMAStatements.S_mo_251126

/-!
# The club dichotomy for analytic sets of codes, and what the dichotomy costs in general

Source: https://mathoverflow.net/questions/251126
Credit: @Kay0k1
-/

namespace Mo251126

open OMA.S_mo_251126 Cardinal Ordinal

/-! ### Boundedness -/

/-- The strict part of a relation. -/
def Strict (x : Real2) (m n : ℕ) : Prop := x m n = true ∧ m ≠ n

/-- The node `q` is an attempt to build a point `z` and a descending sequence in `f z`. -/
def Good (f : (ℕ → ℕ) → Real2) (z : ℕ → ℕ) (q : List (ℕ × ℕ)) : Prop :=
  (∀ i < q.length, z i = (q.getD i 0).1) ∧
    ∀ i, i + 1 < q.length → Strict (f z) (q.getD (i + 1) 0).2 (q.getD i 0).2

def Ext (f : (ℕ → ℕ) → Real2) (p q : List (ℕ × ℕ)) : Prop :=
  (∃ z, Good f z p) ∧ ∃ a, p = q ++ [a]

lemma getD_app (q : List (ℕ × ℕ)) (a : ℕ × ℕ) {i : ℕ} (h : i < q.length) :
    (q ++ [a]).getD i 0 = q.getD i 0 := List.getD_append _ _ _ _ h

lemma getD_app' (q : List (ℕ × ℕ)) (a : ℕ × ℕ) : (q ++ [a]).getD q.length 0 = a := by
  simp [List.getD_eq_getElem?_getD]

lemma no_desc {x : Real2} {α : Ordinal.{0}} (h : Codes x α) (n : ℕ → ℕ)
    (hn : ∀ i, Strict x (n (i + 1)) (n i)) : False := by
  obtain ⟨g, h1, -, h3⟩ := h
  have : ∀ i, g (n (i + 1)) < g (n i) := fun i => by
    obtain ⟨a, b, c⟩ := (h3 _ _).1 (hn i).1
    exact lt_of_le_of_ne c fun h => (hn i).2 (h1 a b h)
  exact (RelEmbedding.natGT (r := ((· < ·) : Ordinal → Ordinal → Prop)) _ this).not_wellFounded
    wellFounded_lt

lemma ext_wf {f : (ℕ → ℕ) → Real2} (hf : Continuous f)
    (hc : ∀ z, ∃ α : CO, Codes (f z) α) : WellFounded (Ext f) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨q, hq⟩ => ?_⟩
  have hlen : ∀ i, i ≤ (q i).length := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      obtain ⟨-, a, ha⟩ := hq i
      rw [ha, List.length_append, List.length_singleton]
      omega
  have hstep : ∀ i j, i < (q j).length → (q (j + 1)).getD i 0 = (q j).getD i 0 := by
    intro i j h
    obtain ⟨-, a, ha⟩ := hq j
    rw [ha, getD_app _ _ h]
  let w : ℕ → ℕ × ℕ := fun i => (q (i + 1)).getD i 0
  have hw : ∀ i d, (q (i + 1 + d)).getD i 0 = w i := by
    intro i d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← add_assoc, hstep i _ (by have := hlen (i + 1 + d); omega), ih]
  have hw' : ∀ i j, i < j → (q j).getD i 0 = w i := by
    intro i j h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show i + d + 1 = i + 1 + d by omega]
    exact hw i d
  choose z hz using fun i => (hq i).1
  let y : ℕ → ℕ := fun i => (w i).1
  have hlim : Filter.Tendsto z Filter.atTop (nhds y) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop i] with j hj
    have h1 := hlen (j + 1)
    rw [(hz j).1 i (by omega), hw' i (j + 1) (by omega)]
  have hlim' := (hf.tendsto y).comp hlim
  obtain ⟨α, hα⟩ := hc y
  refine no_desc hα (fun i => (w i).2) fun i => ?_
  have h2 : ∀ j, i + 1 ≤ j → Strict (f (z j)) (w (i + 1)).2 (w i).2 := by
    intro j hj
    have h1 := hlen (j + 1)
    have h3 := (hz j).2 i (by omega)
    rwa [hw' i (j + 1) (by omega), hw' (i + 1) (j + 1) (by omega)] at h3
  refine ⟨?_, (h2 _ le_rfl).2⟩
  have h4 := ((continuous_apply (w i).2).comp (continuous_apply (w (i + 1)).2)).tendsto (f y)
  have h5 := h4.comp hlim'
  refine tendsto_nhds_unique h5 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (i + 1)] with j hj
  exact (h2 j hj).1.symm

lemma cof_w1 : ℵ₀ < (ω₁ : Ordinal.{0}).cof := by
  have h : (ω₁ : Ordinal.{0}).cof = ℵ₁ := by
    have := (Cardinal.isRegular_aleph_one).cof_ord
    rwa [Cardinal.ord_aleph] at this
  rw [h]
  exact Cardinal.aleph0_lt_aleph_one

lemma rank_lt {N : Type} [Countable N] (r : N → N → Prop) [IsWellFounded N r] (a : N) :
    IsWellFounded.rank r a < ω₁ := by
  induction a using IsWellFounded.induction r with
  | ind a ih =>
    rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_lt_of_lt_cof (lt_of_le_of_lt (Cardinal.mk_le_aleph0) cof_w1) fun b => ?_
    exact (Cardinal.isSuccLimit_omega 1).succ_lt (ih b.1 b.2)

lemma rank_ge {f : (ℕ → ℕ) → Real2} [IsWellFounded _ (Ext f)] (z : ℕ → ℕ) {α : Ordinal.{0}}
    {g : ℕ → Ordinal.{0}} (h2 : g '' {n | f z n n = true} = Set.Iio α)
    (h3 : ∀ m n, f z m n = true ↔ f z m m = true ∧ f z n n = true ∧ g m ≤ g n) (γ : Ordinal.{0}) :
    ∀ (q : List (ℕ × ℕ)) (n : ℕ), Good f z (q ++ [(z q.length, n)]) → f z n n = true → g n = γ →
      γ ≤ IsWellFounded.rank (Ext f) (q ++ [(z q.length, n)]) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro q n hq hn hg
    refine le_of_forall_lt fun δ hδ => ?_
    have h4 : δ ∈ g '' {n | f z n n = true} := by
      rw [h2]
      have : g n ∈ g '' {n | f z n n = true} := ⟨n, hn, rfl⟩
      rw [h2] at this
      exact hδ.trans (hg ▸ this)
    obtain ⟨m, hm, rfl⟩ := h4
    have hm' : f z m m = true := hm
    set p := q ++ [(z q.length, n)] with hp
    have hpl : p.length = q.length + 1 := by simp [hp]
    have hG : Good f z (p ++ [(z p.length, m)]) := by
      constructor
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [getD_app _ _ h]
          exact hq.1 i h
        · rw [h, getD_app']
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
        · rw [getD_app _ _ h, getD_app p _ (show i < p.length by omega)]
          exact hq.2 i h
        · rw [h, getD_app', getD_app p _ (show i < p.length by omega)]
          have h5 : p.getD i 0 = (z q.length, n) := by
            have : i = q.length := by omega
            rw [this, hp, getD_app']
          rw [h5]
          refine ⟨(h3 _ _).2 ⟨hm', hn, (hδ.trans_le hg.ge).le⟩, ?_⟩
          intro h6
          have h7 : m = n := h6
          rw [h7, hg] at hδ
          exact lt_irrefl _ hδ
    exact (ih _ hδ p m hG hm' rfl).trans_lt
      (IsWellFounded.rank_lt_of_rel ⟨⟨z, hG⟩, _, rfl⟩)

lemma bounded {X : Set CO} (hX : X ∈ DefinableSets {A | MeasureTheory.AnalyticSet A}) :
    ∃ β : CO, ∀ α ∈ X, α < β := by
  obtain ⟨A, hA, hc, rfl⟩ := hX
  have hA' : MeasureTheory.AnalyticSet A := hA
  rw [MeasureTheory.AnalyticSet] at hA'
  rcases hA' with rfl | ⟨f, hf, rfl⟩
  · exact ⟨⟨0, Ordinal.omega_pos 1⟩, fun α ⟨x, hx, _⟩ => hx.elim⟩
  · have : IsWellFounded _ (Ext f) := ⟨ext_wf hf fun z => hc _ ⟨z, rfl⟩⟩
    refine ⟨⟨Order.succ (IsWellFounded.rank (Ext f) []),
      (Cardinal.isSuccLimit_omega 1).succ_lt (rank_lt _ _)⟩, ?_⟩
    rintro ⟨α, hα⟩ ⟨_, ⟨z, rfl⟩, g, h1, h2, h3⟩
    refine Subtype.mk_lt_mk.2 (Order.lt_succ_of_le (le_of_forall_lt fun δ hδ => ?_))
    have h4 : δ ∈ g '' {n | f z n n = true} := by
      rw [h2]
      exact hδ
    obtain ⟨n, hn, rfl⟩ := h4
    have hG : Good f z ([] ++ [(z ([] : List (ℕ × ℕ)).length, n)]) := by
      constructor
      · intro i hi
        have : i = 0 := by simpa using hi
        subst this
        rfl
      · intro i hi
        simp at hi
    exact (rank_ge z h2 h3 _ [] n hG hn rfl).trans_lt
      (IsWellFounded.rank_lt_of_rel ⟨⟨z, hG⟩, _, rfl⟩)

/-! ### Clubs -/

lemma cof_CO : ℵ₀ < Order.cof CO := by
  rw [Ordinal.cof_Iio, ← Ordinal.lift_cof, ← Cardinal.lift_aleph0.{1, 0}, Cardinal.lift_lt]
  exact cof_w1

instance : Nonempty CO := ⟨⟨0, Ordinal.omega_pos 1⟩⟩

lemma tail_club (β : CO) : IsClub (Set.Ici β) := by
  constructor
  · intro d hd hne _ a ha
    obtain ⟨x, hx⟩ := hne
    exact (hd hx : β ≤ x).trans (ha.1 hx)
  · exact fun a => ⟨max a β, Set.mem_Ici.2 (le_max_right _ _), le_max_left _ _⟩

lemma cd_analytic : CD {A | MeasureTheory.AnalyticSet A} := by
  intro X hX
  obtain ⟨β, hβ⟩ := bounded hX
  refine Or.inr ⟨Set.Ici β, tail_club β, Set.disjoint_left.2 fun α h1 h2 => ?_⟩
  exact absurd (hβ α h2) (not_lt.2 h1)

lemma const_club {D : Set (Set CO)} (hD : Dichotomy D) (r : CO → ℕ → Bool)
    (hr : ∀ n, {α | r α n = true} ∈ D) : ∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β := by
  have key : ∀ n, ∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α n = r β n := by
    intro n
    rcases hD _ (hr n) with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · refine ⟨C, h1, fun α hα β hβ => ?_⟩
      have a1 : r α n = true := h2 hα
      have a2 : r β n = true := h2 hβ
      rw [a1, a2]
    · refine ⟨C, h1, fun α hα β hβ => ?_⟩
      have a1 : ¬ r α n = true := Set.disjoint_left.1 h2 hα
      have a2 : ¬ r β n = true := Set.disjoint_left.1 h2 hβ
      rw [Bool.not_eq_true] at a1 a2
      rw [a1, a2]
  choose C h1 h2 using key
  refine ⟨⋂ n, C n, IsClub.iInter_of_countable cof_CO.ne' h1, fun α hα β hβ => ?_⟩
  funext n
  exact h2 n α (Set.mem_iInter.1 hα n) β (Set.mem_iInter.1 hβ n)

lemma not_inj {r : CO → ℕ → Bool} (h : ∃ C, IsClub C ∧ ∀ α ∈ C, ∀ β ∈ C, r α = r β) :
    ¬ Function.Injective r := by
  obtain ⟨C, h1, h2⟩ := h
  intro hi
  obtain ⟨a, ha⟩ := h1.nonempty
  have hs : (⟨Order.succ a.1, (Cardinal.isSuccLimit_omega 1).succ_lt a.2⟩ : CO) > a :=
    Order.lt_succ a.1
  obtain ⟨b, hb, hab⟩ := h1.isCofinal ⟨Order.succ a.1, (Cardinal.isSuccLimit_omega 1).succ_lt a.2⟩
  exact absurd (hi (h2 a ha b hb)) (hs.trans_le hab).ne

/-! ### All sets of reals -/

lemma codes_unique {x : Real2} {α β : Ordinal.{0}} (h : Codes x α) (h' : Codes x β) : α ≤ β := by
  obtain ⟨g, a1, a2, a3⟩ := h
  obtain ⟨k, b1, b2, b3⟩ := h'
  have key : ∀ γ, ∀ n, x n n = true → g n = γ → γ ≤ k n := by
    intro γ
    induction γ using WellFoundedLT.induction with
    | ind γ ih =>
      intro n hn hg
      refine le_of_forall_lt fun δ hδ => ?_
      have h4 : δ ∈ g '' {n | x n n = true} := by
        rw [a2]
        have : g n ∈ g '' {n | x n n = true} := ⟨n, hn, rfl⟩
        rw [a2] at this
        exact hδ.trans (hg ▸ this)
      obtain ⟨m, hm, rfl⟩ := h4
      have hm' : x m m = true := hm
      refine (ih _ hδ m hm' rfl).trans_lt ?_
      have h5 := (b3 m n).1 ((a3 m n).2 ⟨hm', hn, (hδ.trans_le hg.ge).le⟩)
      refine lt_of_le_of_ne h5.2.2 fun h => ?_
      rw [b1 hm' hn h, hg] at hδ
      exact lt_irrefl _ hδ
  refine le_of_forall_lt fun δ hδ => ?_
  have h4 : δ ∈ g '' {n | x n n = true} := by
    rw [a2]
    exact hδ
  obtain ⟨n, hn, rfl⟩ := h4
  refine (key _ n hn rfl).trans_lt ?_
  have : k n ∈ k '' {n | x n n = true} := ⟨n, hn, rfl⟩
  rw [b2] at this
  exact this

open Classical in
lemma exists_code (α : CO) : ∃ x, Codes x α := by
  have hc : Countable (Set.Iio α.1) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1, 0},
      Cardinal.lift_le]
    have h1 : α.1.card < ℵ₁ := by
      refine Cardinal.lt_ord.1 ?_
      rw [Cardinal.ord_aleph]
      exact α.2
    rw [← Order.lt_succ_iff, Cardinal.succ_aleph0]
    exact h1
  obtain ⟨e, he⟩ := hc.exists_injective_nat
  have key : ∀ m n, decide (∃ γ δ, e γ = m ∧ e δ = n ∧ γ ≤ δ) = true ↔
      ∃ γ δ, e γ = m ∧ e δ = n ∧ γ ≤ δ := fun m n => decide_eq_true_iff
  let g : ℕ → Ordinal.{0} := fun n => if h : ∃ γ, e γ = n then h.choose.1 else 0
  have hg : ∀ γ, g (e γ) = γ.1 := by
    intro γ
    have h : ∃ δ, e δ = e γ := ⟨γ, rfl⟩
    simp only [g, h, dif_pos]
    rw [he h.choose_spec]
  refine ⟨fun m n => decide (∃ γ δ, e γ = m ∧ e δ = n ∧ γ ≤ δ), g, ?_, ?_, ?_⟩
  · intro m hm n hn h
    obtain ⟨γ, -, rfl, -⟩ := (key _ _).1 hm
    obtain ⟨δ, -, rfl, -⟩ := (key _ _).1 hn
    rw [hg, hg] at h
    rw [Subtype.ext h]
  · ext γ
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨δ, -, rfl, -⟩ := (key _ _).1 hm
      rw [hg]
      exact δ.2
    · intro h
      exact ⟨e ⟨γ, h⟩, (key _ _).2 ⟨_, _, rfl, rfl, le_rfl⟩, hg _⟩
  · intro m n
    simp only [key]
    constructor
    · rintro ⟨γ, δ, rfl, rfl, h⟩
      refine ⟨⟨_, _, rfl, rfl, le_rfl⟩, ⟨_, _, rfl, rfl, le_rfl⟩, ?_⟩
      rw [hg, hg]
      exact h
    · rintro ⟨⟨γ, -, rfl, -⟩, ⟨δ, -, rfl, -⟩, h⟩
      rw [hg, hg] at h
      exact ⟨γ, δ, rfl, rfl, h⟩

lemma definable_univ (X : Set CO) : X ∈ DefinableSets Set.univ := by
  refine ⟨{x | ∃ α ∈ X, Codes x α}, trivial, fun x ⟨α, _, h⟩ => ⟨α, h⟩, ?_⟩
  ext α
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_code α
    exact ⟨x, ⟨α, h, hx⟩, hx⟩
  · rintro ⟨x, ⟨β, hβ, h1⟩, h2⟩
    rwa [Subtype.ext (le_antisymm (codes_unique h2 h1) (codes_unique h1 h2))]

lemma exists_inj : ∃ r : CO → ℕ → Bool, Function.Injective r := by
  have h : Cardinal.lift.{0, 1} #CO ≤ Cardinal.lift.{1, 0} #(ℕ → Bool) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_id'.{0, 1}, Cardinal.lift_le]
    have h1 : (ω₁ : Ordinal.{0}).card = ℵ₁ := by simp
    have h2 : #(ℕ → Bool) = 𝔠 := by simp
    rw [h1, h2]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨r⟩ := Cardinal.lift_mk_le'.1 h
  exact ⟨r, r.injective⟩

lemma not_cd_univ : ¬ CD Set.univ := by
  intro h
  obtain ⟨r, hr⟩ := exists_inj
  exact not_inj (const_club h r fun n => definable_univ _) hr

end Mo251126

open OMA.S_mo_251126 Mo251126 in
theorem OMA.solution : type_of% @OMA.S_mo_251126.main :=
  ⟨fun _ hX => bounded hX, cd_analytic,
    fun _ hD r hr => ⟨const_club hD r hr, not_inj (const_club hD r hr)⟩, not_cd_univ⟩

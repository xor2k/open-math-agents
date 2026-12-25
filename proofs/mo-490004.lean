import OMAStatements.S_mo_490004

/-!
Source: https://mathoverflow.net/questions/490004
Credit: @Kay0k1

Gap-two Chang reflection implies the gap-one reflections at both adjacent levels.
From (mu++, mu) reflecting to (nu++, nu) the reflecting set can be taken with exactly nu+ points below mu+,
giving (mu++, mu+) to (nu++, nu+) and (mu+, mu) to (nu+, nu).
-/

open Cardinal OMA.S_mo_490004

namespace OMA.P490004

lemma card_le_succ (Y : Type) [LinearOrder Y] [WellFoundedLT Y] (θ : Cardinal.{0})
    (h : ∀ y : Y, Cardinal.mk (Set.Iio y) ≤ θ) : Cardinal.mk Y ≤ Order.succ θ := by
  by_contra hc
  rw [not_le] at hc
  have h1 : (Order.succ θ).ord < Ordinal.type (α := Y) (· < ·) := by
    refine lt_of_lt_of_le (Cardinal.ord_lt_ord.2 hc) ?_
    exact Cardinal.ord_le_type _
  obtain ⟨y, hy⟩ := Ordinal.typein_surj (α := Y) (· < ·) h1
  have h2 : Cardinal.mk (Set.Iio y) = Order.succ θ := by
    have := Ordinal.card_typein (α := Y) (r := (· < ·)) y
    rw [hy, Cardinal.card_ord] at this
    exact this.symm
  have h3 := h y
  rw [h2] at h3
  exact absurd h3 (not_le.2 (Order.lt_succ θ))

lemma cover {K : Type} [LinearOrder K] (M : Set K) (hM : M.Nonempty) (b : K)
    (h : Cardinal.mk (Set.Iio b) ≤ Cardinal.mk M) :
    ∃ p : K → K, (∀ x, p x ∈ M) ∧ Set.InjOn p (Set.Iio b) := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h
  obtain ⟨m, hm⟩ := hM
  refine ⟨fun x => if hx : x < b then (e ⟨x, hx⟩).1 else m, ?_, ?_⟩
  · intro x
    dsimp only
    split
    · exact (e _).2
    · exact hm
  · intro x hx y hy hxy
    have hx' : x < b := hx
    have hy' : y < b := hy
    simp only [dif_pos hx', dif_pos hy'] at hxy
    have := e.injective (Subtype.ext hxy)
    exact Subtype.ext_iff.1 this

lemma bound {K : Type} [LinearOrder K] [WellFoundedLT K] (Y Z : Set K) (θ : Cardinal.{0})
    (hZ : Cardinal.mk Z ≤ θ)
    (h : ∀ b ∈ Y, ∃ p : K → K, Set.InjOn p (Set.Iio b) ∧ ∀ x ∈ Y, x < b → p x ∈ Z) :
    Cardinal.mk Y ≤ Order.succ θ := by
  apply card_le_succ
  rintro ⟨b, hb⟩
  obtain ⟨p, hp, hpZ⟩ := h b hb
  refine le_trans ?_ hZ
  refine Cardinal.mk_le_of_injective (f := fun x : Set.Iio (⟨b, hb⟩ : Y) =>
    (⟨p x.1.1, hpZ _ x.1.2 x.2⟩ : Z)) ?_
  intro x y hxy
  have := hp (show x.1.1 < b from x.2) (show y.1.1 < b from y.2) (Subtype.ext_iff.1 hxy)
  exact Subtype.ext (Subtype.ext this)

end OMA.P490004

theorem OMA.solution : type_of% @OMA.S_mo_490004.main := by
  intro K _ _ M0 M1 μ ν _ hM1 hM0 hμ hsub hI hI1 hC
  classical
  have hne0 : M0.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hM0]
    exact (lt_of_lt_of_le aleph0_pos hμ).ne'
  have hne1 : M1.Nonempty := hne0.mono hsub
  have c1 : ∀ b : K, ∃ p : K → K, (∀ x, p x ∈ M1) ∧ Set.InjOn p (Set.Iio b) :=
    fun b => OMA.P490004.cover M1 hne1 b (by rw [hM1]; exact hI b)
  have c0 : ∀ b : K, ∃ p : K → K, (∀ x, p x ∈ M0) ∧ (b ∈ M1 → Set.InjOn p (Set.Iio b)) := by
    intro b
    by_cases hb : b ∈ M1
    · obtain ⟨p, h1, h2⟩ := OMA.P490004.cover M0 hne0 b (by rw [hM0]; exact hI1 b hb)
      exact ⟨p, h1, fun _ => h2⟩
    · obtain ⟨m, hm⟩ := hne0
      exact ⟨fun _ => m, fun _ => hm, fun h => absurd h hb⟩
  choose p1 p1M p1i using c1
  choose p0 p0M p0i using c0
  have main3 : ∀ (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K), ∃ X : Set K, Closed a f X ∧
      Cardinal.mk X = Order.succ (Order.succ ν) ∧
      Cardinal.mk (X ∩ M1 : Set K) = Order.succ ν ∧
      Cardinal.mk (X ∩ M0 : Set K) = ν := by
    intro a f
    let a' : ℕ → ℕ := fun n => match n with
      | 0 => 2
      | 1 => 2
      | k + 2 => a k
    let f' : ∀ i, (Fin (a' i) → K) → K := fun i => match i with
      | 0 => fun v : Fin 2 → K => p1 (v 0) (v 1)
      | 1 => fun v : Fin 2 → K => p0 (v 0) (v 1)
      | k + 2 => f k
    obtain ⟨X, hX, hXc, hX0⟩ := hC a' f'
    have cl1 : ∀ b ∈ X, ∀ x ∈ X, p1 b x ∈ X := by
      intro b hb x hx
      have : ∀ j : Fin 2, ![b, x] j ∈ X := by
        intro j
        fin_cases j
        · exact hb
        · exact hx
      exact hX 0 ![b, x] this
    have cl0 : ∀ b ∈ X, ∀ x ∈ X, p0 b x ∈ X := by
      intro b hb x hx
      have : ∀ j : Fin 2, ![b, x] j ∈ X := by
        intro j
        fin_cases j
        · exact hb
        · exact hx
      exact hX 1 ![b, x] this
    have up : Cardinal.mk (X ∩ M1 : Set K) ≤ Order.succ ν := by
      refine OMA.P490004.bound _ (X ∩ M0) ν hX0.le ?_
      intro b hb
      exact ⟨p0 b, p0i b hb.2, fun x hx _ => ⟨cl0 b hb.1 x hx.1, p0M b x⟩⟩
    have low : Cardinal.mk X ≤ Order.succ (Cardinal.mk (X ∩ M1 : Set K)) := by
      refine OMA.P490004.bound _ (X ∩ M1) _ le_rfl ?_
      intro b hb
      exact ⟨p1 b, p1i b, fun x hx _ => ⟨cl1 b hb x hx, p1M b x⟩⟩
    rw [hXc, Order.succ_le_succ_iff] at low
    exact ⟨X, fun i v hv => hX (i + 2) v hv, hXc, le_antisymm up low, hX0⟩
  refine ⟨main3, ?_, ?_⟩
  · intro a f
    obtain ⟨X, h1, h2, h3, _⟩ := main3 a f
    exact ⟨X, h1, h2, h3⟩
  · intro a f
    let F : ∀ i, (Fin (a i) → K) → K := fun i v =>
      if h : ∀ j, v j ∈ M1 then (f i (fun j => ⟨v j, h j⟩)).1
      else v (Classical.choose (not_forall.1 h))
    obtain ⟨X, hX, _, h3, h4⟩ := main3 a F
    refine ⟨{y : M1 | y.1 ∈ X}, ?_, ?_, ?_⟩
    · intro i v hv
      have h := hX i (fun j => (v j).1) hv
      have hall : ∀ j, (v j).1 ∈ M1 := fun j => (v j).2
      simp only [F, dif_pos hall] at h
      exact h
    · rw [← h3]
      exact Cardinal.mk_congr
        { toFun := fun y => ⟨y.1.1, y.2, y.1.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · rw [← h4]
      exact Cardinal.mk_congr
        { toFun := fun y => ⟨y.1.1, y.2.1, y.2.2⟩
          invFun := fun x => ⟨⟨x.1, hsub x.2.2⟩, x.2.1, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

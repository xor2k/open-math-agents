import OMAStatements.S_mo_287362
import Mathlib

namespace OMA_Helpers
open Cardinal Order OMA.S_mo_287362
universe u

theorem mono {P K : Type u} [Preorder P] {p q : P} {a : K} {ν : K → Set P} (h : ForcesMem p a ν)
    (hq : q ≤ p) : ForcesMem q a ν := fun r hr => h r (hr.trans hq)

theorem maxAnti {P : Type u} [Preorder P] (S : Set P) :
    ∃ W ⊆ S, Anti W ∧ ∀ e ∈ S, ∃ w ∈ W, ∃ t, t ≤ e ∧ t ≤ w := by
  obtain ⟨W, hW⟩ := zorn_subset {W : Set P | W ⊆ S ∧ Anti W} (by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, ha⟩ b ⟨t, ht, hb⟩ hab
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 a (h ha) b hb hab
    · exact (hc hs).2 a ha b (h hb) hab)
  refine ⟨W, hW.prop.1, hW.prop.2, fun e he => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 : insert e W ∈ {W : Set P | W ⊆ S ∧ Anti W} := by
    refine ⟨Set.insert_subset he hW.prop.1, ?_⟩
    rintro a (rfl | ha) b (rfl | hb) hab
    · exact absurd rfl hab
    · rintro ⟨r, h1, h2⟩; exact hcon b hb r h1 h2
    · rintro ⟨r, h1, h2⟩; exact hcon a ha r h2 h1
    · exact hW.prop.2 a ha b hb hab
  have h2 : e ∈ W := hW.le_of_ge h1 (Set.subset_insert e W) (Set.mem_insert e W)
  exact hcon e h2 e le_rfl le_rfl

theorem code {P K : Type u} (E W : Set P) (hWE : W ⊆ E) (h : #W ≤ #K) :
    ∃ f : K → Option E, ∀ w, w ∈ W ↔ ∃ k, ∃ e : E, f k = some e ∧ e.1 = w := by
  classical
  obtain ⟨g⟩ := Cardinal.le_def _ _ |>.1 h
  refine ⟨fun k => if h : ∃ w : W, g w = k then some ⟨h.choose.1, hWE h.choose.2⟩ else none, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · have h : ∃ w' : W, g w' = g ⟨w, hw⟩ := ⟨_, rfl⟩
    refine ⟨g ⟨w, hw⟩, ⟨w, hWE hw⟩, ?_, rfl⟩
    have := g.injective h.choose_spec
    simp [this]
  · rintro ⟨k, e, h1, rfl⟩
    dsimp only at h1
    split_ifs at h1 with h
    · rw [Option.some.injEq] at h1
      rw [← h1]; exact h.choose.2

theorem part1 {P : Type u} [Preorder P] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hcc : ∀ W : Set P, Anti W → #W ≤ κ) (K J : Type u) (p : P) (ν : J → K → Set P) (hK : #K = κ)
    (hd : ForcesDistinct p ν) (E : Set P) (hE : DenseIn E) : #J ≤ max #E ℵ₀ ^ κ := by
  have h1 : ∀ (j : J) (a : K), ∃ f : K → Option E,
      (∀ k e, f k = some e → ForcesMem e.1 a (ν j)) ∧
      ∀ e ∈ E, ForcesMem e a (ν j) → ∃ k, ∃ w : E, f k = some w ∧ ∃ t, t ≤ e ∧ t ≤ w.1 := by
    intro j a
    obtain ⟨W, hWS, hA, hm⟩ := maxAnti {e | e ∈ E ∧ ForcesMem e a (ν j)}
    obtain ⟨f, hf⟩ := code (K := K) E W (fun w hw => (hWS hw).1) (hK ▸ hcc W hA)
    refine ⟨f, fun k e h => (hWS ((hf e.1).2 ⟨k, e, h, rfl⟩)).2, fun e he h => ?_⟩
    obtain ⟨w, hw, t, ht⟩ := hm e ⟨he, h⟩
    obtain ⟨k, w', h3, rfl⟩ := (hf w).1 hw
    exact ⟨k, w', h3, t, ht⟩
  choose F hF1 hF2 using h1
  have key : ∀ i j, F i = F j → ∀ r a, ForcesMem r a (ν i) → ForcesNotMem r a (ν j) → False := by
    intro i j hij r a h1 h2
    obtain ⟨e, he, her⟩ := hE r
    obtain ⟨k, w, hk, t, hte, htw⟩ := hF2 i a e he (mono h1 her)
    rw [hij] at hk
    exact h2 t (hte.trans her) (mono (hF1 j a k w hk) htw)
  have hinj : Function.Injective F := by
    intro i j hij
    by_contra hne
    obtain ⟨r, -, a, h | h⟩ := hd i j hne p le_rfl
    · exact key i j hij r a h.1 h.2
    · exact key j i hij.symm r a h.1 h.2
  have h2 := Cardinal.mk_le_of_injective hinj
  have h3 : #(K → K → Option E) = (#E + 1) ^ κ := by
    simp only [← Cardinal.power_def, Cardinal.mk_option, hK]
    rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]
  rw [h3] at h2
  refine h2.trans (Cardinal.power_le_power_right ?_)
  exact Cardinal.add_le_of_le (le_max_right _ _) (le_max_left _ _) (one_le_aleph0.trans (le_max_right _ _))

theorem part2 {P : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (E : Set P) (hE : #E ≤ 2 ^ κ) :
    max #E ℵ₀ ^ κ ≤ 2 ^ κ := by
  calc max #E ℵ₀ ^ κ ≤ (2 ^ κ) ^ κ :=
        Cardinal.power_le_power_right (max_le hE (hκ.trans (Cardinal.cantor κ).le))
    _ = 2 ^ κ := by rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ]

theorem part4 {P : Type u} [Preorder P] {κ : Cardinal.{u}} (hr : κ.IsRegular) (h0 : ℵ₀ < κ)
    (hcc : ∀ W : Set P, Anti W → #W < κ) (R : P → ℕ → κ.ord.ToType → Prop)
    (h1 : ∀ p q n v, q ≤ p → R p n v → R q n v) (h2 : ∀ p n v w, R p n v → R p n w → v = w) :
    ∃ b, ∀ p n v, R p n v → v < b := by
  have hS : ∀ n, #{v | ∃ p, R p n v} < κ := by
    intro n
    choose f hf using fun v : {v | ∃ p, R p n v} => v.2
    have hinj : Function.Injective f := fun v w h => Subtype.ext (h2 (f v) n _ _ (hf v) (h ▸ hf w))
    rw [← Cardinal.mk_range_eq f hinj]
    apply hcc
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ hne ⟨r, hv, hw⟩
    exact hne (congrArg f (Subtype.ext (h2 r n _ _ (h1 _ _ _ _ hv (hf v)) (h1 _ _ _ _ hw (hf w)))))
  have hU : #(⋃ n : ULift.{u} ℕ, {v | ∃ p, R p n.down v}) < κ := by
    refine (Cardinal.mk_iUnion_le_sum_mk).trans_lt ?_
    refine Cardinal.sum_lt_of_isRegular hr (by simpa using h0) fun n => hS n.down
  by_contra hcon
  push Not at hcon
  have hcof : IsCofinal (⋃ n : ULift.{u} ℕ, {v | ∃ p, R p n.down v}) := by
    intro b
    obtain ⟨p, n, v, h, hb⟩ := hcon b
    exact ⟨v, Set.mem_iUnion.2 ⟨⟨n⟩, p, h⟩, hb⟩
  have h3 := Order.cof_le hcof
  have h4 : Order.cof κ.ord.ToType = κ := by
    simp [hr.cof_ord]
  rw [h4] at h3
  exact absurd hU (not_lt.2 h3)

end OMA_Helpers

open Cardinal Order in
theorem OMA.solution : type_of% @OMA.S_mo_287362.main := by
  intro P _ κ hκ
  refine ⟨fun hcc K J p ν hK hd => ?_, fun hr h0 hcc R h1 h2 => OMA_Helpers.part4 hr h0 hcc R h1 h2⟩
  have A := OMA_Helpers.part1 hκ hcc K J p ν hK hd
  have B : ∀ E : Set P, OMA.S_mo_287362.DenseIn E → #E ≤ 2 ^ κ → #J ≤ 2 ^ κ :=
    fun E hE h => (A E hE).trans (OMA_Helpers.part2 hκ E h)
  refine ⟨A, B, fun hg hJ E hE => ?_⟩
  by_contra hlt
  have h3 : #E ≤ 2 ^ κ := by rw [hg]; exact Order.lt_succ_iff.1 (not_le.1 hlt)
  have h4 := B E hE h3
  rw [hg] at h4
  exact absurd (hJ.trans h4) (not_le.2 (Order.lt_succ _))

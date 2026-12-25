import OMAStatements.S_mo_311329
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_311329

def S (B : Set (ℝ × ℝ → ℝ)) : ℕ → Set (ℝ → ℝ)
  | 0 => {id}
  | n+1 => S B n ∪ ⋃ F ∈ B, Set.image2 (fun s t x => F (s x, t x)) (S B n) (S B n)

lemma S_countable (B : Set (ℝ × ℝ → ℝ)) (hB : B.Countable) (n : ℕ) : (S B n).Countable := by
  induction n with
  | zero => exact Set.countable_singleton _
  | succ n ih => exact ih.union (hB.biUnion fun F _ => ih.image2 ih _)

lemma S_meas (B : Set (ℝ × ℝ → ℝ)) (hB : ∀ F ∈ B, Measurable F) (n : ℕ) :
    ∀ t ∈ S B n, Measurable t := by
  induction n with
  | zero =>
    intro t ht
    have h : t = id := ht
    rw [h]
    exact measurable_id
  | succ n ih =>
    rintro t (ht | ht)
    · exact ih t ht
    · simp only [Set.mem_iUnion] at ht
      obtain ⟨F, hF, s, hs, u, hu, rfl⟩ := ht
      exact (hB F hF).comp ((ih s hs).prodMk (ih u hu))

lemma S_mono (B : Set (ℝ × ℝ → ℝ)) : Monotone (S B) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

lemma gen_sub (B : Set (ℝ × ℝ → ℝ)) (x y : ℝ) (hy : y ∈ Gen B x) :
    ∃ t ∈ ⋃ n, S B n, y = t x := by
  refine hy {y | ∃ t ∈ ⋃ n, S B n, y = t x} ⟨⟨x, id, ?_, rfl⟩, ?_⟩ ⟨id, ?_, rfl⟩
  · exact Set.mem_iUnion.2 ⟨0, rfl⟩
  · rintro F hF _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hu
    refine ⟨fun x => F (s x, u x), Set.mem_iUnion.2 ⟨max n m + 1, Or.inr ?_⟩, rfl⟩
    simp only [Set.mem_iUnion]
    exact ⟨F, hF, s, S_mono B (le_max_left n m) hn, u, S_mono B (le_max_right n m) hm, rfl⟩
  · exact Set.mem_iUnion.2 ⟨0, rfl⟩

lemma self_mem_gen (B : Set (ℝ × ℝ → ℝ)) (x : ℝ) : x ∈ Gen B x := fun _ _ h => h

lemma gen_submodel (B : Set (ℝ × ℝ → ℝ)) (x : ℝ) : IsSubmodel B (Gen B x) :=
  ⟨⟨x, self_mem_gen B x⟩, fun F hF a ha b hb I hI hx =>
    hI.2 F hF a (ha I hI hx) b (hb I hI hx)⟩

lemma ae_ne (t : ℝ → ℝ) (ht : Measurable t) (q : ℝ) :
    ∀ᵐ c : ℝ × ℝ, c.2 ≠ t (q * c.2 + c.1) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, q * p.1 + p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id volume).skew_product (g := fun a b => q * a + b)
      (by fun_prop)
      (Filter.Eventually.of_forall fun a => (measurePreserving_add_left volume (q * a)).map_eq)
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).comp (h1.comp (Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))))
  have hA : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p.2 ≠ t p.1 := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 = t p.1} :=
      measurableSet_eq_fun measurable_snd (ht.comp measurable_fst)
    have h0 : ((volume : Measure ℝ).prod (volume : Measure ℝ)) {p : ℝ × ℝ | p.2 = t p.1} = 0 := by
      rw [Measure.measure_prod_null hm]
      refine Filter.Eventually.of_forall fun x => ?_
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = t p.1} = {t x} := by
        ext y; simp
      show volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = t p.1}) = 0
      rw [this]; simp
    rw [ae_iff]
    simpa using h0
  exact h2.quasiMeasurePreserving.ae hA

lemma extend (B : Set (ℝ × ℝ → ℝ)) (c : ℝ × ℝ) (I : Set ℝ) (hI : Omits B c I) :
    ∃ J, I ⊆ J ∧ Maximal (Omits B c) J := by
  refine zorn_subset_nonempty {I | Omits B c I} ?_ I hI
  intro C hC hch hne
  have key : ∀ a ∈ ⋃₀ C, ∀ b ∈ ⋃₀ C, ∃ K ∈ C, a ∈ K ∧ b ∈ K := by
    rintro a ⟨K, hK, ha⟩ b ⟨L, hL, hb⟩
    rcases hch.total hK hL with h | h
    · exact ⟨L, hL, h ha, hb⟩
    · exact ⟨K, hK, ha, h hb⟩
  refine ⟨⋃₀ C, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · obtain ⟨K, hK⟩ := hne
    obtain ⟨a, ha⟩ := (hC hK).1.1
    exact ⟨a, K, hK, ha⟩
  · intro F hF a ha b hb
    obtain ⟨K, hK, h1, h2⟩ := key a ha b hb
    exact ⟨K, hK, (hC hK).1.2 F hF a h1 b h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨K, hK, h⟩ := key _ h1 _ h2
    exact (hC hK).2 h

end OMA_Helpers

open MeasureTheory OMA.S_mo_311329 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_311329.main := by
  intro B hB hmeas hadd hmul hq
  refine ⟨fun c I h => extend B c I h, ?_⟩
  have hT : (⋃ n, S B n).Countable := Set.countable_iUnion (S_countable B hB)
  have hae : ∀ᵐ c : ℝ × ℝ, ∀ q : ℚ, ∀ t ∈ ⋃ n, S B n, c.2 ≠ t ((q : ℝ) * c.2 + c.1) := by
    rw [ae_all_iff]
    intro q
    rw [ae_ball_iff hT]
    intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ht
    exact ae_ne t (S_meas B hmeas n t hn) q
  filter_upwards [hae] with c hc
  have hom : ∀ q : ℚ, Omits B c (Gen B ((q : ℝ) * c.2 + c.1)) := by
    refine fun q => ⟨gen_submodel B _, fun h => ?_⟩
    obtain ⟨t, ht, e⟩ := gen_sub B _ _ h.2
    exact hc q t ht e
  have hpair : ∀ q r : ℚ, q ≠ r → ∀ I, IsSubmodel B I → Gen B ((q : ℝ) * c.2 + c.1) ⊆ I →
      Gen B ((r : ℝ) * c.2 + c.1) ⊆ I → c.1 ∈ I ∧ c.2 ∈ I := by
    intro q r hqr I hI h1 h2
    have a1 := h1 (self_mem_gen B _)
    have a2 := h2 (self_mem_gen B _)
    have cst : ∀ s : ℚ, (s : ℝ) ∈ I := fun s => hI.2 _ (hq s) _ a1 _ a1
    have add : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I := fun a ha b hb => hI.2 _ hadd a ha b hb
    have mul : ∀ a ∈ I, ∀ b ∈ I, a * b ∈ I := fun a ha b hb => hI.2 _ hmul a ha b hb
    have hne : (q : ℝ) - r ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hqr)
    have b2 : c.2 ∈ I := by
      have := mul _ (cst (q - r)⁻¹) _ (add _ a1 _ (mul _ (cst (-1)) _ a2))
      convert this using 1
      push_cast
      field_simp
      ring
    refine ⟨?_, b2⟩
    have := add _ a1 _ (mul _ (cst (-q)) _ b2)
    convert this using 1
    push_cast
    ring
  refine ⟨fun q => (q : ℝ) * c.2 + c.1, hom, hpair, ?_, ?_⟩
  · choose J hJ using fun q => extend B c _ (hom q)
    refine ⟨J, fun q r h => ?_, hJ⟩
    by_contra hne
    exact (hJ q).2.prop.2 (hpair q r hne _ (hJ q).2.prop.1 (hJ q).1 (h ▸ (hJ r).1))
  · rintro ⟨J, hJ, hmax⟩
    exact hJ.2 (hpair 0 1 (by norm_num) J hJ.1 (hmax _ (hom 0)) (hmax _ (hom 1)))

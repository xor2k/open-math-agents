import OMAStatements.S_arxiv_2211_11626

namespace OMA
namespace S_arxiv_2211_11626

open Submodule

private theorem pair_finrank {L M : Type*} [Field L] [AddCommGroup M] [Module L M]
    (u v : M) :
    Module.finrank L (span L ({u, v} : Set M)) = 2 ↔ LinearIndependent L ![u, v] := by
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.range_cons_cons_empty,
    Fintype.card_fin, Set.finrank, eq_comm]

private theorem binary_pair {M : Type*} [AddCommGroup M] [Module F M] {u v : M}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) : LinearIndependent F ![u, v] := by
  rw [LinearIndependent.pair_iff' hu]
  intro a
  have ha : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases ha a with rfl | rfl
  · simpa using hv.symm
  · simpa using huv

private theorem rank_pos {Q : Submodule F V} {v : V} (hv : v ∈ Q) (hv0 : v ≠ 0) :
    1 ≤ summandRank Q := by
  unfold summandRank
  rw [← finrank_span_singleton (K := E) hv0]
  exact finrank_mono (span_le.mpr (Set.singleton_subset_iff.mpr (subset_span hv)))

private theorem proj_rank_pair (p : (V × V) →ₗ[F] V) (u v : V × V) :
    summandRank ((span F ({u, v} : Set (V × V))).map p) =
      Module.finrank E (span E ({p u, p v} : Set V)) := by
  rw [summandRank, Submodule.map_span, span_span_of_tower, Set.image_pair]

private theorem proj_rank_pos {u v : V × V} {p : (V × V) →ₗ[F] V}
    (hp : LinearIndependent F ![p u, p v]) {W : Submodule F (V × V)}
    (hW : W ≤ span F ({u, v} : Set (V × V))) (hW0 : W ≠ ⊥) :
    1 ≤ summandRank (W.map p) := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  apply rank_pos (mem_map_of_mem hw)
  obtain ⟨a, b, hab⟩ := mem_span_pair.mp (hW hw)
  intro h
  have h' := congrArg p hab
  rw [map_add, map_smul, map_smul, h] at h'
  obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.mp hp a b h'
  exact hw0 (by simpa using hab.symm)

private theorem pair_of_projection {M N : Type*} [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] (p : M →ₗ[F] N) {u v : M}
    (h : LinearIndependent F ![p u, p v]) : LinearIndependent F ![u, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  exact h a b (by simpa using congrArg p hab)

private theorem independent_of_two_projections {u v : V × V}
    (h₁ : LinearIndependent F ![u.1, v.1]) (h₂ : LinearIndependent F ![u.2, v.2]) :
    sumIndependent (span F ({u, v} : Set (V × V))) := by
  have H := (pair_finrank u v).mpr (pair_of_projection (LinearMap.fst F V V) h₁)
  intro W hW
  by_cases hW0 : W = ⊥
  · subst W
    simp
  have hdim := finrank_mono hW
  have h₁' := proj_rank_pos (p := LinearMap.fst F V V) h₁ hW hW0
  have h₂' := proj_rank_pos (p := LinearMap.snd F V V) h₂ hW hW0
  omega

private theorem independent_of_one_projection {u v : V × V} (p q : (V × V) →ₗ[F] V)
    (h : LinearIndependent E ![p u, p v]) :
    ∀ W ≤ span F ({u, v} : Set (V × V)),
      Module.finrank F W ≤ summandRank (W.map p) + summandRank (W.map q) := by
  have hF : LinearIndependent F ![p u, p v] := h.restrict_scalars' F
  intro W hW
  rcases eq_or_lt_of_le hW with rfl | hlt
  · rw [(pair_finrank u v).mpr (pair_of_projection p hF), proj_rank_pair,
      (pair_finrank (p u) (p v)).mpr h]
    omega
  by_cases hW0 : W = ⊥
  · subst W
    simp
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hu := (pair_finrank u v).mpr (pair_of_projection p hF)
  have hp := proj_rank_pos hF hW hW0
  omega

private theorem independent_singleton {u : V × V} (hu : u ≠ 0) :
    sumIndependent (span F ({u} : Set (V × V))) := by
  intro W hW
  rcases eq_or_lt_of_le hW with rfl | hlt
  · rw [finrank_span_singleton hu]
    by_cases h : u.1 = 0
    · have hu₂ : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
      have hr := rank_pos (mem_map_of_mem (f := LinearMap.snd F V V)
        (subset_span (Set.mem_singleton u))) hu₂
      omega
    · have hr := rank_pos (mem_map_of_mem (f := LinearMap.fst F V V)
        (subset_span (Set.mem_singleton u))) h
      omega
  · have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_span_singleton hu] at hdim
    omega

private theorem image_rank_span {K : Type} [Field K] [Algebra F K]
    (g : (V × V) →ₗ[F] (Fin 4 → K)) (s : Set (V × V)) :
    imageRank K g (span F s) = Module.finrank K (span K (g '' s)) := by
  rw [imageRank, ← Submodule.map_coe, Submodule.map_span, span_span_of_tower]

-- adapted from `OMA.P309652.exists_moved` in proofs/mo-309652.lean
private theorem field_element : ∃ w : E, w ≠ 0 ∧ w ≠ 1 ∧ w * w = w + 1 := by
  classical
  have hc : Nat.card E = 4 := by
    rw [GaloisField.card 2 2 (by decide : 2 ≠ 0)]
    decide
  obtain ⟨w, hw0, hw1⟩ : ∃ w : E, w ≠ 0 ∧ w ≠ 1 := by
    by_contra! h
    have hs : Function.Surjective (fun b : Bool => if b then (1 : E) else 0) := by
      intro x
      by_cases hx : x = 0
      · exact ⟨false, hx.symm⟩
      · exact ⟨true, (h x hx).symm⟩
    have hcard := Nat.card_le_card_of_surjective _ hs
    simp [hc] at hcard
  let := Fintype.ofFinite E
  have hc' : Fintype.card E = 4 := by simpa [← Nat.card_eq_fintype_card] using hc
  have hcube : w ^ 3 = 1 := by
    simpa [hc'] using FiniteField.pow_card_sub_one_eq_one w hw0
  have hprod : (w - 1) * (w * w + w + 1) = 0 := by linear_combination hcube
  have hquad := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hw1)
  have htwo : (1 : E) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact CharP.cast_eq_zero E 2
  refine ⟨w, hw0, hw1, ?_⟩
  linear_combination hquad - (w + 1) * htwo

private noncomputable def side (b : Bool) : V →ₗ[F] (V × V) :=
  if b then LinearMap.inr F V V else LinearMap.inl F V V

private theorem side_pair (b : Bool) {u v : V} (h : LinearIndependent F ![u, v]) :
    LinearIndependent F ![side b u, side b v] := by
  cases b
  · exact pair_of_projection (LinearMap.fst F V V) h
  · exact pair_of_projection (LinearMap.snd F V V) h

private theorem scalar_pair {w : E} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    {v : V} (hv : v ≠ 0) : LinearIndependent F ![v, w • v] := by
  refine binary_pair hv (smul_ne_zero hw0 hv) ?_
  intro h
  exact hw1 (smul_left_injective E hv (by simpa using h.symm))

private theorem dependent_on_side (b : Bool) {w : E} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    {v : V} (hv : v ≠ 0) :
    ¬sumIndependent (span F ({side b v, side b (w • v)} : Set (V × V))) := by
  have hdim := (pair_finrank _ _).mpr (side_pair b (scalar_pair hw0 hw1 hv))
  have hrank : Module.finrank E (span E ({v, w • v} : Set V)) ≤ 1 := by
    rw [← finrank_span_singleton (K := E) hv]
    apply finrank_mono
    apply span_le.mpr
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    have hmem : v ∈ span E ({v} : Set V) := subset_span (Set.mem_singleton v)
    exact ⟨hmem, Submodule.smul_mem _ w hmem⟩
  intro h
  specialize h _ le_rfl
  rw [hdim, proj_rank_pair, proj_rank_pair] at h
  have hz : Module.finrank E (span E ({(0 : V), 0} : Set V)) = 0 := by
    rw [Set.pair_eq_singleton, span_zero_singleton, finrank_bot]
  cases b
  · change 2 ≤ Module.finrank E (span E ({v, w • v} : Set V)) +
      Module.finrank E (span E ({(0 : V), 0} : Set V)) at h
    omega
  · change 2 ≤ Module.finrank E (span E ({(0 : V), 0} : Set V)) +
      Module.finrank E (span E ({v, w • v} : Set V)) at h
    omega

private noncomputable def e₁ : V := (1, 0)
private noncomputable def e₂ : V := (0, 1)

private theorem coordinate_pair : LinearIndependent E ![e₁, e₂] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  exact ⟨by simpa [e₁, e₂] using congrArg Prod.fst h,
    by simpa [e₁, e₂] using congrArg Prod.snd h⟩

private theorem independent_on_side (b : Bool) :
    sumIndependent (span F ({side b e₁, side b e₂} : Set (V × V))) := by
  cases b
  · exact independent_of_one_projection (LinearMap.fst F V V) (LinearMap.snd F V V)
      coordinate_pair
  · intro W hW
    simpa only [Nat.add_comm] using
      independent_of_one_projection (LinearMap.snd F V V) (LinearMap.fst F V V)
        (u := side true e₁) (v := side true e₂) coordinate_pair W hW

private theorem pair_coefficients {L M : Type*} [Field L] [AddCommGroup M] [Module L M]
    {x y : M} (hxy : LinearIndependent L ![x, y]) {a b c d : L}
    (h : a • x + b • y = c • x + d • y) : a = c ∧ b = d := by
  have hz : (a - c) • x + (b - d) • y = 0 := by
    rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self]
  exact (LinearIndependent.pair_iff.mp hxy _ _ hz).imp sub_eq_zero.mp sub_eq_zero.mp

section Representation

variable {K : Type} [Field K] [Algebra F K]
variable (g : (V × V) →ₗ[F] (Fin 4 → K))
variable (hg : ∀ U, sumIndependent U ↔ imageRank K g U = Module.finrank F U)

include hg

private theorem representation_pair {u v : V × V} (h : LinearIndependent F ![u, v]) :
    sumIndependent (span F ({u, v} : Set (V × V))) ↔ LinearIndependent K ![g u, g v] := by
  rw [hg, image_rank_span, Set.image_pair, (pair_finrank u v).mpr h, pair_finrank]

private theorem representation_ne_zero {u : V × V} (hu : u ≠ 0) : g u ≠ 0 := by
  intro h
  have hr := (hg _).mp (independent_singleton hu)
  rw [image_rank_span, Set.image_singleton, h, span_zero_singleton, finrank_bot,
    finrank_span_singleton hu] at hr
  contradiction

private theorem scalar_on_side (b : Bool) {w : E} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    {v : V} (hv : v ≠ 0) :
    ∃ a : K, g (side b (w • v)) = a • g (side b v) := by
  have hv' : side b v ≠ 0 := by
    cases b <;> simpa [side] using hv
  have hd : ¬LinearIndependent K ![g (side b v), g (side b (w • v))] :=
    fun h => dependent_on_side b hw0 hw1 hv
      ((representation_pair g hg (side_pair b (scalar_pair hw0 hw1 hv))).mpr h)
  rw [LinearIndependent.pair_iff' (representation_ne_zero g hg hv'), not_forall] at hd
  obtain ⟨a, ha⟩ := hd
  exact ⟨a, (not_not.mp ha).symm⟩

/-- The dependent planes in one summand force the scalar of multiplication by (w)
to satisfy the same quadratic equation as (w). -/
private theorem root_on_side (b : Bool) {w : E} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (hw : w * w = w + 1) :
    ∃ a : K, a * a = a + 1 ∧ g (side b (w • e₁)) = a • g (side b e₁) := by
  let f := g.comp (side b)
  have hli : LinearIndependent K ![f e₁, f e₂] :=
    (representation_pair g hg (side_pair b
      (coordinate_pair.restrict_scalars' F))).mp
      (independent_on_side b)
  have hscalar {v : V} (hv : v ≠ 0) : ∃ a : K, f (w • v) = a • f v :=
    scalar_on_side g hg b hw0 hw1 hv
  obtain ⟨a, ha⟩ := hscalar (v := e₁) (by simp [e₁])
  obtain ⟨b', hb⟩ := hscalar (v := e₂) (by simp [e₂])
  obtain ⟨c, hc⟩ := hscalar (v := e₁ + e₂) (by simp [e₁, e₂, Prod.ext_iff])
  have hcoeff : a • f e₁ + b' • f e₂ = c • f e₁ + c • f e₂ := by
    simpa only [smul_add, map_add, ha, hb] using hc
  obtain ⟨hac, hbc⟩ := pair_coefficients hli hcoeff
  rw [hbc.trans hac.symm] at hb
  obtain ⟨d, hd⟩ := hscalar (v := e₁ + w • e₂) (by simp [e₁, e₂, Prod.ext_iff])
  have hmul : w • (e₁ + w • e₂) = w • e₁ + (w • e₂ + e₂) := by
    rw [smul_add, smul_smul, hw, add_smul, one_smul]
  have hcoeff' : a • f e₁ + (a + 1) • f e₂ = d • f e₁ + (d * a) • f e₂ := by
    simpa only [hmul, map_add, ha, hb, smul_add, smul_smul, add_smul, one_smul] using hd
  obtain ⟨had, hquad⟩ := pair_coefficients hli hcoeff'
  exact ⟨a, by simpa only [← had] using hquad.symm, ha⟩

/-- A plane with injective projections is independent in the sum, even when each
projection spans a line over the extension field. -/
private theorem mixed_plane {w t : E} (hw0 : w ≠ 0) (hw1 : w ≠ 1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) {a : K}
    (h₁ : g (side false (w • e₁)) = a • g (side false e₁))
    (h₂ : g (side true (t • e₁)) = a • g (side true e₁)) : False := by
  have he : e₁ ≠ 0 := by simp [e₁]
  have hl := scalar_pair hw0 hw1 he
  have hr := scalar_pair ht0 ht1 he
  let u : V × V := (e₁, e₁)
  let v : V × V := (w • e₁, t • e₁)
  have hbase : LinearIndependent F ![u, v] :=
    pair_of_projection (LinearMap.fst F V V) (u := u) (v := v) hl
  have hind : sumIndependent (span F ({u, v} : Set (V × V))) :=
    independent_of_two_projections (u := u) (v := v) hl hr
  have hli := (representation_pair g hg hbase).mp hind
  have hadd (x y : V) : g (x, y) = g (side false x) + g (side true y) := by
    rw [← map_add]
    simp [side]
  have hdep : g (w • e₁, t • e₁) = a • g (e₁, e₁) := by
    rw [hadd, h₁, h₂, ← smul_add, ← hadd]
  have hu : u ≠ 0 := by simp [u, he]
  exact (LinearIndependent.pair_iff' (representation_ne_zero g hg hu)).mp hli a hdep.symm

end Representation

end S_arxiv_2211_11626
end OMA

open OMA.S_arxiv_2211_11626 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_11626.main := by
  intro K _ _ _ h
  obtain ⟨g, hg⟩ := h
  obtain ⟨w, hw0, hw1, hw⟩ := field_element
  obtain ⟨a, ha, hleft⟩ := root_on_side g hg false hw0 hw1 hw
  obtain ⟨b, hb, hright⟩ := root_on_side g hg true hw0 hw1 hw
  have hfactor : (b - a) * (b + a - 1) = 0 := by linear_combination hb - ha
  rcases mul_eq_zero.mp hfactor with heq | hconj
  · rw [sub_eq_zero.mp heq] at hright
    exact mixed_plane g hg hw0 hw1 hw0 hw1 hleft hright
  · have htwoK : (1 : K) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap F K) (show (1 : F) + 1 = 0 by decide)
    have htwoE : (1 : E) + 1 = 0 := by
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap F E) (show (1 : F) + 1 = 0 by decide)
    have hsum : b + 1 = a := by linear_combination hconj + (1 - a) * htwoK
    have hconj0 : w + 1 ≠ 0 := by
      intro h
      apply hw1
      linear_combination h - htwoE
    have hconj1 : w + 1 ≠ 1 := fun h => hw0 (add_right_cancel (h.trans (zero_add 1).symm))
    apply mixed_plane g hg hw0 hw1 hconj0 hconj1 hleft
    calc
      g (side true ((w + 1) • e₁)) =
          b • g (side true e₁) + g (side true e₁) := by
        rw [add_smul, one_smul, map_add, map_add, hright]
      _ = (b + 1) • g (side true e₁) := by rw [add_smul, one_smul]
      _ = a • g (side true e₁) := by rw [hsum]

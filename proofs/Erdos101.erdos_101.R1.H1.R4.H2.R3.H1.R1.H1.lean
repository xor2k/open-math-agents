import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
open EuclideanGeometry
open scoped EuclideanGeometry BigOperators

namespace Erdos101Coloring

lemma sum_filter_const {X : Type*} (T : Finset X) (P : X → Prop)
    [DecidablePred P] (r : ℝ) :
    (∑ x ∈ T, (if P x then r else 0)) = ((T.filter P).card : ℝ) * r := by
  rw [← Finset.sum_filter P (fun _ => r), Finset.sum_const, nsmul_eq_mul]

lemma color_count {X : Type*} [Fintype X] [DecidableEq X]
    (x : Fin 4 → X) (hx : Function.Injective x) (P : (X → Fin 4) → Prop)
    [DecidablePred P] (hP : ∀ g, (∀ i, g (x i) = i) → P g) :
    (Fintype.card (X → Fin 4) : ℝ) / 256 ≤
      ∑ g : X → Fin 4, (if P g then (1 : ℝ) else 0) := by
  classical
  let G : Finset (X → Fin 4) := Finset.univ.filter P
  let paint (g : X → Fin 4) (y : X) : Fin 4 :=
    if h : ∃ i : Fin 4, x i = y then Classical.choose h else g y
  have hpaint (g : X → Fin 4) (i : Fin 4) : paint g (x i) = i := by
    have hi : ∃ j : Fin 4, x j = x i := ⟨i, rfl⟩
    simp only [paint, dif_pos hi]
    exact hx (Classical.choose_spec hi)
  have hpaintG (g : X → Fin 4) : paint g ∈ G := by
    change paint g ∈ Finset.univ.filter P
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP (paint g) (hpaint g)⟩
  let encode (g : X → Fin 4) : ↥G × (Fin 4 → Fin 4) :=
    (⟨paint g, hpaintG g⟩, fun i => g (x i))
  have hencode : Function.Injective encode := by
    intro g g' hg
    funext y
    by_cases hy : ∃ i : Fin 4, x i = y
    · obtain ⟨i, rfl⟩ := hy
      exact congrArg (fun z : ↥G × (Fin 4 → Fin 4) => z.2 i) hg
    · have he := congrArg (fun z : ↥G × (Fin 4 → Fin 4) => z.1.val y) hg
      change paint g y = paint g' y at he
      simpa only [paint, dif_neg hy] using he
  have hfour : Fintype.card (Fin 4 → Fin 4) = 256 := by
    norm_num [Fintype.card_fun, Fintype.card_fin]
  have hcard : Fintype.card (X → Fin 4) ≤ G.card * 256 := by
    simpa only [Fintype.card_prod, Fintype.card_coe, hfour] using
      Fintype.card_le_of_injective encode hencode
  have hcardR : (Fintype.card (X → Fin 4) : ℝ) ≤ (G.card : ℝ) * 256 := by
    exact_mod_cast hcard
  calc
    _ ≤ (G.card : ℝ) := (div_le_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr hcardR
    _ = _ := by
      simpa only [G, mul_one] using
        (sum_filter_const (Finset.univ : Finset (X → Fin 4)) P 1).symm

lemma line_data {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ a : ℝ², a ∈ S ∧ ∃ b : ℝ², b ∈ S ∧ ∃ _ : a ≠ b, line[ℝ, a, b] = L) ∧
      ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := by
  exact hL

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p : ℝ²}
    (hpS : p ∈ S) (hpL : p ∈ L) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ x : Fin 4 → ↥S, Function.Injective x ∧ (x 0 : ℝ²) = p ∧
      ∀ i, (x i : ℝ²) ∈ L := by
  classical
  let T := S.filter (fun z => z ∈ L)
  have hcoe : (T : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    apply Set.ext
    intro z
    change z ∈ S.filter (fun y => y ∈ L) ↔ z ∈ L ∧ z ∈ S
    rw [Finset.mem_filter, and_comm]
  have hT : T.card = 4 := by
    calc
      T.card = (T : Set ℝ²).ncard := (Set.ncard_coe_finset T).symm
      _ = ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard := congrArg Set.ncard hcoe
      _ = 4 := (line_data hL).2
  let e : Fin 4 ≃ ↥T := (Finset.equivFinOfCardEq hT).symm
  let pT : ↥T := ⟨p, Finset.mem_filter.mpr ⟨hpS, hpL⟩⟩
  let e' : Fin 4 ≃ ↥T := e.trans (Equiv.swap (e 0) pT)
  have he : e' 0 = pT := Equiv.swap_apply_left (e 0) pT
  have hmem (i : Fin 4) : (e' i).val ∈ S ∧ (e' i).val ∈ L :=
    Finset.mem_filter.mp (e' i).property
  let x (i : Fin 4) : ↥S := ⟨(e' i).val, (hmem i).1⟩
  refine ⟨x, ?_, ?_, fun i => (hmem i).2⟩
  · intro i j hij
    apply e'.injective
    apply Subtype.ext
    exact congrArg (fun z : ↥S => z.val) hij
  · exact congrArg (fun z : ↥T => z.val) he

lemma eq_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  obtain ⟨a, ha, b, hb, hab, he⟩ := (line_data hL).1
  rw [← he] at hp hq ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

end Erdos101Coloring

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H1 := by
  classical
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1.H1
  intro η hη
  let κ : ℝ := η ^ 2 / 512
  have hκ : 0 < κ := div_pos (pow_pos hη _) (by norm_num)
  refine ⟨κ, hκ, ?_⟩
  intro S W hWS hW hlines
  by_cases hS : S = ∅
  · subst S
    refine ⟨fun _ => 0, ∅, Finset.empty_subset W, ?_, ?_⟩
    · simp
    · simp
  let n : ℝ := S.card
  have hn : 0 < n := by
    have hc : 0 < S.card := Nat.pos_of_ne_zero (fun he => hS (Finset.card_eq_zero.mp he))
    change 0 < (S.card : ℝ)
    exact_mod_cast hc
  have hWle : (W.card : ℝ) ≤ n := by
    change (W.card : ℝ) ≤ (S.card : ℝ)
    exact_mod_cast Finset.card_le_card hWS
  have hthreshold : 0 < κ * n := mul_pos hκ hn
  have hAdata : ∀ p : ↥W, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      η * n ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p.val ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun p => hlines p.val p.property
  choose A hAc hAl using hAdata
  have hX : ∀ (p : ↥W) (L : ↥(A p)),
      ∃ x : Fin 4 → ↥S, Function.Injective x ∧ (x 0 : ℝ²) = p.val ∧
        ∀ i, (x i : ℝ²) ∈ L.val := by
    intro p L
    exact Erdos101Coloring.four_points (hWS p.property)
      (hAl p L.val L.property).1 (hAl p L.val L.property).2
  choose x hx hx0 hxL using hX
  have hspan (p : ↥W) (L : ↥(A p)) :
      line[ℝ, p.val, (x p L 1 : ℝ²)] = L.val := by
    refine Erdos101Coloring.eq_line (hAl p L.val L.property).2
      (hAl p L.val L.property).1 (hxL p L 1) ?_
    intro hpq
    have he : x p L 0 = x p L 1 := Subtype.ext ((hx0 p L).trans hpq)
    exact (by decide : (0 : Fin 4) ≠ 1) (hx p L he)
  let Successful (g : ↥S → Fin 4) (p : ↥W) (L : ↥(A p)) : Prop :=
    ∀ i : Fin 4, g (x p L i) = i
  let G (g : ↥S → Fin 4) (p : ↥W) : Finset (↥(A p)) :=
    Finset.univ.filter (Successful g p)
  let degree (g : ↥S → Fin 4) (p : ↥W) : ℝ := (G g p).card
  let score (g : ↥S → Fin 4) : ℝ := ∑ p : ↥W, degree g p
  let m : ℝ := Fintype.card (↥S → Fin 4)
  have hm : 0 < m := by
    letI : Nonempty (↥S → Fin 4) := ⟨fun _ => 0⟩
    change 0 < (Fintype.card (↥S → Fin 4) : ℝ)
    exact_mod_cast Fintype.card_pos (α := ↥S → Fin 4)
  have hm256 : 0 ≤ m / 256 := div_nonneg hm.le (by norm_num)
  have hmass (p : ↥W) : (η * n) * (m / 256) ≤ ∑ g : ↥S → Fin 4, degree g p := by
    calc
      _ ≤ ((A p).card : ℝ) * (m / 256) := mul_le_mul_of_nonneg_right (hAc p) hm256
      _ = ∑ L : ↥(A p), m / 256 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ ∑ L : ↥(A p), ∑ g : ↥S → Fin 4, (if Successful g p L then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro L _
        exact Erdos101Coloring.color_count (x p L) (hx p L) (fun g => Successful g p L)
          (fun _ hg => hg)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro g _
        simpa only [degree, G, mul_one] using
          Erdos101Coloring.sum_filter_const (Finset.univ : Finset (↥(A p))) (Successful g p) 1
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image (Finset.univ : Finset (↥S → Fin 4))
    score ⟨fun _ => 0, Finset.mem_univ _⟩
  have hlower : (η * n) * ((η * n) * (m / 256)) ≤ m * score g := by
    calc
      _ ≤ (W.card : ℝ) * ((η * n) * (m / 256)) :=
        mul_le_mul_of_nonneg_right hW (mul_nonneg (mul_nonneg hη.le hn.le) hm256)
      _ = ∑ p : ↥W, (η * n) * (m / 256) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ ∑ p : ↥W, ∑ g' : ↥S → Fin 4, degree g' p :=
        Finset.sum_le_sum (fun p _ => hmass p)
      _ = ∑ g' : ↥S → Fin 4, score g' := by
        unfold score
        rw [Finset.sum_comm]
      _ ≤ ∑ _ : ↥S → Fin 4, score g := Finset.sum_le_sum hg
      _ = m * score g := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hlower' : (κ * n) * n + (κ * n) * n ≤ score g := by
    have hc : ((κ * n) * n + (κ * n) * n) * m ≤ score g * m := by
      calc
        _ = (η * n) * ((η * n) * (m / 256)) := by
          dsimp only [κ]
          ring
        _ ≤ m * score g := hlower
        _ = _ := mul_comm _ _
    exact le_of_not_gt (fun h => (not_lt_of_ge hc) (mul_lt_mul_of_pos_right h hm))
  let f (z : ℝ²) : Fin 4 := if hz : z ∈ S then g ⟨z, hz⟩ else 0
  have hf (z : ↥S) : f z.val = g z := by
    simp only [f, dif_pos z.property]
  let neigh (p : ℝ²) : Finset ℝ² :=
    S.filter fun q => f q = 1 ∧
      (∃ r ∈ S, f r = 2 ∧ r ∈ line[ℝ, p, q]) ∧
      (∃ s ∈ S, f s = 3 ∧ s ∈ line[ℝ, p, q])
  have hneighbor (p : ↥W) : degree g p ≤ ((neigh p.val).card : ℝ) := by
    have hc : (G g p).card ≤ (neigh p.val).card := by
      apply Finset.card_le_card_of_injOn (fun L : ↥(A p) => (x p L 1 : ℝ²))
      · intro L hL
        have hgood : Successful g p L :=
          (Finset.mem_filter.mp (show L ∈ G g p from hL)).2
        change (x p L 1 : ℝ²) ∈ neigh p.val
        dsimp only [neigh]
        apply Finset.mem_filter.mpr
        refine ⟨(x p L 1).property, (hf (x p L 1)).trans (hgood 1), ?_, ?_⟩
        · refine ⟨(x p L 2 : ℝ²), (x p L 2).property, (hf (x p L 2)).trans (hgood 2), ?_⟩
          rw [hspan p L]
          exact hxL p L 2
        · refine ⟨(x p L 3 : ℝ²), (x p L 3).property, (hf (x p L 3)).trans (hgood 3), ?_⟩
          rw [hspan p L]
          exact hxL p L 3
      · intro L _ L' _ he
        change (x p L 1 : ℝ²) = (x p L' 1 : ℝ²) at he
        apply Subtype.ext
        calc
          L.val = line[ℝ, p.val, (x p L 1 : ℝ²)] := (hspan p L).symm
          _ = line[ℝ, p.val, (x p L' 1 : ℝ²)] := by rw [he]
          _ = L'.val := hspan p L'
    change ((G g p).card : ℝ) ≤ ((neigh p.val).card : ℝ)
    exact_mod_cast hc
  have hdegree (p : ↥W) : degree g p ≤ n := by
    apply (hneighbor p).trans
    have hc : (neigh p.val).card ≤ S.card := Finset.card_filter_le S _
    change ((neigh p.val).card : ℝ) ≤ (S.card : ℝ)
    exact_mod_cast hc
  let P (p : ↥W) : Prop := κ * n ≤ degree g p
  let V : Finset (↥W) := Finset.univ.filter P
  have hupper : score g ≤ (V.card : ℝ) * n + (κ * n) * n := by
    calc
      score g ≤ ∑ p : ↥W, ((if P p then n else 0) + κ * n) := by
        unfold score
        apply Finset.sum_le_sum
        intro p _
        by_cases hp : P p
        · rw [if_pos hp]
          exact (hdegree p).trans (le_add_of_nonneg_right hthreshold.le)
        · rw [if_neg hp, zero_add]
          exact (lt_of_not_ge (show ¬ κ * n ≤ degree g p from hp)).le
      _ = (V.card : ℝ) * n + (W.card : ℝ) * (κ * n) := by
        rw [Finset.sum_add_distrib,
          Erdos101Coloring.sum_filter_const (Finset.univ : Finset (↥W)) P n,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ (V.card : ℝ) * n + n * (κ * n) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hWle hthreshold.le)
      _ = _ := by rw [mul_comm n (κ * n)]
  have hVcard : κ * n ≤ (V.card : ℝ) := by
    have hc : (κ * n) * n ≤ (V.card : ℝ) * n :=
      le_of_add_le_add_right (hlower'.trans hupper)
    exact le_of_not_gt (fun h => (not_lt_of_ge hc) (mul_lt_mul_of_pos_right h hn))
  let valEmbedding : ↥W ↪ ℝ² := ⟨Subtype.val, fun _ _ h => Subtype.ext h⟩
  let U := V.map valEmbedding
  have hUcard : U.card = V.card := by
    simp only [U, Finset.card_map]
  have hU {z : ℝ²} (hz : z ∈ U) : ∃ p ∈ V, p.val = z :=
    Finset.mem_map.mp (show z ∈ V.map valEmbedding from hz)
  refine ⟨f, U, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := hU hz
    exact p.property
  · change κ * n ≤ (U.card : ℝ)
    rw [hUcard]
    exact hVcard
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := hU hz
    have hp' : κ * n ≤ degree g p :=
      (Finset.mem_filter.mp (show p ∈ Finset.univ.filter P from hp)).2
    have hpos : (0 : ℝ) < ((G g p).card : ℝ) := hthreshold.trans_le hp'
    have hposNat : 0 < (G g p).card := by exact_mod_cast hpos
    obtain ⟨L, hL⟩ := Finset.card_pos.mp hposNat
    have hgood : Successful g p L :=
      (Finset.mem_filter.mp (show L ∈ Finset.univ.filter (Successful g p) from hL)).2
    constructor
    · calc
        f p.val = f (x p L 0 : ℝ²) := congrArg f (hx0 p L).symm
        _ = g (x p L 0) := hf (x p L 0)
        _ = 0 := hgood 0
    · change κ * n ≤ ((neigh p.val).card : ℝ)
      exact hp'.trans (hneighbor p)

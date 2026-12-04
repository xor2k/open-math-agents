import OMAStatements.S_mo_492338

open OMA.S_mo_492338
open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace Mo492338
noncomputable def cut {n : ℕ} (g : Fin n → Fin n → ℝ) (A B : Finset (Fin n)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ B, g i j

lemma cut_swap {n : ℕ} (g : Fin n → Fin n → ℝ) (A B : Finset (Fin n)) :
    cut (fun i j => g j i) B A = cut g A B := Finset.sum_comm

lemma trim {n : ℕ} {d : ℝ} (hn : 0 < (n : ℝ)) (hd : 0 < d)
    (g : Fin n → Fin n → ℝ)
    (H : ∀ A B, |cut g A B| ≤ d^2 * (n:ℝ)^2) :
    ∃ G : Finset (Fin n), (n:ℝ) - 2*d*n ≤ G.card ∧
      ∀ i ∈ G, |∑ j : Fin n, g i j| ≤ d*n := by
  classical
  let r (i : Fin n) := ∑ j : Fin n, g i j
  let P := univ.filter (fun i => d*n < r i)
  let M := univ.filter (fun i => r i < - (d*n))
  have bound (S : Finset (Fin n)) (s : ℝ) (hs : s = 1 ∨ s = -1)
      (hS : ∀ i ∈ S, d*n ≤ s*r i) : (S.card:ℝ) ≤ d*n := by
    have h := Finset.sum_le_sum hS
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h
    have h' := H S univ
    change |∑ i ∈ S, r i| ≤ _ at h'
    rcases hs with rfl | rfl
    · simp only [one_mul] at h
      exact le_of_mul_le_mul_right (show (S.card:ℝ)*(d*n) ≤ (d*n)*(d*n) by
        calc
          _ ≤ ∑ i ∈ S, r i := h
          _ ≤ |∑ i ∈ S, r i| := le_abs_self _
          _ ≤ _ := by convert h' using 1 <;> ring) (by positivity)
    · simp only [neg_one_mul] at h
      exact le_of_mul_le_mul_right (show (S.card:ℝ)*(d*n) ≤ (d*n)*(d*n) by
        calc
          _ ≤ -(∑ i ∈ S, r i) := h
          _ ≤ |∑ i ∈ S, r i| := neg_le_abs _
          _ ≤ _ := by convert h' using 1 <;> ring) (by positivity)
  have hp := bound P 1 (Or.inl rfl) (by
    intro i hi
    simpa using (mem_filter.mp hi).2.le)
  have hm := bound M (-1) (Or.inr rfl) (by
    intro i hi
    have hh := (mem_filter.mp hi).2
    change r i < -(d*n) at hh
    linarith)
  refine ⟨univ \ (P ∪ M), ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_card (subset_univ (P ∪ M)))]
    have hu : ((P ∪ M).card:ℝ) ≤ (P.card:ℝ) + M.card := by
      exact_mod_cast card_union_le P M
    linarith
  · intro i hi
    rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hi
    exact abs_le.mpr ⟨le_of_not_gt (fun h => hi.2.2 (mem_filter.mpr ⟨mem_univ _, h⟩)),
      le_of_not_gt (fun h => hi.2.1 (mem_filter.mpr ⟨mem_univ _, h⟩))⟩

lemma cut_short {n : ℕ} {d : ℝ} (g : Fin n → Fin n → ℝ)
    (hg : ∀ i j, |g i j| ≤ 1) (A B : Finset (Fin n))
    (hA : ∀ i ∈ A, |∑ j : Fin n, g i j| ≤ d*n)
    (hB : (n:ℝ) - 3*d*n ≤ B.card) :
    |cut g A B| ≤ (A.card:ℝ) * (4*d*n) := by
  classical
  unfold cut
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  have hh := Finset.sum_sdiff (f := g i) (subset_univ B)
  have hb : ((Finset.univ \ B).card:ℝ) ≤ 3*d*n := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_card (subset_univ B))]
    linarith
  have hc : |∑ j ∈ univ \ B, g i j| ≤ ((Finset.univ \ B).card:ℝ) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using (Finset.sum_le_sum (s := univ \ B) (fun j _ => hg i j))
  rw [show (∑ j ∈ B, g i j) = (∑ j : Fin n, g i j) - ∑ j ∈ univ \ B, g i j by linarith]
  have ht := abs_sub (∑ j : Fin n, g i j) (∑ j ∈ univ \ B, g i j)
  linarith [hA i hi]

noncomputable def entry {n : ℕ} (F : Finset (Edge n)) (p : ℝ) (e : Edge n) : ℝ :=
  (if e ∈ F then 1 else 0) - p

lemma entry_sum {n : ℕ} (F : Finset (Edge n)) (p : ℝ) (S : Finset (Edge n)) :
    ∑ e ∈ S, entry F p e = ((F ∩ S).card:ℝ) - p * S.card := by
  classical
  have hh : S.filter (fun e => e ∈ F) = F ∩ S := by ext; simp [and_comm]
  simp only [entry, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hh]
  ring

lemma cut_density {n : ℕ} (F : Finset (Edge n)) (p : ℝ) (A B : Finset (Fin n)) :
    cut (fun i j => entry F p (i,j)) A B =
      (density F A B - p) * ((A.card:ℝ)*B.card) := by
  rw [cut, ← Finset.sum_product]
  rw [entry_sum, card_product, Nat.cast_mul]
  by_cases h : (A.card:ℝ)*(B.card:ℝ) = 0
  · have hh : (A ×ˢ B).card = 0 := by
      exact_mod_cast (show ((A ×ˢ B).card:ℝ) = 0 by simpa using h)
    simp [Finset.card_eq_zero.mp hh, h]
  · unfold density
    have ha : (A.card:ℝ) ≠ 0 := fun hh => h (by simp [hh])
    have hb : (B.card:ℝ) ≠ 0 := fun hh => h (by simp [hh])
    field_simp
    <;> ring

set_option maxHeartbeats 1000000 in
lemma cut_good {n m : ℕ} (hn : 0 < n) (hm : 4*m ≤ n)
    (F : Finset (Edge n)) {ε p : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hp : 0 < p) (hp₁ : p ≤ 1)
    (H : ∀ A B, |cut (fun i j => entry F p (i,j)) A B| ≤ (ε*p/100)^2*(n:ℝ)^2) :
    ¬ everywhereBad F m ε := by
  classical
  let d := ε*p/100
  let g (i j : Fin n) := entry F p (i,j)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1/100 := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right he₁ hp.le]
  have hg (i j) : |g i j| ≤ 1 := by
    dsimp [g, entry]
    split <;> apply abs_le.mpr <;> constructor <;> linarith
  obtain ⟨G, hG, hGr⟩ := trim hnR hd g H
  obtain ⟨J, hJ, hJr⟩ := trim hnR hd (fun i j => g j i) (by
    intro A B; rw [cut_swap]; exact H B A)
  let k := min G.card J.card
  have hk : (n:ℝ)-2*d*n ≤ (k:ℝ) := by
    dsimp [k]; exact_mod_cast (show (n:ℝ)-2*d*n ≤ (min (G.card:ℝ) (J.card:ℝ)) from le_min hG hJ)
  obtain ⟨X,hX,hXk⟩ := exists_subset_card_eq (min_le_left G.card J.card)
  obtain ⟨Y,hY,hYk⟩ := exists_subset_card_eq (min_le_right G.card J.card)
  change X.card = k at hXk
  change Y.card = k at hYk
  have hdn : d*(n:ℝ) ≤ n/100 := by nlinarith [mul_le_mul_of_nonneg_right hd₁ hnR.le]
  have hk' : (n:ℝ)*9/10 ≤ k := by linarith
  have hclose (A B : Finset (Fin n)) (hA : A ⊆ X) (hB : B ⊆ Y)
      (ha : 0 < (A.card:ℝ)) (hb : 0 < (B.card:ℝ))
      (hs : (k:ℝ) ≤ A.card + (B.card:ℝ)) :
      |density F A B - p| ≤ 10*d := by
    have aux : |cut g A B| ≤ (10*d)*((A.card:ℝ)*B.card) := by
      by_cases hsmall : (A.card:ℝ) ≤ d*n
      · have hb' : (n:ℝ)-3*d*n ≤ B.card := by linarith
        have hshort := cut_short g hg A B (fun i hi => hGr i (hX (hA hi))) hb'
        have hh : 4*d*(n:ℝ) ≤ 10*d*B.card := by
          have : (n:ℝ)/2 ≤ B.card := by linarith
          nlinarith [mul_le_mul_of_nonneg_left this hd.le]
        exact hshort.trans (by nlinarith [mul_le_mul_of_nonneg_left hh ha.le])
      by_cases hsmallB : (B.card:ℝ) ≤ d*n
      · have ha' : (n:ℝ)-3*d*n ≤ A.card := by linarith
        have hshort := cut_short (fun i j => g j i) (fun i j => hg j i) B A
          (fun i hi => hJr i (hY (hB hi))) ha'
        rw [cut_swap] at hshort
        have hh : 4*d*(n:ℝ) ≤ 10*d*A.card := by
          have : (n:ℝ)/2 ≤ A.card := by linarith
          nlinarith [mul_le_mul_of_nonneg_left this hd.le]
        exact hshort.trans (by nlinarith [mul_le_mul_of_nonneg_left hh hb.le])
      have hprod : d*(n:ℝ)*((n:ℝ)/4) ≤ (A.card:ℝ)*B.card := by
        by_cases hh : (n:ℝ)/4 ≤ A.card
        · nlinarith [mul_le_mul hh (le_of_not_ge hsmallB) (by positivity : 0 ≤ d*(n:ℝ)) ha.le]
        · have hb4 : (n:ℝ)/4 ≤ B.card := by linarith
          exact mul_le_mul (le_of_not_ge hsmall) hb4 (by positivity) (by positivity)
      have H' : |cut g A B| ≤ d^2*(n:ℝ)^2 := H A B
      exact H'.trans (by nlinarith [mul_le_mul_of_nonneg_left hprod hd.le,
        show 0 ≤ d^2*(n:ℝ)^2 by positivity])
    change |cut (fun i j => entry F p (i,j)) A B| ≤ _ at aux
    rw [cut_density, abs_mul, abs_of_pos (mul_pos ha hb)] at aux
    exact le_of_mul_le_mul_right aux (mul_pos ha hb)
  have hkpos : 0 < (k:ℝ) := by linarith
  have hxy := hclose X Y (Finset.Subset.rfl) (Finset.Subset.rfl) (by rw [hXk]; exact hkpos)
    (by rw [hYk]; exact hkpos) (by rw [hXk,hYk]; linarith)
  have hglob := H univ univ
  rw [cut_density, abs_mul, card_univ, Fintype.card_fin, abs_of_pos (mul_pos hnR hnR)] at hglob
  have hglobal : |density F univ univ - p| ≤ d^2 :=
    by
      apply le_of_mul_le_mul_right _ (mul_pos hnR hnR)
      simpa only [d, pow_two] using hglob
  have hdt : 10*d ≤ p/10 := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right he₁ hp.le]
  have hgup : density F univ univ ≤ 2*p := by
    have hdd : d^2 ≤ d := by nlinarith [mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith) hd.le]
    linarith [(abs_le.mp hglobal).2]
  have hmr : 4*(m:ℝ) ≤ n := by exact_mod_cast hm
  have hth : density F univ univ * ((m:ℝ)/n) ≤ density F X Y := by
    have hfrac : (m:ℝ)/n ≤ 1/4 := (div_le_iff₀ hnR).2 (by linarith)
    have hmul := mul_le_mul hgup hfrac (by positivity : 0 ≤ (m:ℝ)/n) (by positivity : 0 ≤ 2*p)
    linarith [(abs_le.mp hxy).1]
  intro bad
  apply bad k (by exact_mod_cast (show (m:ℝ) ≤ k by linarith))
    (by simpa [hXk] using Finset.card_le_card (subset_univ X)) X Y hXk hYk hth
  intro α hα hα₁ A hA B hB ha hb
  rw [hXk] at ha
  rw [hYk] at hb
  have hab := hclose A B hA hB (by rw [ha]; exact mul_pos hα hkpos)
    (by rw [hb]; exact mul_pos (sub_pos.mpr hα₁) hkpos) (by rw [ha,hb]; ring_nf; linarith)
  have herr : 20*d < ε*density F X Y := by
    have hlo : p*9/10 ≤ density F X Y := by linarith [(abs_le.mp hxy).1]
    have hmul := mul_le_mul_of_nonneg_left hlo he.le
    dsimp [d]
    nlinarith [mul_pos he hp]
  constructor <;> nlinarith [(abs_le.mp hxy).1, (abs_le.mp hxy).2,
    (abs_le.mp hab).1, (abs_le.mp hab).2]
lemma concentration {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < (n:ℝ))
    (E : Edge n → Set Ω) (hE : ∀ e, MeasurableSet (E e))
    (hi : iIndepSet E μ) (p : ℝ) (hp : ∀ e, μ.real (E e) = p)
    (S : Finset (Edge n)) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | d^2*(n:ℝ)^2 < |∑ e ∈ S, entry (sampleGraph E ω) p e|} ≤
      2 * Real.exp (-2*d^4*(n:ℝ)^2) := by
  classical
  let Z (e : Edge n) : Ω → ℝ := (E e).indicator (fun _ => 1)
  have hz (e : Edge n) : Measurable (Z e) := measurable_const.indicator (hE e)
  have hzmean (e : Edge n) : ∫ ω, Z e ω ∂μ = p := by
    simp [Z, integral_indicator (hE e), setIntegral_const, hp]
  have hsub (e : Edge n) :
      HasSubgaussianMGF (fun ω => Z e ω - p) (1/4) μ := by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (hz e).aemeasurable
      (Filter.Eventually.of_forall (fun ω => show Z e ω ∈ Set.Icc (0:ℝ) 1 by
        by_cases H : ω ∈ E e <;> simp [Z, Set.indicator, H]))
    rw [hzmean e] at h
    convert h using 1 <;> norm_num
  have hind : iIndepFun (fun e ω => Z e ω - p) μ :=
    (hi.iIndepFun_indicator (β := ℝ)).comp (fun _ x => x-p) (fun _ => measurable_id.sub_const _)
  let W (ω : Ω) : ℝ := ∑ e ∈ S, (Z e ω - p)
  have hW : HasSubgaussianMGF W (∑ e ∈ S, (1/4:ℝ≥0)) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hind (s := S) (fun e _ => hsub e)
  have hentry (ω : Ω) (e : Edge n) : entry (sampleGraph E ω) p e = Z e ω - p := by
    simp [entry, sampleGraph, Z, Set.indicator]
  simp only [hentry]
  change μ.real {ω | _ < |W ω|} ≤ _
  by_cases hs : S = ∅
  · have hh : {ω | d^2*(n:ℝ)^2 < |W ω|} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      simp [W, hs, not_lt.mpr (show 0 ≤ d^2*(n:ℝ)^2 by positivity)]
    rw [hh, measureReal_empty]
    positivity
  have hsp : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  let a := d^2*(n:ℝ)^2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let b := Real.exp (-2*d^4*(n:ℝ)^2)
  have hcard : (S.card:ℝ) ≤ (n:ℝ)^2 := by
    have hh := Finset.card_le_card (subset_univ S)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two] at hh
    exact_mod_cast hh
  have hex : Real.exp (-a^2 / (2 * ↑(∑ e ∈ S, (1/4:ℝ≥0)))) ≤ b := by
    apply Real.exp_le_exp.mpr
    push_cast
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left hcard (show 0 ≤ d^4*(n:ℝ)^2 by positivity)
    dsimp [a]
    nlinarith
  calc
    _ ≤ μ.real ({ω | a ≤ W ω} ∪ {ω | a ≤ (-W) ω}) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro ω hω
      change a < |W ω| at hω
      change a ≤ W ω ∨ a ≤ -W ω
      rcases le_total 0 (W ω) with h | h
      · rw [abs_of_nonneg h] at hω
        exact Or.inl hω.le
      · rw [abs_of_nonpos h] at hω
        exact Or.inr hω.le
    _ ≤ _ := (measureReal_union_le _ _).trans (by
      have h₁ := (hW.measure_ge_le ha).trans hex
      have h₂ := (hW.neg.measure_ge_le ha).trans hex
      change _ ≤ 2*b
      linarith)

lemma upper : independentUpper := by
  classical
  intro Ω _ μ _ n m hn hm E hE hi ε p he he₁ hp hp₁ hprob
  let d := ε*p/100
  have hd : 0 < d := by dsimp [d]; positivity
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let V (AB : Finset (Fin n) × Finset (Fin n)) : Set Ω :=
    {ω | d^2*(n:ℝ)^2 < |cut (fun i j => entry (sampleGraph E ω) p (i,j)) AB.1 AB.2|}
  have hV (AB : Finset (Fin n) × Finset (Fin n)) :
      μ.real (V AB) ≤ 2 * Real.exp (-2*d^4*(n:ℝ)^2) := by
    dsimp [V, cut]
    simpa only [Finset.sum_product] using concentration μ hnR E hE hi p hprob (AB.1 ×ˢ AB.2) hd
  calc
    _ ≤ μ.real (⋃ AB, V AB) := by
      refine measureReal_mono ?_ (measure_ne_top μ _)
      intro ω hω
      by_contra hb
      exact cut_good hn hm _ he he₁ hp hp₁ (fun A B =>
        le_of_not_gt (fun h => hb (Set.mem_iUnion.mpr ⟨(A,B), h⟩))) hω
    _ ≤ ∑ AB, μ.real (V AB) := measureReal_iUnion_fintype_le V
    _ ≤ ∑ _AB : Finset (Fin n) × Finset (Fin n), 2 * Real.exp (-2*d^4*(n:ℝ)^2) :=
      Finset.sum_le_sum (fun AB _ => hV AB)
    _ = _ := by
      unfold tailBound
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_finset,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_pow]
      ring
lemma sparse_good {n m : ℕ} (hm : 2 ≤ m)
    (F : Finset (Edge n)) (hf : F.Nonempty) (hs : F.card < m) {ε : ℝ} (he : ε ≤ 1) :
    everywhereBad F m ε := by
  classical
  intro k hmk hkn X Y hX hY hD hr
  have hsub : ¬ X ⊆ F.image Prod.fst := by
    intro hh
    have := (Finset.card_le_card hh).trans (Finset.card_image_le (s := F) (f := Prod.fst))
    omega
  have hx' : ∃ x ∈ X, x ∉ F.image Prod.fst := by
    by_contra h
    apply hsub
    intro x hx
    by_contra he
    exact h ⟨x,hx,he⟩
  obtain ⟨x,hx,hxf⟩ := hx'
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Y.card by omega)
  let α : ℝ := 1/(k:ℝ)
  have hk : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have ha : 0 < α := by dsimp [α]; positivity
  have ha' : α < 1 := (div_lt_iff₀ (by linarith)).2 (by simpa using hk)
  have hB : ((Y.erase y).card:ℝ) = (1-α)*Y.card := by
    rw [card_erase_of_mem hy, hY, Nat.cast_sub (by omega)]
    dsimp [α]
    field_simp
    <;> ring
  have hA : (({x} : Finset (Fin n)).card:ℝ) = α*X.card := by
    simp [α, hX, ne_of_gt (show (0:ℝ) < k by linarith)]
  have hh := (hr α ha ha' {x} (singleton_subset_iff.mpr hx) (Y.erase y)
    (erase_subset _ _) hA hB).1
  have hz : F ∩ ({x} ×ˢ Y.erase y) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he'
    obtain ⟨hF,hprod⟩ := mem_inter.mp he'
    exact hxf (mem_image.mpr ⟨e,hF, by simpa using (mem_product.mp hprod).1⟩)
  have hd : 0 ≤ density F X Y := by unfold density; positivity
  have hzero : density F {x} (Y.erase y) = 0 := by
    unfold density
    rw [hz, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero] at hh
  exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr he) hd)) hh

lemma card_constraints {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι]
    (P : ι → β → Prop) [∀ i b, Decidable (P i b)] :
    (Finset.univ.filter (fun f : ι → β => ∀ i, P i (f i))).card =
      ∏ i, (Finset.univ.filter (P i)).card := by
  classical
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := P)), Fintype.card_pi]
  congr 1
  ext i
  exact Fintype.card_subtype (P i)

lemma card_one {q : ℕ} (hq : 0 < q) :
    (Finset.univ.filter (fun x : Fin q => x.val = 0)).card = 1 := by
  classical
  have hh : (Finset.univ.filter (fun x : Fin q => x.val = 0)) = {⟨0,hq⟩} := by
    ext x
    simp [Fin.ext_iff]
  simp [hh]

lemma card_nonzero {q : ℕ} (hq : 0 < q) :
    (Finset.univ.filter (fun x : Fin q => x.val ≠ 0)).card = q-1 := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
    (fun x => x.val = 0)
  rw [card_one hq, card_univ, Fintype.card_fin] at h
  have h' : (Finset.univ.filter (fun x : Fin q => x.val ≠ 0)).card + 1 = q := by
    simpa [Nat.add_comm] using h
  omega

lemma word_size (n q : ℕ) : Fintype.card (Sample n q) = q^(n^2) := by
  classical
  simp [Sample, Fintype.card_pi, Fintype.card_prod, pow_two]

lemma card_edge {n q : ℕ} (hq : 0 < q) (e : Edge n) :
    (Finset.univ.filter (fun f : Sample n q => (f e).val = 0)).card = q^(n^2-1) := by
  classical
  have h : (fun f : Sample n q => (f e).val = 0) =
      fun f => ∀ i : Edge n, i = e → (f i).val = 0 := by
    funext f
    apply propext
    exact ⟨fun h i hi => hi ▸ h, fun h => h e rfl⟩
  rw [show (Finset.univ.filter _) = Finset.univ.filter _ from by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (congrFun h f)]
  rw [card_constraints (fun i (v : Fin q) => i = e → v.val = 0)]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
  simp only [forall_const, true_implies, card_one hq, mul_one]
  rw [Finset.prod_congr rfl (g := fun _ => q)]
  · simp [card_erase_of_mem, Fintype.card_prod, pow_two]
  · intro i hi
    have hh := (Finset.mem_erase.mp hi).1
    simp [hh]

lemma card_empty {n q : ℕ} (hq : 0 < q) :
    (Finset.univ.filter (fun f : Sample n q => (graph f).card = 0)).card = (q-1)^(n^2) := by
  classical
  have h : (fun f : Sample n q => (graph f).card = 0) =
      fun f => ∀ i : Edge n, (f i).val ≠ 0 := by
    funext f
    apply propext
    simp [Finset.card_eq_zero, graph, Finset.eq_empty_iff_forall_notMem]
  rw [show (Finset.univ.filter _) = Finset.univ.filter _ from by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Iff.of_eq (congrFun h f)]
  rw [card_constraints (fun (_ : Edge n) (v : Fin q) => v.val ≠ 0)]
  simp [card_nonzero hq, Fintype.card_prod, pow_two]

lemma graph_total {n q : ℕ} (hq : 0 < q) :
    ∑ f : Sample n q, (graph f).card = n^2 * q^(n^2-1) := by
  classical
  simp only [graph, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, card_edge hq, Finset.sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_prod, Fintype.card_fin, pow_two, Nat.cast_id]

lemma sparse_first (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (he : ε ≤ 1) :
    1-1/(t:ℝ)-1/(t:ℝ)^2 ≤ failureProbability t ε := by
  classical
  let n := t^4
  let q := t^6
  let m := t^3
  let N := n^2
  have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hq : 0 < q := by dsimp [q]; positivity
  have hn : 0 < N := by dsimp [N,n]; positivity
  have hm : 2 ≤ m := by
    dsimp [m]
    exact (by decide : 2 ≤ 2^3).trans (Nat.pow_le_pow_left ht 3)
  let C := (Finset.univ : Finset (Sample n q))
  let U := C.filter (fun f => (graph f).card = 0)
  let L := C.filter (fun f => m ≤ (graph f).card)
  let P (f : Sample n q) := (graph f).Nonempty ∧ everywhereBad (graph f) m ε
  let G := @Finset.filter _ P (fun f => Classical.propDecidable (P f)) C
  have hC : C.card = q^N := by simp [C, word_size, N, pow_two]
  have hCr : (0:ℝ) < C.card := by rw [hC]; positivity
  have hcover : C ⊆ (G ∪ U) ∪ L := by
    intro f hf
    simp only [Finset.mem_union, G, P, U, L, Finset.mem_filter, C, Finset.mem_univ, true_and]
    by_cases hz : (graph f).card = 0
    · exact Or.inl (Or.inr hz)
    by_cases hl : m ≤ (graph f).card
    · exact Or.inr hl
    have hp : (graph f).Nonempty := card_pos.mp (Nat.pos_of_ne_zero hz)
    exact Or.inl (Or.inl ⟨hp, sparse_good hm _ hp (by omega) he⟩)
  have hc' : (C.card:ℝ) ≤ (G.card:ℝ)+U.card+L.card := by
    exact_mod_cast (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hL : (L.card:ℝ)/C.card ≤ 1/(t:ℝ) := by
    have hsum : L.card*m ≤ N*q^(N-1) := by
      rw [← graph_total hq]
      calc
        _ = ∑ _f ∈ L, m := by simp
        _ ≤ ∑ f ∈ L, (graph f).card := Finset.sum_le_sum (fun f hf => (Finset.mem_filter.mp hf).2)
        _ ≤ ∑ f ∈ C, (graph f).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hsumR : (L.card:ℝ)*(m:ℝ) ≤ (N:ℝ)*(q:ℝ)^(N-1) := by exact_mod_cast hsum
    have hcp : (C.card:ℝ) = (q:ℝ)^(N-1)*(q:ℝ) := by
      rw [hC, Nat.cast_pow, ← pow_succ]
      congr 1
      omega
    apply (div_le_div_iff₀ hCr (by linarith : 0 < (t:ℝ))).2
    have H := mul_le_mul_of_nonneg_right hsumR (show 0 ≤ (t:ℝ) by positivity)
    have hh : (m:ℝ)*(q:ℝ) = (N:ℝ)*(t:ℝ) := by
      norm_num [m,q,N,n]
      ring
    have H' : (L.card:ℝ)*(t:ℝ)*(m:ℝ) ≤ (C.card:ℝ)*(m:ℝ) := by
      rw [hcp]
      nlinarith [congrArg (fun x : ℝ => x*(q:ℝ)^(N-1)) hh]
    simpa using (le_of_mul_le_mul_right H' (show (0:ℝ) < m by exact_mod_cast (show 0 < m by omega)))
  have hU : (U.card:ℝ)/C.card ≤ 1/(t:ℝ)^2 := by
    have hh : U.card = (q-1)^N := card_empty hq
    rw [hh,hC,Nat.cast_pow,Nat.cast_pow,← div_pow,Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    have hb : ((q:ℝ)-1)/(q:ℝ) ≤ Real.exp (-(1/(q:ℝ))) := by
      have hh := Real.add_one_le_exp (-(1/(q:ℝ)))
      convert hh using 1
      field_simp
      <;> ring
    have hnq : (N:ℝ)/(q:ℝ) = (t:ℝ)^2 := by
      norm_num [N,n,q]
      field_simp
      <;> ring
    calc
      _ ≤ Real.exp (-(1/(q:ℝ)))^N := by
        apply pow_le_pow_left₀ _ hb
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))) hqR.le
      _ = Real.exp (-(t:ℝ)^2) := by rw [← Real.exp_nat_mul, ← hnq]; congr 1; ring
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [Real.add_one_le_exp ((t:ℝ)^2)]
  change 1-1/(t:ℝ)-1/(t:ℝ)^2 ≤ (G.card:ℝ)/C.card
  have H := (div_le_div_iff_of_pos_right hCr).2 hc'
  rw [div_self hCr.ne', add_div, add_div] at H
  linarith

lemma negative : negativeResult := by
  constructor
  · intro t ht ε _ he
    exact sparse_first t ht ε he
  · intro ε hε
    have hinv : Tendsto (fun t : ℕ => (t:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlow : Tendsto (fun t : ℕ => 1-1/(t:ℝ)-1/(t:ℝ)^2) atTop (𝓝 1) := by
      simpa [one_div, inv_pow] using (tendsto_const_nhds.sub hinv).sub (hinv.pow 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    · filter_upwards [hε, eventually_ge_atTop 2] with t ht ht'
      exact sparse_first t ht' _ ht.2
    · apply Eventually.of_forall
      intro t
      classical
      unfold failureProbability probability
      apply div_le_one_of_le₀ _ (by positivity)
      exact_mod_cast (Finset.card_le_card (show _ ⊆ Finset.univ from fun _ _ => Finset.mem_univ _))
lemma rpow_eight {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1/8:ℝ))^8 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma rate_bound {ε x p r : ℝ} {n : ℕ} (hx : x = n) (hx₁ : 1 ≤ x)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hr : 1 ≤ r) (hrx : r^8 = x)
    (hp : 1/(8*r) ≤ p) (hc : 5 ≤ (ε/800)^4*r) :
    tailBound n ε p ≤ Real.exp (-(ε^2)*x)/x^2 := by
  have hrp : 0 < r := by linarith
  have hp' : ε/800 ≤ (ε*p/100)*r := by
    have H := (div_le_iff₀ (by positivity : 0 < 8*r)).1 hp
    nlinarith [mul_le_mul_of_nonneg_left H he.le]
  have h4 := pow_le_pow_left₀ (show 0 ≤ ε/800 by positivity) hp' 4
  have hr4 : r ≤ r^4 := by
    calc
      r = r^1 := by ring
      _ ≤ r^4 := pow_le_pow_right₀ hr (by decide)
  have hc' : 5 ≤ (ε*p/100)^4*x := by
    calc
      5 ≤ (ε/800)^4*r := hc
      _ ≤ (ε/800)^4*r^4 := mul_le_mul_of_nonneg_left hr4 (by positivity)
      _ ≤ ((ε*p/100)*r)^4*r^4 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [← hrx]; ring
  have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hfour : (4:ℝ) ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [mul_le_mul htwo htwo (by norm_num : (0:ℝ) ≤ 2) (Real.exp_pos 1).le]
  have hpw : (4:ℝ)^n ≤ Real.exp (2*x) := by
    rw [hx, mul_comm 2, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) hfour _
  have hxexp : x^2 ≤ Real.exp (2*x) := by
    rw [show 2*x=x+x by ring, Real.exp_add, pow_two]
    have h := Real.add_one_le_exp x
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos x).le
  have ht : (2:ℝ) ≤ Real.exp x := htwo.trans (Real.exp_le_exp.mpr hx₁)
  have hε₂ : ε^2 ≤ 1 := by nlinarith [mul_le_mul he₁ he₁ he.le (by norm_num : (0:ℝ) ≤ 1)]
  unfold tailBound
  rw [← hx]
  apply (le_div_iff₀ (by positivity : 0 < x^2)).2
  calc
    _ ≤ Real.exp x * Real.exp (2*x) * Real.exp (-2*(ε*p/100)^4*x^2) *
        Real.exp (2*x) := by gcongr
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hc' (show 0 ≤ x by linarith),
        mul_le_mul_of_nonneg_right hε₂ (show 0 ≤ x by linarith)]

lemma rates : namedRates := by
  intro ε he he₁
  let c := (ε/800)^4
  have hc : 0 < c := by dsimp [c]; positivity
  let R : ℝ := max 1 (5/c)
  have hR : 1 ≤ R := le_max_left _ _
  have hRc : 5 ≤ c*R := by
    have hh := (div_le_iff₀ hc).1 (le_max_right (1:ℝ) (5/c))
    linarith
  have hev : ∀ᶠ n : ℕ in atTop, R^8 + 1 ≤ (n:ℝ) :=
    tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) _
  have setup (n : ℕ) (hn : R^8+1 ≤ (n:ℝ)) :
      let r := (n:ℝ) ^ (1/8:ℝ)
      1 < (n:ℝ) ∧ R ≤ r ∧ r^8 = (n:ℝ) := by
    let r := (n:ℝ) ^ (1/8:ℝ)
    have hR8 : (1:ℝ) ≤ R^8 := one_le_pow₀ hR
    have hn' : 1 < (n:ℝ) := by linarith
    have hrx : r^8 = (n:ℝ) := rpow_eight (by positivity)
    have hr : R ≤ r := by
      by_contra! h
      have hh := pow_lt_pow_left₀ h (show 0 ≤ r by dsimp [r]; positivity) (by decide : 8 ≠ 0)
      rw [hrx] at hh
      linarith
    exact ⟨hn',hr,hrx⟩
  constructor
  · filter_upwards [hev] with n hn
    obtain ⟨hn',hr,hrx⟩ := setup n hn
    let r := (n:ℝ)^(1/8:ℝ)
    have hr₁ : 1 ≤ r := hR.trans hr
    apply rate_bound rfl hn'.le he he₁ hr₁ hrx _ (hRc.trans (mul_le_mul_of_nonneg_left hr hc.le))
    rw [Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)), ← one_div]
    apply one_div_le_one_div_of_le
    · positivity
    · have h := Real.rpow_le_rpow_of_exponent_le hn'.le (by norm_num : (1/100:ℝ) ≤ 1/8)
      change _ ≤ 8*r
      linarith
  · filter_upwards [hev] with n hn
    obtain ⟨hn',hr,hrx⟩ := setup n hn
    let r := (n:ℝ)^(1/8:ℝ)
    have hr₁ : 1 ≤ r := hR.trans hr
    apply rate_bound rfl hn'.le he he₁ hr₁ hrx _ (hRc.trans (mul_le_mul_of_nonneg_left hr hc.le))
    apply one_div_le_one_div_of_le (Real.log_pos hn')
    have hlog := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    have hh : Real.log r = (1/8:ℝ)*Real.log (n:ℝ) := Real.log_rpow (by positivity) _
    linarith
end Mo492338

theorem OMA.solution : type_of% @OMA.S_mo_492338.main := by
  exact ⟨Mo492338.negative, Mo492338.upper, Mo492338.rates⟩

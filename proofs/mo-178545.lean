import OMAStatements.S_mo_178545
import Mathlib

/-!
Sam Hopkins's comparison uses that both graphs are trees and that every legal
star firing sends a chip to the center. For the path, a weighted sum of chip
imbalances across cuts bounds the play length and is attained by an endpoint pile.
-/

namespace OMA.Mo178545

open OMA.S_mo_178545
open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma criticalOrder_tree (G : SimpleGraph V) (hG : G.IsTree) :
    criticalOrder G = 1 := by
  unfold criticalOrder
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨G, le_rfl, hG⟩, ?_⟩
  rintro ⟨T, hT, hTt⟩
  apply Subtype.ext
  have h1 := hTt.card_edgeFinset
  have h2 := hG.card_edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := edgeFinset_subset_edgeFinset.mpr hT
  change T = G
  exact edgeFinset_inj.mp (eq_of_subset_of_card_le hsub (by omega))

private def pile (v : V) (a : ℤ) (u : V) : ℤ :=
  if u = v then a else 0

omit [Fintype V] in
private lemma sum_pile (s : Finset V) (v : V) (a : ℤ) :
    ∑ u ∈ s, pile v a u = if v ∈ s then a else 0 := by
  simp [pile]

private lemma fire_nonneg (G : SimpleGraph V) {x : V → ℤ} {v : V}
    (hx : ∀ i, 0 ≤ x i) (hv : (G.degree v : ℤ) ≤ x v) :
    ∀ i, 0 ≤ fire G x v i := by
  intro i
  by_cases h : i = v
  · subst i
    simpa [fire] using sub_nonneg.mpr hv
  · simp only [fire, h, if_false, sub_zero]
    split <;> linarith [hx i]

private lemma sum_fire (G : SimpleGraph V) (x : V → ℤ) (v : V) :
    ∑ i, fire G x v i = ∑ i, x i := by
  have hdeg : (∑ i : V, if G.Adj v i then (1 : ℤ) else 0) = G.degree v := by
    rw [← sum_filter]
    simp [← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  simp only [fire, sum_add_distrib, sum_sub_distrib]
  rw [hdeg]
  simp

private def Legal (G : SimpleGraph V) (x : V → ℤ) (v : V) : Prop :=
  (G.degree v : ℤ) ≤ x v

omit [DecidableEq V] in
private lemma legal_iff (G : SimpleGraph V) (x : V → ℤ) (v : V)
    (h : Fintype (G.neighborSet v)) :
    Legal G x v ↔ (@degree V G v h : ℤ) ≤ x v := by
  simp only [Legal, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]

private lemma plays_le_potential (G : SimpleGraph V) (good : (V → ℤ) → Prop)
    (potential : (V → ℤ) → ℤ)
    (hn : ∀ x, good x → 0 ≤ potential x)
    (hs : ∀ x v, good x → Legal G x v →
      good (fire G x v) ∧ potential (fire G x v) + 1 ≤ potential x)
    {x y : V → ℤ} {l : ℕ} (play : Plays G x l y) (hx : good x) :
    (l : ℤ) ≤ potential x := by
  induction play with
  | nil x => simpa using hn x hx
  | cons v legal tail ih =>
    obtain ⟨hf, hp⟩ := hs _ v hx legal
    have := ih hf
    omega

private lemma plays_attain_potential (G : SimpleGraph V) (good : (V → ℤ) → Prop)
    (potential : (V → ℤ) → ℤ)
    (hs : ∀ x, good x → 0 < potential x →
      ∃ v, Legal G x v ∧
        good (fire G x v) ∧ potential (fire G x v) + 1 = potential x) :
    ∀ (m : ℕ) (x : V → ℤ), good x → potential x = m → ∃ y, Plays G x m y := by
  intro m
  induction m with
  | zero =>
    intro x _ _
    exact ⟨x, .nil x⟩
  | succ m ih =>
    intro x hx hm
    obtain ⟨v, hlegal, hf, hp⟩ := hs x hx (by omega)
    obtain ⟨y, hy⟩ := ih (fire G x v) hf (by omega)
    exact ⟨y, .cons v hlegal hy⟩

private def placement (k : ℕ) (x : V → ℤ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (k : ℤ)

private lemma placement_fire (G : SimpleGraph V) {k : ℕ} {x : V → ℤ} {v : V}
    (hx : placement k x) (hv : Legal G x v) :
    placement k (fire G x v) :=
  ⟨fire_nonneg G hx.1 hv, (sum_fire G x v).trans hx.2⟩

omit [DecidableEq V] in
private lemma placement_bound {k : ℕ} {x : V → ℤ} (hx : placement k x) (v : V) :
    x v ≤ k := by
  rw [← hx.2]
  exact single_le_sum (fun i _ => hx.1 i) (mem_univ v)

private lemma placement_pile (k : ℕ) (v : V) : placement k (pile v k) := by
  constructor
  · intro i
    unfold pile
    split <;> omega
  · simp [sum_pile]

/-- Every legal firing on the star brings one chip to the center. -/
private lemma star_step {k : ℕ} (x : Fin (k + 2) → ℤ) (v : Fin (k + 2))
    (hx : placement k x)
    (hv : Legal (starGraph (0 : Fin (k + 2))) x v) :
    fire (starGraph (0 : Fin (k + 2))) x v 0 = x 0 + 1 := by
  have hne : v ≠ 0 := by
    rintro rfl
    have hd := (legal_iff _ _ _ inferInstance).mp hv
    rw [degree_starGraph_center, Fintype.card_fin] at hd
    have := placement_bound hx 0
    omega
  simp [fire, hne, hne.symm]

private lemma star_greatest (k : ℕ) :
    IsGreatest (lengths (starGraph (0 : Fin (k + 2))) k) k := by
  let G := starGraph (0 : Fin (k + 2))
  let p (x : Fin (k + 2) → ℤ) := (k : ℤ) - x 0
  have step (x : Fin (k + 2) → ℤ) (v : Fin (k + 2)) (hx : placement k x)
      (hv : Legal G x v) :
      placement k (fire G x v) ∧ p (fire G x v) + 1 = p x := by
    refine ⟨placement_fire G hx hv, ?_⟩
    dsimp [p, G]
    rw [star_step x v hx hv]
    omega
  constructor
  · let initial := pile (1 : Fin (k + 2)) (k : ℤ)
    have hinit : placement k initial := placement_pile k _
    have hone : (0 : Fin (k + 2)) ≠ 1 := by
      intro h
      have := congrArg Fin.val h
      simp at this
    have hp : p initial = k := by simp [p, initial, pile, hone]
    obtain ⟨y, hy⟩ := plays_attain_potential G (placement k) p (fun x hx hp => by
      have hex : ∃ v : Fin (k + 2), v ≠ 0 ∧ 0 < x v := by
        by_contra! h
        have hsum : (∑ i, x i) = x 0 :=
          sum_eq_single 0 (fun i _ hi => le_antisymm (h i hi) (hx.1 i)) (by simp)
        have htotal := hx.2
        dsimp [p] at hp
        omega
      obtain ⟨v, hv, hpos⟩ := hex
      have hlegal : Legal G x v := by
        apply (legal_iff (starGraph (0 : Fin (k + 2))) x v inferInstance).mpr
        rw [degree_starGraph_of_ne_center hv]
        omega
      exact ⟨v, hlegal, step x v hx hlegal⟩) k initial hinit hp
    exact ⟨initial, y, hinit.1, hinit.2, hy⟩
  · rintro l ⟨x, y, hx, hsum, hplay⟩
    have hle := plays_le_potential G (placement k) p
      (fun z hz => sub_nonneg.mpr (placement_bound hz 0))
      (fun z v hz hv => ⟨(step z v hz hv).1, (step z v hz hv).2.le⟩)
      hplay ⟨hx, hsum⟩
    dsimp [p] at hle
    have hzero := hx 0
    change l ≤ k
    omega

private def pathPrev {k : ℕ} (v : Fin (k + 2)) : Fin (k + 2) :=
  ⟨v.val - 1, by omega⟩

private def pathNext {k : ℕ} (v : Fin (k + 2)) : Fin (k + 2) :=
  ⟨min (v.val + 1) (k + 1), by omega⟩

private lemma path_adj {k : ℕ} (v u : Fin (k + 2)) :
    (pathGraph (k + 2)).Adj v u ↔
      (v.val ≠ 0 ∧ u = pathPrev v) ∨ (v.val ≠ k + 1 ∧ u = pathNext v) := by
  rw [pathGraph_adj]
  simp only [Fin.ext_iff, pathPrev, pathNext]
  omega

private lemma path_degree {k : ℕ} (v : Fin (k + 2)) :
    (pathGraph (k + 2)).degree v =
      (if v.val = 0 then 0 else 1) + (if v.val = k + 1 then 0 else 1) := by
  classical
  let L : Finset (Fin (k + 2)) := if v.val = 0 then ∅ else {pathPrev v}
  let R : Finset (Fin (k + 2)) := if v.val = k + 1 then ∅ else {pathNext v}
  have hset : (pathGraph (k + 2)).neighborFinset v = L ∪ R := by
    ext u
    simp only [mem_neighborFinset, path_adj, mem_union, L, R]
    split_ifs <;> simp_all
  have hd : Disjoint L R := by
    by_cases hL : v.val = 0 <;> by_cases hR : v.val = k + 1 <;> simp [L, R, hL, hR]
    intro he
    have := congrArg Fin.val he
    simp only [pathPrev, pathNext] at this
    omega
  rw [← card_neighborFinset_eq_degree, hset, card_union_of_disjoint hd]
  by_cases hL : v.val = 0 <;> by_cases hR : v.val = k + 1 <;> simp [L, R, hL, hR]

private lemma path_isTree (k : ℕ) : (pathGraph (k + 2)).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected (k + 1), ?_⟩
  have hsum := (pathGraph (k + 2)).sum_degrees_eq_twice_card_edges
  simp only [path_degree, sum_add_distrib] at hsum
  have sum_except (a : Fin (k + 2)) : (∑ v : Fin (k + 2), if v = a then 0 else 1) = k + 1 := by
    have ht (v : Fin (k + 2)) : (if v = a then 0 else 1 : ℕ) = if v ≠ a then 1 else 0 := by
      by_cases h : v = a <;> simp [h]
    simp_rw [ht]
    rw [← sum_filter]
    simp [filter_ne']
  have left (v : Fin (k + 2)) : v.val = 0 ↔ v = 0 := by
    rw [Fin.ext_iff]
    simp
  have right (v : Fin (k + 2)) : v.val = k + 1 ↔ v = Fin.last (k + 1) := by
    rw [Fin.ext_iff]
    simp
  simp_rw [left, right, sum_except] at hsum
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, Fintype.card_fin]
  omega

private lemma path_fire {k : ℕ} (x : Fin (k + 2) → ℤ) (v u : Fin (k + 2)) :
    fire (pathGraph (k + 2)) x v u = x u +
      (if v.val = 0 then 0 else pile (pathPrev v) 1 u - pile v 1 u) +
      (if v.val = k + 1 then 0 else pile (pathNext v) 1 u - pile v 1 u) := by
  have hd : pathPrev v ≠ pathNext v := by
    simp only [ne_eq, Fin.ext_iff, pathPrev, pathNext]
    omega
  have ha : (if (pathGraph (k + 2)).Adj v u then 1 else 0 : ℤ) =
      (if v.val = 0 then 0 else pile (pathPrev v) 1 u) +
      (if v.val = k + 1 then 0 else pile (pathNext v) 1 u) := by
    by_cases hL : u = pathPrev v
    · by_cases h : v.val = 0 <;> simp [path_adj, pile, hL, hd, h]
    · by_cases hR : u = pathNext v <;> by_cases h : v.val = k + 1 <;>
        simp [path_adj, pile, hL, hR, hd.symm, h]
  rw [fire, ha, path_degree]
  by_cases hu : u = v <;> by_cases hL : v.val = 0 <;> by_cases hR : v.val = k + 1 <;>
    simp [pile, hu, hL, hR] <;> ring

private def prefixChips {k : ℕ} (x : Fin (k + 2) → ℤ) (i : ℕ) : ℤ :=
  ∑ v ∈ univ.filter (fun v => v.val ≤ i), x v

private lemma prefix_zero {k : ℕ} (x : Fin (k + 2) → ℤ) : prefixChips x 0 = x 0 := by
  have h : (univ.filter (fun v : Fin (k + 2) => v.val ≤ 0)) = {0} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, Nat.le_zero, mem_singleton]
    exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [prefixChips, h, sum_singleton]

private lemma prefix_last {k : ℕ} (x : Fin (k + 2) → ℤ) :
    prefixChips x (k + 1) = ∑ v, x v := by
  have h (v : Fin (k + 2)) : v.val ≤ k + 1 := by omega
  simp [prefixChips, h]

private lemma prefix_succ {k : ℕ} (x : Fin (k + 2) → ℤ) (v : Fin (k + 2)) (hv : 0 < v.val) :
    prefixChips x v.val = prefixChips x (v.val - 1) + x v := by
  have h : univ.filter (fun u : Fin (k + 2) => u.val ≤ v.val) =
      insert v (univ.filter (fun u => u.val ≤ v.val - 1)) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hv' : v ∉ univ.filter (fun u : Fin (k + 2) => u.val ≤ v.val - 1) := by
    simp only [mem_filter, mem_univ, true_and]
    omega
  unfold prefixChips
  rw [h, sum_insert hv', add_comm (x v)]

private lemma prefix_mono {k : ℕ} {x : Fin (k + 2) → ℤ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (prefixChips x) := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    omega
  · intro v _ _
    exact hx v

private lemma prefix_bounds {k : ℕ} {x : Fin (k + 2) → ℤ} (hx : placement k x)
    (i : Fin (k + 1)) : 0 ≤ prefixChips x i.val ∧ prefixChips x i.val ≤ k := by
  refine ⟨sum_nonneg (fun v _ => hx.1 v), ?_⟩
  have h := prefix_mono hx.1 (show i.val ≤ k + 1 by omega)
  rwa [prefix_last, hx.2] at h

private lemma path_prefix_fire {k : ℕ} (x : Fin (k + 2) → ℤ) (v : Fin (k + 2))
    (i : Fin (k + 1)) :
    prefixChips (fire (pathGraph (k + 2)) x v) i.val =
      prefixChips x i.val + (if i.val + 1 = v.val then 1 else 0) -
        (if i.val = v.val then 1 else 0) := by
  let s := univ.filter (fun u : Fin (k + 2) => u.val ≤ i.val)
  have left : (∑ u ∈ s, if v.val = 0 then 0 else pile (pathPrev v) 1 u - pile v 1 u) =
      (if i.val + 1 = v.val then 1 else 0) := by
    by_cases h : v.val = 0
    · simp [h]
    · simp only [h, if_false, sum_sub_distrib, sum_pile, s, mem_filter, mem_univ, true_and,
        pathPrev]
      split_ifs <;> omega
  have right : (∑ u ∈ s,
      if v.val = k + 1 then 0 else pile (pathNext v) 1 u - pile v 1 u) =
      -(if i.val = v.val then 1 else 0) := by
    by_cases h : v.val = k + 1
    · have hne : i.val ≠ k + 1 := by omega
      simp [h, hne]
    · simp only [h, if_false, sum_sub_distrib, sum_pile, s, mem_filter, mem_univ, true_and,
        pathNext]
      split_ifs <;> omega
  change (∑ u ∈ s, fire (pathGraph (k + 2)) x v u) = _
  simp only [path_fire, sum_add_distrib, left, right, ← sub_eq_add_neg]
  rfl

/-- The excess of chips to the left of a cut over the stable placement. -/
private def height {k : ℕ} (x : Fin (k + 2) → ℤ) (i : Fin (k + 1)) : ℤ :=
  prefixChips x i.val - i.val

private lemma height_fire {k : ℕ} (x : Fin (k + 2) → ℤ) (v : Fin (k + 2))
    (i : Fin (k + 1)) :
    height (fire (pathGraph (k + 2)) x v) i =
      height x i + (if i.val + 1 = v.val then 1 else 0) -
        (if i.val = v.val then 1 else 0) := by
  unfold height
  rw [path_prefix_fire]
  ring

/-- Weight positive excess by the distance to the left end and negative excess
    by the distance to the right end. -/
private def cutWeight (k i : ℕ) (h : ℤ) : ℤ :=
  ((i : ℤ) + 1) * h + ((k : ℤ) + 2) * max (-h) 0

private lemma cutWeight_of_nonneg (k i : ℕ) {h : ℤ} (hh : 0 ≤ h) :
    cutWeight k i h = ((i : ℤ) + 1) * h := by
  simp [cutWeight, max_eq_right (show -h ≤ 0 by omega)]

private lemma cutWeight_of_nonpos (k i : ℕ) {h : ℤ} (hh : h ≤ 0) :
    cutWeight k i h = ((k : ℤ) + 1 - i) * (-h) := by
  rw [cutWeight, max_eq_left (show 0 ≤ -h by omega)]
  ring

private def pathPotential {k : ℕ} (x : Fin (k + 2) → ℤ) : ℤ :=
  ∑ i : Fin (k + 1), cutWeight k i.val (height x i)

private lemma pathPotential_nonneg {k : ℕ} (x : Fin (k + 2) → ℤ) :
    0 ≤ pathPotential x := by
  apply sum_nonneg
  intro i _
  by_cases h : 0 ≤ height x i
  · rw [cutWeight_of_nonneg _ _ h]
    positivity
  · rw [cutWeight_of_nonpos _ _ (by omega)]
    exact mul_nonneg (by omega) (by omega)

/-- The linear interpolation of the cut weight between zero and `k` chips on the left. -/
private lemma cutWeight_bound (k i : ℕ) (hi : i ≤ k) {t : ℤ}
    (ht : 0 ≤ t) (hk : t ≤ k) :
    (k : ℤ) * cutWeight k i (t - i) ≤
      (k : ℤ) * (((k : ℤ) + 1 - i) * i) + ((k : ℤ) - 2 * i) * t := by
  by_cases h : (i : ℤ) ≤ t
  · rw [cutWeight_of_nonneg _ _ (by omega)]
    have hprod : 0 ≤ ((k : ℤ) + 2) * i * (k - t) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hk)
    nlinarith only [hprod]
  · rw [cutWeight_of_nonpos _ _ (by omega)]
    have hprod : 0 ≤ ((k : ℤ) + 2) * ((k : ℤ) - i) * t :=
      mul_nonneg (mul_nonneg (by positivity) (by omega)) ht
    nlinarith only [hprod]

private lemma cast_val_rev {k : ℕ} (i : Fin (k + 1)) :
    ((Fin.rev i).val : ℤ) = (k : ℤ) - i.val := by
  rw [Fin.val_rev]
  omega

private lemma prefix_weighted_nonpos {k : ℕ} {x : Fin (k + 2) → ℤ} (hx : ∀ i, 0 ≤ x i) :
    ∑ i : Fin (k + 1), ((k : ℤ) - 2 * i.val) * prefixChips x i.val ≤ 0 := by
  let f (i : Fin (k + 1)) := ((k : ℤ) - 2 * i.val) * prefixChips x i.val
  have hrev : (∑ i, f (Fin.rev i)) = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  have hpair (i : Fin (k + 1)) : f i + f (Fin.rev i) ≤ 0 := by
    have he : f i + f (Fin.rev i) =
        ((k : ℤ) - 2 * i.val) * (prefixChips x i.val - prefixChips x (Fin.rev i).val) := by
      dsimp only [f]
      rw [cast_val_rev]
      ring
    rw [he]
    have hr := cast_val_rev i
    by_cases h : i.val ≤ (Fin.rev i).val
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (sub_nonpos.mpr (prefix_mono hx h))
    · exact mul_nonpos_of_nonpos_of_nonneg (by omega)
        (sub_nonneg.mpr (prefix_mono hx (by omega)))
  have hsum : (∑ i, (f i + f (Fin.rev i))) ≤ 0 := sum_nonpos (fun i _ => hpair i)
  rw [sum_add_distrib, hrev] at hsum
  change (∑ i, f i) ≤ 0
  omega

private lemma sum_succ_values (m : ℕ) :
    (∑ i : Fin m, ((i.val : ℤ) + 1)) = ((m + 1).choose 2 : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    push_cast
    ring

private lemma sum_cut_products (m : ℕ) :
    (∑ i : Fin m, ((i.val : ℤ) + 1) * ((m : ℤ) - 1 - i.val)) = ((m + 1).choose 3 : ℤ) := by
  induction m with
  | zero => simp [Nat.choose_eq_zero_of_lt (by decide : 1 < 3)]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hterm (i : Fin m) :
        ((i.val : ℤ) + 1) * ((m.succ : ℤ) - 1 - i.val) =
          ((i.val : ℤ) + 1) * ((m : ℤ) - 1 - i.val) + ((i.val : ℤ) + 1) := by
      push_cast
      ring
    simp_rw [hterm]
    rw [sum_add_distrib, ih, sum_succ_values, Nat.choose_succ_succ (m + 1) 2]
    push_cast
    ring

private lemma sum_left_weights (k : ℕ) :
    (∑ i : Fin (k + 1), ((i.val : ℤ) + 1) * ((k : ℤ) - i.val)) = ((k + 2).choose 3 : ℤ) := by
  simpa using sum_cut_products (k + 1)

private lemma sum_right_weights (k : ℕ) :
    (∑ i : Fin (k + 1), ((k : ℤ) + 1 - i.val) * i.val) = ((k + 2).choose 3 : ℤ) := by
  let f (i : Fin (k + 1)) := ((k : ℤ) + 1 - i.val) * i.val
  calc
    (∑ i, f i) = ∑ i, f (Fin.rev i) := (Equiv.sum_comp Fin.revPerm f).symm
    _ = ∑ i : Fin (k + 1), ((i.val : ℤ) + 1) * ((k : ℤ) - i.val) := by
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      rw [cast_val_rev]
      ring
    _ = _ := sum_left_weights k

private lemma pathPotential_bound {k : ℕ} {x : Fin (k + 2) → ℤ} (hx : placement k x) :
    pathPotential x ≤ ((k + 2).choose 3 : ℤ) := by
  by_cases hk : k = 0
  · subst k
    have hzero (i : Fin 1) : height x i = 0 := by
      have ⟨hl, hu⟩ := prefix_bounds hx i
      have hi := i.isLt
      unfold height
      omega
    simp [pathPotential, hzero, cutWeight]
  · have hpos : (0 : ℤ) < k := by omega
    apply le_of_mul_le_mul_left _ hpos
    calc
      (k : ℤ) * pathPotential x = ∑ i : Fin (k + 1), (k : ℤ) * cutWeight k i.val (height x i) :=
        mul_sum _ _ _
      _ ≤ ∑ i : Fin (k + 1),
          ((k : ℤ) * (((k : ℤ) + 1 - i.val) * i.val) + ((k : ℤ) - 2 * i.val) * prefixChips x i.val) := by
        apply sum_le_sum
        intro i _
        exact cutWeight_bound k i.val (by omega) (prefix_bounds hx i).1 (prefix_bounds hx i).2
      _ = (k : ℤ) * ((k + 2).choose 3 : ℤ) +
          ∑ i : Fin (k + 1), ((k : ℤ) - 2 * i.val) * prefixChips x i.val := by
        rw [sum_add_distrib, ← mul_sum, sum_right_weights]
      _ ≤ _ := add_le_of_nonpos_right (prefix_weighted_nonpos hx.1)

private lemma potential_single_change {k : ℕ} (x y : Fin (k + 2) → ℤ) (a : Fin (k + 1))
    (h : ∀ i, i ≠ a → height y i = height x i) :
    pathPotential y - pathPotential x =
      cutWeight k a.val (height y a) - cutWeight k a.val (height x a) := by
  simp only [pathPotential, ← sum_sub_distrib]
  apply sum_eq_single a
  · intro i _ hi
    rw [h i hi, sub_self]
  · simp

private lemma potential_pair_change {k : ℕ} (x y : Fin (k + 2) → ℤ) (a b : Fin (k + 1))
    (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → height y i = height x i) :
    pathPotential y - pathPotential x =
      (cutWeight k a.val (height y a) - cutWeight k a.val (height x a)) +
      (cutWeight k b.val (height y b) - cutWeight k b.val (height x b)) := by
  let d (i : Fin (k + 1)) := cutWeight k i.val (height y i) - cutWeight k i.val (height x i)
  have hb : (∑ i ∈ univ.erase a, d i) = d b := by
    apply sum_eq_single b
    · intro i hi hib
      dsimp [d]
      rw [h i (ne_of_mem_erase hi) hib, sub_self]
    · simp [hab.symm]
  change (∑ i, cutWeight k i.val (height y i)) - (∑ i, cutWeight k i.val (height x i)) = d a + d b
  rw [← sum_sub_distrib]
  change (∑ i, d i) = d a + d b
  rw [← sum_erase_add univ d (mem_univ a), hb, add_comm]

/-- An interior firing transfers one unit from a larger cut excess to its left neighbor.
    The sum of the negative parts cannot increase. -/
private lemma cutWeight_transfer (k i : ℕ) {a b : ℤ} (hab : a < b) :
    let d := (cutWeight k i (a + 1) - cutWeight k i a) +
      (cutWeight k (i + 1) (b - 1) - cutWeight k (i + 1) b)
    d ≤ -1 ∧ (0 ≤ a → d = -1) := by
  dsimp only
  let delta := max (-(a + 1)) 0 + max (-(b - 1)) 0 - (max (-a) 0 + max (-b) 0)
  have hnonpos : delta ≤ 0 := by
    dsimp [delta]
    by_cases h : b ≤ 0
    · simp only [max_eq_left (show 0 ≤ -(a + 1) by omega),
        max_eq_left (show 0 ≤ -(b - 1) by omega), max_eq_left (show 0 ≤ -a by omega),
        max_eq_left (show 0 ≤ -b by omega)]
      omega
    · simp only [max_eq_right (show -(b - 1) ≤ 0 by omega),
        max_eq_right (show -b ≤ 0 by omega), add_zero, sub_nonpos]
      exact max_le_max (by omega) le_rfl
  have hformula :
      (cutWeight k i (a + 1) - cutWeight k i a) +
        (cutWeight k (i + 1) (b - 1) - cutWeight k (i + 1) b) =
        -1 + ((k : ℤ) + 2) * delta := by
    dsimp [cutWeight, delta]
    ring
  rw [hformula]
  refine ⟨?_, ?_⟩
  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k : ℤ) + 2 by positivity) hnonpos
    omega
  · intro ha
    have hzero : delta = 0 := by
      dsimp only [delta]
      simp only [max_eq_right (show -(a + 1) ≤ 0 by omega),
        max_eq_right (show -(b - 1) ≤ 0 by omega), max_eq_right (show -a ≤ 0 by omega),
        max_eq_right (show -b ≤ 0 by omega), add_zero, sub_self]
    simp [hzero]

private lemma path_step {k : ℕ} (x : Fin (k + 2) → ℤ) (v : Fin (k + 2))
    (hx : placement k x) (hlegal : Legal (pathGraph (k + 2)) x v) :
    let y := fire (pathGraph (k + 2)) x v
    pathPotential y + 1 ≤ pathPotential x ∧
      ((∀ i, 0 ≤ height x i) → (∀ i, 0 ≤ height y i) ∧ pathPotential y + 1 = pathPotential x) := by
  let y := fire (pathGraph (k + 2)) x v
  change pathPotential y + 1 ≤ pathPotential x ∧
    ((∀ i, 0 ≤ height x i) → (∀ i, 0 ≤ height y i) ∧ pathPotential y + 1 = pathPotential x)
  unfold Legal at hlegal
  rw [path_degree] at hlegal
  by_cases hL : v.val = 0
  · have hv : v = 0 := Fin.ext hL
    have hpos : 0 < height x 0 := by
      simp only [height, Fin.val_zero, prefix_zero, Nat.cast_zero, sub_zero]
      have h := hlegal
      rw [hv] at h
      simp at h
      omega
    have hup (i : Fin (k + 1)) : height y i = height x i - (if i = 0 then 1 else 0) := by
      have hi : i.val + 1 ≠ v.val := by omega
      have he : i.val = v.val ↔ i = 0 := by
        rw [hv, Fin.ext_iff]
        rfl
      rw [height_fire]
      simp [hi, he]
    have hdiff := potential_single_change x y 0 (fun i hi => by simp [hup, hi])
    have hzero : height y 0 = height x 0 - 1 := by simp [hup]
    have hchange : pathPotential y - pathPotential x = -1 := by
      have ha : 0 ≤ height x 0 - 1 := by omega
      rw [hdiff, hzero, cutWeight_of_nonneg _ _ ha, cutWeight_of_nonneg _ _ hpos.le]
      simp
    refine ⟨by omega, fun hnonneg => ⟨?_, by omega⟩⟩
    intro i
    by_cases hi : i = 0
    · subst i
      rw [hzero]
      omega
    · rw [hup, if_neg hi, sub_zero]
      exact hnonneg i
  · by_cases hR : v.val = k + 1
    · let a := Fin.last k
      have hp := prefix_succ x v (by omega)
      rw [hR, Nat.add_sub_cancel, prefix_last, hx.2] at hp
      have hneg : height x a < 0 := by
        change prefixChips x k - (k : ℤ) < 0
        simp [hR] at hlegal
        omega
      have hup (i : Fin (k + 1)) : height y i = height x i + (if i = a then 1 else 0) := by
        have hne : i.val ≠ k + 1 := by omega
        have he : i.val + 1 = k + 1 ↔ i = a := by
          rw [Fin.ext_iff]
          simp only [a, Fin.val_last]
          omega
        rw [height_fire]
        simp only [hR, he, if_neg hne, sub_zero]
      have hdiff := potential_single_change x y a (fun i hi => by simp [hup, hi])
      have ha : height y a = height x a + 1 := by simp [hup]
      rw [ha, cutWeight_of_nonpos _ _ (by omega), cutWeight_of_nonpos _ _ hneg.le] at hdiff
      have he : pathPotential y - pathPotential x = -1 := by
        rw [hdiff]
        dsimp [a]
        ring
      exact ⟨by omega, fun hn => False.elim ((not_lt_of_ge (hn a)) hneg)⟩
    · let a : Fin (k + 1) := ⟨v.val - 1, by omega⟩
      let b : Fin (k + 1) := ⟨v.val, by omega⟩
      have hab : a.val + 1 = b.val := by dsimp [a, b]; omega
      have hab' : a ≠ b := by
        intro he
        rw [he] at hab
        omega
      have hlt : height x a < height x b := by
        have hp := prefix_succ x v (by omega)
        dsimp [height, a, b]
        simp [hL, hR] at hlegal
        omega
      have hup (i : Fin (k + 1)) :
          height y i = height x i + (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
        have ha : i.val + 1 = v.val ↔ i = a := by
          rw [Fin.ext_iff]
          dsimp [a]
          omega
        have hb : i.val = v.val ↔ i = b := by rw [Fin.ext_iff]
        rw [height_fire]
        simp [ha, hb]
      have hdiff := potential_pair_change x y a b hab' (fun i hi hj => by simp [hup, hi, hj])
      have ha : height y a = height x a + 1 := by simp [hup, hab']
      have hb : height y b = height x b - 1 := by simp [hup, hab'.symm]
      rw [ha, hb] at hdiff
      have hd := cutWeight_transfer k a.val hlt
      dsimp only at hd
      rw [hab] at hd
      refine ⟨by linarith [hd.1], ?_⟩
      intro hn
      refine ⟨?_, by linarith [hd.2 (hn a)]⟩
      intro i
      by_cases hi : i = a
      · subst i
        rw [ha]
        have := hn a
        omega
      · by_cases hj : i = b
        · subst i
          rw [hb]
          have := hn a
          omega
        · rw [hup, if_neg hi, if_neg hj, add_zero, sub_zero]
          exact hn i

private lemma height_nonpos_of_stable {k : ℕ} (x : Fin (k + 2) → ℤ)
    (hs : ∀ v, ¬ Legal (pathGraph (k + 2)) x v) (i : Fin (k + 1)) :
    height x i ≤ 0 := by
  have aux (j : ℕ) (hj : j ≤ k) : prefixChips x j ≤ (j : ℤ) := by
    induction j with
    | zero =>
      have h := hs 0
      simp [Legal, path_degree] at h
      rw [prefix_zero]
      omega
    | succ j ih =>
      let v : Fin (k + 2) := ⟨j + 1, by omega⟩
      have h := hs v
      unfold Legal at h
      rw [path_degree] at h
      have h0 : v.val ≠ 0 := by dsimp [v]; omega
      have h1 : v.val ≠ k + 1 := by dsimp [v]; omega
      simp only [if_neg h0, if_neg h1] at h
      have hp := prefix_succ x v (by omega)
      change prefixChips x (j + 1) = prefixChips x j + x v at hp
      have hprev := ih (by omega)
      omega
  exact sub_nonpos.mpr (aux i.val (by omega))

private lemma path_legal_exists {k : ℕ} (x : Fin (k + 2) → ℤ)
    (hn : ∀ i, 0 ≤ height x i) (hp : 0 < pathPotential x) :
    ∃ v, Legal (pathGraph (k + 2)) x v := by
  by_contra h
  have hs (v : Fin (k + 2)) : ¬ Legal (pathGraph (k + 2)) x v := fun hv => h ⟨v, hv⟩
  have he (i : Fin (k + 1)) : height x i = 0 :=
    le_antisymm (height_nonpos_of_stable x hs i) (hn i)
  simp [pathPotential, he, cutWeight] at hp

private lemma path_greatest (k : ℕ) :
    IsGreatest (lengths (pathGraph (k + 2)) k) ((k + 2).choose 3) := by
  let G := pathGraph (k + 2)
  constructor
  · let initial := pile (0 : Fin (k + 2)) (k : ℤ)
    have hinit : placement k initial := placement_pile k _
    have hprefix (i : ℕ) : prefixChips initial i = k := by
      unfold prefixChips
      dsimp only [initial]
      rw [sum_pile]
      simp
    have hheight (i : Fin (k + 1)) : height initial i = (k : ℤ) - i.val := by
      rw [height, hprefix]
    have hn (i : Fin (k + 1)) : 0 ≤ height initial i := by
      rw [hheight]
      omega
    have hp : pathPotential initial = ((k + 2).choose 3 : ℤ) := by
      unfold pathPotential
      simp_rw [fun i => cutWeight_of_nonneg k i.val (hn i), hheight]
      exact sum_left_weights k
    let good (x : Fin (k + 2) → ℤ) := placement k x ∧ ∀ i, 0 ≤ height x i
    obtain ⟨y, hy⟩ := plays_attain_potential G good pathPotential (fun x hx hp => by
      obtain ⟨v, hv⟩ := path_legal_exists x hx.2 hp
      obtain ⟨hn', hp'⟩ := (path_step x v hx.1 hv).2 hx.2
      exact ⟨v, hv, ⟨placement_fire G hx.1 hv, hn'⟩, hp'⟩)
      ((k + 2).choose 3) initial ⟨hinit, hn⟩ hp
    exact ⟨initial, y, hinit.1, hinit.2, hy⟩
  · rintro l ⟨x, y, hx, hsum, hplay⟩
    have hle := plays_le_potential G (placement k) pathPotential
      (fun z _ => pathPotential_nonneg z)
      (fun z v hz hv => ⟨placement_fire G hz hv, (path_step z v hz hv).1⟩)
      hplay ⟨hx, hsum⟩
    exact_mod_cast hle.trans (pathPotential_bound ⟨hx, hsum⟩)

end OMA.Mo178545

theorem OMA.solution : type_of% @OMA.S_mo_178545.main := by
  intro k
  exact ⟨Mo178545.criticalOrder_tree _ (Mo178545.path_isTree k),
    Mo178545.criticalOrder_tree _ (SimpleGraph.isTree_starGraph _),
    Mo178545.path_greatest k, Mo178545.star_greatest k⟩

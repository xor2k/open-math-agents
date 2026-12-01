import OMAStatements.S_mo_243955

namespace OMA.MO243955

open Finset
open scoped BigOperators

private def neighbors {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (x : Fin n) : Finset (Fin n) :=
  univ.filter (E x)

-- Adapted from `card_eq_sum` in proofs/mo-211107.lean.
private lemma sum_degrees {n : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E] :
    (univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card =
      ∑ x, (neighbors E x).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro x _
  let row : Fin n ↪ Fin n × Fin n :=
    ⟨fun y => (x, y), fun _ _ h => congrArg Prod.snd h⟩
  have hrow :
      ((univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).filter
        (fun p => p.1 = x)) = (neighbors E x).map row := by
    ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, neighbors, row]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨v, h, rfl⟩
    · rintro ⟨y, h, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨h, rfl⟩
  rw [hrow, card_map]

private lemma missing_endpoints {n k m : ℕ} (E : Fin n → Fin n → Prop) [DecidableRel E]
    (a b : Fin m → Fin k ↪ Fin n)
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l) (i : Fin m) (j : Fin k) :
    ((univ.erase j).map (b i)) ⊆ (neighbors E (a i j))ᶜ := by
  intro y hy
  obtain ⟨l, hl, rfl⟩ := mem_map.mp hy
  simpa [neighbors, hind i j l, eq_comm] using (mem_erase.mp hl).1

private lemma saturated_degrees {n k m : ℕ} (hkn : k < n) (E : Fin n → Fin n → Prop)
    [DecidableRel E] (a b : Fin m → Fin k ↪ Fin n)
    (hinj : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (hcover : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hlarge : n * (n + 1 - k) ≤ m * k) :
    ∀ x, (neighbors E x).card = n + 1 - k := by
  have hbound (x : Fin n) : (neighbors E x).card ≤ n + 1 - k := by
    by_cases hx : ∃ y, E x y
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨i, j, hij⟩ := (hcover x y).mp hy
      have hj := j.isLt
      rw [← (Prod.mk.inj hij).1]
      have h := card_le_card (missing_endpoints E a b hind i j)
      have hdeg := card_le_univ (neighbors E (a i j))
      rw [Fintype.card_fin] at hdeg
      rw [card_map, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
        card_compl, Fintype.card_fin] at h
      omega
    · have hempty : neighbors E x = ∅ := by
        ext y
        simp [neighbors, fun y => show ¬ E x y from fun hy => hx ⟨y, hy⟩]
      simp [hempty]
  let endpoints : Fin m × Fin k ↪ Fin n × Fin n :=
    ⟨fun p => (a p.1 p.2, b p.1 p.2), hinj⟩
  have hedges : (univ.filter (fun p : Fin n × Fin n => E p.1 p.2)) = univ.map endpoints := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, hcover, mem_map, endpoints,
      Function.Embedding.coeFn_mk, Prod.exists]
  have hsum : (∑ x, (neighbors E x).card) = m * k := by
    rw [← sum_degrees E, hedges, card_map, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  intro x
  apply le_antisymm (hbound x)
  by_contra! hlt
  have hs : (∑ x, (neighbors E x).card) < ∑ _ : Fin n, (n + 1 - k) :=
    sum_lt_sum (fun y _ => hbound y) ⟨x, mem_univ x, hlt⟩
  apply not_lt_of_ge hlarge
  simpa [hsum, nsmul_eq_mul] using hs

private lemma nonneighbor_in_matching {n k m : ℕ} (hkn : k < n)
    (E : Fin n → Fin n → Prop) [DecidableRel E] (a b : Fin m → Fin k ↪ Fin n)
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hdegree : ∀ x, (neighbors E x).card = n + 1 - k)
    (i : Fin m) (j : Fin k) (y : Fin n) (hy : ¬ E (a i j) y) :
    ∃ l, b i l = y := by
  have hsub := missing_endpoints E a b hind i j
  have heq : ((univ.erase j).map (b i)) = (neighbors E (a i j))ᶜ := by
    apply eq_of_subset_of_card_le hsub
    rw [card_compl, Fintype.card_fin, hdegree, card_map,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
    omega
  have hymem : y ∈ (neighbors E (a i j))ᶜ := by simpa [neighbors] using hy
  rw [← heq] at hymem
  obtain ⟨l, _, hl⟩ := mem_map.mp hymem
  exact ⟨l, hl⟩

end OMA.MO243955

open OMA.MO243955 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  classical
  intro n k m hk hkn _ E a b hinj hcover hind
  by_contra! hlarge
  have hinj' : Function.Injective (fun p : Fin m × Fin k => (b p.1 p.2, a p.1 p.2)) :=
    fun _ _ h => hinj (congrArg Prod.swap h)
  have hcover' : ∀ x y, E y x ↔ ∃ i j, (b i j, a i j) = (x, y) := by
    intro x y
    simpa only [Prod.mk.injEq, and_comm] using hcover y x
  have hind' : ∀ i j l, E (a i l) (b i j) ↔ j = l :=
    fun i j l => (hind i l j).trans eq_comm
  have hright := nonneighbor_in_matching hkn E a b hind
    (saturated_degrees hkn E a b hinj hcover hind hlarge)
  have hleft := nonneighbor_in_matching hkn (fun x y => E y x) b a hind'
    (saturated_degrees hkn (fun x y => E y x) b a hinj' hcover' hind' hlarge)

  have hm : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    rw [hm0, zero_mul] at hlarge
    have hpos : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
    omega
  let i : Fin m := ⟨0, hm⟩
  have hsize : ((univ : Finset (Fin k)).map (b i)).card < (univ : Finset (Fin n)).card := by
    simpa using hkn
  obtain ⟨y, _, hy⟩ := exists_mem_notMem_of_card_lt_card hsize
  -- Every left endpoint of the chosen matching is adjacent to the outside vertex.
  have h_adj (j : Fin k) : E (a i j) y := by
    by_contra h
    obtain ⟨l, hl⟩ := hright i j y h
    exact hy (mem_map.mpr ⟨l, mem_univ _, hl⟩)
  let j : Fin k := ⟨0, by omega⟩
  obtain ⟨r, s, hrs⟩ := (hcover (a i j) y).mp (h_adj j)
  obtain ⟨ha_r, hb_r⟩ := Prod.mk.inj hrs
  obtain ⟨p, hps⟩ := Fintype.exists_ne_of_one_lt_card (α := Fin k)
    (by simpa using (show 1 < k by omega)) s
  have hpair : ({s, p} : Finset (Fin k)).card < (univ : Finset (Fin k)).card := by
    rw [card_pair hps.symm, card_univ, Fintype.card_fin]
    omega
  obtain ⟨q, _, hq⟩ := exists_mem_notMem_of_card_lt_card hpair
  have hqs : q ≠ s := fun h => hq (by simp [h])
  have hqp : q ≠ p := fun h => hq (by simp [h])

  have hxy : ¬ E (a r p) y := by
    rw [← hb_r]
    exact fun h => hps ((hind r p s).mp h)
  have hxw : ¬ E (a r p) (b r q) := fun h => hqp ((hind r p q).mp h).symm
  have hnonedge : ¬ E (a i j) (b r q) := by
    rw [← ha_r]
    exact fun h => hqs ((hind r s q).mp h).symm
  obtain ⟨l, hl⟩ := hright i j (b r q) hnonedge

  -- The two nonedges force the right endpoint of the original edge into the new matching.
  obtain ⟨t, u, htu⟩ := (hcover (a i l) y).mp (h_adj l)
  obtain ⟨ha_t, hb_t⟩ := Prod.mk.inj htu
  obtain ⟨v, hv⟩ := hleft t u (a r p) (by rwa [hb_t])
  obtain ⟨w, hw⟩ := hright t v (b r q) (by rwa [hv])
  have huw : u = w := (hind t u w).mp (by
    rw [ha_t, hw, ← hl]
    exact (hind i l l).mpr rfl)
  subst w
  exact hqs ((b r).injective (hw.symm.trans (hb_t.trans hb_r.symm)))

import OMAStatements.S_mo_300904
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace LR
open OMA.S_mo_300904

private lemma frob (G : Type) [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]
    (χ : G → ℤ) (ψ : H → ℤ) (hc : IsClassFun G χ) :
    charInner G χ (indCharSum H ψ) = (Fintype.card G : ℤ) * charInner H (fun h => χ h.1) ψ := by
  unfold charInner indCharSum
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have aux (x : G) :
      ∑ g : G, χ g * (if h : x * g⁻¹ * x⁻¹ ∈ H then ψ ⟨_, h⟩ else 0) =
      ∑ h : H, χ h.1 * ψ h⁻¹ := by
    let e : G ≃ G :=
      { toFun := fun g => x⁻¹ * g * x
        invFun := fun u => x * u * x⁻¹
        left_inv := fun g => by group
        right_inv := fun u => by group }
    rw [← Equiv.sum_comp e]
    have term (u : G) :
        χ (e u) * (if h : x * (e u)⁻¹ * x⁻¹ ∈ H then ψ ⟨_, h⟩ else 0) =
        if hu : u ∈ H then χ u * ψ (⟨u, hu⟩ : H)⁻¹ else 0 := by
      have h1 : χ (e u) = χ u := by simpa [e] using hc x⁻¹ u
      have h2 : x * (e u)⁻¹ * x⁻¹ = u⁻¹ := by dsimp [e]; group
      rw [h1]
      by_cases hu : u ∈ H
      · have hv : x * (e u)⁻¹ * x⁻¹ ∈ H := by rw [h2]; exact H.inv_mem hu
        rw [dif_pos hv, dif_pos hu]
        exact congrArg (fun z => χ u * ψ z) (Subtype.ext h2)
      · have hv : x * (e u)⁻¹ * x⁻¹ ∉ H := by simpa [h2] using hu
        rw [dif_neg hv, dif_neg hu, mul_zero]
    simp_rw [term]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ H)))]
    · refine Finset.sum_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun h _ => ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
        (fun u hu => by rw [dif_pos (Finset.mem_filter.mp hu).2])
    · intro u _ hu
      exact dif_neg (by simpa using hu)
  simp_rw [aux]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma conjInd (G : Type) [Group G] [Fintype G] (H K : Subgroup G)
    [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)]
    (s : G) (hc : ∀ g : G, s * g * s⁻¹ ∈ K ↔ g ∈ H)
    (ψ : H → ℤ) (g : G) :
    indCharSum H ψ g =
      indCharSum K (fun h => ψ ⟨s⁻¹ * h.1 * s, (hc _).mp (by simp [mul_assoc, h.2])⟩) g := by
  unfold indCharSum
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft s)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : (Equiv.mulLeft s x) * g * (Equiv.mulLeft s x)⁻¹ = s * (x * g * x⁻¹) * s⁻¹ := by
    change s * x * g * (s * x)⁻¹ = _; group
  by_cases h : x * g * x⁻¹ ∈ H
  · have hk : (Equiv.mulLeft s x) * g * (Equiv.mulLeft s x)⁻¹ ∈ K := by
      rw [he]; exact (hc _).mpr h
    rw [dif_pos hk, dif_pos h]
    apply congrArg ψ
    apply Subtype.ext
    dsimp only
    rw [he]
    group
  · have hk : (Equiv.mulLeft s x) * g * (Equiv.mulLeft s x)⁻¹ ∉ K := by
      rw [he, hc]; exact h
    rw [dif_neg hk, dif_neg h]

private lemma out {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

private lemma inside {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private lemma monoPart {l : List ℕ} (hl : IsPartition l) {i j : ℕ} (h : i ≤ j) :
    l.getD j 0 ≤ l.getD i 0 := by
  by_cases hj : j < l.length
  · have hi := lt_of_le_of_lt h hj
    rw [inside hi, inside hj]
    rcases eq_or_lt_of_le h with rfl | h'
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hl.2) i j hi hj h'
  · rw [out (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

private lemma sumRows {l : List ℕ} {n : ℕ} (h : l.length ≤ n) :
    ((List.range n).map (fun i => l.getD i 0)).sum = l.sum := by
  induction n, h using Nat.le_induction with
  | base =>
    have e : (List.range l.length).map (fun i => l.getD i 0) = l := by
      apply List.ext_getElem
      · simp
      · intro i _ hi
        simp only [List.getElem_map, List.getElem_range]
        exact inside hi
    rw [e]
  | succ n hn ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, out hn, Nat.add_zero]

variable {m l : List ℕ} {T U : ℕ → ℕ → ℕ} {r : ℕ}

private lemma size (hm : IsPartition m) (hs : PartSubset m l) (T : ℕ → ℕ → ℕ) :
    l.sum = m.sum + (revReadWord m l T).length := by
  have hlen : m.length ≤ l.length := by
    by_contra! h
    have hp := hm.1 _ (List.getElem_mem h)
    have hle := hs l.length
    rw [inside h, out le_rfl] at hle
    omega
  have add (s : List ℕ) : (s.map (fun i => l.getD i 0)).sum =
      (s.map (fun i => m.getD i 0)).sum + (s.map (fun i => l.getD i 0 - m.getD i 0)).sum := by
    induction s with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have := hs a
      omega
  rw [← sumRows (le_rfl : l.length ≤ l.length), ← sumRows hlen, add]
  simp [revReadWord, rowRevWord, List.length_flatten, Function.comp_def]

private lemma rowBound {i j : ℕ} (h : InSkew m l i j) : i < l.length := by
  by_contra! hn
  have := h.2
  rw [out hn] at this
  omega

private lemma memWord (x : ℕ) :
    x ∈ revReadWord m l T ↔ ∃ i j, InSkew m l i j ∧ T i j = x := by
  unfold revReadWord rowRevWord
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, _, rfl⟩, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    rw [List.mem_range] at hk
    exact ⟨i, m.getD i 0 + k, ⟨Nat.le_add_right _ _, by omega⟩, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    have hi := rowBound h
    unfold InSkew at h
    exact ⟨_, ⟨i, hi, rfl⟩, List.mem_reverse.mpr (List.mem_map.mpr
      ⟨j - m.getD i 0, List.mem_range.mpr (by omega), congrArg (T i) (by omega)⟩)⟩

private lemma tableExt (ht : IsSkewSSYT m l T) (hu : IsSkewSSYT m l U)
    (h : ∀ i j, InSkew m l i j → T i j = U i j) : T = U := by
  funext i j
  by_cases hij : InSkew m l i j
  · exact h i j hij
  · have ht' := mt (ht.1 i j).mpr hij
    have hu' := mt (hu.1 i j).mpr hij
    omega

private def fill (m l : List ℕ) (f : ℕ → ℕ) (i j : ℕ) :=
  if m.getD i 0 ≤ j ∧ j < l.getD i 0 then f i else 0

private lemma cell {i j : ℕ} (f : ℕ → ℕ) (h : InSkew m l i j) : fill m l f i j = f i :=
  if_pos h

private lemma fillSS (f : ℕ → ℕ) (hp : ∀ i, 0 < f i)
    (hc : ∀ i k j, InSkew m l i j → InSkew m l k j → i < k → f i < f k) :
    IsSkewSSYT m l (fill m l f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold InSkew fill
    split <;> simp_all
  · intro i j k hj hk _
    rw [cell f hj, cell f hk]
  · intro i k j hi hk h
    rw [cell f hi, cell f hk]
    exact hc i k j hi hk h

private lemma ones (h : IsLRTableau m l [r] T) {i j : ℕ} (hij : InSkew m l i j) :
    T i j = 1 := by
  have hp := (h.1.1 i j).mp hij
  have hc := h.2.1 (T i j) hp
  have hx : T i j ∈ revReadWord m l T := (memWord _).mpr ⟨i,j,hij,rfl⟩
  have := List.count_pos_iff.mpr hx
  by_contra hn
  rw [out (by simp only [List.length_cons, List.length_nil]; omega)] at hc
  omega

private lemma allOnes (h : ∀ i j, InSkew m l i j → T i j = 1) :
    revReadWord m l T = List.replicate (revReadWord m l T).length 1 := by
  refine List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
  intro x hx
  obtain ⟨i,j,hij,rfl⟩ := (memWord _).mp hx
  exact h i j hij

private lemma pieri (m l : List ℕ) (r : ℕ)
    (hm : IsPartition m) (hl : IsPartition l) (hs : PartSubset m l) (_ : 0 < r) :
    ((∃ T, IsLRTableau m l [r] T) ↔ IsHorizStrip m l r) ∧
    (∀ T U, IsLRTableau m l [r] T → IsLRTableau m l [r] U → T = U) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ ht hu => tableExt ht.1 hu.1
    (fun _ _ h => (ones ht h).trans (ones hu h).symm)⟩
  · rintro ⟨T, ht⟩
    refine ⟨hs, ?_, ?_⟩
    · have hc := ht.2.1 1 le_rfl
      rw [allOnes (fun _ _ h => ones ht h), List.count_replicate] at hc
      have he : (revReadWord m l T).length = r := by simpa using hc
      rw [size hm hs T, he]
    · intro i
      by_contra! h
      have h₁ : InSkew m l i (m.getD i 0) := ⟨le_rfl, h.trans_le (monoPart hl (Nat.le_succ i))⟩
      have h₂ : InSkew m l (i+1) (m.getD i 0) := ⟨monoPart hm (Nat.le_succ i), h⟩
      have := ht.1.2.2 _ _ _ h₁ h₂ (Nat.lt_succ_self i)
      rw [ones ht h₁, ones ht h₂] at this
      omega
  · rintro ⟨_, hsum, hor⟩
    let T := fill m l (fun _ => 1)
    have hw : revReadWord m l T = List.replicate r 1 := by
      have he : (revReadWord m l T).length = r := by have := size hm hs T; omega
      exact (allOnes (T := T) (m := m) (l := l) (fun _ _ h => cell _ h)).trans (by rw [he])
    refine ⟨T, fillSS _ (fun _ => by decide) ?_, ?_, ?_⟩
    · intro i k j hi hk h
      exact (not_lt_of_ge ((monoPart hl h).trans ((hor i).trans hi.1)) hk.2).elim
    · intro a ha
      rw [hw, List.count_replicate]
      by_cases he : a = 1
      · subst a; simp
      · rw [out (by simp only [List.length_cons, List.length_nil]; omega)]
        simp [Ne.symm he]
    · rw [hw]
      intro k _ a ha
      rw [List.take_replicate, List.count_replicate]
      simp only [beq_iff_eq]
      split <;> omega

private def seq (n : ℕ) := (List.range n).map (· + 1)

private lemma seqSucc (n : ℕ) : seq (n+1) = seq n ++ [n+1] := by
  simp [seq, List.range_succ]

private lemma seqCount (n a : ℕ) (ha : 1 ≤ a) :
    (seq n).count a = if a ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [seq, show ¬ a ≤ 0 by omega]
  | succ n ih =>
    rw [seqSucc, List.count_append, ih]
    simp only [List.count_singleton, beq_iff_eq]
    split_ifs <;> omega

private lemma seqLat (n : ℕ) : IsLatticeWord (seq n) := by
  intro k hk a ha
  have ht : (seq n).take k = seq k := by
    simp [seq] at hk
    simp [seq, ← List.map_take, List.take_range, Nat.min_eq_left hk]
  rw [ht, seqCount _ a ha, seqCount _ (a+1) (by omega)]
  split_ifs <;> omega

private lemma repVal (r a : ℕ) (ha : 1 ≤ a) :
    (List.replicate r 1 : List ℕ).getD (a-1) 0 = if a ≤ r then 1 else 0 := by
  split
  · rw [inside (by simp only [List.length_replicate]; omega)]
    simp
  · exact out (by simp only [List.length_replicate]; omega)

private lemma latticeSeq {w : List ℕ} (hp : ∀ a ∈ w, 1 ≤ a)
    (hc : ∀ a, 1 ≤ a → w.count a = (List.replicate r 1).getD (a-1) 0)
    (hl : IsLatticeWord w) : w = seq r := by
  have cnt (a : ℕ) (ha : 1 ≤ a) : w.count a = if a ≤ r then 1 else 0 :=
    (hc a ha).trans (repVal r a ha)
  have pref (k : ℕ) (hk : k ≤ w.length) : w.take k = seq k := by
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      have h : k < w.length := hk
      have he : w.take (k+1) = seq k ++ [w[k]] := by
        rw [List.take_succ_eq_append_getElem h, ih (by omega)]
      have hx := hp w[k] (List.getElem_mem h)
      have hd : k < w[k] := by
        have hle := (List.take_sublist (k+1) w).count_le w[k]
        rw [he, List.count_append, seqCount k _ hx, cnt _ hx] at hle
        simp only [List.count_singleton, beq_self_eq_true, ↓reduceIte] at hle
        split_ifs at hle <;> omega
      have hu : w[k] ≤ k+1 := by
        by_contra! hbig
        have hlat := hl (k+1) hk (w[k]-1) (by omega)
        rw [Nat.sub_add_cancel hx, he, List.count_append, List.count_append,
          seqCount k _ hx, seqCount k (w[k]-1) (by omega)] at hlat
        simp only [List.count_singleton, beq_iff_eq] at hlat
        split_ifs at hlat <;> omega
      rw [he, seqSucc, show w[k] = k+1 by omega]
  have hw := pref w.length le_rfl
  rw [List.take_length] at hw
  have len : w.length = r := by
    have same (a : ℕ) (ha : 1 ≤ a) : (if a ≤ w.length then 1 else 0 : ℕ) =
        if a ≤ r then 1 else 0 := by
      rw [← seqCount _ a ha, ← hw, cnt a ha]
    have h₁ := same (w.length+1) (by omega)
    have h₂ := same (r+1) (by omega)
    split_ifs at * <;> omega
  exact hw.trans (congrArg seq len)

private lemma necessary (hm : IsPartition m) (hs : PartSubset m l)
    (ht : IsLRTableau m l (List.replicate r 1) T) :
    IsVertStrip m l r ∧ revReadWord m l T = seq r := by
  have hw : revReadWord m l T = seq r := by
    refine latticeSeq ?_ ht.2.1 ht.2.2
    intro x hx
    obtain ⟨i,j,hij,rfl⟩ := (memWord _).mp hx
    exact (ht.1.1 i j).mp hij
  refine ⟨⟨hs, ?_, ?_⟩, hw⟩
  · rw [size hm hs T, hw]
    simp [seq]
  · intro i
    by_contra! h
    have h₀ : InSkew m l i (m.getD i 0) := ⟨le_rfl, by omega⟩
    have h₁ : InSkew m l i (m.getD i 0 + 1) := ⟨Nat.le_succ _, h⟩
    have pw : (revReadWord m l T).Pairwise (· < ·) := by
      rw [hw, seq, List.pairwise_map]
      exact List.pairwise_lt_range.imp (fun {_ _} h => Nat.add_lt_add_right h 1)
    have pr : (rowRevWord m l T i).Pairwise (· < ·) :=
      (List.pairwise_flatten.mp pw).1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (rowBound h₀), rfl⟩)
    unfold rowRevWord at pr
    rw [List.pairwise_reverse, List.pairwise_map] at pr
    have hn : 1 < (List.range (l.getD i 0 - m.getD i 0)).length := by
      rw [List.length_range]; omega
    have bad : T i (m.getD i 0 + 1) < T i (m.getD i 0) := by
      simpa using (List.pairwise_iff_getElem.mp pr) 0 1 (by omega) hn (by omega)
    exact (not_lt_of_ge (ht.1.2.1 _ _ _ h₀ h₁ (Nat.le_succ _))) bad

private def active (m l : List ℕ) (i : ℕ) := decide (m.getD i 0 < l.getD i 0)

private lemma vword (hv : IsVertStrip m l r) (T : ℕ → ℕ → ℕ) :
    revReadWord m l T = ((List.range l.length).filter (active m l)).map
      (fun i => T i (m.getD i 0)) := by
  unfold revReadWord
  generalize List.range l.length = s
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons, List.flatten_cons, ih, List.filter_cons]
    have hi := hv.2.2 i
    by_cases h : m.getD i 0 < l.getD i 0
    · have he : l.getD i 0 - m.getD i 0 = 1 := by omega
      simp only [active, rowRevWord, he, h, decide_true, ↓reduceIte, List.map_cons] <;> rfl
    · have he : l.getD i 0 - m.getD i 0 = 0 := by omega
      simp only [active, rowRevWord, he, h, decide_false, Bool.false_eq_true, ↓reduceIte] <;> rfl

private def rank (P : ℕ → Bool) (i : ℕ) := ((List.range i).filter P).length + 1

private lemma ranks (P : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter P).map (rank P) = seq ((List.range n).filter P).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    cases h : P n
    · simp [ih]
    · simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil, ih,
        List.length_append, List.length_singleton, seqSucc] <;> rfl

private lemma rank_lt (P : ℕ → Bool) {i j : ℕ} (hi : P i = true) (h : i < j) :
    rank P i < rank P j := by
  induction j, h using Nat.le_induction with
  | base =>
    unfold rank
    rw [List.range_succ, List.filter_append, List.length_append]
    simp [hi]
  | succ j _ ih =>
    unfold rank at *
    rw [List.range_succ, List.filter_append, List.length_append]
    omega

private lemma dual (m l : List ℕ) (r : ℕ)
    (hm : IsPartition m) (_ : IsPartition l) (hs : PartSubset m l) (_ : 0 < r) :
    ((∃ T, IsLRTableau m l (List.replicate r 1) T) ↔ IsVertStrip m l r) ∧
    (∀ T U, IsLRTableau m l (List.replicate r 1) T →
      IsLRTableau m l (List.replicate r 1) U → T = U) := by
  refine ⟨⟨fun ⟨_, ht⟩ => (necessary hm hs ht).1, ?_⟩, ?_⟩
  · intro hv
    let P := active m l
    let T := fill m l (rank P)
    have hw : revReadWord m l T = seq r := by
      have he : ((List.range l.length).filter P).length = r := by
        have h := size hm hs T
        rw [vword hv, List.length_map] at h
        have := hv.2.1
        unfold P
        omega
      rw [vword hv, ← he, ← ranks]
      refine List.map_congr_left fun i hi => ?_
      have h : m.getD i 0 < l.getD i 0 := of_decide_eq_true (List.mem_filter.mp hi).2
      exact cell _ (show InSkew m l i (m.getD i 0) from ⟨le_rfl, h⟩)
    refine ⟨T, fillSS _ (fun _ => Nat.succ_pos _) ?_, ?_, ?_⟩
    · intro i j k hi _ hij
      exact rank_lt P (decide_eq_true (lt_of_le_of_lt hi.1 hi.2)) hij
    · intro a ha
      rw [hw, seqCount _ a ha, repVal _ a ha]
    · rw [hw]
      exact seqLat _
  · intro T U ht hu
    obtain ⟨hv, hw⟩ := necessary hm hs ht
    have e := hw.trans (necessary hm hs hu).2.symm
    rw [vword hv, vword hv, List.map_inj_left] at e
    apply tableExt ht.1 hu.1
    intro i j hij
    have hi := rowBound hij
    have h := hv.2.2 i
    unfold InSkew at hij
    have hj : j = m.getD i 0 := by omega
    subst j
    exact e i (List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true hij.2⟩)

private def diag (q : ℕ) := fill [2,1] [3,2,1] (fun i => if i = q then 2 else 1)

private lemma shape (i j : ℕ) : InSkew [2,1] [3,2,1] i j ↔ i + j = 2 := by
  unfold InSkew
  rcases i with _ | _ | _ | i <;> simp <;> omega

private lemma diagSS (q : ℕ) : IsSkewSSYT [2,1] [3,2,1] (diag q) := by
  apply fillSS
  · intro i
    split <;> decide
  · intro i k j hi hk h
    rw [shape] at hi hk
    omega

private lemma diagWord (T : ℕ → ℕ → ℕ) :
    revReadWord [2,1] [3,2,1] T = [T 0 2, T 1 1, T 2 0] := by rfl

private lemma diagContent (q : ℕ) (hq : q ≤ 2) : HasContent [2,1] [3,2,1] (diag q) [2,1] := by
  intro a ha
  rw [diagWord]
  rcases a with _ | _ | _ | a
  · omega
  · have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · rw [out (by simp), List.count_eq_zero]
    simp [diag, fill] <;> split_ifs <;> omega

private lemma diagLR (q : ℕ) (hq : q = 1 ∨ q = 2) : IsLRTableau [2,1] [3,2,1] [2,1] (diag q) := by
  refine ⟨diagSS q, diagContent q (by omega), ?_⟩
  rw [diagWord]
  intro k hk a ha
  by_cases h : a = 1
  · subst a
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    rcases hq with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl <;> decide
  · have hn : a+1 ∉ [diag q 0 2, diag q 1 1, diag q 2 0] := by
      simp [diag, fill] <;> split_ifs <;> omega
    rw [List.count_eq_zero.mpr (fun hm => hn (List.mem_of_mem_take hm))]
    exact Nat.zero_le _

private lemma diagEq {q : ℕ} (ht : IsSkewSSYT [2,1] [3,2,1] T)
    (h₀ : T 0 2 = diag q 0 2) (h₁ : T 1 1 = diag q 1 1) (h₂ : T 2 0 = diag q 2 0) :
    T = diag q := by
  apply tableExt ht (diagSS q)
  intro i j h
  rw [shape] at h
  have : (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) := by omega
  rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> assumption

set_option maxHeartbeats 1000000 in
private lemma diagOnly (T : ℕ → ℕ → ℕ) (ht : IsLRTableau [2,1] [3,2,1] [2,1] T) :
    T = diag 1 ∨ T = diag 2 := by
  have hc : [T 0 2, T 1 1, T 2 0].count 1 = 2 := ht.2.1 1 le_rfl
  have hd : [T 0 2, T 1 1, T 2 0].count 2 = 1 := ht.2.1 2 (by decide)
  have he : [T 0 2].count 2 ≤ [T 0 2].count 1 := ht.2.2 1 (by rw [diagWord]; simp) 1 le_rfl
  have choices : (T 0 2 = 1 ∧ T 1 1 = 2 ∧ T 2 0 = 1) ∨
      (T 0 2 = 1 ∧ T 1 1 = 1 ∧ T 2 0 = 2) := by
    simp only [List.count_cons, List.count_nil, beq_iff_eq] at hc hd he
    split_ifs at hc hd he <;> omega
  rcases choices with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · exact Or.inl (diagEq ht.1 h₀ h₁ h₂)
  · exact Or.inr (diagEq ht.1 h₀ h₁ h₂)

private lemma different : diag 1 ≠ diag 2 := by
  intro h
  have e := congrFun (congrFun h 1) 1
  exact absurd e (by decide)

private lemma bad : ¬ IsLatticeWord (revReadWord [2,1] [3,2,1] (diag 0)) := by
  intro h
  have := h 1 (by decide) 1 le_rfl
  exact absurd this (by decide)

set_option maxHeartbeats 2000000 in
private lemma ortho : ∀ i j : Fin 5,
    charInner (Equiv.Perm (Fin 4)) (irrepS4 i) (irrepS4 j) = if i = j then 24 else 0 := by
  decide +kernel

private lemma fixConj (x s : Equiv.Perm (Fin 4)) :
    fixPts4 (x * s * x⁻¹) = fixPts4 s := by
  unfold fixPts4
  symm
  refine Finset.card_bij (fun i _ => x i) ?_ (fun _ _ _ _ h => x.injective h) ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change x (s (x.symm (x i))) = x i
    rw [Equiv.symm_apply_apply, hi]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨x.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, x.apply_symm_apply i⟩
    apply x.injective
    rw [Equiv.apply_symm_apply]
    exact hi

private lemma isClass (i : Fin 5) : IsClassFun (Equiv.Perm (Fin 4)) (irrepS4 i) := by
  intro x s
  have hs : Equiv.Perm.sign (x * s * x⁻¹) = Equiv.Perm.sign s := by
    rw [map_mul, map_mul, map_inv, mul_comm (Equiv.Perm.sign x), mul_assoc,
      mul_inv_cancel, mul_one]
  have hsq : fixPtsSq4 (x * s * x⁻¹) = fixPtsSq4 s := by
    change fixPts4 ((x * s * x⁻¹) * (x * s * x⁻¹)) = fixPts4 (s * s)
    rw [show (x * s * x⁻¹) * (x * s * x⁻¹) = x * (s * s) * x⁻¹ by group, fixConj]
  unfold irrepS4
  rw [hs, hsq, fixConj]

private def test (m l : List ℕ) (b : Bool) : Bool :=
  decide ((∀ i : Fin 4, m.getD i.val 0 ≤ l.getD i.val 0) ∧
    l.sum = m.sum + 2 ∧
    ∀ i : Fin 4, (if b then l.getD i.val 0 else l.getD (i.val+1) 0) ≤
      (if b then m.getD i.val 0 + 1 else m.getD i.val 0))

private lemma test_spec (m l : List ℕ) (b : Bool) (hm : m.length ≤ 4) (hl : l.length ≤ 4) :
    (if b then IsVertStrip m l 2 else IsHorizStrip m l 2) ↔ test m l b = true := by
  unfold test
  rw [decide_eq_true_eq]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, IsHorizStrip, IsVertStrip, PartSubset] <;>
    constructor
  all_goals
    first
    | exact fun ⟨a, c, d⟩ => ⟨fun i => a i.val, c, fun i => d i.val⟩
    | rintro ⟨a, c, d⟩
      refine ⟨?_, c, ?_⟩
      · intro i
        by_cases h : i < 4
        · exact a ⟨i, h⟩
        · rw [out (show m.length ≤ i by omega)]
          exact Nat.zero_le _
      · intro i
        by_cases h : i < 4
        · exact d ⟨i, h⟩
        · rw [out (l := l) (by omega)]
          exact Nat.zero_le _

set_option maxHeartbeats 2000000 in
private lemma small : ∀ (a b : Bool) (i : Fin 5),
    24 * charInner youngSubgroup22 (fun h => irrepS4 i h.1) (irrepS22 a b) =
      if test (if a then [1,1] else [2]) (partS4 i) b then 96 else 0 := by
  decide +kernel

private lemma bridge (a b : Bool) (i : Fin 5) :
    let m := if a then [1,1] else [2]
    let l := partS4 i
    let p := if b then IsVertStrip m l 2 else IsHorizStrip m l 2
    (p → charInner (Equiv.Perm (Fin 4)) (irrepS4 i)
      (indCharSum youngSubgroup22 (irrepS22 a b)) = 96) ∧
    (¬ p → charInner (Equiv.Perm (Fin 4)) (irrepS4 i)
      (indCharSum youngSubgroup22 (irrepS22 a b)) = 0) := by
  dsimp only
  have hm : (if a then [1,1] else [2] : List ℕ).length ≤ 4 := by cases a <;> decide
  have hl : (partS4 i).length ≤ 4 := by fin_cases i <;> decide
  rw [frob _ _ _ _ (isClass i), show (Fintype.card (Equiv.Perm (Fin 4)) : ℤ) = 24 by decide,
    small, test_spec _ _ b hm hl]
  exact ⟨fun h => if_pos h, fun h => if_neg h⟩

end LR

open LR in
theorem OMA.solution : type_of% @OMA.S_mo_300904.main :=
  ⟨frob, conjInd, pieri, dual,
    ⟨diag 1, diag 2, different, diagLR 1 (Or.inl rfl), diagLR 2 (Or.inr rfl), diagOnly⟩,
    ⟨diag 0, diagSS 0, diagContent 0 (by decide), bad⟩,
    ortho, bridge⟩

import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1

lemma erdos101_triangle_card_le_of_codegree {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ x y, G.Adj x y →
      (((Finset.univ : Finset V).filter fun z => G.Adj z x ∧ G.Adj z y).card : ℝ) ≤ b) :
    ((G.cliqueFinset 3).card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 * b := by
  classical
  let E := (Finset.univ : Finset (V × V)).filter fun e => G.Adj e.1 e.2
  let K (e : V × V) := (Finset.univ : Finset V).filter fun z => G.Adj z e.1 ∧ G.Adj z e.2
  let L (e : V × V) := (K e).image fun z => ({e.1, e.2, z} : Finset V)
  have hcover : G.cliqueFinset 3 ⊆ E.biUnion L := by
    intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp ht)
    refine Finset.mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    · change ({x, y, z} : Finset V) ∈ (K (x, y)).image (fun w => {x, y, w})
      refine Finset.mem_image.mpr ⟨z, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz.symm, hyz.symm⟩
  have hE : E.card ≤ Fintype.card V ^ 2 := by
    simpa only [Fintype.card_prod, pow_two] using (Finset.card_le_univ E)
  have hE' : (E.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
    exact_mod_cast hE
  calc
    ((G.cliqueFinset 3).card : ℝ) ≤ ((E.biUnion L).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ E.sum (fun e => ((L e).card : ℝ)) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ E.sum (fun _ => b) := by
      apply Finset.sum_le_sum
      intro e he
      have he' : G.Adj e.1 e.2 :=
        (Finset.mem_filter.mp (show e ∈ Finset.univ.filter
          (fun p : V × V => G.Adj p.1 p.2) from he)).2
      have hL : (L e).card ≤ (K e).card := Finset.card_image_le
      exact (Nat.cast_le.mpr hL).trans (h e.1 e.2 he')
    _ = (E.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card V : ℝ) ^ 2 * b := mul_le_mul_of_nonneg_right hE' hb

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H1 := by
  classical
  unfold H1
  intro ε hε
  let d : ℝ := ε / 2
  let δ : ℝ := SimpleGraph.triangleRemovalBound d
  let a : ℝ := min d (δ / 2)
  have hd : 0 < d := half_pos hε
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hd
  have ha : 0 < a := lt_min hd (half_pos hδ)
  have had : a ≤ d := min_le_left _ _
  have haδ : a < δ := (min_le_right d (δ / 2)).trans_lt (half_lt_self hδ)
  refine ⟨a, ha, 1, ?_⟩
  intro α β _ _ U C B hN hC hB hUnique
  let r (x y : α) : Prop := x ≠ y ∧ ∃ n ∈ C, x ∈ B n ∧ y ∈ B n
  change ∃ D ⊆ C, ∃ W : β → Finset α,
    a * (U.card : ℝ) ^ 2 ≤ D.card ∧
    ∀ n ∈ D, W n ⊆ U ∧ a * (U.card : ℝ) ≤ (W n).card ∧
      ∃ x ∈ B n, ∃ y ∈ B n, x ≠ y ∧ ∀ p ∈ W n, r p x ∧ r p y
  let K (x y : α) := U.filter fun p => r p x ∧ r p y
  let good (n : β) : Prop :=
    ∃ x ∈ B n, ∃ y ∈ B n, x ≠ y ∧ a * (U.card : ℝ) ≤ (K x y).card
  let D := C.filter good
  let E := C \ D
  have hDC : D ⊆ C := Finset.filter_subset _ _
  have hEC : E ⊆ C := fun _ hn => (Finset.mem_sdiff.mp hn).1
  have hDcard : a * (U.card : ℝ) ^ 2 ≤ D.card := by
    by_contra hD
    have hsplit : (E.card : ℝ) + (D.card : ℝ) = (C.card : ℝ) := by
      exact_mod_cast (show E.card + D.card = C.card from
        Finset.card_sdiff_add_card_eq_card hDC)
    have hDsmall : (D.card : ℝ) < d * (U.card : ℝ) ^ 2 :=
      (lt_of_not_ge hD).trans_le (mul_le_mul_of_nonneg_right had (sq_nonneg _))
    have htC : 2 * (d * (U.card : ℝ) ^ 2) ≤ (C.card : ℝ) := by
      calc
        _ = ε * (U.card : ℝ) ^ 2 := by dsimp [d]; ring
        _ ≤ _ := hC
    have hEdense : d * (U.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
      linarith only [hsplit, hDsmall, htC]
    have hsmall {n : β} (hn : n ∈ E) {x y : α}
        (hx : x ∈ B n) (hy : y ∈ B n) (hne : x ≠ y) :
        ((K x y).card : ℝ) ≤ a * (U.card : ℝ) := by
      have hn' : ¬ a * (U.card : ℝ) ≤ (K x y).card := by
        intro hk
        exact (Finset.mem_sdiff.mp hn).2
          (Finset.mem_filter.mpr ⟨hEC hn, ⟨x, hx, y, hy, hne, hk⟩⟩)
      exact (lt_of_not_ge hn').le
    let V := {x : α // x ∈ U}
    letI : Fintype V := inferInstanceAs (Fintype {x : α // x ∈ U})
    letI : DecidableEq V := inferInstanceAs (DecidableEq {x : α // x ∈ U})
    have hV : Fintype.card V = U.card := Fintype.card_coe U
    let G : SimpleGraph V := {
      Adj := fun x y => x.val ≠ y.val ∧ ∃ n ∈ E, x.val ∈ B n ∧ y.val ∈ B n
      symm := by
        first | constructor | skip
        intro x y h
        obtain ⟨hne, n, hn, hx, hy⟩ := h
        exact ⟨hne.symm, n, hn, hy, hx⟩
      loopless := by
        first | constructor | skip
        intro x h
        exact h.1 rfl }
    letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
    have hmono {x y : V} (hxy : G.Adj x y) : r x.val y.val := by
      obtain ⟨hne, n, hn, hx, hy⟩ := hxy
      exact ⟨hne, n, hEC hn, hx, hy⟩
    let P (n : β) : Finset V := (B n).subtype fun x => x ∈ U
    have hPmem {n : β} {x : V} (hx : x ∈ P n) : x.val ∈ B n :=
      Finset.mem_subtype.mp hx
    have hPcard (n : β) (hn : n ∈ E) : (P n).card = 4 := by
      change ((B n).subtype (fun x => x ∈ U)).card = 4
      have hf : (B n).filter (fun x => x ∈ U) = B n :=
        Finset.filter_eq_self.mpr fun _ hx => (hB n (hEC hn)).1 hx
      rw [Finset.card_subtype, hf]
      exact (hB n (hEC hn)).2
    have hT : ∀ i : {n : β // n ∈ E}, ∃ t ⊆ P i.val, t.card = 3 := by
      intro i
      apply Finset.exists_subset_card_eq
      rw [hPcard i.val i.property]
      norm_num
    choose T hTsub hTcard using hT
    have hpair {i j : {n : β // n ∈ E}} {x y : V}
        (hxi : x ∈ T i) (hyi : y ∈ T i) (hxj : x ∈ T j) (hyj : y ∈ T j)
        (hne : x ≠ y) : i = j := by
      apply Subtype.ext
      exact hUnique i.val (hEC i.property) j.val (hEC j.property)
        x.val (hPmem (hTsub i hxi)) y.val (hPmem (hTsub i hyi))
        (fun h => hne (Subtype.ext h)) (hPmem (hTsub j hxj)) (hPmem (hTsub j hyj))
    have hTi : Function.Injective T := by
      intro i j hij
      have hi : 1 < (T i).card := by rw [hTcard i]; norm_num
      obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp hi
      exact hpair hx hy (hij ▸ hx) (hij ▸ hy) hne
    let S : Finset (Finset V) := E.attach.image T
    have hSc : S.card = E.card := by
      change (E.attach.image T).card = E.card
      rw [Finset.card_image_of_injective _ hTi, Finset.card_attach]
    have hSs : S ⊆ G.cliqueFinset 3 := by
      intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show t ∈ E.attach.image T from ht)
      apply SimpleGraph.mem_cliqueFinset_iff.mpr
      refine ⟨?_, hTcard i⟩
      intro x hx y hy hne
      exact ⟨fun h => hne (Subtype.ext h), i.val, i.property,
        hPmem (hTsub i hx), hPmem (hTsub i hy)⟩
    have hSp : (S : Set (Finset V)).Pairwise
        (fun s t => ((s : Set V) ∩ (t : Set V)).Subsingleton) := by
      intro s hs t ht hst
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show s ∈ E.attach.image T from hs)
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (show t ∈ E.attach.image T from ht)
      intro x hx y hy
      change x ∈ T i ∧ x ∈ T j at hx
      change y ∈ T i ∧ y ∈ T j at hy
      by_contra hne
      exact hst (congrArg T (hpair hx.1 hy.1 hx.2 hy.2 hne))
    have hFar : G.FarFromTriangleFree d := by
      apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles S hSs hSp
      simpa only [Nat.cast_pow, hV, hSc] using hEdense
    have hLower : δ * (U.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
      simpa only [δ, Nat.cast_pow, hV] using hFar.le_card_cliqueFinset
    have hcode (x y : V) (hxy : G.Adj x y) :
        (((Finset.univ : Finset V).filter fun z => G.Adj z x ∧ G.Adj z y).card : ℝ) ≤
          a * (U.card : ℝ) := by
      let F := (Finset.univ : Finset V).filter fun z => G.Adj z x ∧ G.Adj z y
      have hf : F ⊆ (K x.val y.val).subtype (fun z : α => z ∈ U) := by
        intro z hz
        have hz' : G.Adj z x ∧ G.Adj z y :=
          (Finset.mem_filter.mp (show z ∈ Finset.univ.filter
            (fun w : V => G.Adj w x ∧ G.Adj w y) from hz)).2
        exact Finset.mem_subtype.mpr
          (Finset.mem_filter.mpr ⟨z.property, hmono hz'.1, hmono hz'.2⟩)
      have hcard : F.card ≤ (K x.val y.val).card := by
        apply (Finset.card_le_card hf).trans
        rw [Finset.card_subtype]
        exact Finset.card_filter_le _ _
      obtain ⟨hne, n, hn, hx, hy⟩ := hxy
      exact (Nat.cast_le.mpr hcard).trans (hsmall hn hx hy hne)
    have hUpper : ((G.cliqueFinset 3).card : ℝ) ≤ a * (U.card : ℝ) ^ 3 := by
      calc
        _ ≤ (Fintype.card V : ℝ) ^ 2 * (a * (U.card : ℝ)) :=
          erdos101_triangle_card_le_of_codegree G _ (by positivity) hcode
        _ = _ := by rw [hV]; ring
    have hu : 0 < (U.card : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    exact (not_lt_of_ge (hLower.trans hUpper))
      (mul_lt_mul_of_pos_right haδ (pow_pos hu 3))
  have hex : ∀ i : {n : β // n ∈ D}, ∃ w : Finset α,
      w ⊆ U ∧ a * (U.card : ℝ) ≤ w.card ∧
      ∃ x ∈ B i.val, ∃ y ∈ B i.val, x ≠ y ∧ ∀ p ∈ w, r p x ∧ r p y := by
    intro i
    have hi : good i.val :=
      (Finset.mem_filter.mp (show i.val ∈ C.filter good from i.property)).2
    obtain ⟨x, hx, y, hy, hne, hk⟩ := hi
    refine ⟨K x y, Finset.filter_subset _ _, hk, x, hx, y, hy, hne, ?_⟩
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  choose W hW using hex
  let W' (n : β) : Finset α := if hn : n ∈ D then W ⟨n, hn⟩ else ∅
  refine ⟨D, hDC, W', hDcard, ?_⟩
  intro n hn
  simpa only [W', dif_pos hn] using hW (⟨n, hn⟩ : {m : β // m ∈ D})

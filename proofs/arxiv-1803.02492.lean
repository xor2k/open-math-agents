import OMAStatements.S_arxiv_1803_02492

namespace OMA.S_arxiv_1803_02492

open Finset
open scoped BigOperators

private abbrev Vertex (m : ℕ) := Fin m × Bool

private def coordinate {m : ℕ} (x : Vertex m) : ℕ :=
  x.1.val + if x.2 then m else 0

private def encode (n : ℕ) (x : Vertex (n + 1)) : ZMod (2 * n + 2) :=
  (coordinate x : ℕ)

private lemma val_encode (n : ℕ) (x : Vertex (n + 1)) :
    (encode n x).val = coordinate x := by
  apply ZMod.val_natCast_of_lt
  have hx := x.1.isLt
  rcases x with ⟨x, b⟩
  cases b <;> simp [coordinate] at * <;> omega

private noncomputable def vertexEquiv (n : ℕ) : Vertex (n + 1) ≃ ZMod (2 * n + 2) :=
  Equiv.ofBijective (encode n) (by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      have h' := congrArg ZMod.val h
      simp only [val_encode] at h'
      have ha := a.isLt
      have hb := b.isLt
      cases i <;> cases j <;> simp [coordinate] at h' ⊢ <;>
        first | exact Fin.ext (by omega) | omega
    · intro x
      have hx := x.val_lt
      by_cases h : x.val < n + 1
      · refine ⟨(⟨x.val, h⟩, false), ZMod.val_injective _ ?_⟩
        simp [val_encode, coordinate]
      · refine ⟨(⟨x.val - (n + 1), by omega⟩, true), ZMod.val_injective _ ?_⟩
        simp [val_encode, coordinate]
        omega)

private lemma val_cyclicSub (n : ℕ) (a x : ZMod (2 * n + 2)) :
    (x - a).val = if a.val ≤ x.val then x.val - a.val else 2 * n + 2 - (a.val - x.val) := by
  split_ifs with h
  · exact ZMod.val_sub h
  · rw [← neg_sub, ZMod.neg_val, if_neg (sub_ne_zero.mpr ?_), ZMod.val_sub (by omega)]
    intro e
    exact h (by rw [e])

private def inArc {m : ℕ} (a x : Vertex m) : Prop :=
  if a.2 = x.2 then a.1 ≤ x.1 else x.1 ≤ a.1

private instance {m : ℕ} (a x : Vertex m) : Decidable (inArc a x) :=
  inferInstanceAs (Decidable (if a.2 = x.2 then a.1 ≤ x.1 else x.1 ≤ a.1))

private lemma mem_halfDisk_encode (n : ℕ) (a x : Vertex (n + 1)) :
    vertexEquiv n x ∈ halfDisk n (vertexEquiv n a) ↔ inArc a x := by
  change encode n x ∈ halfDisk n (encode n a) ↔ inArc a x
  simp only [halfDisk, mem_filter, mem_univ, true_and, val_cyclicSub, val_encode]
  rcases a with ⟨a, i⟩
  rcases x with ⟨x, j⟩
  have ha := a.isLt
  have hx := x.isLt
  cases i <;> cases j <;>
    simp only [coordinate, inArc, Fin.le_def, Bool.false_eq_true, Bool.true_eq_false,
      if_true, if_false, add_zero] <;> split_ifs <;> omega

private lemma anchored (n : ℕ) {S : Finset (ZMod (2 * n + 2))} (hS : S.Nonempty) :
    (∃ i, S ⊆ halfDisk n i) ↔ ∃ a ∈ S, S ⊆ halfDisk n a := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun x => (x - i).val) hS
    refine ⟨a, ha, fun x hx => ?_⟩
    have hle := hmin x hx
    have hxi := hi hx
    simp only [halfDisk, mem_filter, mem_univ, true_and] at hxi ⊢
    rw [show x - a = (x - i) - (a - i) by abel, ZMod.val_sub hle]
    omega
  · rintro ⟨a, _, ha⟩
    exact ⟨a, ha⟩

private def covers {m : ℕ} (S : Finset (Vertex m)) : Prop :=
  ∃ a ∈ S, ∀ x ∈ S, inArc a x

private instance {m : ℕ} (S : Finset (Vertex m)) : Decidable (covers S) :=
  inferInstanceAs (Decidable (∃ a ∈ S, ∀ x ∈ S, inArc a x))

private def quads (m : ℕ) : Finset (Finset (Vertex m)) :=
  univ.powersetCard 4

private lemma mem_quads {m : ℕ} {S : Finset (Vertex m)} : S ∈ quads m ↔ S.card = 4 := by
  simp [quads]

private lemma card_cover (n : ℕ) :
    (Q₁ n).card = ((quads (n + 1)).filter covers).card := by
  let e := vertexEquiv n
  have hm (S : Finset (Vertex (n + 1))) :
      S.map e.toEmbedding ∈ Q₁ n ↔ S ∈ (quads (n + 1)).filter covers := by
    simp only [Q₁, mem_filter, mem_powersetCard, subset_univ, true_and, card_map, mem_quads]
    refine and_congr_right fun hcard => ?_
    rw [anchored n (card_pos.mp (by rw [card_map, hcard]; decide))]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      exact ⟨b, hb, fun x hx => (mem_halfDisk_encode n b x).mp (h (mem_map_of_mem _ hx))⟩
    · rintro ⟨a, ha, h⟩
      refine ⟨e a, mem_map_of_mem _ ha, ?_⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact (mem_halfDisk_encode n a y).mpr (h y hy)
  symm
  refine card_nbij (map e.toEmbedding) (fun S h => (hm S).mpr h)
    (fun _ _ _ _ h => map_injective _ h) ?_
  intro S hS
  have he : (S.map e.symm.toEmbedding).map e.toEmbedding = S := by
    simp [map_map, Function.Embedding.trans]
  exact ⟨S.map e.symm.toEmbedding, (hm _).mp (he.symm ▸ hS), he⟩

private def patterns (k : ℕ) : Finset (Finset (Vertex k)) :=
  (quads k).filter fun S => S.image Prod.fst = univ

private def coveredPatterns (k : ℕ) : Finset (Finset (Vertex k)) :=
  (patterns k).filter covers

private def clockwise {k : ℕ} (a x : Vertex k) : ℕ :=
  if coordinate a ≤ coordinate x then coordinate x - coordinate a
  else 2 * k - (coordinate a - coordinate x)

/-- In the clockwise order beginning at the first vertex of a containing arc,
replace the second vertex by its antipode. -/
private def flipSecond {k : ℕ} (S : Finset (Vertex k)) : Finset (Vertex k) :=
  let vertices := (List.finRange k).flatMap fun i => [(i, false), (i, true)]
  match vertices.find? (fun a => decide (a ∈ S ∧ ∀ x ∈ S, inArc a x)) with
  | none => S
  | some a =>
    match vertices.find? (fun b =>
        decide (b ∈ S ∧ b ≠ a ∧ ∀ x ∈ S, x = a ∨ clockwise a b ≤ clockwise a x)) with
    | some b => insert (b.1, !b.2) (S.erase b)
    | none => S

/-- On the ordered antipodal classes of a quadrilateral, the flip pairs the
covered patterns with the uncovered ones, except for the pattern of two full pairs. -/
private lemma pattern_flip (k : ℕ) (hk : k ≤ 4) :
    ((coveredPatterns k).image flipSecond).card = (coveredPatterns k).card ∧
    (coveredPatterns k).image flipSecond =
      (patterns k).filter (fun S => ¬ covers S ∧ k ≠ 2) ∧
    ((patterns k).filter (fun S => ¬ covers S ∧ k = 2)).card = if k = 2 then 1 else 0 := by
  interval_cases k <;> decide +kernel

private lemma pattern_count (k : ℕ) :
    (patterns k).card = 2 * (coveredPatterns k).card + (if k = 2 then 1 else 0) := by
  by_cases hk : k ≤ 4
  · obtain ⟨hinj, himage, htwo⟩ := pattern_flip k hk
    have hsplit := card_filter_add_card_filter_not (s := patterns k) (p := covers)
    have hout := card_filter_add_card_filter_not
      (s := (patterns k).filter (fun S => ¬ covers S)) (p := fun _ => k = 2)
    rw [filter_filter, filter_filter, ← himage, htwo, hinj] at hout
    change _ + _ = _ at hsplit
    unfold coveredPatterns at *
    omega
  · have hempty : patterns k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hS
      obtain ⟨hcard, himage⟩ := mem_filter.mp hS
      have hle := card_image_le (s := S) (f := Prod.fst)
      rw [himage, card_univ, Fintype.card_fin, mem_quads.mp hcard] at hle
      contradiction
    have hne : k ≠ 2 := by omega
    simp [coveredPatterns, hempty, hne]

private def classes {m : ℕ} (S : Finset (Vertex m)) : Finset (Fin m) :=
  S.image Prod.fst

private def liftVertices {k m : ℕ} (e : Fin k ↪o Fin m) : Vertex k ↪ Vertex m :=
  e.toEmbedding.prodMap (Function.Embedding.refl Bool)

private lemma inArc_lift {k m : ℕ} (e : Fin k ↪o Fin m) (a x : Vertex k) :
    inArc (liftVertices e a) (liftVertices e x) ↔ inArc a x := by
  change (if a.2 = x.2 then e a.1 ≤ e x.1 else e x.1 ≤ e a.1) ↔ _
  simp only [inArc]
  split_ifs <;> exact e.le_iff_le

private lemma covers_lift {k m : ℕ} (e : Fin k ↪o Fin m) (S : Finset (Vertex k)) :
    covers (S.map (liftVertices e)) ↔ covers S := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    exact ⟨b, hb, fun x hx => (inArc_lift e b x).mp (h _ (mem_map_of_mem _ hx))⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨_, mem_map_of_mem _ ha, ?_⟩
    exact forall_mem_map.mpr fun x hx => (inArc_lift e a x).mpr (h x hx)

private lemma classes_lift {k m : ℕ} (e : Fin k ↪o Fin m) (S : Finset (Vertex k)) :
    classes (S.map (liftVertices e)) = (classes S).map e.toEmbedding := by
  simp only [classes, map_eq_image, image_image]
  rfl

/-- Reindexing the antipodal classes in increasing order preserves containment
in a semicircle. -/
private lemma card_fiber {m : ℕ} (D : Finset (Fin m))
    (p : Finset (Vertex m) → Prop) (q : Finset (Vertex D.card) → Prop)
    [DecidablePred p] [DecidablePred q]
    (hp : ∀ S, p (S.map (liftVertices (D.orderEmbOfFin rfl))) ↔ q S) :
    ((quads m).filter (fun S => p S ∧ classes S = D)).card =
      ((patterns D.card).filter q).card := by
  let e := D.orderEmbOfFin rfl
  let f := liftVertices e
  have he : univ.map e.toEmbedding = D := D.map_orderEmbOfFin_univ rfl
  have hm (S : Finset (Vertex D.card)) :
      S.map f ∈ (quads m).filter (fun S => p S ∧ classes S = D) ↔
        S ∈ (patterns D.card).filter q := by
    have hc : classes (S.map f) = D ↔ classes S = univ := by
      change classes (S.map (liftVertices e)) = D ↔ _
      rw [classes_lift]
      exact ⟨fun h => map_injective e.toEmbedding (h.trans he.symm),
        fun h => (congrArg (Finset.map e.toEmbedding) h).trans he⟩
    rw [mem_filter, mem_filter, patterns, mem_filter, mem_quads, mem_quads, card_map, hc]
    change (_ ∧ p (S.map (liftVertices (D.orderEmbOfFin rfl))) ∧ _) ↔ _
    rw [hp S]
    tauto
  symm
  refine card_nbij (map f) (fun S hS => (hm S).mpr hS) (fun _ _ _ _ h => map_injective f h) ?_
  intro S hS
  have hD := (mem_filter.mp hS).2.2
  let T := S.preimage f f.injective.injOn
  have hT : T.map f = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hy
    · intro hx
      have hxD : x.1 ∈ D := hD ▸ mem_image_of_mem Prod.fst hx
      rw [← he] at hxD
      obtain ⟨j, _, hj⟩ := mem_map.mp hxD
      have hf : f (j, x.2) = x := Prod.ext hj rfl
      exact mem_map.mpr ⟨(j, x.2), mem_preimage.mpr (hf.symm ▸ hx), hf⟩
  exact ⟨T, (hm T).mp (hT.symm ▸ hS), hT⟩

private lemma fiber_count {m : ℕ} (D : Finset (Fin m)) :
    ((quads m).filter (fun S => classes S = D)).card =
      2 * (((quads m).filter covers).filter (fun S => classes S = D)).card +
        (if D.card = 2 then 1 else 0) := by
  have h₁ := card_fiber D (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
  have h₂ := card_fiber D covers covers (covers_lift (D.orderEmbOfFin rfl))
  simp only [true_and, filter_true] at h₁
  rw [filter_filter, h₂, h₁]
  exact pattern_count D.card

private lemma count_quads (m : ℕ) :
    (2 * m).choose 4 = 2 * ((quads m).filter covers).card + m.choose 2 := by
  let allClasses := (univ : Finset (Fin m)).powerset
  have h₁ : (quads m).card =
      ∑ D ∈ allClasses, ((quads m).filter (fun S => classes S = D)).card :=
    card_eq_sum_card_fiberwise (fun S _ => mem_powerset.mpr (subset_univ (classes S)))
  have h₂ : ((quads m).filter covers).card =
      ∑ D ∈ allClasses, (((quads m).filter covers).filter (fun S => classes S = D)).card :=
    card_eq_sum_card_fiberwise (fun S _ => mem_powerset.mpr (subset_univ (classes S)))
  have h₃ : (∑ D ∈ allClasses, if D.card = 2 then 1 else 0) = m.choose 2 := by
    rw [sum_boole]
    have heq : allClasses.filter (fun D => D.card = 2) =
        (univ : Finset (Fin m)).powersetCard 2 := by
      ext D
      simp [allClasses]
    simp [heq]
  have h₄ : (quads m).card = (2 * m).choose 4 := by
    simp [quads, Fintype.card_prod, Nat.mul_comm]
  rw [← h₄, h₁]
  simp_rw [fiber_count]
  rw [sum_add_distrib, ← mul_sum, ← h₂, h₃]

private theorem count_halfDisks (n : ℕ) :
    (2 * n + 2).choose 4 = 2 * (Q₁ n).card + (n + 1).choose 2 := by
  rw [card_cover, show 2 * n + 2 = 2 * (n + 1) by omega]
  exact count_quads (n + 1)

end OMA.S_arxiv_1803_02492

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_02492.main := by
  intro n _
  have h := OMA.S_arxiv_1803_02492.count_halfDisks n
  have hq := congrArg (fun a : ℕ => (a : ℚ)) h
  push_cast at hq
  linarith

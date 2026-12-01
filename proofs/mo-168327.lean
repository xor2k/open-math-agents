import OMAStatements.S_mo_168327

open scoped BigOperators
open OMA.S_mo_168327

namespace OMA.MeanLength

private noncomputable def column {n : ℕ} (i : Fin n) : ℝ := (i.val % 2 : ℕ)

private noncomputable def height {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / (n + 1)

private noncomputable def point {n : ℕ} (i : Fin n) : Point :=
  WithLp.toLp 2 ![column i, height i]

@[simp] private lemma point_zero {n : ℕ} (i : Fin n) : point i 0 = column i := rfl

@[simp] private lemma point_one {n : ℕ} (i : Fin n) : point i 1 = height i := rfl

private lemma column_eq {n : ℕ} (i j : Fin n) :
    column i = column j ↔ i.val % 2 = j.val % 2 := by
  simp [column]

private lemma column_cases {n : ℕ} (i : Fin n) : column i = 0 ∨ column i = 1 := by
  have hi : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hi with hi | hi <;> simp [column, hi]

private lemma height_strictMono (n : ℕ) : StrictMono (@height n) := by
  intro i j hij
  exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by exact_mod_cast hij)

private lemma point_injective (n : ℕ) : Function.Injective (@point n) := by
  intro i j h
  exact (height_strictMono n).injective (congrArg (fun p : Point => p 1) h)

private lemma in_square {n : ℕ} (i : Fin n) (d : Fin 2) :
    point i d ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases d
  · change column i ∈ Set.Icc (0 : ℝ) 1
    rcases column_cases i with h | h <;> rw [h] <;> norm_num
  · change height i ∈ Set.Icc (0 : ℝ) 1
    refine ⟨by unfold height; positivity, (div_le_iff₀ (by positivity)).2 ?_⟩
    have hi : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast i.isLt
    linarith

private noncomputable def edge {n : ℕ} (i j : Fin n) : Set Point :=
  segment ℝ (point i) (point j)

private lemma edge_symm {n : ℕ} (i j : Fin n) : edge i j = edge j i :=
  segment_symm ℝ _ _

private lemma left_mem {n : ℕ} (i j : Fin n) : point i ∈ edge i j :=
  left_mem_segment ℝ _ _

private lemma right_mem {n : ℕ} (i j : Fin n) : point j ∈ edge i j :=
  right_mem_segment ℝ _ _

private lemma mem_edge {n : ℕ} {i j : Fin n} {p : Point} :
    p ∈ edge i j ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap (point i) (point j) t = p := by
  rw [edge, segment_eq_image_lineMap]
  rfl

private lemma line_coord {n : ℕ} (i j : Fin n) (t : ℝ) (d : Fin 2) :
    AffineMap.lineMap (point i) (point j) t d =
      (1 - t) * point i d + t * point j d := by
  simp [AffineMap.lineMap_apply_module]

private lemma on_vertical {n : ℕ} {i j : Fin n} {p : Point}
    (hc : column i = column j) (hp : p ∈ edge i j) : p 0 = column i := by
  obtain ⟨t, _, rfl⟩ := mem_edge.mp hp
  rw [line_coord, point_zero, point_zero, ← hc]
  ring

private lemma edge_height {n : ℕ} {i j : Fin n} {p : Point}
    (hij : i ≤ j) (hp : p ∈ edge i j) : p 1 ∈ Set.Icc (height i) (height j) := by
  have hle := (height_strictMono n).monotone hij
  obtain ⟨t, ht, rfl⟩ := mem_edge.mp hp
  rw [Set.mem_Icc, line_coord, point_one, point_one]
  obtain ⟨ht₀, ht₁⟩ := ht
  constructor
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr hle)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hle)]

private lemma left_of_coord {n : ℕ} {i j : Fin n} {p : Point} {d : Fin 2}
    (hp : p ∈ edge i j) (hd : point i d ≠ point j d) (he : p d = point i d) :
    p = point i := by
  obtain ⟨t, _, rfl⟩ := mem_edge.mp hp
  rw [line_coord] at he
  have ht : t * (point j d - point i d) = 0 := by linarith
  rw [(mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hd.symm)]
  exact AffineMap.lineMap_apply_zero _ _

private lemma right_of_coord {n : ℕ} {i j : Fin n} {p : Point} {d : Fin 2}
    (hp : p ∈ edge i j) (hd : point i d ≠ point j d) (he : p d = point j d) :
    p = point j :=
  left_of_coord (edge_symm i j ▸ hp) hd.symm he

private lemma index_bounds {n : ℕ} {i j k : Fin n} (hij : i ≤ j)
    (hp : point k ∈ edge i j) : i ≤ k ∧ k ≤ j := by
  have hh : height k ∈ Set.Icc (height i) (height j) := edge_height hij hp
  exact ⟨(height_strictMono n).le_iff_le.mp hh.1, (height_strictMono n).le_iff_le.mp hh.2⟩

private lemma edge_indices {n : ℕ} {i j a b : Fin n} (hij : i ≤ j) (hab : a ≤ b)
    (he : edge i j = edge a b) : i = a ∧ j = b := by
  have h₁ := index_bounds hab (he ▸ left_mem i j)
  have h₂ := index_bounds hab (he ▸ right_mem i j)
  have h₃ := index_bounds hij (he.symm ▸ left_mem a b)
  have h₄ := index_bounds hij (he.symm ▸ right_mem a b)
  exact ⟨le_antisymm h₃.1 h₁.1, le_antisymm h₂.2 h₄.2⟩

private lemma edge_available {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    edge i j ∈ availableEdges (@point n) := by
  classical
  exact Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (point_injective n).ne hij⟩, rfl⟩

private lemma available_edge {n : ℕ} {s : Set Point} (hs : s ∈ availableEdges (@point n)) :
    ∃ i j : Fin n, i < j ∧ s = edge i j := by
  classical
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hs
  have hne : i ≠ j := fun h => (Finset.mem_filter.mp hij).2 (congrArg point h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, rfl⟩
  · exact ⟨j, i, h, edge_symm i j⟩

private lemma endpoint_mem {n : ℕ} {i j : Fin n} {p : Point}
    (hij : i ≠ j) (hp : p = point i ∨ p = point j) : p ∈ endpoints (@point n) (edge i j) :=
  ⟨i, j, (point_injective n).ne hij, rfl, hp⟩

private lemma endpoint_cases {n : ℕ} {i j : Fin n} {p : Point} (hij : i < j)
    (hp : p ∈ endpoints (@point n) (edge i j)) : p = point i ∨ p = point j := by
  obtain ⟨a, b, hab, he, hp⟩ := hp
  have hne : a ≠ b := fun h => hab (congrArg point h)
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨rfl, rfl⟩ := edge_indices h.le hij.le he
    exact hp
  · obtain ⟨rfl, rfl⟩ := edge_indices h.le hij.le ((edge_symm b a).trans he)
    exact hp.symm

private lemma vertical_mem {n : ℕ} {i j k : Fin n} (hik : i ≤ k) (hkj : k ≤ j)
    (hij : column i = column j) (hki : column k = column i) : point k ∈ edge i j := by
  have hm := (height_strictMono n).monotone
  have hk : height k ∈ segment ℝ (height i) (height j) := by
    rw [segment_eq_Icc (hm (hik.trans hkj))]
    exact ⟨hm hik, hm hkj⟩
  rw [segment_eq_image_lineMap] at hk
  obtain ⟨t, ht, he⟩ := hk
  refine mem_edge.mpr ⟨t, ht, ?_⟩
  apply PiLp.ext
  intro d
  fin_cases d
  · simpa using on_vertical hij (mem_edge.mpr ⟨t, ht, rfl⟩) |>.trans hki.symm
  · simpa [line_coord, AffineMap.lineMap_apply_ring] using he

private lemma mem_graphs {n : ℕ} {x : Fin n → Point} {G : Finset (Set Point)} :
    G ∈ noncrossingGraphs x ↔ G ⊆ availableEdges x ∧
      ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s ∩ t ⊆ endpoints x s ∩ endpoints x t := by
  classical
  simp [noncrossingGraphs]

private lemma one_step {n : ℕ} {i j : Fin n} (h : j.val = i.val + 1) :
    column i ≠ column j := by
  rw [Ne, column_eq]
  omega

private lemma two_steps {n : ℕ} {i j : Fin n} (h : j.val = i.val + 2) :
    column i = column j := by
  rw [column_eq]
  omega

private lemma vertical_vertex {n : ℕ} {i j k : Fin n} (h : j.val = i.val + 2)
    (hp : point k ∈ edge i j) : point k = point i ∨ point k = point j := by
  have hle : i ≤ j := by omega
  obtain ⟨hik, hkj⟩ := index_bounds hle hp
  have hc : column k = column i := on_vertical (two_steps h) hp
  have hmod := (column_eq k i).mp hc
  have hk : k.val = i.val ∨ k.val = j.val := by omega
  exact hk.imp (fun e => congrArg point (Fin.ext e)) (fun e => congrArg point (Fin.ext e))

private lemma at_boundary {n : ℕ} {i j : Fin n} {p : Point}
    (hc : column i ≠ column j) (hp : p ∈ edge i j) (hx : p 0 = 0 ∨ p 0 = 1) :
    p = point i ∨ p = point j := by
  have h : p 0 = column i ∨ p 0 = column j := by
    rcases column_cases i with hi | hi <;> rcases column_cases j with hj | hj <;>
      simp_all [or_comm]
  exact h.imp (left_of_coord (d := 0) hp hc) (right_of_coord (d := 0) hp hc)

private lemma apart_edges {n : ℕ} {i j a b : Fin n} {p : Point}
    (hij : i < j) (hab : a < b) (hja : j ≤ a) (hp : p ∈ edge i j) (hq : p ∈ edge a b) :
    p = point j ∧ p = point a := by
  have hh := (height_strictMono n).monotone hja
  have hp' := (edge_height hij.le hp).2
  have hq' := (edge_height hab.le hq).1
  exact ⟨right_of_coord (d := 1) hp (height_strictMono n hij).ne (by simp only [point_one]; linarith),
    left_of_coord (d := 1) hq (height_strictMono n hab).ne (by simp only [point_one]; linarith)⟩

private lemma mixed_edges {n : ℕ} {i j a b : Fin n} {p : Point}
    (hs : j.val = i.val + 1) (ht : b.val = a.val + 2)
    (hp : p ∈ edge i j) (hq : p ∈ edge a b) :
    (p = point i ∨ p = point j) ∧ (p = point a ∨ p = point b) := by
  have hx := on_vertical (two_steps ht) hq
  have he := at_boundary (one_step hs) hp (hx ▸ column_cases a)
  exact ⟨he, by rcases he with rfl | rfl <;> exact vertical_vertex ht hq⟩

private lemma chosen_compatible {n : ℕ} {i j a b : Fin n}
    (hij : i < j) (hab : a < b)
    (hs : j.val = i.val + 1 ∨ j.val = i.val + 2)
    (ht : b.val = a.val + 1 ∨ b.val = a.val + 2)
    (hne : edge i j ≠ edge a b) :
    edge i j ∩ edge a b ⊆ endpoints (@point n) (edge i j) ∩ endpoints (@point n) (edge a b) := by
  intro p ⟨hp, hq⟩
  have separate (h : j ≤ a ∨ b ≤ i) :
      (p = point i ∨ p = point j) ∧ (p = point a ∨ p = point b) := by
    rcases h with h | h
    · obtain ⟨r, s⟩ := apart_edges hij hab h hp hq
      exact ⟨Or.inr r, Or.inl s⟩
    · obtain ⟨r, s⟩ := apart_edges hab hij h hq hp
      exact ⟨Or.inl s, Or.inr r⟩
  have no_same_start (hlen : j.val - i.val = b.val - a.val) : i.val ≠ a.val := by
    intro h
    have hjb : j.val = b.val := by omega
    exact hne (congrArg₂ edge (Fin.ext h) (Fin.ext hjb))
  have hends : (p = point i ∨ p = point j) ∧ (p = point a ∨ p = point b) := by
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · have hh := no_same_start (by omega)
      exact separate (by omega)
    · exact mixed_edges hs ht hp hq
    · exact (mixed_edges ht hs hq hp).symm
    · have hh := no_same_start (by omega)
      have hc := (on_vertical (two_steps hs) hp).symm.trans (on_vertical (two_steps ht) hq)
      have hmod := (column_eq i a).mp hc
      exact separate (by omega)
  exact ⟨endpoint_mem hij.ne hends.1, endpoint_mem hab.ne hends.2⟩

private def chosenFirst {m : ℕ} (z : Bool × Fin m) : Fin (m + 2) :=
  z.2.castAdd 2

private def chosenLast {m : ℕ} (z : Bool × Fin m) : Fin (m + 2) :=
  ⟨z.2.val + (if z.1 then 2 else 1), by
    have := z.2.isLt
    split <;> omega⟩

private lemma chosen_dist {m : ℕ} (z : Bool × Fin m) :
    (chosenLast z).val = (chosenFirst z).val + 1 ∨
      (chosenLast z).val = (chosenFirst z).val + 2 := by
  cases z.1 <;> simp_all [chosenLast, chosenFirst]

private lemma chosen_lt {m : ℕ} (z : Bool × Fin m) : chosenFirst z < chosenLast z := by
  rcases chosen_dist z with h | h <;> omega

private noncomputable def chosenEdge {m : ℕ} (z : Bool × Fin m) : Set Point :=
  edge (chosenFirst z) (chosenLast z)

private lemma chosen_injective (m : ℕ) : Function.Injective (@chosenEdge m) := by
  intro z w he
  obtain ⟨hi, hj⟩ := edge_indices (chosen_lt z).le (chosen_lt w).le he
  have hval : z.2.val = w.2.val := congrArg (fun t : Fin (m + 2) => t.val) hi
  have hk := congrArg Fin.val hj
  rcases z with ⟨c, i⟩
  rcases w with ⟨d, j⟩
  have hij : i = j := Fin.ext hval
  subst j
  cases c <;> cases d <;> simp_all [chosenLast]

/-- Joining consecutive points in height order gives the zigzag path of Mike's construction.
The segments between consecutive points within each column can be added to it. -/
private lemma many_graphs (m : ℕ) :
    4 ^ m ≤ (noncrossingGraphs (@point (m + 2))).card := by
  classical
  let S := Finset.univ.image (@chosenEdge m)
  have hcard : S.card = 2 * m := by
    simp [S, Finset.card_image_of_injective _ (chosen_injective m)]
  calc
    4 ^ m = S.powerset.card := by rw [Finset.card_powerset, hcard, pow_mul]; norm_num
    _ ≤ (noncrossingGraphs (@point (m + 2))).card := by
      apply Finset.card_le_card
      intro G hG
      have hsub : G ⊆ S := Finset.mem_powerset.mp hG
      refine mem_graphs.mpr ⟨?_, ?_⟩
      · intro s hs
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (hsub hs)
        exact edge_available (chosen_lt z).ne
      · intro s hs t ht hne
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (hsub hs)
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (hsub ht)
        exact chosen_compatible (chosen_lt z) (chosen_lt w) (chosen_dist z) (chosen_dist w) hne

private def starts {n : ℕ} (G : Finset (Set Point)) (i : Fin n) : Prop :=
  ∃ j : Fin n, i < j ∧ column i = column j ∧ edge i j ∈ G

private def interior {n : ℕ} (G : Finset (Set Point)) (i : Fin n) : Prop :=
  ∃ a b : Fin n, a < i ∧ i < b ∧ column a = column i ∧ column b = column i ∧ edge a b ∈ G

private lemma endpoint_not_interior {n : ℕ} {G : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) {i j k : Fin n} (hij : i < j)
    (hs : edge i j ∈ G) (hk : k = i ∨ k = j) : ¬ interior G k := by
  rintro ⟨a, b, hak, hkb, ha, hb, ht⟩
  have hne : edge a b ≠ edge i j := by
    intro he
    obtain ⟨rfl, rfl⟩ := edge_indices (hak.trans hkb).le hij.le he
    rcases hk with rfl | rfl <;> omega
  have hp : point k ∈ edge a b := vertical_mem hak.le hkb.le (ha.trans hb.symm) ha.symm
  have hq : point k ∈ edge i j := by
    rcases hk with rfl | rfl
    · exact left_mem _ _
    · exact right_mem _ _
  have he := ((mem_graphs.mp hG).2 _ ht _ hs hne ⟨hp, hq⟩).1
  rcases endpoint_cases (hak.trans hkb) he with h | h
  · exact hak.ne' (point_injective n h)
  · exact hkb.ne (point_injective n h)

/-- A vertical segment is determined by its lower endpoint and the first subsequent
vertex in its column that is outside the interiors of all vertical segments. -/
private noncomputable def labels {n : ℕ} (G : Finset (Set Point)) (i : Fin n) : Fin 3 := by
  classical
  exact if interior G i then 2 else if starts G i then 1 else 0

private lemma labels_interior {n : ℕ} {G : Finset (Set Point)} {i : Fin n} :
    labels G i = 2 ↔ interior G i := by
  classical
  by_cases h : interior G i <;> by_cases hs : starts G i <;> simp [labels, h, hs]

private lemma labels_starts {n : ℕ} {G : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) {i : Fin n} :
    labels G i = 1 ↔ starts G i := by
  classical
  by_cases hs : starts G i
  · obtain ⟨j, hij, hc, hj⟩ := hs
    have hn := endpoint_not_interior hG hij hj (Or.inl rfl)
    have hs : starts G i := ⟨j, hij, hc, hj⟩
    simp [labels, hn, hs]
  · by_cases h : interior G i <;> simp [labels, h, hs]

private lemma vertical_from_labels {n : ℕ} {G H : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) (hH : H ∈ noncrossingGraphs (@point n))
    (he : @labels n G = labels H) {i j : Fin n} (hij : i < j) (hc : column i = column j)
    (hs : edge i j ∈ G) : edge i j ∈ H := by
  have hstart : labels G i = 1 := (labels_starts hG).mpr ⟨j, hij, hc, hs⟩
  rw [he] at hstart
  obtain ⟨l, hil, hl, ht⟩ := (labels_starts hH).mp hstart
  rcases lt_trichotomy j l with h | rfl | h
  · have hinside : labels H j = 2 := labels_interior.mpr ⟨i, l, hij, h, hc, hl.symm.trans hc, ht⟩
    rw [← he] at hinside
    exact False.elim (endpoint_not_interior hG hij hs (Or.inr rfl) (labels_interior.mp hinside))
  · exact ht
  · have hinside : labels G l = 2 := labels_interior.mpr ⟨i, j, hil, h, hl, hc.symm.trans hl, hs⟩
    rw [he] at hinside
    exact False.elim (endpoint_not_interior hH hil ht (Or.inr rfl) (labels_interior.mp hinside))

private def isVertical (n : ℕ) (s : Set Point) : Prop :=
  ∃ i j : Fin n, i < j ∧ column i = column j ∧ s = edge i j

private noncomputable def across (n : ℕ) (G : Finset (Set Point)) : Finset (Set Point) := by
  classical
  exact G.filter (fun s => ¬ isVertical n s)

private lemma mem_across {n : ℕ} {G : Finset (Set Point)} {s : Set Point} :
    s ∈ across n G ↔ s ∈ G ∧ ¬ isVertical n s := by
  classical
  simp [across]

private lemma graph_from_labels_across {n : ℕ} {G H : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) (hH : H ∈ noncrossingGraphs (@point n))
    (he : @labels n G = labels H) (hc : across n G = across n H) : G = H := by
  classical
  have sub {A B : Finset (Set Point)} (hA : A ∈ noncrossingGraphs (@point n))
      (hB : B ∈ noncrossingGraphs (@point n)) (hl : @labels n A = labels B)
      (hab : across n A = across n B) : A ⊆ B := by
    intro s hs
    by_cases hv : isVertical n s
    · obtain ⟨i, j, hij, hc, rfl⟩ := hv
      exact vertical_from_labels hA hB hl hij hc hs
    · exact (mem_across.mp (hab ▸ mem_across.mpr ⟨hs, hv⟩)).1
  exact Finset.Subset.antisymm (sub hG hH he hc) (sub hH hG he.symm hc.symm)

private noncomputable def smallSubsets {α : Type*} (S : Finset α) (k : ℕ) : Finset (Finset α) := by
  classical
  exact S.powerset.filter (fun t => t.card ≤ k)

private lemma smallSubsets_card {α : Type*} (S : Finset α) (k B : ℕ)
    (hB : 1 ≤ B) (hS : S.card ≤ B) :
    (smallSubsets S k).card ≤ (k + 1) * B ^ k := by
  classical
  let R := Finset.range (k + 1)
  let A := fun j => S.powersetCard j
  have hsub : smallSubsets S k ⊆ R.biUnion A := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    exact Finset.mem_biUnion.mpr
      ⟨t.card, Finset.mem_range.mpr (Nat.lt_succ_of_le ht'.2),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp ht'.1, rfl⟩⟩
  calc
    _ ≤ (R.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ R, (A j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ R, B ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      change (S.powersetCard j).card ≤ B ^ k
      rw [Finset.card_powersetCard]
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact (Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left hS j).trans (Nat.pow_le_pow_right (by omega) hj'))
    _ = (k + 1) * B ^ k := by simp [R]

private lemma edge_count (n : ℕ) : (availableEdges (@point n)).card ≤ (n + 1) ^ 2 := by
  classical
  calc
    _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by
      unfold availableEdges
      exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
    _ = n * n := by simp
    _ ≤ (n + 1) ^ 2 := by rw [pow_two]; gcongr <;> omega

private noncomputable def fewGraphs (n k : ℕ) : Finset (Finset (Set Point)) := by
  classical
  exact (noncrossingGraphs (@point n)).filter fun G => (across n G).card ≤ k

/-- Each vertex supplies one of three labels for the vertical segments, and a graph
with at most `k` remaining segments has polynomially many choices for those segments. -/
private lemma few_graphs_bound (n k : ℕ) :
    (fewGraphs n k).card ≤ 3 ^ n * ((k + 1) * ((n + 1) ^ 2) ^ k) := by
  classical
  let T := (Finset.univ : Finset (Fin n → Fin 3)).product (smallSubsets (availableEdges (@point n)) k)
  calc
    _ ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun G => (@labels n G, across n G))
      · intro G hG
        have h := Finset.mem_filter.mp hG
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, h.2⟩⟩
        exact Finset.mem_powerset.mpr fun s hs => (mem_graphs.mp h.1).1 (mem_across.mp hs).1
      · intro G hG H hH he
        exact graph_from_labels_across (Finset.mem_filter.mp hG).1 (Finset.mem_filter.mp hH).1
          (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ ≤ _ := by
      have hcard : T.card = 3 ^ n * (smallSubsets (availableEdges (@point n)) k).card := by
        simp [T]
      rw [hcard]
      exact Nat.mul_le_mul_left _
        (smallSubsets_card _ _ _ (Nat.succ_le_iff.mpr (by positivity)) (edge_count n))

private lemma across_length {n : ℕ} {G : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) {s : Set Point} (hs : s ∈ across n G) :
    1 ≤ Metric.diam s := by
  obtain ⟨hm, hn⟩ := mem_across.mp hs
  obtain ⟨i, j, hij, rfl⟩ := available_edge ((mem_graphs.mp hG).1 hm)
  have hcol : column i ≠ column j := fun h => hn ⟨i, j, hij, h, rfl⟩
  have hd : dist (point i 0) (point j 0) = 1 := by
    rw [point_zero, point_zero]
    rcases column_cases i with hi | hi <;> rcases column_cases j with hj | hj <;>
      simp_all [Real.dist_eq]
  have hb : Bornology.IsBounded (edge i j) := by
    rw [edge, segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isBounded
  calc
    1 = dist (point i 0) (point j 0) := hd.symm
    _ ≤ dist (point i) (point j) := PiLp.dist_apply_le _ _ 0
    _ ≤ Metric.diam (edge i j) := Metric.dist_le_diam_of_mem hb (left_mem i j) (right_mem i j)

private lemma length_lower {n : ℕ} {G : Finset (Set Point)}
    (hG : G ∈ noncrossingGraphs (@point n)) :
    ((across n G).card : ℝ) ≤ ∑ s ∈ G, Metric.diam s := by
  classical
  calc
    ((across n G).card : ℝ) = ∑ _s ∈ across n G, (1 : ℝ) := by simp
    _ ≤ ∑ s ∈ across n G, Metric.diam s :=
      Finset.sum_le_sum fun _ hs => across_length hG hs
    _ ≤ ∑ s ∈ G, Metric.diam s :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Metric.diam_nonneg

private lemma many_few (n k : ℕ) (h : meanTotalLength (@point n) ≤ ((k : ℝ) + 1) / 2) :
    (noncrossingGraphs (@point n)).card ≤ 2 * (fewGraphs n k).card := by
  classical
  let graphs := noncrossingGraphs (@point n)
  let large := graphs.filter fun G => ¬ (across n G).card ≤ k
  let weight := fun G : Finset (Set Point) => ∑ s ∈ G, Metric.diam s
  have hpos : 0 < (graphs.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨∅, mem_graphs.mpr (by simp)⟩ : 0 < graphs.card)
  have hmass : ∑ G ∈ graphs, weight G ≤ (((k : ℝ) + 1) / 2) * graphs.card :=
    (div_le_iff₀ hpos).mp h
  have hl : ((k : ℝ) + 1) * large.card ≤ ∑ G ∈ graphs, weight G := calc
    ((k : ℝ) + 1) * large.card = ∑ _G ∈ large, ((k : ℝ) + 1) := by simp [mul_comm, add_mul]
    _ ≤ ∑ G ∈ large, weight G := by
      apply Finset.sum_le_sum
      intro G hG
      have hg := Finset.mem_filter.mp hG
      have hc : k + 1 ≤ (across n G).card := Nat.succ_le_of_lt (lt_of_not_ge hg.2)
      have hc' : (k : ℝ) + 1 ≤ ((across n G).card : ℝ) := by exact_mod_cast hc
      exact hc'.trans (length_lower hg.1)
    _ ≤ ∑ G ∈ graphs, weight G :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Metric.diam_nonneg
  have hle : (2 : ℝ) * large.card ≤ graphs.card := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)
    nlinarith only [hl.trans hmass]
  have hle' : 2 * large.card ≤ graphs.card := by exact_mod_cast hle
  have hsplit : (fewGraphs n k).card + large.card = graphs.card :=
    Finset.card_filter_add_card_filter_not _
  change graphs.card ≤ _
  omega

open Filter Topology in
/-- A polynomial is eventually smaller than an exponential of base greater than one.
This generalizes the polynomial growth lemma `s76` in
`ShelahSpencerZeroOneLaw.zeroOne_rational.R1.H2.lean`. -/
private lemma eventually_polynomial_lt (c : ℝ) (d : ℕ) {r : ℝ} (hr : 1 < r) (hc : 0 < c) :
    ∃ N : ℕ, ∀ m ≥ N, c * (m : ℝ) ^ d < r ^ m := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hb := ht.eventually (gt_mem_nhds (inv_pos.mpr hc))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hb
  refine ⟨N, fun m hm => ?_⟩
  have hh : (m : ℝ) ^ d / r ^ m < c⁻¹ := hN m hm
  rw [← one_div, div_lt_div_iff₀ (pow_pos (lt_trans zero_lt_one hr) _) hc, one_mul, mul_comm] at hh
  exact hh

private lemma upper_lt_lower (k : ℕ) :
    ∃ m : ℕ, 2 * (3 ^ (m + 2) * ((k + 1) * ((m + 2 + 1) ^ 2) ^ k)) < 4 ^ m := by
  let c : ℝ := 18 * ((k : ℝ) + 1) * (2 : ℝ) ^ (2 * k)
  obtain ⟨N, hN⟩ := eventually_polynomial_lt c (2 * k) (r := 4 / 3)
    (by norm_num) (by dsimp [c]; positivity)
  let m := max N 3
  have hm : (m : ℝ) + 2 + 1 ≤ 2 * (m : ℝ) := by
    have hm' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_max_right N 3)
    linarith
  have hg := mul_lt_mul_of_pos_right (hN m (le_max_left _ _))
    (show (0 : ℝ) < (3 : ℝ) ^ m by positivity)
  rw [div_pow, div_mul_cancel₀ _ (by positivity)] at hg
  have hreal :
      (2 : ℝ) * (3 ^ (m + 2) * (((k : ℝ) + 1) * (((m : ℝ) + 2 + 1) ^ 2) ^ k)) < 4 ^ m := by
    calc
      _ ≤ 2 * (3 ^ (m + 2) * (((k : ℝ) + 1) * ((2 * (m : ℝ)) ^ 2) ^ k)) := by
        gcongr
      _ = c * (m : ℝ) ^ (2 * k) * 3 ^ m := by
        dsimp [c]
        rw [pow_add, ← pow_mul, mul_pow]
        norm_num
        ring
      _ < _ := hg
  exact ⟨m, by exact_mod_cast hreal⟩

end OMA.MeanLength

open OMA.MeanLength

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168327.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * C)
  obtain ⟨m, hm⟩ := upper_lt_lower k
  have hmean : meanTotalLength (@point (m + 2)) ≤ ((k : ℝ) + 1) / 2 :=
    (hC (m + 2) (@point (m + 2)) in_square).trans (by linarith)
  have hcount : 4 ^ m ≤ 2 * (3 ^ (m + 2) * ((k + 1) * ((m + 2 + 1) ^ 2) ^ k)) := calc
    _ ≤ (noncrossingGraphs (@point (m + 2))).card := many_graphs m
    _ ≤ 2 * (fewGraphs (m + 2) k).card := many_few _ _ hmean
    _ ≤ _ := Nat.mul_le_mul_left 2 (few_graphs_bound _ _)
  exact (not_lt_of_ge hcount) hm

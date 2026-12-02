import OMAStatements.S_mo_347610
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace OMA.Mo347610Proof

open Finset S_mo_347610 S_mo_347610.Residual

variable {V : Type*} [Fintype V] [DecidableEq V]

private def other (a : Fin 3) (b : Bool) : Fin 3 :=
  if b then (if a = 2 then 1 else 2) else (if a = 0 then 1 else 0)

private theorem other_ne (a : Fin 3) (b : Bool) : other a b ≠ a := by
  fin_cases a <;> cases b <;> decide

private theorem other_inj (a : Fin 3) : Function.Injective (other a) := by
  intro b c h
  fin_cases a <;> cases b <;> cases c <;> (first | rfl | contradiction)

private theorem other_decode (a c : Fin 3) (h : c ≠ a) :
    other a (decide (c = other a true)) = c := by
  fin_cases a <;> fin_cases c <;> (first | rfl | contradiction)

private theorem firstOK_iff (q : ℕ) (a : Fin 3) (s : Fin 3 → ℕ) :
    firstOK q a (s (other a false)) (s (other a true)) ↔
      ∀ b : Fin 3, b < a → q < s b := by
  fin_cases a <;> simp [firstOK, other, Fin.forall_fin_succ]

private noncomputable def colorClass (g : V → Fin 3) (a : Fin 3) : Finset V :=
  univ.filter (fun x => g x = a)

omit [DecidableEq V] in
private theorem mem_colorClass (g : V → Fin 3) (a : Fin 3) (x : V) :
    x ∈ colorClass g a ↔ g x = a := by simp [colorClass]

private noncomputable def side {G : SimpleGraph V} (f : BiColor G) (b : Bool) : ℕ :=
  (univ.filter fun x => f.val x = b).card

private abbrev Rest (G : SimpleGraph V) (A : Finset V) := G.induce (↑Aᶜ : Set V)

private def extend (G : SimpleGraph V) (A : Finset V) (hA : Independent G A)
    (f : BiColor (Rest G A)) (a : Fin 3) : Proper G := by
  let g (x : V) := if hx : x ∈ A then a else other a (f.val ⟨x, mem_compl.mpr hx⟩)
  refine ⟨g, ?_⟩
  intro x y hxy
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
  · exact (hA x hx y hy hxy).elim
  · simpa [g, hx, hy] using (other_ne a (f.val ⟨y, mem_compl.mpr hy⟩)).symm
  · simpa [g, hx, hy] using other_ne a (f.val ⟨x, mem_compl.mpr hx⟩)
  · simp only [g, dif_neg hx, dif_neg hy]
    exact fun h => f.property ⟨x, mem_compl.mpr hx⟩ ⟨y, mem_compl.mpr hy⟩ hxy (other_inj a h)

private theorem extend_class (G : SimpleGraph V) (A : Finset V) (hA : Independent G A)
    (f : BiColor (Rest G A)) (a : Fin 3) : colorClass (extend G A hA f a).val a = A := by
  ext x
  by_cases hx : x ∈ A <;> simp [mem_colorClass, extend, hx, other_ne]

private theorem extend_side (G : SimpleGraph V) (A : Finset V) (hA : Independent G A)
    (f : BiColor (Rest G A)) (a : Fin 3) (b : Bool) :
    (colorClass (extend G A hA f a).val (other a b)).card = side f b := by
  let e : (↑(Aᶜ : Finset V) : Set V) ↪ V := Function.Embedding.subtype _
  have he : (univ.filter (fun x => f.val x = b)).map e =
      colorClass (extend G A hA f a).val (other a b) := by
    ext x
    rw [mem_map, mem_colorClass]
    by_cases hx : x ∈ A
    · simp only [extend, dif_pos hx]
      constructor
      · rintro ⟨y, _, rfl⟩
        exact (mem_compl.mp y.property hx).elim
      · exact fun h => (other_ne a b h.symm).elim
    · simp only [extend, dif_neg hx]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact congrArg (other a) (mem_filter.mp hy).2
      · intro h
        exact ⟨⟨x, mem_compl.mpr hx⟩, mem_filter.mpr ⟨mem_univ _, other_inj a h⟩, rfl⟩
  rw [← he, card_map, side]

private def IsAnchor (g : V → Fin 3) (a : Fin 3) : Prop :=
  (colorClass g a).card ≤ Fintype.card V / 3 ∧
    ∀ b : Fin 3, b < a → Fintype.card V / 3 < (colorClass g b).card

omit [DecidableEq V] in
private theorem exists_anchor (g : V → Fin 3) : ∃ a, IsAnchor g a := by
  classical
  let s := (univ : Finset (Fin 3)).filter (fun a => (colorClass g a).card ≤ Fintype.card V / 3)
  have hs : s.Nonempty := by
    by_contra h
    have hb (a : Fin 3) : Fintype.card V / 3 < (colorClass g a).card := by
      apply Nat.lt_of_not_ge
      intro ha
      exact h ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
    have he : Fintype.card V = ∑ a : Fin 3, (colorClass g a).card :=
      card_eq_sum_card_fiberwise (s := (univ : Finset V)) (f := g) (fun _ _ => mem_univ _)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one] at he
    have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb 2
    change Fintype.card V = (colorClass g 0).card +
      ((colorClass g 1).card + (colorClass g 2).card) at he
    omega
  refine ⟨s.min' hs, (mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro b hb
  apply Nat.lt_of_not_ge
  intro h
  exact (not_le_of_gt hb) (s.min'_le b (mem_filter.mpr ⟨mem_univ _, h⟩))

omit [DecidableEq V] in
private theorem anchor_unique {g : V → Fin 3} {a b : Fin 3}
    (ha : IsAnchor g a) (hb : IsAnchor g b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (not_lt_of_ge ha.1 (hb.2 a h)).elim
  · exact h
  · exact (not_lt_of_ge hb.1 (ha.2 b h)).elim

omit [DecidableEq V] in
private theorem small_iff (G : SimpleGraph V) (A : Finset V) :
    A ∈ smallSets G ↔ A.card ≤ Fintype.card V / 3 ∧ Independent G A := by
  classical
  simp [smallSets]

private theorem allowed_iff (q u v : ℕ) (a : Fin 3) : a ∈ allowed q u v ↔ firstOK q a u v := by
  classical
  simp [allowed]

private abbrev Packet (G : SimpleGraph V) (A : Finset V) :=
  Σ f : BiColor (Rest G A), ↥(allowed (Fintype.card V / 3) (side f false) (side f true))

private def assemble (G : SimpleGraph V) (p : Σ A : ↥(smallSets G), Packet G A) : Proper G :=
  extend G p.1 ((small_iff G p.1).mp p.1.property).2 p.2.1 p.2.2

private theorem assemble_anchor (G : SimpleGraph V) (p : Σ A : ↥(smallSets G), Packet G A) :
    IsAnchor (assemble G p).val p.2.2 := by
  rcases p with ⟨A, f, a⟩
  let hA := (small_iff G A).mp A.property
  change IsAnchor (extend G A hA.2 f a).val a
  refine ⟨?_, ?_⟩
  · rw [extend_class]
    exact hA.1
  · rw [← firstOK_iff _ _ (fun b => (colorClass (extend G A hA.2 f a).val b).card),
      extend_side, extend_side]
    exact (allowed_iff _ _ _ _).mp a.property

/-- Each proper coloring has exactly one decomposition using its first small color class. -/
private theorem assemble_bijective (G : SimpleGraph V) : Function.Bijective (assemble G) := by
  classical
  constructor
  · rintro ⟨A, f, a⟩ ⟨B, g, b⟩ h
    have ha := assemble_anchor G ⟨A, f, a⟩
    have hb := assemble_anchor G ⟨B, g, b⟩
    rw [← h] at hb
    have hab : (a : Fin 3) = (b : Fin 3) := anchor_unique ha hb
    have hAB : A = B := by
      apply Subtype.ext
      calc
        (A : Finset V) = colorClass (assemble G ⟨A, f, a⟩).val a := (extend_class ..).symm
        _ = colorClass (assemble G ⟨B, g, b⟩).val b := by rw [h, hab]
        _ = B := extend_class ..
    subst B
    have hfg : f = g := by
      apply Subtype.ext
      funext x
      have hx := congrArg (fun c : Proper G => c.val x.val) h
      have hnot : x.val ∉ (A : Finset V) := mem_compl.mp x.property
      change (extend G A _ f a).val x.val = (extend G A _ g b).val x.val at hx
      simp only [extend, dif_neg hnot] at hx
      exact other_inj (a : Fin 3) (hx.trans (congrArg (fun k => other k (g.val x)) hab).symm)
    subst g
    have hab' : a = b := Subtype.ext hab
    subst b
    rfl
  · intro g
    obtain ⟨a, ha⟩ := exists_anchor g.val
    let A := colorClass g.val a
    have hA : Independent G A := by
      intro x hx y hy hxy
      exact g.property x y hxy ((mem_colorClass ..).mp hx |>.trans ((mem_colorClass ..).mp hy).symm)
    have hsmall : A ∈ smallSets G := (small_iff G A).mpr ⟨ha.1, hA⟩
    have hn (x : (↑(Aᶜ : Finset V) : Set V)) : g.val x.val ≠ a := by
      intro h
      exact mem_compl.mp x.property ((mem_colorClass ..).mpr h)
    let decode (x : (↑(Aᶜ : Finset V) : Set V)) := decide (g.val x.val = other a true)
    have hd (x) : other a (decode x) = g.val x.val := other_decode a _ (hn x)
    let f : BiColor (Rest G A) := ⟨decode, fun x y hxy h =>
      g.property x.val y.val hxy ((hd x).symm.trans ((congrArg (other a) h).trans (hd y)))⟩
    have he : extend G A hA f a = g := by
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ A
      · simpa only [extend, dif_pos hx] using ((mem_colorClass ..).mp hx).symm
      · simpa only [extend, dif_neg hx] using hd ⟨x, mem_compl.mpr hx⟩
    have hallow : a ∈ allowed (Fintype.card V / 3) (side f false) (side f true) := by
      rw [allowed_iff, ← extend_side G A hA f a false, ← extend_side G A hA f a true, he]
      exact (firstOK_iff _ _ (fun b => (colorClass g.val b).card)).mpr ha.2
    exact ⟨⟨⟨A, hsmall⟩, f, a, hallow⟩, he⟩

private theorem decision (G : SimpleGraph V) :
    Nonempty (Proper G) ↔ ∃ A ∈ smallSets G, Nonempty (BiColor (Rest G A)) := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨⟨A, f, _⟩, _⟩ := (assemble_bijective G).2 g
    exact ⟨A, A.property, ⟨f⟩⟩
  · rintro ⟨A, hA, ⟨f⟩⟩
    exact ⟨extend G A ((small_iff G A).mp hA).2 f 0⟩

private theorem sum_bool_pair (f : Bool → ℕ) : ∑ b, f b = f false + f true := by
  have h : (univ : Finset Bool) = {false, true} := by decide
  simp [h]

private def flip (b x : Bool) : Bool := if b then !x else x

private theorem flip_left_injective (x : Bool) : Function.Injective (fun b => flip b x) := by
  intro a b
  cases a <;> cases b <;> cases x <;> decide

private theorem flip_right_injective (b : Bool) : Function.Injective (flip b) := by
  intro x y
  cases b <;> cases x <;> cases y <;> decide

private theorem flip_compare (x y : Bool) : flip (decide (y ≠ x)) x = y := by
  cases x <;> cases y <;> decide

private theorem flip_false (b x : Bool) : flip b x = false ↔ x = b := by
  cases b <;> cases x <;> decide

private def flipColors {G : SimpleGraph V} (ref : BiColor G)
    (bits : G.ConnectedComponent → Bool) : BiColor G := by
  refine ⟨fun x => flip (bits (G.connectedComponentMk x)) (ref.val x), ?_⟩
  intro x y hxy h
  change flip (bits (G.connectedComponentMk x)) (ref.val x) =
    flip (bits (G.connectedComponentMk y)) (ref.val y) at h
  rw [SimpleGraph.ConnectedComponent.sound hxy.reachable] at h
  exact ref.property x y hxy (flip_right_injective _ h)

omit [Fintype V] [DecidableEq V] in
/-- The disagreement of two bipartitions is constant on each connected component. -/
private theorem flipColors_bijective {G : SimpleGraph V} (ref : BiColor G) :
    Function.Bijective (flipColors ref) := by
  constructor
  · intro a b h
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      exact flip_left_injective (ref.val x) (congrArg (fun f : BiColor G => f.val x) h)
  · intro f
    let cmp (x : V) := decide (f.val x ≠ ref.val x)
    have edge (x y : V) (h : G.Adj x y) : cmp x = cmp y := by
      have hr := ref.property x y h
      have hf := f.property x y h
      change decide (f.val x ≠ ref.val x) = decide (f.val y ≠ ref.val y)
      revert hr hf
      cases ref.val x <;> cases ref.val y <;> cases f.val x <;> cases f.val y <;> decide
    have walk {x y : V} (p : G.Walk x y) : cmp x = cmp y := by
      induction p with
      | nil => rfl
      | cons h _ ih => exact (edge _ _ h).trans ih
    let bits := SimpleGraph.ConnectedComponent.lift cmp (fun _ _ p _ => walk p)
    refine ⟨bits, Subtype.ext (funext fun x => ?_)⟩
    exact flip_compare (ref.val x) (f.val x)

omit [DecidableEq V] in
private theorem side_flipColors {G : SimpleGraph V} (ref : BiColor G)
    [Fintype G.ConnectedComponent] (bits : G.ConnectedComponent → Bool) :
    side (flipColors ref bits) false = ∑ c, partSize ref c (bits c) := by
  classical
  let s := univ.filter (fun x => (flipColors ref bits).val x = false)
  calc
    side (flipColors ref bits) false = ∑ c : G.ConnectedComponent,
        (s.filter fun x => G.connectedComponentMk x = c).card :=
      card_eq_sum_card_fiberwise (s := s) (f := G.connectedComponentMk) (fun _ _ => mem_univ _)
    _ = _ := by
      apply sum_congr rfl
      intro c _
      rw [partSize]
      congr 1
      ext x
      simp only [s, mem_filter, mem_univ, true_and, flipColors, flip_false]
      constructor
      · rintro ⟨hb, hc⟩
        exact ⟨hc, hc ▸ hb⟩
      · rintro ⟨hc, hb⟩
        exact ⟨hc.symm ▸ hb, hc⟩

private theorem side_true {G : SimpleGraph V} (f : BiColor G) :
    side f true = Fintype.card V - side f false := by
  classical
  have h : (univ.filter fun x => f.val x = true) = (univ.filter fun x => f.val x = false)ᶜ := by
    ext x
    cases hx : f.val x <;> simp [hx]
  rw [side, h, card_compl, side]

private def weight (xs : List (ℕ × ℕ)) (b : Fin xs.length → Bool) : ℕ :=
  ∑ j : Fin xs.length, if b j then (xs.get j).2 else (xs.get j).1

private theorem weight_cons (p q : ℕ) (xs : List (ℕ × ℕ))
    (b : Bool) (bits : Fin xs.length → Bool) :
    weight ((p,q) :: xs) (Fin.cons b bits) = (if b then q else p) + weight xs bits := by
  let f (j : Fin (xs.length + 1)) :=
    if (Fin.cons (α := fun _ => Bool) b bits j : Bool) then (((p,q) :: xs).get j).2 else (((p,q) :: xs).get j).1
  change (∑ j, f j) = _
  rw [Fin.sum_univ_succ]
  simp [f, weight, List.get_eq_getElem]

private theorem vector_get_fn {W : ℕ} (f : Fin W → ℕ) (i : Fin W) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp

/-- The bounded row counts all choices whose total is the given index. -/
private theorem table_weight (W : ℕ) (xs : List (ℕ × ℕ)) (i : Fin (W+1)) :
    (table W xs).get i = ∑ b : Fin xs.length → Bool, if weight xs b = i.val then 1 else 0 := by
  classical
  induction xs generalizing i with
  | nil =>
    by_cases h : i = 0 <;> simp [table, vector_get_fn, weight, h, Ne.symm]
  | cons pair xs ih =>
    obtain ⟨p,q⟩ := pair
    have shift (d : ℕ) :
        (if d ≤ i.val then (table W xs).get
            ⟨i.val - d, Nat.lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩ else 0) =
          ∑ b : Fin xs.length → Bool, if d + weight xs b = i.val then 1 else 0 := by
      split_ifs with h
      · rw [ih]
        refine sum_congr rfl fun b _ => ?_
        change (if weight xs b = i.val - d then (1 : ℕ) else 0) = _
        have he : weight xs b = i.val - d ↔ d + weight xs b = i.val := by omega
        simp [he]
      · refine (sum_eq_zero fun b _ => ?_).symm
        exact if_neg (by omega)
    let e := Fin.consEquiv (fun _ : Fin (xs.length+1) => Bool)
    calc
      (table W ((p,q) :: xs)).get i =
          (∑ b : Fin xs.length → Bool, if p + weight xs b = i.val then 1 else 0) +
          (∑ b : Fin xs.length → Bool, if q + weight xs b = i.val then 1 else 0) := by
        simpa only [table, vector_get_fn] using
          congrArg₂ (· + ·) (shift p) (shift q)
      _ = ∑ b : Fin ((p,q) :: xs).length → Bool, if weight ((p,q) :: xs) b = i.val then 1 else 0 := by
        let f (b : Fin (xs.length + 1) → Bool) : ℕ :=
          if weight ((p,q) :: xs) b = i.val then 1 else 0
        change _ = ∑ b, f b
        rw [← e.sum_comp f, Fintype.sum_prod_type, sum_bool_pair]
        simp [e, f, Fin.consEquiv, weight_cons]

open scoped Classical in
private theorem table_map_weight {C : Type*} [Fintype C] (L : List C)
    (hL : Function.Bijective L.get) (w : C → ℕ × ℕ) (W : ℕ) (i : Fin (W+1)) :
    (table W (L.map w)).get i =
      ∑ b : C → Bool, if (∑ c, if b c then (w c).2 else (w c).1) = i.val then 1 else 0 := by
  classical
  let e : Fin (L.map w).length ≃ C := (finCongr (List.length_map w)).trans (Equiv.ofBijective L.get hL)
  rw [table_weight]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)) _ _ (fun b => ?_)
  have hw : weight (L.map w) b =
      ∑ c, if b (e.symm c) then (w c).2 else (w c).1 := by
    unfold weight
    refine Fintype.sum_equiv (M := ℕ) e _ _ (fun j => ?_)
    rw [e.symm_apply_apply]
    have he : (L.map w).get j = w (e j) := by
      simp [e, List.get_eq_getElem, finCongr]
    rw [he]
  change (if weight (L.map w) b = i.val then (1 : ℕ) else 0) =
    (if (∑ c, if b (e.symm c) then (w c).2 else (w c).1) = i.val then 1 else 0)
  rw [hw]

open scoped Classical in
private theorem table_coloring {G : SimpleGraph V} (ref : BiColor G) (W : ℕ) (i : Fin (W+1)) :
    (table W (sizes ref)).get i = ∑ f : BiColor G, if side f false = i.val then 1 else 0 := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let L : List G.ConnectedComponent := (univ : Finset G.ConnectedComponent).toList
  have hL : Function.Bijective L.get := by
    constructor
    · intro a b h
      exact ((nodup_toList _).get_inj_iff).mp h
    · intro c
      exact List.mem_iff_get.mp (mem_toList.mpr (mem_univ c))
  let w (c : G.ConnectedComponent) := (partSize ref c false, partSize ref c true)
  change (table W (L.map w)).get i = _
  rw [table_map_weight L hL w]
  refine Fintype.sum_equiv (M := ℕ) (Equiv.ofBijective (flipColors ref) (flipColors_bijective ref))
    _ _ (fun bits => ?_)
  change (if (∑ c, if bits c then (w c).2 else (w c).1) = i.val then 1 else 0) =
    (if side (flipColors ref bits) false = i.val then 1 else 0)
  rw [side_flipColors]
  have hw : (∑ c, if bits c then (w c).2 else (w c).1) = ∑ c, partSize ref c (bits c) :=
    sum_congr rfl fun c _ => by cases bits c <;> rfl
  rw [hw]

private theorem anchor_card (G : SimpleGraph V) (A : Finset V) :
    Nat.card (Packet G A) = anchorCount G A := by
  classical
  by_cases h : Nonempty (BiColor (Rest G A))
  · rw [anchorCount, dif_pos h, Nat.card_sigma]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, table_coloring, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    let m := (Aᶜ : Finset V).card
    have hm : Fintype.card (↑(Aᶜ : Finset V) : Set V) = m := Fintype.card_coe _
    have hb : side f false ≤ m := by
      rw [← hm]
      exact card_le_univ _
    let j : Fin (m+1) := ⟨side f false, by omega⟩
    rw [sum_eq_single j]
    · have htrue : side f true = m - side f false := by rw [side_true, hm]
      simp [j, htrue, m]
    · intro i _ hi
      have hne : side f false ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [hne]
    · simp
  · rw [anchorCount, dif_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun p => h ⟨p.1⟩⟩)

private theorem scan_card (G : SimpleGraph V) : Nat.card (Proper G) = scanCount G := by
  classical
  let e := Equiv.ofBijective (assemble G) (assemble_bijective G)
  rw [← Nat.card_congr e, Nat.card_sigma]
  simp only [anchor_card, sum_coe_sort, scanCount]

private theorem edgeless_card (n : ℕ) :
    (smallSets (⊥ : SimpleGraph (Fin n))).card = scanSize n := by
  classical
  let s := smallSets (⊥ : SimpleGraph (Fin n))
  unfold scanSize
  calc
    s.card = ∑ k ∈ range (n/3+1), (s.filter fun A => A.card = k).card := by
      apply card_eq_sum_card_fiberwise (f := Finset.card)
      intro A hA
      have ha := ((small_iff _ _).mp hA).1
      rw [Fintype.card_fin] at ha
      exact mem_range.mpr (by omega)
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      have hkn := mem_range.mp hk
      have he : s.filter (fun A => A.card = k) = (univ : Finset (Fin n)).powersetCard k := by
        ext A
        simp [s, small_iff, Independent, mem_powersetCard]
        omega
      rw [he, card_powersetCard, card_univ, Fintype.card_fin]

private theorem small_card_le (n : ℕ) (G : SimpleGraph (Fin n)) :
    (smallSets G).card ≤ scanSize n := by
  rw [← edgeless_card]
  apply card_le_card
  intro A hA
  exact (small_iff _ _).mpr ⟨((small_iff _ _).mp hA).1, by simp [Independent]⟩

/-- S. Zhang's lower-bound example consists of a four-clique and isolated vertices. -/
private theorem hard_uncolorable (n : ℕ) : ¬ Nonempty (Proper (hardDecision n)) := by
  rintro ⟨f⟩
  have hf : Function.Injective (fun i : Fin 4 => f.val (Sum.inl i)) := by
    intro x y he
    by_contra hn
    exact f.property _ _ ⟨fun h => hn (Sum.inl.inj h), rfl, rfl⟩ he
  have h := Fintype.card_le_of_injective _ hf
  simp at h

private theorem hard_card_ge (n : ℕ) : scanSize n ≤ (smallSets (hardDecision n)).card := by
  rw [← edgeless_card]
  let e : Fin n ↪ Fin 4 ⊕ Fin n := Function.Embedding.inr
  refine card_le_card_of_injOn (Finset.map e) ?_ (map_injective e).injOn
  intro A hA
  apply (small_iff _ _).mpr
  constructor
  · have ha := ((small_iff _ _).mp hA).1
    simp only [Fintype.card_fin] at ha
    simp only [card_map, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx y _ hadj
    obtain ⟨x, _, rfl⟩ := mem_map.mp hx
    exact Bool.false_ne_true hadj.2.1

/-- Adjacent binomial terms can be compared after clearing denominators, as in
`mass_adj` in `proofs/mo-478827.lean`. -/
private theorem scan_bounds (n : ℕ) :
    scanSize n * 2^(n-n/3) ≤ 3^n ∧ 3^n ≤ (n+1) * (scanSize n * 2^(n-n/3)) := by
  let q := n / 3
  let w (k : ℕ) := n.choose k * 2^(n-k)
  have hqn : q ≤ n := by dsimp [q]; omega
  have hsum : (∑ k ∈ range (n+1), w k) = 3^n := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, add_pow]
    exact sum_congr rfl fun k _ => by simp [w, Nat.mul_comm]
  have adjacent (k : ℕ) (hk : k < n) : (2*(k+1)) * w (k+1) = (n-k) * w k := by
    have hp : (2 : ℕ)^(n-k) = 2^(n-(k+1))*2 := by
      rw [← pow_succ]
      congr 1
      omega
    change (2*(k+1)) * (n.choose (k+1) * 2^(n-(k+1))) = (n-k) * (n.choose k * 2^(n-k))
    rw [hp]
    calc
      _ = (n.choose (k+1) * (k+1)) * (2^(n-(k+1))*2) := by ring
      _ = _ := by rw [Nat.choose_succ_right_eq]; ring
  have stepUp (k : ℕ) (hk : k < q) : w k ≤ w (k+1) := by
    have h : 2*(k+1) ≤ n-k := by dsimp [q] at hk; omega
    apply Nat.le_of_mul_le_mul_left (c := 2*(k+1)) _ (by omega)
    rw [adjacent k (by omega)]
    exact Nat.mul_le_mul_right _ h
  have stepDown (k : ℕ) (hq : q ≤ k) (hk : k < n) : w (k+1) ≤ w k := by
    have h : n-k ≤ 2*(k+1) := by dsimp [q] at hq; omega
    apply Nat.le_of_mul_le_mul_left (c := 2*(k+1)) _ (by omega)
    rw [adjacent k hk]
    exact Nat.mul_le_mul_right _ h
  have up : ∀ l k : ℕ, k+l ≤ q → w k ≤ w (k+l) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro k h
      exact (ih k (by omega)).trans (stepUp (k+l) (by omega))
  have down : ∀ l k : ℕ, q ≤ k → k+l ≤ n → w (k+l) ≤ w k := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro k hq hn
      exact (stepDown (k+l) (by omega) (by omega)).trans (ih k hq (by omega))
  have mode (k : ℕ) (hk : k ≤ n) : w k ≤ w q := by
    rcases le_total k q with h | h
    · simpa only [Nat.add_sub_of_le h] using up (q-k) k (by omega)
    · simpa only [Nat.add_sub_of_le h] using down (k-q) q (le_refl q) (by omega)
  have hchoose : n.choose q ≤ scanSize n := by
    apply single_le_sum (fun k _ => Nat.zero_le (n.choose k))
    exact mem_range.mpr (by dsimp [q]; omega)
  constructor
  · calc
      scanSize n * 2^(n-q) = ∑ k ∈ range (q+1), n.choose k * 2^(n-q) := by
        rw [scanSize, sum_mul]
      _ ≤ ∑ k ∈ range (q+1), w k := by
        apply sum_le_sum
        intro k hk
        have hkq := mem_range.mp hk
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ ∑ k ∈ range (n+1), w k := sum_le_sum_of_subset (range_mono (by omega))
      _ = 3^n := hsum
  · calc
      3^n = (∑ k ∈ range (n+1), w k) := hsum.symm
      _ ≤ ∑ _k ∈ range (n+1), w q := sum_le_sum fun k hk => mode k (by simpa using hk)
      _ = (n+1) * w q := by simp
      _ ≤ (n+1) * (scanSize n * 2^(n-q)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hchoose)

end OMA.Mo347610Proof

open OMA.Mo347610Proof in
theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  refine ⟨?_, ?_, scan_bounds⟩
  · intro n G
    exact ⟨decision G, scan_card G, small_card_le n G⟩
  · intro n
    exact ⟨edgeless_card n, hard_uncolorable n, hard_card_ge n⟩

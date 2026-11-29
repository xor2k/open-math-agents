import OMAStatements.S_oeis_a120643
import Mathlib

/-! Proof of OEIS A120643 column 1 = A007059: both sides equal the level-structure count cc 1 (n - 1). -/
namespace OMA.P_oeis_a120643

/-- number of ways to cut a list of length h into g nonempty consecutive blocks -/
def N : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | h + 1, g + 1 => N h g + N h (g + 1)

def blocks {α : Type*} (F : List α) (g : ℕ) : Set (List (List α)) :=
  {L | L.length = g ∧ (∀ l ∈ L, l ≠ []) ∧ L.flatten = F}

theorem blocks_nil_zero {α : Type*} : blocks ([] : List α) 0 = {[]} := by
  ext L; simp only [blocks, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -, -⟩; exact List.length_eq_zero_iff.mp h
  · rintro rfl; simp

theorem blocks_nil_succ {α : Type*} (g : ℕ) : blocks ([] : List α) (g + 1) = ∅ := by
  ext L; simp only [blocks, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, hne, hf⟩
  cases L with
  | nil => simp at h
  | cons l L => simp at hf; exact hne l (by simp) hf.1

theorem blocks_cons_zero {α : Type*} (x : α) (F : List α) : blocks (x :: F) 0 = ∅ := by
  ext L; simp only [blocks, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨h, -, hf⟩
  rw [List.length_eq_zero_iff] at h; subst h; simp at hf

theorem blocks_cons_succ {α : Type*} (x : α) (F : List α) (g : ℕ) :
    blocks (x :: F) (g + 1) =
      (fun L => [x] :: L) '' blocks F g ∪
      (fun L => match L with | [] => [] | l :: L' => (x :: l) :: L') '' blocks F (g + 1) := by
  ext L
  simp only [blocks, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hl, hne, hf⟩
    match L, hl, hne, hf with
    | l :: L', hl, hne, hf =>
      match l, hne, hf with
      | [], hne, _ => exact absurd rfl (hne [] (by simp))
      | [y], hne, hf =>
        simp at hf
        left
        refine ⟨L', ⟨by simpa using hl, fun l hl => hne l (by simp [hl]), hf.2⟩, by simp [hf.1]⟩
      | y :: z :: l, hne, hf =>
        simp at hf
        right
        refine ⟨(z :: l) :: L', ⟨by simpa using hl, ?_, by simp [hf.2]⟩, by simp [hf.1]⟩
        intro m hm
        simp at hm
        rcases hm with rfl | hm
        · simp
        · exact hne m (by simp [hm])
  · rintro (⟨L', ⟨hl, hne, hf⟩, rfl⟩ | ⟨L', ⟨hl, hne, hf⟩, rfl⟩)
    · refine ⟨by simp [hl], ?_, by simp [hf]⟩
      intro m hm; simp at hm; rcases hm with rfl | hm
      · simp
      · exact hne m hm
    · match L', hl, hne, hf with
      | l :: L'', hl, hne, hf =>
        refine ⟨by simpa using hl, ?_, by simpa using hf⟩
        intro m hm; simp at hm; rcases hm with rfl | hm
        · simp
        · exact hne m (by simp [hm])

theorem blocks_encard {α : Type*} (F : List α) (g : ℕ) :
    (blocks F g).encard = N F.length g := by
  induction F generalizing g with
  | nil =>
    cases g with
    | zero => simp [blocks_nil_zero, N]
    | succ g => simp [blocks_nil_succ, N]
  | cons x F ih =>
    cases g with
    | zero => simp [blocks_cons_zero, N]
    | succ g =>
      rw [blocks_cons_succ, Set.encard_union_eq, Set.InjOn.encard_image, Set.InjOn.encard_image,
        ih, ih]
      · simp [N]
      · rintro L1 ⟨-, hne1, -⟩ L2 ⟨-, hne2, -⟩ h
        match L1, L2, hne1, hne2, h with
        | [], [], _, _, _ => rfl
        | [], _ :: _, _, _, h => simp at h
        | _ :: _, [], _, _, h => simp at h
        | a :: A, b :: B, _, _, h => simp at h; rw [h.1, h.2]
      · intro L1 _ L2 _ h; simpa using h
      · rw [Set.disjoint_left]
        rintro L ⟨L1, -, rfl⟩ ⟨L2, ⟨-, hne2, -⟩, h⟩
        match L2, hne2, h with
        | [], _, h => simp at h
        | l :: L', hne2, h =>
          simp at h
          exact hne2 l (by simp) h.1

end OMA.P_oeis_a120643

namespace OMA.P_oeis_a120643
open OMA.S_oeis_a120643

theorem sizeList_append (a b : List OrdTree) :
    OrdTree.sizeList (a ++ b) = OrdTree.sizeList a + OrdTree.sizeList b := by
  induction a with
  | nil => simp [OrdTree.sizeList]
  | cons t a ih => simp [OrdTree.sizeList, ih]; omega

theorem leavesAtList_append (a b : List OrdTree) (d : ℕ) :
    OrdTree.LeavesAtList (a ++ b) d ↔ OrdTree.LeavesAtList a d ∧ OrdTree.LeavesAtList b d := by
  induction a with
  | nil => simp [OrdTree.LeavesAtList]
  | cons t a ih => simp [OrdTree.LeavesAtList, ih, and_assoc]

theorem leavesAtList_iff (f : List OrdTree) (d : ℕ) :
    OrdTree.LeavesAtList f d ↔ ∀ t ∈ f, OrdTree.LeavesAt t d := by
  induction f with
  | nil => simp [OrdTree.LeavesAtList]
  | cons t f ih => simp [OrdTree.LeavesAtList, ih]

def children : OrdTree → List OrdTree
  | .node l => l

theorem node_children (t : OrdTree) : OrdTree.node (children t) = t := by
  cases t; rfl

theorem sizeList_map_node (L : List (List OrdTree)) :
    OrdTree.sizeList (L.map .node) = L.length + OrdTree.sizeList L.flatten := by
  induction L with
  | nil => simp [OrdTree.sizeList]
  | cons l L ih => simp [OrdTree.sizeList, OrdTree.size, sizeList_append, ih]; omega

theorem leavesAt_node_succ (l : List OrdTree) (hl : l ≠ []) (d : ℕ) :
    OrdTree.LeavesAt (.node l) (d + 1) ↔ OrdTree.LeavesAtList l d := by
  match l, hl with
  | t :: l, _ => simp [OrdTree.LeavesAt]

theorem leavesAtList_map_node (L : List (List OrdTree)) (hL : ∀ l ∈ L, l ≠ []) (d : ℕ) :
    OrdTree.LeavesAtList (L.map .node) (d + 1) ↔ OrdTree.LeavesAtList L.flatten d := by
  induction L with
  | nil => simp [OrdTree.LeavesAtList]
  | cons l L ih =>
    simp only [List.map_cons, OrdTree.LeavesAtList, List.flatten_cons, leavesAtList_append]
    rw [leavesAt_node_succ l (hL l (by simp)), ih (fun l' h => hL l' (by simp [h]))]

theorem size_pos (t : OrdTree) : 1 ≤ t.size := by
  cases t; simp [OrdTree.size]

theorem length_le_sizeList (f : List OrdTree) : f.length ≤ OrdTree.sizeList f := by
  induction f with
  | nil => simp
  | cons t f ih => simp [OrdTree.sizeList]; have := size_pos t; omega

theorem length_le_flatten {α : Type*} (L : List (List α)) (hne : ∀ l ∈ L, l ≠ []) :
    L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have := List.length_pos_iff.mpr (hne l (by simp))
    have := ih (fun l' h => hne l' (by simp [h]))
    omega

/-- balanced forests: g trees, g + m nodes, all leaves at one common depth -/
def BalF (g m : ℕ) : Set (List OrdTree) :=
  {f | f.length = g ∧ OrdTree.sizeList f = g + m ∧ ∃ d, OrdTree.LeavesAtList f d}

/-- the children-forests of a balanced forest with h trees -/
def Grp (g h m : ℕ) : Set (List (List OrdTree)) :=
  ⋃ F ∈ BalF h m, blocks F g

theorem BalF_zero (g : ℕ) : BalF g 0 = {List.replicate g (.node [])} := by
  ext f
  simp only [BalF, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.add_zero]
  constructor
  · rintro ⟨hl, hs, -⟩
    subst hl
    induction f with
    | nil => rfl
    | cons t f ih =>
      have h1 := size_pos t
      have h2 := length_le_sizeList f
      simp [OrdTree.sizeList] at hs
      have ht : t.size = 1 := by omega
      have hf : OrdTree.sizeList f = f.length := by omega
      rw [List.length_cons, List.replicate_succ, ← ih hf]
      cases t with
      | node l =>
        cases l with
        | nil => rfl
        | cons c l => simp [OrdTree.size, OrdTree.sizeList] at ht; have := size_pos c; omega
  · rintro rfl
    refine ⟨by simp, ?_, 0, ?_⟩
    · induction g with
      | zero => simp [OrdTree.sizeList]
      | succ g ih => simp [List.replicate_succ, OrdTree.sizeList, OrdTree.size, ih]; omega
    · rw [leavesAtList_iff]; intro t ht
      rw [List.eq_of_mem_replicate ht]; simp [OrdTree.LeavesAt]

theorem BalF_succ (g m : ℕ) (hg : 1 ≤ g) :
    BalF g (m + 1) = ⋃ h ∈ Set.Icc 1 (m + 1), (List.map OrdTree.node) '' Grp g h (m + 1 - h) := by
  ext f
  simp only [BalF, Grp, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc,
    blocks, exists_prop]
  constructor
  · rintro ⟨hl, hs, d, hd⟩
    set L := f.map children with hLdef
    have hfL : f = L.map .node := by
      simp [hLdef, List.map_map, Function.comp_def, node_children]
    -- some tree is not a leaf
    have hne : ∀ l ∈ L, l ≠ [] := by
      by_contra hc
      push Not at hc
      obtain ⟨l, hlL, rfl⟩ := hc
      have hleaf : OrdTree.node [] ∈ f := by
        rw [hfL]; exact List.mem_map_of_mem hlL
      have hd0 : d = 0 := by
        have := (leavesAtList_iff f d).mp hd _ hleaf
        simpa [OrdTree.LeavesAt] using this
      subst hd0
      have hall : ∀ t ∈ f, t = .node [] := by
        intro t ht
        have := (leavesAtList_iff f 0).mp hd t ht
        cases t with
        | node l => cases l with
          | nil => rfl
          | cons c l => simp [OrdTree.LeavesAt] at this
      have : f = List.replicate g (.node []) := by
        rw [List.eq_replicate_iff]; exact ⟨hl, hall⟩
      have hmem : f ∈ BalF g 0 := by rw [BalF_zero]; exact this
      obtain ⟨-, h0, -⟩ := hmem
      omega
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := by
      obtain ⟨l, hl'⟩ : ∃ l, l ∈ L := by
        cases hL : f with
        | nil => subst hL; simp at hl; omega
        | cons t f' => exact ⟨children t, by simp [hLdef, hL]⟩
      have hmem : OrdTree.node l ∈ f := by rw [hfL]; exact List.mem_map_of_mem hl'
      have := (leavesAtList_iff f d).mp hd _ hmem
      match l, hne l hl', this with
      | c :: l, _, h =>
        simp [OrdTree.LeavesAt] at h
        exact ⟨d - 1, by omega⟩
    rw [hfL, leavesAtList_map_node L hne] at hd
    rw [hfL, sizeList_map_node] at hs
    rw [hfL] at hl; simp at hl
    have h1 := length_le_sizeList L.flatten
    have h2 : g ≤ L.flatten.length := by
      rw [← hl]; exact length_le_flatten L hne
    refine ⟨L.flatten.length, ⟨by omega, by omega⟩, L, ⟨L.flatten, ⟨rfl, by omega, d, hd⟩,
      hl, hne, rfl⟩, hfL.symm⟩
  · rintro ⟨h, ⟨h1, h2⟩, L, ⟨F, ⟨hFl, hFs, d, hFd⟩, hLl, hne, rfl⟩, rfl⟩
    refine ⟨by simp [hLl], ?_, d + 1, ?_⟩
    · rw [sizeList_map_node, hFs, hLl]; omega
    · rw [leavesAtList_map_node L hne]; exact hFd

end OMA.P_oeis_a120643

namespace OMA.P_oeis_a120643
open OMA.S_oeis_a120643

/-- the common recurrence: cc g m counts level structures below a level of g nodes with m
further nodes -/
def cc (g : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => ∑ k ∈ Finset.range (m + 1), N (k + 1) g * cc (k + 1) (m - k)
termination_by m => m
decreasing_by omega

theorem cc_succ (g m : ℕ) :
    cc g (m + 1) = ∑ k ∈ Finset.range (m + 1), N (k + 1) g * cc (k + 1) (m - k) := by
  rw [cc]

theorem BalF_succ' (g m : ℕ) (hg : 1 ≤ g) :
    BalF g (m + 1) = ⋃ k ∈ (↑(Finset.range (m + 1)) : Set ℕ),
      (List.map OrdTree.node) '' Grp g (k + 1) (m - k) := by
  rw [BalF_succ g m hg]
  ext f
  simp only [Set.mem_iUnion, Set.mem_Icc, Finset.coe_range, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨h, ⟨h1, h2⟩, hf⟩
    refine ⟨h - 1, by omega, ?_⟩
    have e1 : h - 1 + 1 = h := by omega
    have e2 : m - (h - 1) = m + 1 - h := by omega
    rw [e1, e2]; exact hf
  · rintro ⟨k, hk, hf⟩
    refine ⟨k + 1, ⟨by omega, by omega⟩, ?_⟩
    have e2 : m + 1 - (k + 1) = m - k := by omega
    rw [e2]; exact hf

theorem Grp_encard (g h k : ℕ) (c : ℕ) (hc : (BalF h k).encard = c) :
    (Grp g h k).encard = (c * N h g : ℕ) := by
  have hfin : (BalF h k).Finite := Set.finite_of_encard_eq_coe hc
  rw [Grp, hfin.encard_biUnion]
  · have : ∀ F ∈ BalF h k, (blocks F g).encard = (N h g : ℕ∞) := by
      rintro F ⟨hl, -, -⟩; rw [blocks_encard, hl]
    rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_const,
      ← Set.ncard_eq_toFinset_card _ hfin]
    have : (BalF h k).ncard = c := by
      rw [Set.ncard_def, hc]; rfl
    rw [this]; simp
  · intro F1 _ F2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro L ⟨-, -, h1⟩ ⟨-, -, h2⟩
    exact hne (h1.symm.trans h2)

theorem map_node_injective : Function.Injective (List.map OrdTree.node) := by
  apply List.map_injective_iff.mpr
  intro a b h; cases h; rfl

theorem BalF_encard (m : ℕ) : ∀ g, 1 ≤ g → (BalF g m).encard = (cc g m : ℕ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g hg
    cases m with
    | zero => rw [BalF_zero]; simp [cc]
    | succ m =>
      rw [BalF_succ' g m hg, (Finset.finite_toSet _).encard_biUnion, finsum_mem_coe_finset,
        cc_succ]
      · push_cast
        apply Finset.sum_congr rfl
        intro k hk
        rw [map_node_injective.injOn.encard_image,
          Grp_encard g (k + 1) (m - k) _ (ih (m - k) (by omega) (k + 1) (by omega))]
        push_cast; ring
      · intro k1 _ k2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro f ⟨L1, h1, rfl⟩ ⟨L2, h2, he⟩
        simp only [Grp, Set.mem_iUnion, exists_prop, blocks, Set.mem_ofPred_eq] at h1 h2
        obtain ⟨F1, ⟨hl1, -⟩, -, -, rfl⟩ := h1
        obtain ⟨F2, ⟨hl2, -⟩, -, -, rfl⟩ := h2
        have := map_node_injective he
        apply hne
        subst this; omega

/-- tree side: A007059 n = cc 1 (n - 1) for n ≥ 1 -/
theorem A007059_eq (n : ℕ) (hn : 1 ≤ n) : A007059 n = cc 1 (n - 1) := by
  have hset : BalF 1 (n - 1) = (fun t => [t]) '' {t : OrdTree | t.size = n ∧ t.Balanced} := by
    ext f
    simp only [BalF, Set.mem_ofPred_eq, Set.mem_image, OrdTree.Balanced]
    constructor
    · rintro ⟨hl, hs, d, hd⟩
      match f, hl with
      | [t], _ =>
        simp [OrdTree.sizeList, OrdTree.LeavesAtList] at hs hd
        exact ⟨t, ⟨by omega, d, hd⟩, rfl⟩
    · rintro ⟨t, ⟨hs, d, hd⟩, rfl⟩
      simp [OrdTree.sizeList, OrdTree.LeavesAtList]
      exact ⟨by omega, d, hd⟩
  have h := BalF_encard (n - 1) 1 le_rfl
  rw [hset, (show Function.Injective (fun t : OrdTree => [t]) from
    fun a b h => by simpa using h).injOn.encard_image] at h
  rw [A007059, Set.ncard_def, h]; rfl

end OMA.P_oeis_a120643

namespace OMA.P_oeis_a120643
open OMA.S_oeis_a120643

theorem firsts_snoc (seen s : List ℕ) (x : ℕ) :
    firsts seen (s ++ [x]) = firsts seen s ++ (if x ∈ seen ∨ x ∈ s then [] else [x]) := by
  induction s generalizing seen with
  | nil => by_cases h : x ∈ seen <;> simp [firsts, h]
  | cons y s ih =>
    by_cases hy : y ∈ seen
    · simp only [List.cons_append, firsts, hy, if_true, ih]
      congr 2
      apply propext; simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [List.cons_append, firsts, hy, if_false, ih, List.mem_cons, List.cons_append]
      congr 3
      apply propext; tauto

theorem repeats_snoc (seen s : List ℕ) (x : ℕ) :
    repeats seen (s ++ [x]) = repeats seen s ++ (if x ∈ seen ∨ x ∈ s then [x] else []) := by
  induction s generalizing seen with
  | nil => by_cases h : x ∈ seen <;> simp [repeats, h]
  | cons y s ih =>
    by_cases hy : y ∈ seen
    · simp only [List.cons_append, repeats, hy, if_true, ih]
      congr 3
      apply propext; simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [List.cons_append, repeats, hy, if_false, ih, List.mem_cons]
      congr 2
      apply propext; tauto

theorem mem_firsts (seen s : List ℕ) (x : ℕ) :
    (x ∈ seen ∨ x ∈ firsts seen s) ↔ (x ∈ seen ∨ x ∈ s) := by
  induction s generalizing seen with
  | nil => simp [firsts]
  | cons y s ih =>
    by_cases hy : y ∈ seen
    · simp only [firsts, hy, if_true, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hy
        · exact Or.inr h
    · simp only [firsts, hy, if_false, List.mem_cons]
      have := ih (y :: seen)
      simp only [List.mem_cons] at this
      tauto

theorem length_firsts_add (seen s : List ℕ) :
    (firsts seen s).length + (repeats seen s).length = s.length := by
  induction s generalizing seen with
  | nil => simp [firsts, repeats]
  | cons y s ih =>
    by_cases hy : y ∈ seen
    · simp only [firsts, repeats, hy, if_true, List.length_cons]; have := ih seen; omega
    · simp only [firsts, repeats, hy, if_false, List.length_cons]; have := ih (y :: seen); omega

theorem firsts_ne_nil (s : List ℕ) (hs : s ≠ []) : 0 < (firsts [] s).length := by
  match s, hs with
  | y :: s, _ => simp [firsts]

/-- the binary choice: a nonempty list extends by x to a fractal initial sequence iff it is
one and x is either the new value or the next repeat -/
theorem fis_snoc (s : List ℕ) (hs : s ≠ []) (x : ℕ) :
    IsFractalInitial (s ++ [x]) ↔ IsFractalInitial s ∧
      (x = (firsts [] s).length + 1 ∨ s[(repeats [] s).length]? = some x) := by
  have hlen := length_firsts_add [] s
  have hpos := firsts_ne_nil s hs
  have hmem : x ∈ s ↔ x ∈ firsts [] s := by
    have := mem_firsts [] s x; simp at this; exact this.symm
  unfold IsFractalInitial
  rw [firsts_snoc, repeats_snoc]
  by_cases hx : x ∈ s
  · simp only [List.not_mem_nil, false_or, hx, if_true, List.append_nil]
    constructor
    · rintro ⟨h1, h2⟩
      have hl : (repeats [] s ++ [x]).length ≤ s.length := by
        simp; omega
      have h3 : repeats [] s ++ [x] <+: s := by
        rw [List.prefix_iff_eq_take] at h2 ⊢
        rw [List.take_append_of_le_length hl] at h2; exact h2
      refine ⟨⟨h1, (List.prefix_append _ _).trans h3⟩, Or.inr ?_⟩
      obtain ⟨t, ht⟩ := h3
      nth_rewrite 1 [← ht]; simp
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · exfalso; rw [hmem, h1, List.mem_range'] at hx; omega
      · refine ⟨h1, ?_⟩
        apply List.IsPrefix.trans _ (List.prefix_append s [x])
        rw [List.prefix_iff_eq_take] at h2 ⊢
        have hl : (repeats [] s).length < s.length := by omega
        rw [List.length_append, List.length_singleton, List.take_add_one, ← h2, h]
        simp
  · simp only [List.not_mem_nil, false_or, hx, if_false, List.append_nil]
    constructor
    · rintro ⟨h1, h2⟩
      have hl : (repeats [] s).length ≤ s.length := by omega
      have h3 : repeats [] s <+: s := by
        rw [List.prefix_iff_eq_take] at h2 ⊢
        rw [List.take_append_of_le_length hl] at h2; exact h2
      rw [List.length_append, List.length_singleton, List.range'_concat] at h1
      obtain ⟨h1a, h1b⟩ := List.append_inj' h1 (by simp)
      simp at h1b
      exact ⟨⟨h1a, h3⟩, Or.inl (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, h | h⟩
      · refine ⟨?_, h2.trans (List.prefix_append s [x])⟩
        rw [List.length_append, List.length_singleton, List.range'_concat, ← h1, h]
        simp; omega
      · exfalso; exact hx (List.mem_of_getElem? h)

end OMA.P_oeis_a120643

namespace OMA.P_oeis_a120643
open OMA.S_oeis_a120643

theorem fis_of_append (a b : List ℕ) (ha : a ≠ []) (h : IsFractalInitial (a ++ b)) :
    IsFractalInitial a := by
  induction b using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton b x ih =>
    apply ih
    rw [← List.append_assoc] at h
    exact ((fis_snoc (a ++ b) (by simp [ha]) x).mp h).1

theorem repeats_prefix (a b : List ℕ) : repeats [] a <+: repeats [] (a ++ b) := by
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton b x ih =>
    rw [← List.append_assoc, repeats_snoc]
    exact ih.trans (List.prefix_append _ _)

theorem fis_head (s : List ℕ) (hs : s ≠ []) (h : IsFractalInitial s) : s[0]? = some 1 := by
  match s, hs with
  | y :: s, _ =>
    have h1 := h.1
    simp only [firsts, List.not_mem_nil, if_false, List.length_cons] at h1
    rw [List.range'_succ] at h1
    simp at h1
    simp [h1.1]

/-- the new value appended -/
def newv (v : List ℕ) : ℕ := (firsts [] v).length + 1
/-- the repeated value appended -/
def repv (v : List ℕ) : ℕ := v[(repeats [] v).length]?.getD 0

theorem newv_not_mem (v : List ℕ) (h : IsFractalInitial v) : newv v ∉ v := by
  intro hm
  have := (mem_firsts [] v (newv v)).mpr (Or.inr hm)
  simp only [List.not_mem_nil, false_or] at this
  rw [h.1, List.mem_range'] at this
  simp [newv] at this; omega

theorem repv_spec (v : List ℕ) (hv : v ≠ []) :
    v[(repeats [] v).length]? = some (repv v) := by
  have hlen := length_firsts_add [] v
  have hpos := firsts_ne_nil v hv
  have : (repeats [] v).length < v.length := by omega
  simp [repv, List.getElem?_eq_getElem this]

theorem repv_mem (v : List ℕ) (hv : v ≠ []) : repv v ∈ v :=
  List.mem_of_getElem? (repv_spec v hv)

theorem fis_snoc' (s : List ℕ) (hs : s ≠ []) (x : ℕ) :
    IsFractalInitial (s ++ [x]) ↔ IsFractalInitial s ∧ (x = newv s ∨ x = repv s) := by
  rw [fis_snoc s hs, repv_spec s hs]
  simp only [newv, Option.some.injEq]
  constructor
  · rintro ⟨h1, h | h⟩
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr h.symm⟩
  · rintro ⟨h1, h | h⟩
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr h.symm⟩

end OMA.P_oeis_a120643

namespace OMA.P_oeis_a120643
open OMA.S_oeis_a120643

/-- extensions of u by j terms with c further repeats and no further 1 -/
def Mid (u : List ℕ) (j c : ℕ) : Set (List ℕ) :=
  {v | IsFractalInitial v ∧ u <+: v ∧ v.length = u.length + j ∧
    (repeats [] v).length = (repeats [] u).length + c ∧ ∀ k, u.length ≤ k → v[k]? ≠ some 1}

theorem Mid_zero (u : List ℕ) (hu : IsFractalInitial u) (c : ℕ) :
    Mid u 0 c = if c = 0 then {u} else ∅ := by
  ext v
  simp only [Mid, Set.mem_ofPred_eq, Nat.add_zero]
  constructor
  · rintro ⟨-, hp, hl, hr, -⟩
    have : v = u := (hp.eq_of_length hl.symm).symm
    subst this
    have : c = 0 := by omega
    simp [this]
  · intro h
    split_ifs at h with hc
    · rw [Set.mem_singleton_iff] at h; subst h; subst hc
      refine ⟨hu, List.prefix_refl _, rfl, rfl, ?_⟩
      intro k hk; simp [List.getElem?_eq_none hk]
    · simp at h

theorem prefix_snoc {u v : List ℕ} {x : ℕ} (h : u <+: v ++ [x]) (hl : u.length ≤ v.length) :
    u <+: v := by
  rw [List.prefix_iff_eq_take] at h ⊢
  rw [List.take_append_of_le_length hl] at h; exact h

theorem prefix_getElem? {xs ys : List ℕ} (h : xs <+: ys) {i : ℕ} (hi : i < xs.length) :
    ys[i]? = xs[i]? := by
  obtain ⟨t, rfl⟩ := h; rw [List.getElem?_append_left hi]

theorem snoc_inj {v w : List ℕ} {x y : ℕ} (h : v ++ [x] = w ++ [y]) : v = w ∧ x = y := by
  have := List.append_inj' h rfl
  simpa using this

theorem Mid_succ (u : List ℕ) (hu : IsFractalInitial u) (hne : u ≠ []) (j c : ℕ)
    (hinv : ∀ k, (repeats [] u).length ≤ k → k + 1 < u.length → u[k]? ≠ some 1)
    (hc : c + 1 < (firsts [] u).length) :
    Mid u (j + 1) (c + 1) = (fun v => v ++ [newv v]) '' Mid u j (c + 1) ∪
      (fun v => v ++ [repv v]) '' Mid u j c := by
  have hlenu := length_firsts_add [] u
  ext w
  simp only [Mid, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hp, hl, hr, h1⟩
    obtain ⟨v, x, rfl⟩ : ∃ v x, w = v ++ [x] := by
      rcases List.eq_nil_or_concat w with h | ⟨v, x, h⟩
      · subst h; simp at hl
      · exact ⟨v, x, by simpa using h⟩
    simp at hl
    have hvne : v ≠ [] := by intro h; subst h; simp at hl; omega
    have hp' : u <+: v := prefix_snoc hp (by omega)
    have h1' : ∀ k, u.length ≤ k → v[k]? ≠ some 1 := by
      intro k hk h; apply h1 k hk
      rw [List.getElem?_append_left]; exact h
      exact (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨hv, hx | hx⟩ := (fis_snoc' v hvne x).mp hw
    · left
      refine ⟨v, ⟨hv, hp', by omega, ?_, h1'⟩, by rw [hx]⟩
      rw [repeats_snoc] at hr
      have : x ∉ v := hx ▸ newv_not_mem v hv
      simpa [this] using hr
    · right
      refine ⟨v, ⟨hv, hp', by omega, ?_, h1'⟩, by rw [hx]⟩
      rw [repeats_snoc] at hr
      have : x ∈ v := hx ▸ repv_mem v hvne
      simp [this] at hr; omega
  · have hvne : ∀ v, u <+: v → v ≠ [] := by
      intro v hp h; subst h; exact hne (List.prefix_nil.mp hp)
    rintro (⟨v, ⟨hv, hp, hl, hr, h1⟩, rfl⟩ | ⟨v, ⟨hv, hp, hl, hr, h1⟩, rfl⟩)
    · refine ⟨(fis_snoc' v (hvne v hp) _).mpr ⟨hv, Or.inl rfl⟩, hp.trans (List.prefix_append _ _),
        by simp [hl]; omega, ?_, ?_⟩
      · rw [repeats_snoc]; simp [newv_not_mem v hv, hr]
      · intro k hk
        rcases Nat.lt_or_ge k v.length with hk' | hk'
        · rw [List.getElem?_append_left hk']; exact h1 k hk
        · rw [List.getElem?_append_right hk']
          intro h
          have : k - v.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
          rw [this] at h
          have h' : newv v = 1 := by simpa using h
          have := firsts_ne_nil v (hvne v hp)
          unfold newv at h'; omega
    · refine ⟨(fis_snoc' v (hvne v hp) _).mpr ⟨hv, Or.inr rfl⟩, hp.trans (List.prefix_append _ _),
        by simp [hl]; omega, ?_, ?_⟩
      · rw [repeats_snoc]; simp [repv_mem v (hvne v hp), hr]; omega
      · intro k hk
        rcases Nat.lt_or_ge k v.length with hk' | hk'
        · rw [List.getElem?_append_left hk']; exact h1 k hk
        · rw [List.getElem?_append_right hk']
          intro h
          have h0 : k - v.length = 0 := by
            have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
          rw [h0] at h; simp at h
          have hs := repv_spec v (hvne v hp)
          rw [h, hr] at hs
          have hidx : (repeats [] u).length + c < u.length := by omega
          rw [prefix_getElem? hp hidx] at hs
          exact hinv _ (by omega) (by omega) hs

theorem Mid_succ_zero (u : List ℕ) (hne : u ≠ []) (j : ℕ) :
    Mid u (j + 1) 0 = (fun v => v ++ [newv v]) '' Mid u j 0 := by
  ext w
  simp only [Mid, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hp, hl, hr, h1⟩
    obtain ⟨v, x, rfl⟩ : ∃ v x, w = v ++ [x] := by
      rcases List.eq_nil_or_concat w with h | ⟨v, x, h⟩
      · subst h; simp at hl
      · exact ⟨v, x, by simpa using h⟩
    simp at hl
    have hvne : v ≠ [] := by
      intro h; subst h; apply hne; rw [← List.length_eq_zero_iff]
      simp only [List.length_nil] at hl; omega
    have hp' : u <+: v := prefix_snoc hp (by omega)
    have h1' : ∀ k, u.length ≤ k → v[k]? ≠ some 1 := by
      intro k hk h; apply h1 k hk
      rw [List.getElem?_append_left]; exact h
      exact (List.getElem?_eq_some_iff.mp h).1
    have hrv : (repeats [] u).length ≤ (repeats [] v).length := by
      obtain ⟨t, ht⟩ := hp'; rw [← ht]; exact (repeats_prefix u t).length_le
    obtain ⟨hv, hx | hx⟩ := (fis_snoc' v hvne x).mp hw
    · refine ⟨v, ⟨hv, hp', by omega, ?_, h1'⟩, by rw [hx]⟩
      rw [repeats_snoc] at hr
      have : x ∉ v := hx ▸ newv_not_mem v hv
      simpa [this] using hr
    · exfalso
      rw [repeats_snoc] at hr
      have : x ∈ v := hx ▸ repv_mem v hvne
      simp [this] at hr; omega
  · have hvne : ∀ v, u <+: v → v ≠ [] := by
      intro v hp h; subst h; exact hne (List.prefix_nil.mp hp)
    rintro ⟨v, ⟨hv, hp, hl, hr, h1⟩, rfl⟩
    refine ⟨(fis_snoc' v (hvne v hp) _).mpr ⟨hv, Or.inl rfl⟩, hp.trans (List.prefix_append _ _),
      by simp [hl]; omega, ?_, ?_⟩
    · rw [repeats_snoc]; simp [newv_not_mem v hv, hr]
    · intro k hk
      rcases Nat.lt_or_ge k v.length with hk' | hk'
      · rw [List.getElem?_append_left hk']; exact h1 k hk
      · rw [List.getElem?_append_right hk']
        intro h
        have : k - v.length = 0 := by
          have := (List.getElem?_eq_some_iff.mp h).1; simp at this; omega
        rw [this] at h
        have h' : newv v = 1 := by simpa using h
        have := firsts_ne_nil v (hvne v hp)
        unfold newv at h'; omega

theorem snoc_injective (g : List ℕ → ℕ) : Function.Injective (fun v => v ++ [g v]) := by
  intro a b h; exact (snoc_inj h).1

theorem Mid_encard (u : List ℕ) (hu : IsFractalInitial u) (hne : u ≠ [])
    (hinv : ∀ k, (repeats [] u).length ≤ k → k + 1 < u.length → u[k]? ≠ some 1) (j : ℕ) :
    ∀ c, c + 1 ≤ (firsts [] u).length → (Mid u j c).encard = N (j + 1) (c + 1) := by
  induction j with
  | zero =>
    intro c hc
    rw [Mid_zero u hu]
    cases c with
    | zero => simp [N]
    | succ c => simp [N]
  | succ j ih =>
    intro c hc
    cases c with
    | zero =>
      rw [Mid_succ_zero u hne, (snoc_injective _).injOn.encard_image, ih 0 hc]
      cases j <;> simp [N]
    | succ c =>
      rw [Mid_succ u hu hne j c hinv (by omega), Set.encard_union_eq,
        (snoc_injective _).injOn.encard_image, (snoc_injective _).injOn.encard_image,
        ih (c + 1) hc, ih c (by omega)]
      · simp [N]; ring
      · rw [Set.disjoint_left]
        rintro w ⟨v, ⟨hv, hp, -⟩, rfl⟩ ⟨v', ⟨-, hp', -⟩, he⟩
        obtain ⟨hvv, hx⟩ := snoc_inj he
        rw [hvv] at hx
        have hvne : v ≠ [] := by intro h; subst h; exact hne (List.prefix_nil.mp hp)
        exact newv_not_mem v hv (hx ▸ repv_mem v hvne)

/-- the state invariant at a position holding 1 -/
def Inv (u : List ℕ) : Prop :=
  u ≠ [] ∧ IsFractalInitial u ∧ u.getLast? = some 1 ∧
    ∀ k, (repeats [] u).length ≤ k → k + 1 < u.length → u[k]? ≠ some 1

def Ext (u : List ℕ) (m : ℕ) : Set (List ℕ) :=
  {s | IsFractalInitial s ∧ u <+: s ∧ s.length = u.length + m ∧ s.getLast? = some 1}

theorem last_eq (u : List ℕ) (hne : u ≠ []) (h : u.getLast? = some 1) :
    u[u.length - 1]? = some 1 := by
  rw [List.getLast?_eq_getElem?] at h; exact h

theorem repv_of_Mid (u : List ℕ) (hu : Inv u) (j : ℕ) (v : List ℕ)
    (hv : v ∈ Mid u j ((firsts [] u).length - 1)) : repv v = 1 := by
  obtain ⟨hne, -, hlast, -⟩ := hu
  obtain ⟨-, hp, -, hr, -⟩ := hv
  have hvne : v ≠ [] := by intro h; subst h; exact hne (List.prefix_nil.mp hp)
  have hs := repv_spec v hvne
  have hlen := length_firsts_add [] u
  have hpos := firsts_ne_nil u hne
  have e : (repeats [] v).length = u.length - 1 := by omega
  rw [e, prefix_getElem? hp (by have := List.length_pos_iff.mpr hne; omega),
    last_eq u hne hlast] at hs
  exact (Option.some.inj hs).symm

theorem Inv_next (u : List ℕ) (hu : Inv u) (j : ℕ) (v : List ℕ)
    (hv : v ∈ Mid u j ((firsts [] u).length - 1)) :
    Inv (v ++ [1]) ∧ (firsts [] (v ++ [1])).length = j + 1 ∧ u <+: v ++ [1] ∧
      (v ++ [1]).length = u.length + (j + 1) := by
  have hrep := repv_of_Mid u hu j v hv
  obtain ⟨hne, -, -, -⟩ := hu
  obtain ⟨hfv, hp, hl, hr, h1⟩ := hv
  have hvne : v ≠ [] := by intro h; subst h; exact hne (List.prefix_nil.mp hp)
  have hlen := length_firsts_add [] u
  have hpos := firsts_ne_nil u hne
  have hmem : (1 : ℕ) ∈ v := hrep ▸ repv_mem v hvne
  have hr' : (repeats [] (v ++ [1])).length = u.length := by
    rw [repeats_snoc]; simp [hmem, hr]; omega
  have hlen2 := length_firsts_add [] (v ++ [1])
  refine ⟨⟨by simp, (fis_snoc' v hvne 1).mpr ⟨hfv, Or.inr hrep.symm⟩, by simp, ?_⟩, ?_,
    hp.trans (List.prefix_append _ _), by simp [hl]; omega⟩
  · intro k hk1 hk2
    rw [hr'] at hk1
    simp at hk2
    rw [List.getElem?_append_left (by omega)]
    exact h1 k hk1
  · simp at hlen2; omega

theorem Ext_zero (u : List ℕ) (hu : Inv u) : Ext u 0 = {u} := by
  ext s
  simp only [Ext, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.add_zero]
  constructor
  · rintro ⟨-, hp, hl, -⟩; exact (hp.eq_of_length hl.symm).symm
  · rintro rfl; exact ⟨hu.2.1, List.prefix_refl _, rfl, hu.2.2.1⟩


theorem take_of_prefix {a s : List ℕ} (h : a <+: s) : s.take a.length = a := by
  rw [List.prefix_iff_eq_take] at h; exact h.symm

theorem ext_unique (u s : List ℕ) {k1 k2 c1 c2 : ℕ} {v1 v2 : List ℕ}
    (h1 : v1 ∈ Mid u k1 c1) (h2 : v2 ∈ Mid u k2 c2)
    (p1 : v1 ++ [1] <+: s) (p2 : v2 ++ [1] <+: s) : v1 = v2 := by
  have g1 : s[v1.length]? = some 1 := by
    rw [prefix_getElem? p1 (by simp)]; simp
  have g2 : s[v2.length]? = some 1 := by
    rw [prefix_getElem? p2 (by simp)]; simp
  have q1 : v1 <+: s := (List.prefix_append _ _).trans p1
  have q2 : v2 <+: s := (List.prefix_append _ _).trans p2
  obtain ⟨-, -, hl1, -, n1⟩ := h1
  obtain ⟨-, -, hl2, -, n2⟩ := h2
  rcases Nat.lt_trichotomy v1.length v2.length with h | h | h
  · exfalso; apply n2 v1.length (by omega)
    rw [← prefix_getElem? q2 h]; exact g1
  · rw [← take_of_prefix q1, ← take_of_prefix q2, h]
  · exfalso; apply n1 v2.length (by omega)
    rw [← prefix_getElem? q1 h]; exact g2

theorem Ext_succ (u : List ℕ) (hu : Inv u) (m : ℕ) :
    Ext u (m + 1) = ⋃ k ∈ (↑(Finset.range (m + 1)) : Set ℕ),
      ⋃ v ∈ Mid u k ((firsts [] u).length - 1), Ext (v ++ [1]) (m - k) := by
  have hlen := length_firsts_add [] u
  have hpos := firsts_ne_nil u hu.1
  ext s
  simp only [Set.mem_iUnion, Finset.coe_range, Set.mem_Iio, exists_prop]
  constructor
  · rintro ⟨hs, hp, hl, hlast⟩
    have hex : ∃ i, u.length ≤ i ∧ s[i]? = some 1 := by
      refine ⟨s.length - 1, by omega, ?_⟩
      rw [List.getLast?_eq_getElem?] at hlast; exact hlast
    classical
    let i := Nat.find hex
    have hi : u.length ≤ i ∧ s[i]? = some 1 := Nat.find_spec hex
    have hmin : ∀ j, u.length ≤ j → j < i → s[j]? ≠ some 1 := by
      intro j hj hji h; exact Nat.find_min hex hji ⟨hj, h⟩
    have his : i < s.length := (List.getElem?_eq_some_iff.mp hi.2).1
    set v := s.take i with hvdef
    have hvl : v.length = i := by simp [hvdef]; omega
    have hvs : v ++ [1] = s.take (i + 1) := by
      rw [List.take_add_one, hi.2]; rfl
    have hvp : v ++ [1] <+: s := by rw [hvs]; exact List.take_prefix _ _
    have hfis1 : IsFractalInitial (v ++ [1]) := by
      rw [hvs]; exact fis_of_append _ (s.drop (i + 1)) (by rw [← hvs]; simp) (by simpa using hs)
    have hup : u <+: v := by
      rw [List.prefix_iff_eq_take] at hp ⊢
      rw [hvdef, List.take_take, Nat.min_eq_left hi.1]; exact hp
    have hvne : v ≠ [] := by intro h; rw [h] at hup; exact hu.1 (List.prefix_nil.mp hup)
    obtain ⟨hfv, hch⟩ := (fis_snoc' v hvne 1).mp hfis1
    have hno : ∀ k, u.length ≤ k → v[k]? ≠ some 1 := by
      intro k hk h
      have hkv : k < v.length := (List.getElem?_eq_some_iff.mp h).1
      apply hmin k hk (by omega)
      rw [prefix_getElem? ((List.prefix_append _ _).trans hvp) hkv]; exact h
    have hrep : repv v = 1 := by
      rcases hch with h | h
      · exfalso; have := firsts_ne_nil v hvne; unfold newv at h; omega
      · exact h.symm
    have hrv : (repeats [] u).length ≤ (repeats [] v).length := by
      obtain ⟨t, ht⟩ := hup; rw [← ht]; exact (repeats_prefix u t).length_le
    have hspec := repv_spec v hvne
    rw [hrep] at hspec
    have hrv2 : (repeats [] v).length + 1 = u.length := by
      rcases Nat.lt_or_ge (repeats [] v).length u.length with h | h
      · rw [prefix_getElem? hup h] at hspec
        by_contra hc
        exact hu.2.2.2 _ hrv (by omega) hspec
      · exact absurd hspec (hno _ h)
    refine ⟨i - u.length, by omega, v, ⟨hfv, hup, by omega, by omega, hno⟩, hs, hvp,
      by simp; omega, hlast⟩
  · rintro ⟨k, hk, v, hv, hs, hp, hl, hlast⟩
    obtain ⟨-, -, hup, hvl⟩ := Inv_next u hu k v hv
    exact ⟨hs, hup.trans hp, by omega, hlast⟩

theorem Ext_encard (m : ℕ) : ∀ u, Inv u → (Ext u m).encard = (cc (firsts [] u).length m : ℕ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu
    have hpos := firsts_ne_nil u hu.1
    cases m with
    | zero => rw [Ext_zero u hu]; simp [cc]
    | succ m =>
      rw [Ext_succ u hu m, (Finset.finite_toSet _).encard_biUnion, finsum_mem_coe_finset, cc_succ]
      · push_cast
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hM := Mid_encard u hu.2.1 hu.1 hu.2.2.2 k ((firsts [] u).length - 1) (by omega)
        have hfin : (Mid u k ((firsts [] u).length - 1)).Finite :=
          Set.finite_of_encard_eq_coe hM
        rw [hfin.encard_biUnion]
        · have : ∀ v ∈ Mid u k ((firsts [] u).length - 1),
              (Ext (v ++ [1]) (m - k)).encard = (cc (k + 1) (m - k) : ℕ∞) := by
            intro v hv
            obtain ⟨hI, hf, -⟩ := Inv_next u hu k v hv
            rw [ih (m - k) (by omega) _ hI, hf]
          rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ hfin,
            Finset.sum_const, ← Set.ncard_eq_toFinset_card _ hfin]
          have hc : (Mid u k ((firsts [] u).length - 1)).ncard = N (k + 1) (firsts [] u).length := by
            rw [Set.ncard_def, hM]
            have : (firsts [] u).length - 1 + 1 = (firsts [] u).length := by omega
            rw [this]; rfl
          rw [hc]; simp
        · intro v1 hv1 v2 hv2 hne
          rw [Function.onFun, Set.disjoint_left]
          rintro s ⟨-, p1, -⟩ ⟨-, p2, -⟩
          exact hne (ext_unique u s hv1 hv2 p1 p2)
      · intro k1 _ k2 _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro s h1 h2
        simp only [Set.mem_iUnion, exists_prop] at h1 h2
        obtain ⟨v1, hv1, -, p1, -⟩ := h1
        obtain ⟨v2, hv2, -, p2, -⟩ := h2
        have := ext_unique u s hv1 hv2 p1 p2
        subst this
        obtain ⟨-, -, l1, -⟩ := hv1
        obtain ⟨-, -, l2, -⟩ := hv2
        exact hne (by omega)

theorem Inv_one : Inv [1] := by
  refine ⟨by simp, ⟨by decide, ?_⟩, rfl, ?_⟩
  · simp [repeats]
  · intro k _ hk; simp at hk

theorem T_eq (n : ℕ) (hn : 1 ≤ n) : T n 1 = cc 1 (n - 1) := by
  have hset : {s : List ℕ | s.length = n ∧ IsFractalInitial s ∧ s.getLast? = some 1} =
      Ext [1] (n - 1) := by
    ext s
    simp only [Ext, Set.mem_ofPred_eq, List.length_singleton]
    constructor
    · rintro ⟨hl, hs, hlast⟩
      have hne : s ≠ [] := by intro h; subst h; simp at hl; omega
      refine ⟨hs, ?_, by omega, hlast⟩
      have h0 := fis_head s hne hs
      match s, hne with
      | y :: t, _ => simp at h0; subst h0; exact ⟨t, rfl⟩
    · rintro ⟨hs, -, hl, hlast⟩
      exact ⟨by omega, hs, hlast⟩
  have h := Ext_encard (n - 1) [1] Inv_one
  have h1 : (firsts [] [1]).length = 1 := by simp [firsts]
  rw [h1, ← hset] at h
  rw [T, Set.ncard_def, h]; rfl

theorem final : ∀ n : ℕ, 1 ≤ n → T n 1 = A007059 n := by
  intro n hn
  rw [T_eq n hn, A007059_eq n hn]

end OMA.P_oeis_a120643

theorem OMA.solution : type_of% @OMA.S_oeis_a120643.main := OMA.P_oeis_a120643.final

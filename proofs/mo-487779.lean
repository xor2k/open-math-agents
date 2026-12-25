import OMAStatements.S_mo_487779

namespace OMA.P_mo_487779

open OMA.S_mo_487779

lemma join_even (x y : R) (n : ℕ) : join x y (2 * n) = x n := by
  simp [join]

lemma join_odd (x y : R) (n : ℕ) : join x y (2 * n + 1) = y n := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [join, h1, h2]

lemma lc_coord (n : ℕ) : IsLocallyConstant (fun z : R => z n) :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_apply n)

lemma cont_of_lc {f : R → R} (h : ∀ n, IsLocallyConstant (fun z => f z n)) : Continuous f :=
  continuous_pi fun n => (h n).continuous

lemma lc_map (n : ℕ) : IsLocallyConstant (fun z : R => (List.range n).map z) := by
  induction n with
  | zero => exact IsLocallyConstant.const _
  | succ n ih =>
    have := ih.comp₂ (lc_coord n) (fun l a => l ++ [a])
    simpa [List.range_succ] using this

lemma lc_join {f g : R → R} (hf : ∀ n, IsLocallyConstant (fun z => f z n))
    (hg : ∀ n, IsLocallyConstant (fun z => g z n)) (n : ℕ) :
    IsLocallyConstant (fun z => join (f z) (g z) n) := by
  by_cases h : n % 2 = 0
  · simpa [join, h] using hf (n / 2)
  · simpa [join, h] using hg (n / 2)

section
variable {G : Set (Set R)} (hG : Pointclass G)
include hG

lemma inter_mem {X Y : Set R} (hX : X ∈ G) (hY : Y ∈ G) : X ∩ Y ∈ G := by
  have h := hG.compl _ (hG.iUnion (fun n => if n = 0 then Xᶜ else Yᶜ) (by
    intro n; split_ifs
    · exact hG.compl _ hX
    · exact hG.compl _ hY))
  convert h using 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨h1, h2⟩ n
    split_ifs
    · simpa using h1
    · simpa using h2
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩

lemma ctbl_union {ι : Type} [Countable ι] [Nonempty ι] (X : ι → Set R) (hX : ∀ i, X i ∈ G) :
    (⋃ i, X i) ∈ G := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iUnion_comp]
  exact hG.iUnion _ fun n => hX _

lemma ctbl_inter {ι : Type} [Countable ι] [Nonempty ι] (X : ι → Set R) (hX : ∀ i, X i ∈ G) :
    (⋂ i, X i) ∈ G := by
  have := hG.compl _ (ctbl_union hG (fun i => (X i)ᶜ) fun i => hG.compl _ (hX i))
  simpa [Set.compl_iUnion] using this

end

/-! ### The Wadge game -/

lemma wadge_game {G : Set (Set R)} (hG : Pointclass G) {A B : Set R} (hA : A ∈ G) (hB : B ∈ G)
    (h1 : ¬ Wadge A B) (h2 : ¬ Wadge B Aᶜ) : ∃ X ∈ G, ¬ Determined X := by
  let ev : R → R := fun z n => z (2 * n)
  let od : R → R := fun z n => z (2 * n + 1)
  have hev : Continuous ev := cont_of_lc fun n => lc_coord _
  have hod : Continuous od := cont_of_lc fun n => lc_coord _
  have ha := hG.preimage ev hev A hA
  have hb := hG.preimage od hod B hB
  -- player II wins if (x in A iff y in B)
  let Y : Set R := {z | ev z ∈ A ↔ od z ∈ B}
  have hY : Y ∈ G := by
    have := inter_mem hG (hG.compl _ (inter_mem hG ha (hG.compl _ hb)))
      (hG.compl _ (inter_mem hG hb (hG.compl _ ha)))
    convert this using 1
    ext z
    simp only [Y, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
    tauto
  have hje : ∀ x y, ev (join x y) = x := fun x y => funext fun n => join_even x y n
  have hjo : ∀ x y, od (join x y) = y := fun x y => funext fun n => join_odd x y n
  refine ⟨Yᶜ, hG.compl _ hY, ?_⟩
  rintro (⟨s, hs⟩ | ⟨t, ht⟩)
  · refine h2 ⟨fun y n => s ((List.range n).map y), cont_of_lc fun n => (lc_map n).comp s, ?_⟩
    ext y
    have := hs y
    simp only [Y, Set.mem_compl_iff, Set.mem_ofPred_eq, hje, hjo] at this
    simp only [Set.mem_preimage, Set.mem_compl_iff]
    tauto
  · refine h1 ⟨fun x n => t ((List.range (n + 1)).map x), cont_of_lc fun n => (lc_map (n + 1)).comp t, ?_⟩
    ext x
    have := ht x
    simp only [Y, Set.mem_compl_iff, Set.mem_ofPred_eq, hje, hjo, not_not] at this
    exact this

/-! ### Playing finite blocks -/

/-- A nonempty list for each natural number. -/
def dec (n : ℕ) : List ℕ :=
  match (Encodable.decode n : Option (List ℕ)) with
  | some (a :: l) => a :: l
  | _ => [0]

lemma dec_enc (a : ℕ) (l : List ℕ) : dec (Encodable.encode (a :: l)) = a :: l := by
  simp only [dec, Encodable.encodek]

lemma dec_pos (n : ℕ) : 0 < (dec n).length := by
  unfold dec
  split <;> simp

/-- Concatenation of the first n blocks. -/
def pre (z : R) (n : ℕ) : List ℕ := (List.range n).flatMap fun i => dec (z i)

lemma pre_succ (z : R) (n : ℕ) : pre z (n + 1) = pre z n ++ dec (z n) := by
  simp [pre, List.range_succ]

lemma le_len (z : R) (n : ℕ) : n ≤ (pre z n).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pre_succ, List.length_append]
    have := dec_pos (z n)
    omega

/-- The infinite concatenation of the blocks. -/
def cat (z : R) : R := fun n => ((pre z (n + 1))[n]?).getD 0

lemma pre_ext (z : R) (n k : ℕ) : ∃ l, pre z (n + k) = pre z n ++ l := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ dec (z (n + k)), by rw [← Nat.add_assoc, pre_succ, hl, List.append_assoc]⟩

lemma cat_eq (z : R) (n m : ℕ) (h : m < (pre z n).length) : cat z m = ((pre z n)[m]?).getD 0 := by
  have h2 : m < (pre z (m + 1)).length := le_len z (m + 1)
  unfold cat
  rcases Nat.le_total n (m + 1) with h3 | h3
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨l, hl⟩ := pre_ext z n k
    rw [hk, hl, List.getElem?_append_left h]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨l, hl⟩ := pre_ext z (m + 1) k
    rw [hk, hl, List.getElem?_append_left h2]

lemma cat_cont : Continuous cat := by
  have : ∀ n, IsLocallyConstant (fun z : R => pre z n) := by
    intro n
    induction n with
    | zero => exact IsLocallyConstant.const _
    | succ n ih =>
      have := ih.comp₂ (lc_coord n) (fun l a => l ++ dec a)
      simpa only [pre_succ] using this
  exact cont_of_lc fun n => (this (n + 1)).comp fun l => (l[n]?).getD 0

lemma cat_diff (u : List ℕ) (T : ℕ → List ℕ) (hT : ∀ k, k ≤ (T k).length) (hT2 : ∀ k, ∃ l, T (k + 1) = T k ++ l)
    (z z' : R) (i j : ℕ) (hz : ∀ k, pre z (k + i) = u ++ 1 :: T (k + 1))
    (hz' : ∀ k, pre z' (k + j) = u ++ 0 :: T k) :
    cat z u.length = 1 ∧ cat z' u.length = 0 ∧ ∀ m, m ≠ u.length → cat z m = cat z' m := by
  refine ⟨?_, ?_, fun m hm => ?_⟩
  · rw [cat_eq z (0 + i) _ (by rw [hz]; simp), hz]; simp
  · rw [cat_eq z' (0 + j) _ (by rw [hz']; simp), hz']; simp
  · have h1 := hT m
    have h2 := hT (m + 1)
    rw [cat_eq z (m + i) _ (by rw [hz]; simp; omega), cat_eq z' (m + j) _ (by rw [hz']; simp; omega), hz, hz']
    rcases Nat.lt_or_gt_of_ne hm with h | h
    · rw [List.getElem?_append_left h, List.getElem?_append_left h]
    · obtain ⟨k, hk⟩ : ∃ k, m - u.length = k + 1 := ⟨m - u.length - 1, by omega⟩
      rw [List.getElem?_append_right h.le, List.getElem?_append_right h.le, hk]
      obtain ⟨l, hl⟩ := hT2 m
      rw [List.getElem?_cons_succ, List.getElem?_cons_succ, hl, List.getElem?_append_left (by omega)]

/-- The moves of the opponent in two runs against the same strategy s, listed. -/
def st (s : List ℕ → ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([Encodable.encode (1 :: dec (s [Encodable.encode [0]]))], [Encodable.encode [0]])
  | n + 1 => ((st s n).1 ++ [s ((st s n).2 ++ [s (st s n).1])], (st s n).2 ++ [s (st s n).1])

def b1 (s : List ℕ → ℕ) : R
  | 0 => Encodable.encode (1 :: dec (s [Encodable.encode [0]]))
  | n + 1 => s ((st s n).2 ++ [s (st s n).1])

def b2 (s : List ℕ → ℕ) : R
  | 0 => Encodable.encode [0]
  | n + 1 => s (st s n).1

lemma st_eq (s : List ℕ → ℕ) (n : ℕ) :
    (List.range (n + 1)).map (b1 s) = (st s n).1 ∧ (List.range (n + 1)).map (b2 s) = (st s n).2 := by
  induction n with
  | zero => simp [st, b1, b2]
  | succ n ih =>
    constructor
    · rw [List.range_succ, List.map_append, ih.1]; simp [st, b1]
    · rw [List.range_succ, List.map_append, ih.2]; simp [st, b2]

lemma b1_succ (s : List ℕ → ℕ) (n : ℕ) : b1 s (n + 1) = s ((List.range (n + 2)).map (b2 s)) := by
  rw [(st_eq s (n + 1)).2]; rfl

lemma b2_succ (s : List ℕ → ℕ) (n : ℕ) : b2 s (n + 1) = s ((List.range (n + 1)).map (b1 s)) := by
  rw [(st_eq s n).1]; rfl

/-- The common tail of blocks of the two runs. -/
def tl (s : List ℕ → ℕ) (k : ℕ) : ℕ :=
  if k % 2 = 0 then s ((List.range (k / 2 + 1)).map (b2 s)) else s ((List.range (k / 2 + 1)).map (b1 s))

lemma tl_even (s : List ℕ → ℕ) (n : ℕ) : tl s (2 * n) = s ((List.range (n + 1)).map (b2 s)) := by
  simp [tl]

lemma tl_odd (s : List ℕ → ℕ) (n : ℕ) : tl s (2 * n + 1) = s ((List.range (n + 1)).map (b1 s)) := by
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp [tl, h1, h2]

lemma dec_b1 (s : List ℕ → ℕ) : dec (b1 s 0) = 1 :: dec (tl s 0) := by
  have h : tl s 0 = s [Encodable.encode [0]] := by
    have := tl_even s 0
    simpa [b2] using this
  rw [h]; exact dec_enc _ _

lemma dec_b2 (s : List ℕ → ℕ) : dec (b2 s 0) = [0] := dec_enc _ _

lemma pre_shift (z w : R) (i : ℕ) (u : List ℕ) (h0 : pre z i = u) (h : ∀ k, z (k + i) = w k) (k : ℕ) :
    pre z (k + i) = u ++ pre w k := by
  induction k with
  | zero => rw [Nat.zero_add, h0]; simp [pre]
  | succ k ih =>
    rw [show k + 1 + i = (k + i) + 1 by omega, pre_succ, ih, h, pre_succ, List.append_assoc]

lemma pre_one (z : R) : pre z 1 = dec (z 0) := by simp [pre, List.range_succ]

lemma pre_front (w : R) (k : ℕ) : pre w (k + 1) = dec (w 0) ++ pre (fun n => w (n + 1)) k :=
  pre_shift w _ 1 _ (pre_one w) (fun _ => rfl) k

/-- A set of reals whose membership changes when one coordinate changes between 0 and 1. -/
def Flip (S : Set R) : Prop :=
  ∀ (x y : R) (k : ℕ), x k = 1 → y k = 0 → (∀ m, m ≠ k → x m = y m) → (x ∈ S ↔ y ∉ S)

lemma flip_undet {S : Set R} (hS : Flip S) : ¬ Determined (cat ⁻¹' S) := by
  have fin : ∀ (s : List ℕ → ℕ) (u : List ℕ) (z z' : R) (i j : ℕ),
      (∀ k, pre z (k + i) = u ++ 1 :: pre (tl s) (k + 1)) → (∀ k, pre z' (k + j) = u ++ 0 :: pre (tl s) k) →
      (cat z ∈ S ↔ cat z' ∉ S) := by
    intro s u z z' i j h1 h2
    obtain ⟨h3, h4, h5⟩ := cat_diff u (pre (tl s)) (le_len _) (fun k => ⟨_, pre_succ _ k⟩) z z' i j h1 h2
    exact hS _ _ _ h3 h4 h5
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · set z := join (fun n => s ((List.range n).map (b1 s))) (b1 s) with hz
    set z' := join (fun n => s ((List.range n).map (b2 s))) (b2 s) with hz'
    have e0 : z 0 = s [] := join_even _ _ 0
    have e0' : z' 0 = s [] := join_even _ _ 0
    have e1 : z 1 = b1 s 0 := join_odd _ _ 0
    have e1' : z' 1 = b2 s 0 := join_odd _ _ 0
    have t1 : ∀ k, z (k + 2) = tl s (k + 1) := by
      intro k
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [tl_odd]; exact join_even _ _ (n + 1)
      · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, tl_even, ← b1_succ s]
        exact join_odd _ _ (n + 1)
    have t2 : ∀ k, z' (k + 2) = tl s k := by
      intro k
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [tl_even]; exact join_even _ _ (n + 1)
      · rw [tl_odd, ← b2_succ s]
        exact join_odd _ _ (n + 1)
    have := fin s (dec (s [])) z z' 2 2 (fun k => by
        rw [pre_shift z _ 2 _ rfl t1 k, pre_succ z 1, pre_one, e0, e1, dec_b1, pre_front (tl s) k]
        simp) (fun k => by
        rw [pre_shift z' _ 2 _ rfl t2 k, pre_succ z' 1, pre_one, e0', e1', dec_b2]
        simp)
    exact this.1 (hs _) (hs _)
  · set z := join (b1 s) (fun n => s ((List.range (n + 1)).map (b1 s))) with hz
    set z' := join (b2 s) (fun n => s ((List.range (n + 1)).map (b2 s))) with hz'
    have e0 : z 0 = b1 s 0 := join_even _ _ 0
    have e0' : z' 0 = b2 s 0 := join_even _ _ 0
    have t1 : ∀ k, z (k + 1) = tl s (k + 1) := by
      intro k
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [tl_odd]; exact join_odd _ _ n
      · rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, tl_even, ← b1_succ s]
        exact join_even _ _ (n + 1)
    have t2 : ∀ k, z' (k + 1) = tl s k := by
      intro k
      rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [tl_even]; exact join_odd _ _ n
      · rw [tl_odd, ← b2_succ s]
        exact join_even _ _ (n + 1)
    have := fin s [] z z' 1 1 (fun k => by
        rw [pre_shift z _ 1 _ rfl t1 k, pre_one, e0, dec_b1, pre_front (tl s) k]
        simp) (fun k => by
        rw [pre_shift z' _ 1 _ rfl t2 k, pre_one, e0', dec_b2]
        simp)
    exact hs (b1 s) (this.2 (hs (b2 s)))

/-! ### A flip set from a well-ordering -/

/-- Replace an initial segment of x by the list p. -/
def md (p : List ℕ) (x : R) : R := fun n => if n < p.length then (p[n]?).getD 0 else x n

lemma lc_md (p : List ℕ) (n : ℕ) : IsLocallyConstant (fun x => md p x n) := by
  by_cases h : n < p.length
  · simp only [md, h, if_true]
    exact IsLocallyConstant.const _
  · simpa [md, h] using lc_coord n

/-- The points x whose representative md p x, the least one in the class of x, differs from x by an even
amount. -/
def par (r : R → R → Prop) : Set R :=
  ⋃ p : List ℕ, (⋂ q : List ℕ, {x | ¬ r (md q x) (md p x)}) ∩
    {x | Even (∑ n ∈ Finset.range p.length, (md p x n + x n))}

lemma par_mem {G : Set (Set R)} (hG : Pointclass G) {r : R → R → Prop} (hr : code r ∈ G) : par r ∈ G := by
  refine ctbl_union hG _ fun p => inter_mem hG (ctbl_inter hG _ fun q => ?_) (hG.isOpen_mem _ ?_)
  · have := hG.compl _ (hG.preimage (fun x => join (md q x) (md p x))
      (cont_of_lc (lc_join (lc_md q) (lc_md p))) _ hr)
    convert this using 1
    ext x
    simp [code, join_even, join_odd]
  · have h : ∀ N, IsLocallyConstant (fun x : R => ∑ n ∈ Finset.range N, (md p x n + x n)) := by
      intro N
      induction N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact IsLocallyConstant.const _
      | succ N ih =>
        have := ih.comp₂ ((lc_md p N).comp₂ (lc_coord N) (fun a b => a + b)) (fun a b => a + b)
        simpa only [Finset.sum_range_succ] using this
    exact h p.length {n | Even n}

lemma par_flip {r : R → R → Prop} (hr : IsWellOrder R r) : Flip (par r) := by
  intro x y k hx hy hxy
  have hwf : WellFounded r := hr.wf
  -- extensions of lists
  have mdext : ∀ (p : List ℕ) (x : R) (N : ℕ), p.length ≤ N →
      md p x = md ((List.range N).map (md p x)) x := by
    intro p x N hN
    funext n
    by_cases h : n < N
    · conv_rhs => rw [md]
      simp [h]
    · conv_rhs => rw [md]
      have : ¬ n < p.length := by omega
      simp [h, md, this]
  have parity : ∀ (p : List ℕ) (x : R) (N : ℕ), p.length ≤ N →
      (Even (∑ n ∈ Finset.range p.length, (md p x n + x n)) ↔
        Even (∑ n ∈ Finset.range N, (md p x n + x n))) := by
    intro p x N hN
    induction N, hN using Nat.le_induction with
    | base => rfl
    | succ N hN ih =>
      rw [ih, Finset.sum_range_succ]
      have : md p x N = x N := by simp [md, not_lt.2 hN]
      rw [this, Nat.even_add]
      simp
  have cls : ∀ q : List ℕ, ∃ q' : List ℕ, md q' x = md q y := by
    intro q
    refine ⟨(List.range (max q.length (k + 1))).map (md q y), funext fun n => ?_⟩
    by_cases h : n < max q.length (k + 1)
    · rw [md]; simp [h]
    · have h1 : ¬ n < q.length := fun h' => h (lt_max_of_lt_left h')
      have h2 : n ≠ k := fun h' => h (lt_max_of_lt_right (by omega))
      rw [md]; simp only [List.length_map, List.length_range, h, if_false]
      rw [md]; simp only [h1, if_false]; exact hxy n h2
  have cls' : ∀ q : List ℕ, ∃ q' : List ℕ, md q' y = md q x := by
    intro q
    refine ⟨(List.range (max q.length (k + 1))).map (md q x), funext fun n => ?_⟩
    by_cases h : n < max q.length (k + 1)
    · rw [md]; simp [h]
    · have h1 : ¬ n < q.length := fun h' => h (lt_max_of_lt_left h')
      have h2 : n ≠ k := fun h' => h (lt_max_of_lt_right (by omega))
      rw [md]; simp only [List.length_map, List.length_range, h, if_false]
      rw [md]; simp only [h1, if_false]; exact (hxy n h2).symm
  obtain ⟨m, ⟨p, hp⟩, hmin⟩ := hwf.has_min (Set.range fun p => md p x) ⟨_, [], rfl⟩
  have hp : md p x = m := hp
  have uniq : ∀ v, (∃ q, md q x = v) → (∀ q, ¬ r (md q x) v) → v = m := by
    rintro v ⟨q, hq⟩ hv
    have h1 := hv p
    rw [hp] at h1
    have h2 := hmin v ⟨q, hq⟩
    rcases trichotomous_of r v m with h3 | h3 | h3
    · exact absurd h3 h2
    · exact h3
    · exact absurd h3 h1
  -- membership computed at a large bound
  have memx : x ∈ par r ↔ ∃ N₀, ∀ N ≥ N₀, Even (∑ n ∈ Finset.range N, (m n + x n)) := by
    simp only [par, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, h1, h2⟩
      have h3 := uniq _ ⟨q, rfl⟩ h1
      exact ⟨q.length, fun N hN => by rw [← h3]; exact (parity q x N hN).1 h2⟩
    · rintro ⟨N₀, h⟩
      refine ⟨p, fun q hq => hmin _ ⟨q, rfl⟩ (by rwa [hp] at hq), ?_⟩
      rw [parity p x (max N₀ p.length) (le_max_right _ _), hp]
      exact h _ (le_max_left _ _)
  obtain ⟨p', hp'⟩ := cls' p
  rw [hp] at hp'
  have memy : y ∈ par r ↔ ∃ N₀, ∀ N ≥ N₀, Even (∑ n ∈ Finset.range N, (m n + y n)) := by
    simp only [par, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, h1, h2⟩
      have h3 : md q y = m := by
        obtain ⟨q', hq'⟩ := cls q
        refine uniq _ ⟨q', hq'⟩ fun w hw => ?_
        obtain ⟨w', hw'⟩ := cls' w
        rw [← hw'] at hw
        exact h1 w' hw
      exact ⟨q.length, fun N hN => by rw [← h3]; exact (parity q y N hN).1 h2⟩
    · rintro ⟨N₀, h⟩
      refine ⟨p', fun q hq => ?_, ?_⟩
      · rw [hp'] at hq
        obtain ⟨q', hq'⟩ := cls q
        exact hmin _ ⟨q', hq'⟩ hq
      · rw [parity p' y (max N₀ p'.length) (le_max_right _ _), hp']
        exact h _ (le_max_left _ _)
  have hsum : ∀ N ≥ k + 1, ∑ n ∈ Finset.range N, (m n + x n) = ∑ n ∈ Finset.range N, (m n + y n) + 1 := by
    intro N hN
    have hk : k ∈ Finset.range N := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hk, ← Finset.add_sum_erase _ (fun n => m n + y n) hk, hx, hy]
    have : ∑ n ∈ (Finset.range N).erase k, (m n + x n) = ∑ n ∈ (Finset.range N).erase k, (m n + y n) :=
      Finset.sum_congr rfl fun n hn => by rw [hxy n (Finset.ne_of_mem_erase hn)]
    rw [this]; ring
  have stab : ∃ N₀, ∀ N ≥ N₀, (Even (∑ n ∈ Finset.range N, (m n + y n)) ↔
      Even (∑ n ∈ Finset.range p'.length, (m n + y n))) :=
    ⟨p'.length, fun N hN => by rw [← hp']; exact (parity p' y N hN).symm⟩
  obtain ⟨N₁, hN₁⟩ := stab
  rw [memx, memy]
  constructor
  · rintro ⟨N₀, h⟩ ⟨N₂, h'⟩
    have h1 := h (max (max N₀ N₂) (k + 1)) ((le_max_left _ _).trans (le_max_left _ _))
    have h2 := h' (max (max N₀ N₂) (k + 1)) ((le_max_right _ _).trans (le_max_left _ _))
    rw [hsum _ (le_max_right _ _), Nat.even_add_one] at h1
    exact h1 h2
  · intro h
    refine ⟨max N₁ (k + 1), fun N hN => ?_⟩
    rw [hsum N ((le_max_right _ _).trans hN), Nat.even_add_one, hN₁ N ((le_max_left _ _).trans hN)]
    intro h2
    exact h ⟨N₁, fun N' hN' => (hN₁ N' hN').2 h2⟩

lemma wo_undet {G : Set (Set R)} (hG : Pointclass G) {r : R → R → Prop} (hr : IsWellOrder R r)
    (h : code r ∈ G) : ∃ X ∈ G, ¬ Determined X :=
  ⟨_, hG.preimage cat cat_cont _ (par_mem hG h), flip_undet (par_flip hr)⟩

theorem main : ∀ M N : Set (Set R), Pointclass M → Pointclass N → AD M → AD N →
    ∀ A B : Set R, A ∈ M → A ∉ N → B ∈ N → B ∉ M →
    -- 1. AD fails in each pointclass containing A and B
    (∀ G : Set (Set R), Pointclass G → A ∈ G → B ∈ G → ∃ X ∈ G, ¬ Determined X) ∧
    -- 2. a well-ordering of the reals is outside M and N, and not reducible to their members
    (∀ r : R → R → Prop, IsWellOrder R r → code r ∉ M ∧ code r ∉ N ∧
      ∀ X, X ∈ M ∨ X ∈ N → ¬ Wadge (code r) X) ∧
    -- 3. a pointclass with a well-ordering of the reals contains an undetermined game
    ∀ G : Set (Set R), Pointclass G → (∃ r, IsWellOrder R r ∧ code r ∈ G) → ∃ X ∈ G, ¬ Determined X := by
  intro M N hM hN aM aN A B hA hA' hB hB'
  have key : ∀ G : Set (Set R), Pointclass G → AD G → ∀ r, IsWellOrder R r → code r ∉ G := by
    intro G hG aG r hr h
    obtain ⟨X, hX, h2⟩ := wo_undet hG hr h
    exact h2 (aG X hX)
  refine ⟨fun G hG h1 h2 => wadge_game hG h1 h2 ?_ ?_, fun r hr => ⟨key M hM aM r hr, key N hN aN r hr, ?_⟩,
    fun G hG ⟨r, hr, h⟩ => wo_undet hG hr h⟩
  · rintro ⟨f, hf, rfl⟩
    exact hA' (hN.preimage f hf B hB)
  · rintro ⟨f, hf, h⟩
    rw [h] at hB'
    exact hB' (hM.preimage f hf _ (hM.compl _ hA))
  · rintro X (hX | hX) ⟨f, hf, h⟩
    · exact key M hM aM r hr (h ▸ hM.preimage f hf X hX)
    · exact key N hN aN r hr (h ▸ hN.preimage f hf X hX)

end OMA.P_mo_487779

theorem OMA.solution : type_of% @OMA.S_mo_487779.main := by
  exact OMA.P_mo_487779.main

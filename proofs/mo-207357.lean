import OMAStatements.S_mo_207357
import Mathlib

namespace MO207357Aux
open OMA.S_mo_207357

abbrev V := {q : Fin 18 × Fin 18 // (q.1.val + q.2.val) % 2 = 0}

def root : V := ⟨(8, 8), by decide⟩

def par (v : V) : V :=
  if h1 : 16 < v.1.1.val + v.1.2.val then
    ⟨(⟨v.1.1.val - 1, by have := v.1.1.isLt; omega⟩, ⟨v.1.2.val - 1, by have := v.1.2.isLt; omega⟩),
      by have := v.1.1.isLt; have := v.1.2.isLt; have := v.2; simp only; omega⟩
  else if h2 : v.1.1.val + v.1.2.val < 16 then
    ⟨(⟨v.1.1.val + 1, by omega⟩, ⟨v.1.2.val + 1, by omega⟩),
      by have := v.2; simp only; omega⟩
  else if h3 : 8 < v.1.1.val then
    ⟨(⟨v.1.1.val - 1, by have := v.1.1.isLt; omega⟩, ⟨v.1.2.val + 1, by omega⟩),
      by have := v.2; simp only; omega⟩
  else if h4 : v.1.1.val < 8 then
    ⟨(⟨v.1.1.val + 1, by omega⟩, ⟨v.1.2.val - 1, by omega⟩),
      by have := v.2; simp only; omega⟩
  else v

def mu (v : V) : ℕ :=
  (if 16 ≤ v.1.1.val + v.1.2.val then v.1.1.val + v.1.2.val - 16 else 16 - v.1.1.val - v.1.2.val) +
  (if 8 ≤ v.1.1.val then v.1.1.val - 8 else 8 - v.1.1.val)

lemma ne_root_iff (v : V) : v ≠ root ↔ ¬ (v.1.1.val = 8 ∧ v.1.2.val = 8) := by
  constructor
  · intro h hh
    apply h
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; simp [root, hh.1]
    · apply Fin.ext; simp [root, hh.2]
  · intro h hh
    apply h
    subst hh
    simp [root]

lemma par_x (v : V) : (par v).1.1.val =
    (if 16 < v.1.1.val + v.1.2.val then v.1.1.val - 1 else if v.1.1.val + v.1.2.val < 16 then
      v.1.1.val + 1 else if 8 < v.1.1.val then v.1.1.val - 1 else if v.1.1.val < 8 then
      v.1.1.val + 1 else v.1.1.val) := by
  unfold par; split_ifs <;> rfl

lemma par_y (v : V) : (par v).1.2.val =
    (if 16 < v.1.1.val + v.1.2.val then v.1.2.val - 1 else if v.1.1.val + v.1.2.val < 16 then
      v.1.2.val + 1 else if 8 < v.1.1.val then v.1.2.val + 1 else if v.1.1.val < 8 then
      v.1.2.val - 1 else v.1.2.val) := by
  unfold par; split_ifs <;> rfl

lemma par_step (v : V) (hv : v ≠ root) :
    ((par v).1.1.val = v.1.1.val + 1 ∨ (par v).1.1.val + 1 = v.1.1.val) ∧
    ((par v).1.2.val = v.1.2.val + 1 ∨ (par v).1.2.val + 1 = v.1.2.val) ∧
    mu (par v) < mu v := by
  rw [ne_root_iff] at hv
  have := v.1.1.isLt
  have := v.1.2.isLt
  have := v.2
  simp only [mu, par_x, par_y]
  split_ifs <;> omega

def G : SimpleGraph V := SimpleGraph.fromRel (fun u v : V => u ≠ root ∧ par u = v)

lemma par_ne (v : V) (hv : v ≠ root) : par v ≠ v := by
  intro h
  have := (par_step v hv).2.2
  rw [h] at this
  exact lt_irrefl _ this

lemma adj_par (v : V) (hv : v ≠ root) : G.Adj v (par v) := by
  rw [G, SimpleGraph.fromRel_adj]
  exact ⟨(par_ne v hv).symm, Or.inl ⟨hv, rfl⟩⟩

lemma reach_root : ∀ n : ℕ, ∀ v : V, mu v = n → G.Reachable v root := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases h : v = root
    · rw [h]
    · have hs := (par_step v h).2.2
      exact (adj_par v h).reachable.trans (ih _ (hv ▸ hs) _ rfl)

lemma G_connected : G.Connected := by
  have : Nonempty V := ⟨root⟩
  refine ⟨fun u v => ?_⟩
  exact (reach_root _ u rfl).trans (reach_root _ v rfl).symm

set_option maxRecDepth 100000 in
lemma card_V : Fintype.card V = 162 := by
  rw [Fintype.card_subtype]
  rfl

lemma G_edges_le : Nat.card G.edgeSet ≤ 161 := by
  classical
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hsub : G.edgeFinset ⊆ (Finset.univ.erase root).image (fun v => s(v, par v)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj] at he
      rcases he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Finset.mem_image.mpr ⟨u, by simp [h1], by rw [h2]⟩
      · exact Finset.mem_image.mpr ⟨w, by simp [h1], by rw [h2, Sym2.eq_swap]⟩
  calc G.edgeFinset.card ≤ ((Finset.univ.erase root).image (fun v => s(v, par v))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.erase root).card := Finset.card_image_le
    _ = 161 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V]

lemma G_tree : G.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨G_connected, ?_⟩
  have h1 := G_connected.card_vert_le_card_edgeSet_add_one
  have h2 := G_edges_le
  have hV : Nat.card V = 162 := by rw [Nat.card_eq_fintype_card, card_V]
  rw [hV] at h1 ⊢
  omega

noncomputable def pos (v : V) : ℝ × ℝ := ((v.1.1.val : ℝ), (v.1.2.val : ℝ))

lemma pos_inj : Function.Injective pos := by
  intro u v h
  simp only [pos, Prod.mk.injEq] at h
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; exact_mod_cast h.1
  · apply Fin.ext; exact_mod_cast h.2

lemma edgeLength_mk (u v : V) :
    edgeLength pos s(u, v) =
      Real.sqrt (((u.1.1.val : ℝ) - v.1.1.val) ^ 2 + ((u.1.2.val : ℝ) - v.1.2.val) ^ 2) := rfl

lemma len_par (v : V) (hv : v ≠ root) : edgeLength pos s(v, par v) = Real.sqrt 2 := by
  rw [edgeLength_mk]
  obtain ⟨hx, hy, _⟩ := par_step v hv
  congr 1
  have ex : ((v.1.1.val : ℝ) - (par v).1.1.val) ^ 2 = 1 := by
    rcases hx with h | h
    · rw [h]; push_cast; ring
    · rw [← h]; push_cast; ring
  have ey : ((v.1.2.val : ℝ) - (par v).1.2.val) ^ 2 = 1 := by
    rcases hy with h | h
    · rw [h]; push_cast; ring
    · rw [← h]; push_cast; ring
  rw [ex, ey]; norm_num

lemma dist_ge (u v : V) (h : u ≠ v) :
    (2 : ℝ) ≤ ((u.1.1.val : ℝ) - v.1.1.val) ^ 2 + ((u.1.2.val : ℝ) - v.1.2.val) ^ 2 := by
  have hu := u.2
  have hv := v.2
  set a : ℤ := (u.1.1.val : ℤ) - v.1.1.val with ha
  set b : ℤ := (u.1.2.val : ℤ) - v.1.2.val with hb
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; omega
    · apply Fin.ext; omega
  have hpar : (a + b) % 2 = 0 := by omega
  have key : (2 : ℤ) ≤ a ^ 2 + b ^ 2 := by
    rcases hab with h1 | h1
    · by_cases h2 : b = 0
      · have : a ≥ 2 ∨ a ≤ -2 := by omega
        rcases this with h3 | h3 <;> nlinarith
      · have : a ≥ 1 ∨ a ≤ -1 := by omega
        have : b ≥ 1 ∨ b ≤ -1 := by omega
        rcases this with h3 | h3 <;> rcases ‹a ≥ 1 ∨ a ≤ -1› with h4 | h4 <;> nlinarith
    · by_cases h2 : a = 0
      · have : b ≥ 2 ∨ b ≤ -2 := by omega
        rcases this with h3 | h3 <;> nlinarith
      · have : a ≥ 1 ∨ a ≤ -1 := by omega
        have : b ≥ 1 ∨ b ≤ -1 := by omega
        rcases this with h3 | h3 <;> rcases ‹a ≥ 1 ∨ a ≤ -1› with h4 | h4 <;> nlinarith
  have e : ((u.1.1.val : ℝ) - v.1.1.val) ^ 2 + ((u.1.2.val : ℝ) - v.1.2.val) ^ 2
      = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
    rw [ha, hb]; push_cast; ring
  rw [e]
  exact_mod_cast key

lemma tree_lower (H : SimpleGraph V) (hH : H.IsTree) :
    161 * Real.sqrt 2 ≤ treeLength pos H := by
  classical
  unfold treeLength
  have hc := hH.card_edgeFinset
  rw [card_V] at hc
  have hle : ∀ e ∈ H.edgeFinset, Real.sqrt 2 ≤ edgeLength pos e := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rw [edgeLength_mk]
      exact Real.sqrt_le_sqrt (dist_ge u w (H.ne_of_adj he))
  have := Finset.card_nsmul_le_sum _ _ _ hle
  rw [nsmul_eq_mul] at this
  have h161 : (H.edgeFinset.card : ℝ) = 161 := by
    exact_mod_cast (show H.edgeFinset.card = 161 by omega)
  rw [h161] at this
  exact this

lemma tree_len_G : treeLength pos G = 161 * Real.sqrt 2 := by
  classical
  unfold treeLength
  have hc := G_tree.card_edgeFinset
  rw [card_V] at hc
  have heq : ∀ e ∈ G.edgeFinset, edgeLength pos e = Real.sqrt 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, G, SimpleGraph.fromRel_adj] at he
      rcases he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [← h2]; exact len_par u h1
      · rw [← h2, Sym2.eq_swap]; exact len_par w h1
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have : G.edgeFinset.card = 161 := by omega
  rw [this]; norm_num

lemma edge_in (u w : V) (hx : w.1.1.val = u.1.1.val + 1) (hy : w.1.2.val = u.1.2.val + 1) :
    G.Adj u w := by
  have hu1 := u.1.1.isLt
  have hu2 := u.1.2.isLt
  have hw1 := w.1.1.isLt
  have hw2 := w.1.2.isLt
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨fun h => by rw [h] at hx; omega, ?_⟩
  by_cases hs : 16 < w.1.1.val + w.1.2.val
  · right
    refine ⟨by rw [ne_root_iff]; omega, ?_⟩
    unfold par
    rw [dif_pos hs]
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; simp only; omega
    · apply Fin.ext; simp only; omega
  · left
    have hs' : u.1.1.val + u.1.2.val < 16 := by omega
    refine ⟨by rw [ne_root_iff]; omega, ?_⟩
    unfold par
    rw [dif_neg (by omega), dif_pos hs']
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext; simp only; omega
    · apply Fin.ext; simp only; omega

lemma mkV (x y : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 17) (h2 : 0 ≤ y) (h3 : y ≤ 17) (h4 : (x + y) % 2 = 0) :
    ∃ v : V, ((v.1.1.val : ℤ) = x ∧ (v.1.2.val : ℤ) = y) :=
  ⟨⟨(⟨x.toNat, by omega⟩, ⟨y.toNat, by omega⟩), by simp only; omega⟩, by simp only; omega⟩

lemma meets : meetsSquares pos G (2 ^ 4 + 1) := by
  intro a b ha ha' hb hb'
  have h17 : (((2 ^ 4 + 1 : ℕ)) : ℝ) = 17 := by norm_num
  rw [h17] at ha' hb'
  set k : ℤ := ⌊(a - b + 1) / 2⌋ with hk
  have hk1 : (k : ℝ) ≤ (a - b + 1) / 2 := Int.floor_le _
  have hk2 : (a - b + 1) / 2 < k + 1 := Int.lt_floor_add_one _
  have kup : k ≤ 8 := by
    have : (k : ℝ) < 9 := by linarith
    exact_mod_cast (show k < 9 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
  have klo : -8 ≤ k := by
    have : (-9 : ℝ) < k := by linarith
    have : (-9 : ℤ) < k := by exact_mod_cast this
    omega
  set X : ℝ := max a (b + 2 * k) with hX
  set Y : ℝ := X - 2 * k with hY
  have hXa : a ≤ X := le_max_left _ _
  have hXb : X ≤ a + 1 := by
    rcases le_total a (b + 2 * k) with h | h
    · rw [hX, max_eq_right h]; linarith
    · rw [hX, max_eq_left h]; linarith
  have hYb : b ≤ Y := by
    rcases le_total a (b + 2 * k) with h | h
    · rw [hY, hX, max_eq_right h]; linarith
    · rw [hY, hX, max_eq_left h]; linarith
  have hYb' : Y ≤ b + 1 := by
    rcases le_total a (b + 2 * k) with h | h
    · rw [hY, hX, max_eq_right h]; linarith
    · rw [hY, hX, max_eq_left h]; linarith
  set i : ℤ := min ⌊X⌋ (min 16 (16 + 2 * k)) with hi
  have hfl : (⌊X⌋ : ℝ) ≤ X := Int.floor_le _
  have hfl2 : X < ⌊X⌋ + 1 := Int.lt_floor_add_one _
  have i_le_fl : i ≤ ⌊X⌋ := min_le_left _ _
  have i_le16 : i ≤ 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have i_le16k : i ≤ 16 + 2 * k := le_trans (min_le_right _ _) (min_le_right _ _)
  have hiX : (i : ℝ) ≤ X := le_trans (by exact_mod_cast i_le_fl) hfl
  have hXi : X ≤ i + 1 := by
    rcases min_choice ⌊X⌋ (min 16 (16 + 2 * k)) with h | h
    · rw [hi, h]; linarith
    · rcases min_choice (16 : ℤ) (16 + 2 * k) with h' | h'
      · rw [hi, h, h']; push_cast; linarith
      · rw [hi, h, h']; push_cast; linarith
  have fl0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr (by linarith)
  have fl2k : 2 * k ≤ ⌊X⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have i0 : 0 ≤ i := le_min fl0 (le_min (by norm_num) (by omega))
  have i2k : 2 * k ≤ i := le_min fl2k (le_min (by omega) (by omega))
  obtain ⟨L, hL1, hL2⟩ := mkV i (i - 2 * k) i0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨U, hU1, hU2⟩ := mkV (i + 1) (i + 1 - 2 * k) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hadj : G.Adj L U := edge_in L U (by omega) (by omega)
  refine ⟨(X, Y), ⟨hXa, hXb⟩, ⟨hYb, hYb'⟩, Or.inr ⟨L, U, hadj, ?_⟩⟩
  have rL1 : (L.1.1.val : ℝ) = (i : ℝ) := by exact_mod_cast hL1
  have rL2 : (L.1.2.val : ℝ) = (i : ℝ) - 2 * k := by
    have : ((L.1.2.val : ℤ) : ℝ) = ((i - 2 * k : ℤ) : ℝ) := by rw [hL2]
    push_cast at this; linarith
  have rU1 : (U.1.1.val : ℝ) = (i : ℝ) + 1 := by
    have : ((U.1.1.val : ℤ) : ℝ) = ((i + 1 : ℤ) : ℝ) := by rw [hU1]
    push_cast at this; linarith
  have rU2 : (U.1.2.val : ℝ) = (i : ℝ) + 1 - 2 * k := by
    have : ((U.1.2.val : ℤ) : ℝ) = ((i + 1 - 2 * k : ℤ) : ℝ) := by rw [hU2]
    push_cast at this; linarith
  refine ⟨1 - (X - i), X - i, by linarith, by linarith, by ring, ?_⟩
  simp only [pos, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, rL1, rL2, rU1, rU2, Prod.mk.injEq]
  constructor
  · ring
  · rw [hY]; ring

end MO207357Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207357.main) := by
  intro h
  have hlb := (h 4).2
  have hr : (161 * Real.sqrt 2) ∈ OMA.S_mo_207357.admissibleLengths (2 ^ 4 + 1) :=
    ⟨MO207357Aux.V, inferInstance, MO207357Aux.pos, MO207357Aux.G, MO207357Aux.pos_inj,
      MO207357Aux.G_tree, fun H hH => by rw [MO207357Aux.tree_len_G]; exact MO207357Aux.tree_lower H hH,
      MO207357Aux.meets, MO207357Aux.tree_len_G.symm⟩
  have hle := hlb hr
  have h3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 < 1.415 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  norm_num at hle
  linarith

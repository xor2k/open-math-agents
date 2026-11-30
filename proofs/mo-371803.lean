import OMAStatements.S_mo_371803
import Mathlib


namespace OMA.P_mo_371803

open Set

/-- three-connectivity from an ordering certificate -/
lemma conn_of_order {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 3 ≤ n)
    (hc : ∀ v : Fin n, (∀ u, u < v → G.Adj u v) ∨
      ∃ u₁ u₂ u₃, u₁ < v ∧ u₂ < v ∧ u₃ < v ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        G.Adj u₁ v ∧ G.Adj u₂ v ∧ G.Adj u₃ v)
    (S : Finset (Fin n)) (hS : S.card ≤ 2) :
    (G.induce ((S : Set (Fin n))ᶜ)).Connected := by
  classical
  have key : ∀ v : Fin n, v ∉ S → (∃ u, u < v ∧ u ∉ S ∧ G.Adj u v) ∨ (∀ u, u < v → u ∈ S) := by
    intro v hv
    by_cases hall : ∀ u, u < v → u ∈ S
    · exact Or.inr hall
    · left
      push Not at hall
      rcases hc v with h | ⟨u₁, u₂, u₃, h1, h2, h3, d12, d13, d23, a1, a2, a3⟩
      · obtain ⟨u, hu, huS⟩ := hall
        exact ⟨u, hu, huS, h u hu⟩
      · by_cases m1 : u₁ ∈ S
        · by_cases m2 : u₂ ∈ S
          · by_cases m3 : u₃ ∈ S
            · exfalso
              have : 2 < S.card := Finset.two_lt_card_iff.2 ⟨u₁, u₂, u₃, m1, m2, m3, d12, d13, d23⟩
              omega
            · exact ⟨u₃, h3, m3, a3⟩
          · exact ⟨u₂, h2, m2, a2⟩
        · exact ⟨u₁, h1, m1, a1⟩
  have hne : (Finset.univ.filter (fun v => v ∉ S)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    have : (Finset.univ : Finset (Fin n)) ⊆ S := fun x _ => by simpa using h (Finset.mem_univ x)
    have := Finset.card_le_card this
    simp at this
    omega
  set m := (Finset.univ.filter (fun v => v ∉ S)).min' hne with hm
  have hmS : m ∉ S := by
    have := Finset.min'_mem _ hne
    simpa [← hm] using this
  have hmin : ∀ v, v ∉ S → m ≤ v := fun v hv =>
    Finset.min'_le _ _ (by simpa using hv)
  have reach : ∀ k : ℕ, ∀ v : Fin n, v.val = k → (hv : v ∉ S) →
      (G.induce ((S : Set (Fin n))ᶜ)).Reachable ⟨m, by simpa using hmS⟩ ⟨v, by simpa using hv⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hvk hv
      rcases key v hv with ⟨u, hu, huS, hadj⟩ | hall
      · have r1 := ih u.val (by rw [← hvk]; exact hu) u rfl huS
        refine r1.trans (SimpleGraph.Adj.reachable ?_)
        simpa using hadj
      · have : m = v := by
          rcases lt_or_ge m v with h | h
          · exact absurd (hall m h) hmS
          · exact le_antisymm (hmin v hv) h
        subst this
        rfl
  have : Nonempty ↥((S : Set (Fin n))ᶜ) := ⟨⟨m, by simpa using hmS⟩⟩
  refine ⟨?_⟩
  · intro x y
    have hx := reach x.1.val x.1 rfl x.2
    have hy := reach y.1.val y.1 rfl y.2
    exact hx.symm.trans hy

end OMA.P_mo_371803

namespace OMA.P_mo_371803

open Set


/-- orientation of three points of the plane -/
def orient (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma seg_coords {a b x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ x 0 = s * a 0 + t * b 0 ∧ x 1 = s * a 1 + t * b 1 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
  exact ⟨s, t, hs, ht, hst, by simp, by simp⟩

lemma orient_seg_affine (a b : EuclideanSpace ℝ (Fin 2)) {c d x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ c d) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ orient a b x = s * orient a b c + t * orient a b d := by
  obtain ⟨s, t, hs, ht, hst, h0, h1⟩ := seg_coords hx
  refine ⟨s, t, hs, ht, hst, ?_⟩
  simp only [orient, h0, h1]
  have : s = 1 - t := by linarith
  subst this
  ring

lemma orient_on_seg {a b x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) : orient a b x = 0 := by
  obtain ⟨s, t, hs, ht, hst, h0, h1⟩ := seg_coords hx
  simp only [orient, h0, h1]
  have : s = 1 - t := by linarith
  subst this
  ring

lemma disjoint_of_sign {a b c d x : EuclideanSpace ℝ (Fin 2)} (hab : x ∈ segment ℝ a b) (hcd : x ∈ segment ℝ c d)
    (h : 0 < orient a b c * orient a b d) : False := by
  have h0 := orient_on_seg hab
  obtain ⟨s, t, hs, ht, hst, he⟩ := orient_seg_affine a b hcd
  rw [h0] at he
  rcases lt_or_gt_of_ne (show orient a b c ≠ 0 by intro h'; simp [h'] at h) with hc | hc
  · have hd : orient a b d < 0 := by
      by_contra hd; push Not at hd; nlinarith
    rcases eq_or_lt_of_le hs with hs' | hs' <;> rcases eq_or_lt_of_le ht with ht' | ht' <;> nlinarith
  · have hd : 0 < orient a b d := by
      by_contra hd; push Not at hd; nlinarith
    rcases eq_or_lt_of_le hs with hs' | hs' <;> rcases eq_or_lt_of_le ht with ht' | ht' <;> nlinarith

lemma common_of_orient {a b d x : EuclideanSpace ℝ (Fin 2)} (hab : x ∈ segment ℝ a b) (had : x ∈ segment ℝ a d)
    (h : orient a b d ≠ 0) : x = a := by
  obtain ⟨s, t, hs, ht, hst, h0, h1⟩ := seg_coords hab
  obtain ⟨s', t', hs', ht', hst', h0', h1'⟩ := seg_coords had
  have e0 : t * (b 0 - a 0) = t' * (d 0 - a 0) := by
    have : s = 1 - t := by linarith
    have : s' = 1 - t' := by linarith
    subst_vars; linarith
  have e1 : t * (b 1 - a 1) = t' * (d 1 - a 1) := by
    have : s = 1 - t := by linarith
    have : s' = 1 - t' := by linarith
    subst_vars; linarith
  have ht0 : t * orient a b d = 0 := by
    simp only [orient]
    linear_combination (d 1 - a 1) * e0 - (d 0 - a 0) * e1
  have : t = 0 := by
    rcases mul_eq_zero.1 ht0 with h' | h'
    · exact h'
    · exact absurd h' h
  subst this
  have : s = 1 := by linarith
  subst this
  ext i
  fin_cases i <;> simp [h0, h1]

end OMA.P_mo_371803

namespace OMA.P_mo_371803

open Set Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- an affine basis from independence and the right number of points -/
noncomputable def mkB {ι : Type*} [Fintype ι] (y : ι → V) (h : AffineIndependent ℝ y)
    (hc : Fintype.card ι = finrank ℝ V + 1) : AffineBasis ι ℝ V :=
  ⟨y, h, (h.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 hc⟩

lemma mkB_coe {ι : Type*} [Fintype ι] (y : ι → V) (h : AffineIndependent ℝ y)
    (hc : Fintype.card ι = finrank ℝ V + 1) : ⇑(mkB y h hc) = y := rfl

lemma coord_comb {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ V) (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (i : ι) : b.coord i (∑ j, w j • b j) = w i := by
  rw [← Finset.univ.affineCombination_eq_linear_combination _ _ hw]
  exact b.coord_apply_combination_of_mem (Finset.mem_univ i) hw

lemma interior_of_pos {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ V) (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i) :
    (∑ j, w j • b j) ∈ interior (convexHull ℝ (range b)) := by
  rw [b.interior_convexHull]
  intro i
  rw [coord_comb b w hw i]
  exact hp i

lemma not_frontier_of_pos {ι : Type*} [Fintype ι] (b : AffineBasis ι ℝ V) (s : Set V)
    (hs : range b ⊆ s) (w : ι → ℝ) (hw : ∑ i, w i = 1) (hp : ∀ i, 0 < w i) :
    (∑ j, w j • b j) ∉ frontier (convexHull ℝ s) := by
  intro hf
  have h1 := interior_mono (convexHull_mono hs) (interior_of_pos b w hw hp)
  rw [frontier, mem_sdiff] at hf
  exact hf.2 h1

end OMA.P_mo_371803
namespace OMA.P_mo_371803

open Set Module OMA.S_mo_371803

/-- the edges of the counterexample graph, a triangulation on seven vertices -/
def edgeList : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3),
    (3, 4), (4, 5), (4, 6), (5, 6)]

def eb (a b : Fin 7) : Bool := edgeList.contains (a.val, b.val) || edgeList.contains (b.val, a.val)

def G : SimpleGraph (Fin 7) where
  Adj a b := eb a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (eb a b = true))

def qxz : Fin 7 → ℤ := ![0, 173, 0, 57, 77, 68, 43]
def qyz : Fin 7 → ℤ := ![0, 0, 173, 47, 14, 3, 5]
def pxz : Fin 7 → ℤ := ![0, 173, 0, 61, 71, 73, 48]
def pyz : Fin 7 → ℤ := ![0, 0, 173, 46, 11, 4, 5]
def pzz : Fin 7 → ℤ := ![0, 0, 0, -270, -388, -377, -428]

noncomputable def qq (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(qxz i : ℝ), (qyz i : ℝ)]

noncomputable def pp (i : Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(pxz i : ℝ), (pyz i : ℝ), (pzz i : ℝ)]

def orientZ (a b c : Fin 7) : ℤ :=
  (qxz b - qxz a) * (qyz c - qyz a) - (qyz b - qyz a) * (qxz c - qxz a)

lemma orient_qq (a b c : Fin 7) : orient (qq a) (qq b) (qq c) = (orientZ a b c : ℝ) := by
  simp [orient, qq, orientZ]

lemma chk1 : ∀ a b w : Fin 7, G.Adj a b → w ≠ a → w ≠ b → orientZ a b w ≠ 0 := by decide

lemma chk2 : ∀ a b c d : Fin 7, G.Adj a b → G.Adj c d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    0 < orientZ a b c * orientZ a b d ∨ 0 < orientZ c d a * orientZ c d b := by decide

lemma chk3 : ∀ a b d : Fin 7, G.Adj a b → G.Adj a d → b ≠ d → orientZ a b d ≠ 0 := by decide

lemma chk_inj : ∀ a b : Fin 7, qxz a = qxz b → qyz a = qyz b → a = b := by decide

lemma order_cert : ∀ v : Fin 7, (∀ u, u < v → G.Adj u v) ∨
      ∃ u₁ u₂ u₃, u₁ < v ∧ u₂ < v ∧ u₃ < v ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
        G.Adj u₁ v ∧ G.Adj u₂ v ∧ G.Adj u₃ v := by decide

lemma three_conn : IsThreeConnected G :=
  ⟨by norm_num, fun S hS => conn_of_order G (by norm_num) order_cert S hS⟩

lemma ne_zero_of_orient {a b c : Fin 7} (h : orientZ a b c ≠ 0) :
    orient (qq a) (qq b) (qq c) ≠ 0 := by
  rw [orient_qq]; exact_mod_cast h

lemma pos_of_orient {a b c d : Fin 7} (h : 0 < orientZ a b c * orientZ a b d) :
    0 < orient (qq a) (qq b) (qq c) * orient (qq a) (qq b) (qq d) := by
  rw [orient_qq, orient_qq]; exact_mod_cast h

lemma plane : IsPlaneDrawing G qq := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [qq] at h0 h1
    exact chk_inj a b (by exact_mod_cast h0) (by exact_mod_cast h1)
  · intro a b w hab hw
    by_contra hne
    push Not at hne
    exact ne_zero_of_orient (chk1 a b w hab hne.1 hne.2) (orient_on_seg hw)
  · intro a b c d hab hcd hne x hx1 hx2
    have hba : G.Adj b a := G.adj_symm hab
    have hdc : G.Adj d c := G.adj_symm hcd
    by_cases e1 : a = c
    · subst e1
      have hbd : b ≠ d := by rintro rfl; exact hne rfl
      exact ⟨a, Or.inl rfl, Or.inl rfl, common_of_orient hx1 hx2 (ne_zero_of_orient (chk3 a b d hab hcd hbd))⟩
    by_cases e2 : a = d
    · subst e2
      have hbc : b ≠ c := by rintro rfl; exact hne (Sym2.eq_swap)
      rw [segment_symm] at hx2
      exact ⟨a, Or.inl rfl, Or.inr rfl, common_of_orient hx1 hx2 (ne_zero_of_orient (chk3 a b c hab hdc hbc))⟩
    by_cases e3 : b = c
    · subst e3
      rw [segment_symm] at hx1
      exact ⟨b, Or.inr rfl, Or.inl rfl, common_of_orient hx1 hx2 (ne_zero_of_orient (chk3 b a d hba hcd e2))⟩
    by_cases e4 : b = d
    · subst e4
      rw [segment_symm] at hx1 hx2
      exact ⟨b, Or.inr rfl, Or.inr rfl, common_of_orient hx1 hx2 (ne_zero_of_orient (chk3 b a c hba hdc e1))⟩
    exfalso
    rcases chk2 a b c d hab hcd e1 e2 e3 e4 with h | h
    · exact disjoint_of_sign hx1 hx2 (pos_of_orient h)
    · exact disjoint_of_sign hx2 hx1 (pos_of_orient h)

/-! The outer triangle as an affine basis of the plane. -/

lemma tri_ind : AffineIndependent ℝ ![qq 0, qq 1, qq 2] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [Fin.sum_univ_three, qq, qxz, qyz] at h0 h1 hw
  intro i
  fin_cases i <;> simp <;> linarith

noncomputable def tb : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  mkB ![qq 0, qq 1, qq 2] tri_ind (by simp)

lemma tb_apply (i : Fin 3) : tb i = qq (Fin.castLE (by norm_num) i) := by
  fin_cases i <;> rfl

lemma range_tb : range tb ⊆ range qq := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, (tb_apply i).symm⟩

/-- barycentric weights of the inner drawn vertices -/
noncomputable def qw (v : Fin 7) : Fin 3 → ℝ :=
  ![(173 - qxz v - qyz v) / 173, (qxz v : ℝ) / 173, (qyz v : ℝ) / 173]

lemma qq_eq (v : Fin 7) : qq v = ∑ j, qw v j • tb j := by
  simp only [Fin.sum_univ_three, tb, mkB_coe]
  ext k
  have e1 : qxz 0 = 0 := rfl
  have e2 : qxz 1 = 173 := rfl
  have e3 : qxz 2 = 0 := rfl
  have e4 : qyz 0 = 0 := rfl
  have e5 : qyz 1 = 0 := rfl
  have e6 : qyz 2 = 173 := rfl
  fin_cases k <;> simp [qq, qw, e1, e2, e3, e4, e5, e6] <;> field_simp <;> ring

lemma qw_sum (v : Fin 7) : ∑ j, qw v j = 1 := by
  simp [Fin.sum_univ_three, qw]; field_simp; ring

lemma qw_pos (v : Fin 7) (hv : 3 ≤ v.val) : ∀ j, 0 < qw v j := by
  intro j
  fin_cases v <;> simp at hv <;> fin_cases j <;> simp [qw, qxz, qyz] <;> norm_num

lemma hull_eq : convexHull ℝ (range qq) = convexHull ℝ (range tb) := by
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨v, rfl⟩
    rw [tb.convexHull_eq_nonneg_coord, mem_setOf_eq, qq_eq v]
    intro i
    rw [coord_comb tb _ (qw_sum v) i]
    fin_cases v <;> fin_cases i <;> simp [qw, qxz, qyz] <;> norm_num
  · exact convexHull_mono range_tb

lemma outer_iff (v : Fin 7) : IsOuter qq v ↔ v.val < 3 := by
  constructor
  · intro h
    by_contra hv
    push Not at hv
    rw [IsOuter, qq_eq v] at h
    exact not_frontier_of_pos tb _ range_tb _ (qw_sum v) (qw_pos v hv) h
  · intro hv
    rw [IsOuter, hull_eq]
    have hmem : qq v ∈ convexHull ℝ (range tb) := by
      rw [← hull_eq]; exact subset_convexHull ℝ _ ⟨v, rfl⟩
    rw [frontier, mem_sdiff]
    refine ⟨subset_closure hmem, ?_⟩
    rw [tb.interior_convexHull]
    intro hall
    have e : qq v = tb ⟨v.val, hv⟩ := by rw [tb_apply]; rfl
    have hj : (⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) ≠ ⟨v.val, hv⟩ := by
      intro h'
      simp [Fin.ext_iff] at h'
      omega
    have := hall ⟨(v.val + 1) % 3, Nat.mod_lt _ (by norm_num)⟩
    rw [e, tb.coord_apply_ne hj] at this
    exact lt_irrefl _ this

lemma outer_face : OuterFaceConvex G qq := by
  intro x hx
  rw [hull_eq, frontier, mem_sdiff] at hx
  have hcl : IsClosed (convexHull ℝ (range tb)) :=
    ((Set.finite_range tb).isCompact_convexHull ℝ).isClosed
  have hmem : x ∈ convexHull ℝ (range tb) := hcl.closure_subset hx.1
  rw [tb.convexHull_eq_nonneg_coord] at hmem
  have hnot : ¬ ∀ i, 0 < tb.coord i x := by
    intro h
    have : x ∈ interior (convexHull ℝ (range tb)) := by
      rw [tb.interior_convexHull]; exact h
    exact hx.2 this
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hz : tb.coord i x = 0 := le_antisymm hi (hmem i)
  have hsum := tb.sum_coord_apply_eq_one x
  have hx' := tb.linear_combination_coord_eq_self x
  simp only [Fin.sum_univ_three] at hsum hx'
  simp only [mem_iUnion]
  fin_cases i
  · refine ⟨1, 2, by decide, ?_⟩
    have hz' : tb.coord 0 x = 0 := hz
    refine ⟨tb.coord 1 x, tb.coord 2 x, hmem 1, hmem 2, by linarith, ?_⟩
    rw [hz', zero_smul, zero_add] at hx'
    exact hx'
  · refine ⟨0, 2, by decide, ?_⟩
    have hz' : tb.coord 1 x = 0 := hz
    refine ⟨tb.coord 0 x, tb.coord 2 x, hmem 0, hmem 2, by linarith, ?_⟩
    rw [hz', zero_smul, add_zero] at hx'
    exact hx'
  · refine ⟨0, 1, by decide, ?_⟩
    have hz' : tb.coord 2 x = 0 := hz
    refine ⟨tb.coord 0 x, tb.coord 1 x, hmem 0, hmem 1, by linarith, ?_⟩
    rw [hz', zero_smul, add_zero] at hx'
    exact hx'

/-! The tetrahedron around node 3 of the equilibrium. -/

lemma tet_ind : AffineIndependent ℝ ![pp 1, pp 2, pp 4, pp 5] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [Fin.sum_univ_four, pp, pxz, pyz, pzz] at h0 h1 h2 hw
  intro i
  fin_cases i <;> simp <;> linarith

noncomputable def tt : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  mkB ![pp 1, pp 2, pp 4, pp 5] tet_ind (by simp)

lemma range_tt : range tt ⊆ range pp := by
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩

noncomputable def tw : Fin 4 → ℝ := ![1 / 17, 4 / 17, 6 / 17, 6 / 17]

lemma pp3_eq : pp 3 = ∑ j, tw j • tt j := by
  simp only [Fin.sum_univ_four, tt, mkB_coe]
  ext k
  fin_cases k <;> simp [pp, tw, pxz, pyz, pzz] <;> norm_num

lemma equil (v : Fin 7) (hv : ¬ IsOuter qq v) :
    ∑ w ∈ G.neighborFinset v, (pp w - pp v) = ((173 : ℝ) * G.degree v) • up := by
  rw [outer_iff] at hv
  have hd : G.degree v = (![6, 5, 3, 4, 5, 4, 3] : Fin 7 → ℕ) v := by
    revert v; decide
  rw [hd, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  fin_cases v <;> simp at hv
  all_goals
    ext k
    fin_cases k <;> simp [Fin.sum_univ_seven, pp, up, pxz, pyz, pzz, G, eb, edgeList] <;> norm_num

end OMA.P_mo_371803

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371803.main) := by
  intro h
  have h3 := h 7 OMA.P_mo_371803.G OMA.P_mo_371803.qq 173 OMA.P_mo_371803.pp
    OMA.P_mo_371803.three_conn OMA.P_mo_371803.plane OMA.P_mo_371803.outer_face (by norm_num)
    (by
      intro v hv
      rw [OMA.P_mo_371803.outer_iff] at hv
      fin_cases v <;> simp at hv <;>
        ext k <;> fin_cases k <;>
        simp [OMA.P_mo_371803.pp, OMA.P_mo_371803.qq, OMA.S_mo_371803.lift, OMA.P_mo_371803.pxz,
          OMA.P_mo_371803.pyz, OMA.P_mo_371803.pzz, OMA.P_mo_371803.qxz, OMA.P_mo_371803.qyz])
    OMA.P_mo_371803.equil 3
  rw [OMA.P_mo_371803.pp3_eq] at h3
  exact OMA.P_mo_371803.not_frontier_of_pos OMA.P_mo_371803.tt _ OMA.P_mo_371803.range_tt _
    (by simp [OMA.P_mo_371803.tw, Fin.sum_univ_four]; norm_num)
    (by intro j; fin_cases j <;> simp [OMA.P_mo_371803.tw]) h3

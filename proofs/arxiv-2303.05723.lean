import OMAStatements.S_arxiv_2303_05723
import Mathlib

open OMA.S_arxiv_2303_05723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  intro V _ G hconn ⟨K, hK, hI⟩
  classical
  by_cases hKe : K.Nonempty
  · obtain ⟨k0, hk0⟩ := hKe
    have hpar : ∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k := by
      intro v hv
      obtain ⟨p⟩ := hconn.preconnected v k0
      cases p with
      | nil => exact absurd hk0 hv
      | cons h _ =>
        rename_i w _
        refine ⟨w, ?_, h⟩
        by_contra hw
        exact hI v hv w hw h
    choose! par hparK hparA using hpar
    let f : V → V := fun v => if v ∈ K then k0 else par v
    have hfK : ∀ v, f v ∈ K := by
      intro v; simp only [f]; split_ifs with h
      · exact hk0
      · exact hparK v h
    have hfne : ∀ v, v ≠ k0 → f v ≠ v := by
      intro v hv; simp only [f]; split_ifs with h
      · exact fun e => hv e.symm
      · intro e; exact h (e ▸ hparK v h)
    have hfG : ∀ v, v ≠ k0 → G.Adj v (f v) := by
      intro v hv; simp only [f]; split_ifs with h
      · exact hK h hk0 hv
      · exact hparA v h
    let T : SimpleGraph V := SimpleGraph.fromRel fun x y => x ≠ k0 ∧ y = f x
    have hTadj : ∀ v, v ≠ k0 → T.Adj v (f v) := by
      intro v hv
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨(hfne v hv).symm, Or.inl ⟨hv, rfl⟩⟩
    have hTk : ∀ k ∈ K, k ≠ k0 → T.Adj k k0 := by
      intro k hk hne; have := hTadj k hne; simpa [f, hk] using this
    have hreach : ∀ v, T.Reachable v k0 := by
      intro v
      by_cases hv : v = k0
      · rw [hv]
      by_cases hvK : v ∈ K
      · exact (hTk v hvK hv).reachable
      · have h1 := hTadj v hv
        by_cases h2 : f v = k0
        · rw [h2] at h1; exact h1.reachable
        · exact h1.reachable.trans (hTk _ (hfK v) h2).reachable
    have hTconn : T.Connected := by
      have : Nonempty V := ⟨k0⟩
      exact SimpleGraph.Connected.mk (fun u v => (hreach u).trans (hreach v).symm)
    refine ⟨T, ?_, ?_, ?_⟩
    · intro x y hxy
      simp only [T, SimpleGraph.fromRel_adj] at hxy
      rcases hxy with ⟨_, ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
      · exact hfG x hx
      · exact (hfG y hy).symm
    · rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hTconn, ?_⟩
      let φ : {v : V // v ≠ k0} → T.edgeSet := fun v => ⟨s(v.1, f v.1), hTadj v.1 v.2⟩
      have hbij : Function.Bijective φ := by
        constructor
        · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
          have h' : s(v, f v) = s(w, f w) := congrArg Subtype.val h
          rw [Sym2.eq_iff] at h'
          rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact Subtype.ext h1
          · exfalso
            have hvK : v ∈ K := h1 ▸ hfK w
            have : f v = k0 := by simp [f, hvK]
            exact hw (h2.symm.trans this)
        · rintro ⟨e, he⟩
          induction e using Sym2.ind with
          | _ x y =>
            simp only [T, SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at he
            rcases he with ⟨_, ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
            · exact ⟨⟨x, hx⟩, rfl⟩
            · exact ⟨⟨y, hy⟩, Subtype.ext Sym2.eq_swap⟩
      rw [← Nat.card_congr (Equiv.ofBijective φ hbij)]
      simp only [Nat.card_eq_fintype_card]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨k0⟩
      omega
    · have hd1 : ∀ k ∈ K, T.dist k k0 ≤ 1 := by
        intro k hk
        by_cases h : k = k0
        · rw [h, SimpleGraph.dist_self]; omega
        · exact (SimpleGraph.dist_le (hTk k hk h).toWalk).trans (by simp)
      have hdI : ∀ v, T.dist v (f v) ≤ 1 := by
        intro v
        by_cases h : v = k0
        · have : f v = k0 := by simp [f, h, hk0]
          rw [this, h, SimpleGraph.dist_self]; omega
        · exact (SimpleGraph.dist_le (hTadj v h).toWalk).trans (by simp)
      have tri : ∀ a b c, T.dist a c ≤ T.dist a b + T.dist b c := fun a b c =>
        hTconn.dist_triangle
      have hsym : ∀ a b, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
      intro x y hxy
      by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
      · have := tri x k0 y; have := hd1 x hx; have := hd1 y hy; rw [hsym k0 y] at *; omega
      · -- y not in K: y - f y - k0 - x
        have h1 := hdI y; have h2 := hd1 (f y) (hfK y); have h3 := hd1 x hx
        have := tri x k0 y; have := tri k0 (f y) y
        rw [hsym k0 (f y), hsym (f y) y, hsym x k0] at *; omega
      · have h1 := hdI x; have h2 := hd1 (f x) (hfK x); have h3 := hd1 y hy
        have := tri x (f x) y; have := tri (f x) k0 y
        rw [hsym k0 y] at *; omega
      · exact absurd hxy (hI x hx y hy)
  · have hKe' : K = ∅ := Set.not_nonempty_iff_eq_empty.1 hKe
    obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
    refine ⟨T, hle, hT, fun x y hxy => ?_⟩
    exact absurd hxy (hI x (by simp [hKe']) y (by simp [hKe']))

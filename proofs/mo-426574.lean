import OMAStatements.S_mo_426574

/-!
Explicit construction of the directed graph on pairs `(h, S)` where `h : ℕ`
and `S : Finset ℕ` contains `{0, ..., h}` (representing the complement of the
separation set). The parent of `(h, S)` has height equal to the least natural
number omitted from `S` and finite complement `insert (nextFree S) S`, while
the set-theoretic value is the `S.card`-fold powerset of the empty set.
-/

namespace OMA426574

private structure Vertex where
  h : ℕ
  S : Finset ℕ
  le_mem : ∀ x, x ≤ h → x ∈ S

private lemma Vertex.ext {v w : Vertex} (hh : v.h = w.h) (hS : v.S = w.S) : v = w := by
  cases v
  cases w
  cases hh
  cases hS
  rfl

private lemma exists_not_mem (S : Finset ℕ) : ∃ n : ℕ, n ∉ S := by
  refine ⟨S.sup id + 1, fun hmem => ?_⟩
  have hle : S.sup id + 1 ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

private noncomputable def nextFree (S : Finset ℕ) : ℕ :=
  Nat.find (exists_not_mem S)

private lemma nextFree_not_mem (S : Finset ℕ) : nextFree S ∉ S :=
  Nat.find_spec (exists_not_mem S)

private lemma nextFree_le_of_not_mem {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) : nextFree S ≤ x :=
  Nat.find_min' (exists_not_mem S) hx

private lemma mem_of_lt_nextFree {S : Finset ℕ} {x : ℕ} (hx : x < nextFree S) : x ∈ S := by
  by_contra hmem
  exact Nat.find_min (exists_not_mem S) hx hmem

private lemma nextFree_eq_of {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) (hlt : ∀ x < a, x ∈ S) :
    nextFree S = a := by
  apply le_antisymm
  · exact nextFree_le_of_not_mem ha
  · by_contra hlt'
    have h1 : nextFree S < a := Nat.lt_of_not_le hlt'
    exact nextFree_not_mem S (hlt (nextFree S) h1)

private noncomputable def parent (v : Vertex) : Vertex where
  h := nextFree v.S
  S := insert (nextFree v.S) v.S
  le_mem x hx := by
    rw [Finset.mem_insert]
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr (mem_of_lt_nextFree hlt)

private def height (v : Vertex) : ℕ := v.h

private noncomputable def value (v : Vertex) : ZFSet.{0} :=
  ZFSet.powerset^[v.S.card] (∅ : ZFSet.{0})

private def separation (v : Vertex) : Set ℕ := { n | n ∉ v.S }

private lemma height_lt_parent (v : Vertex) : v.h < (parent v).h := by
  by_contra hle
  have hle' : nextFree v.S ≤ v.h := Nat.le_of_not_lt hle
  exact nextFree_not_mem v.S (v.le_mem (nextFree v.S) hle')

private lemma parent_card (v : Vertex) : (parent v).S.card = v.S.card + 1 := by
  change (insert (nextFree v.S) v.S).card = v.S.card + 1
  exact Finset.card_insert_of_notMem (nextFree_not_mem v.S)

private lemma iter_card (v : Vertex) : ∀ i : ℕ, ((parent^[i]) v).S.card = v.S.card + i
  | 0 => rfl
  | i + 1 => by
    rw [Function.iterate_succ_apply', parent_card, iter_card v i]
    omega

private lemma subset_iter_S (v : Vertex) : ∀ i : ℕ, v.S ⊆ ((parent^[i]) v).S
  | 0 => Finset.Subset.refl _
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans (subset_iter_S v i) (Finset.subset_insert _ _)

private lemma iter_S_eq_range (M : ℕ) :
    ∀ (d : ℕ) (v : Vertex), M - v.S.card = d → v.S ⊆ Finset.range M →
      ((parent^[d]) v).S = Finset.range M
  | 0, v, hd, hsub => by
    have hle : (Finset.range M).card ≤ v.S.card := by
      rw [Finset.card_range]
      omega
    exact Finset.eq_of_subset_of_card_le hsub hle
  | d + 1, v, hd, hsub => by
    have hlt : v.S.card < (Finset.range M).card := by
      rw [Finset.card_range]
      omega
    have hex : ∃ x ∈ Finset.range M, x ∉ v.S := by
      by_contra hno
      have hsup : Finset.range M ⊆ v.S := by
        intro x hx
        by_contra hx'
        exact hno ⟨x, hx, hx'⟩
      have hcard := Finset.card_le_card hsup
      omega
    rcases hex with ⟨x, hxR, hxS⟩
    have hxM : x < M := Finset.mem_range.mp hxR
    have hnf : nextFree v.S < M := lt_of_le_of_lt (nextFree_le_of_not_mem hxS) hxM
    have hsub' : (parent v).S ⊆ Finset.range M := by
      intro y hy
      rw [parent, Finset.mem_insert] at hy
      rcases hy with rfl | hy'
      · exact Finset.mem_range.mpr hnf
      · exact hsub hy'
    have hd' : M - (parent v).S.card = d := by
      rw [parent_card]
      omega
    rw [Function.iterate_succ_apply]
    exact iter_S_eq_range M d (parent v) hd' hsub'

private lemma exists_height_of_not_mem_of_mem_iter {v : Vertex} {n : ℕ} (hn : n ∉ v.S) :
    ∀ d, n ∈ ((parent^[d]) v).S → ∃ i : ℕ, 0 < i ∧ ((parent^[i]) v).h = n
  | 0, hmem => False.elim (hn hmem)
  | d + 1, hmem => by
    rw [Function.iterate_succ_apply'] at hmem
    change n ∈ insert (nextFree (((parent^[d]) v).S)) (((parent^[d]) v).S) at hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with hEq | hmem'
    · refine ⟨d + 1, Nat.succ_pos d, ?_⟩
      rw [Function.iterate_succ_apply']
      exact hEq.symm
    · exact exists_height_of_not_mem_of_mem_iter hn d hmem'

private def child (v : Vertex) (h' : ℕ) (hh : h' < v.h) : Vertex where
  h := h'
  S := v.S.erase v.h
  le_mem x hx := Finset.mem_erase.mpr ⟨by omega, v.le_mem x (by omega)⟩

private lemma parent_child (v : Vertex) (h' : ℕ) (hh : h' < v.h) :
    parent (child v h' hh) = v := by
  have hnf : nextFree (v.S.erase v.h) = v.h := by
    apply nextFree_eq_of
    · exact Finset.notMem_erase v.h v.S
    · intro x hx
      exact Finset.mem_erase.mpr ⟨by omega, v.le_mem x (by omega)⟩
  apply Vertex.ext
  · change nextFree (v.S.erase v.h) = v.h
    exact hnf
  · change insert (nextFree (v.S.erase v.h)) (v.S.erase v.h) = v.S
    rw [hnf]
    exact Finset.insert_erase (v.le_mem v.h le_rfl)

private def downChain (v : Vertex) (k : ℕ) (hk : k ≤ v.h) : Vertex where
  h := v.h - k
  S := v.S.filter (fun x => x ≤ v.h - k ∨ v.h < x)
  le_mem x hx := Finset.mem_filter.mpr ⟨v.le_mem x (by omega), Or.inl hx⟩

private lemma downChain_zero (v : Vertex) : downChain v 0 (Nat.zero_le v.h) = v := by
  apply Vertex.ext
  · change v.h - 0 = v.h
    omega
  · change v.S.filter (fun x => x ≤ v.h - 0 ∨ v.h < x) = v.S
    ext x
    simp only [Finset.mem_filter, Nat.sub_zero, and_iff_left_iff_imp]
    intro _
    omega

private lemma parent_downChain (v : Vertex) (k : ℕ) (hk : k + 1 ≤ v.h) :
    parent (downChain v (k + 1) hk) = downChain v k (Nat.le_of_succ_le hk) := by
  have hnf : nextFree (downChain v (k + 1) hk).S = v.h - k := by
    apply nextFree_eq_of
    · change v.h - k ∉ v.S.filter (fun x => x ≤ v.h - (k + 1) ∨ v.h < x)
      rw [Finset.mem_filter]
      intro hmem
      omega
    · intro x hx
      change x ∈ v.S.filter (fun x => x ≤ v.h - (k + 1) ∨ v.h < x)
      rw [Finset.mem_filter]
      exact ⟨v.le_mem x (by omega), Or.inl (by omega)⟩
  apply Vertex.ext
  · change nextFree (downChain v (k + 1) hk).S = v.h - k
    exact hnf
  · change insert (nextFree (downChain v (k + 1) hk).S) (downChain v (k + 1) hk).S =
      (downChain v k (Nat.le_of_succ_le hk)).S
    rw [hnf]
    ext x
    simp only [downChain, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hxS, hxP⟩)
      · exact ⟨v.le_mem (v.h - k) (by omega), Or.inl le_rfl⟩
      · refine ⟨hxS, ?_⟩
        rcases hxP with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2
    · rintro ⟨hxS, hxP⟩
      rcases eq_or_ne x (v.h - k) with rfl | hne
      · exact Or.inl rfl
      · refine Or.inr ⟨hxS, ?_⟩
        rcases hxP with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2

private lemma downPath_iter {v : Vertex} {m : ℕ} {p : Fin (m + 1) → Vertex}
    (hp : OMA.S_mo_426574.DownPath parent v p) :
    ∀ k (hk : k ≤ m), (parent^[k]) (p ⟨k, Nat.lt_succ_of_le hk⟩) = v
  | 0, _ => hp.1
  | k + 1, hk => by
    rw [Function.iterate_succ_apply]
    have hstep := hp.2 ⟨k, hk⟩
    change parent (p ⟨k + 1, Nat.lt_succ_of_le hk⟩) = p ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ at hstep
    rw [hstep]
    exact downPath_iter hp k (Nat.le_of_succ_le hk)

private lemma downPath_iter_pred {v : Vertex} {m : ℕ} {p : Fin (m + 1) → Vertex}
    (hp : OMA.S_mo_426574.DownPath parent v p) :
    ∀ r (hr : r + 1 ≤ m),
      (parent^[r]) (p ⟨r + 1, Nat.lt_succ_of_le hr⟩) = p ⟨1, Nat.lt_succ_of_le (by omega)⟩
  | 0, _ => rfl
  | r + 1, hr => by
    rw [Function.iterate_succ_apply]
    have hstep := hp.2 ⟨r + 1, hr⟩
    change parent (p ⟨r + 2, Nat.lt_succ_of_le hr⟩) =
      p ⟨r + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ at hstep
    rw [hstep]
    exact downPath_iter_pred hp r (Nat.le_of_succ_le hr)

private lemma downPath_height_le {v : Vertex} {m : ℕ} {p : Fin (m + 1) → Vertex}
    (hp : OMA.S_mo_426574.DownPath parent v p) :
    ∀ k (hk : k ≤ m), (p ⟨k, Nat.lt_succ_of_le hk⟩).h + k ≤ v.h
  | 0, _ => by
    have h0 : p ⟨0, Nat.lt_succ_of_le (Nat.zero_le m)⟩ = p 0 := rfl
    rw [h0, hp.1]
    omega
  | k + 1, hk => by
    have hlt := height_lt_parent (p ⟨k + 1, Nat.lt_succ_of_le hk⟩)
    have hstep := hp.2 ⟨k, hk⟩
    change parent (p ⟨k + 1, Nat.lt_succ_of_le hk⟩) =
      p ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ at hstep
    rw [hstep] at hlt
    have hk' := downPath_height_le hp k (Nat.le_of_succ_le hk)
    omega

end OMA426574

open OMA426574 in
theorem OMA.solution : type_of% @OMA.S_mo_426574.main := by
  refine ⟨Vertex, parent, height, value, separation, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Injectivity of (height v, value v, separation v)
    intro v w hEq
    have hh : v.h = w.h := congrArg Prod.fst hEq
    have hsep : separation v = separation w := congrArg (fun x => x.2.2) hEq
    apply Vertex.ext hh
    ext x
    have hx : x ∈ separation v ↔ x ∈ separation w := by rw [hsep]
    change x ∉ v.S ↔ x ∉ w.S at hx
    by_contra hne
    tauto
  · -- Upward connectedness
    intro v w
    let M : ℕ := max (v.S.sup id) (w.S.sup id) + 1
    have hvsub : v.S ⊆ Finset.range M := by
      intro x hx
      rw [Finset.mem_range]
      have hle : x ≤ v.S.sup id := Finset.le_sup (f := id) hx
      omega
    have hwsub : w.S ⊆ Finset.range M := by
      intro x hx
      rw [Finset.mem_range]
      have hle : x ≤ w.S.sup id := Finset.le_sup (f := id) hx
      omega
    let dv : ℕ := M - v.S.card
    let dw : ℕ := M - w.S.card
    have hvS : ((parent^[dv]) v).S = Finset.range M := iter_S_eq_range M dv v rfl hvsub
    have hwS : ((parent^[dw]) w).S = Finset.range M := iter_S_eq_range M dw w rfl hwsub
    refine ⟨dv + 1, dw + 1, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Vertex.ext
    · change nextFree ((parent^[dv]) v).S = nextFree ((parent^[dw]) w).S
      rw [hvS, hwS]
    · change insert (nextFree ((parent^[dv]) v).S) ((parent^[dv]) v).S =
        insert (nextFree ((parent^[dw]) w).S) ((parent^[dw]) w).S
      rw [hvS, hwS]
  · -- Acyclicity
    intro v i hi hEq
    have hcard : ((parent^[i]) v).S.card = v.S.card := congrArg (fun x => x.S.card) hEq
    rw [iter_card] at hcard
    omega
  · -- Upper bound on DownPath length
    intro v m p hp
    have h := downPath_height_le hp m le_rfl
    change (p ⟨m, Nat.lt_succ_self m⟩).h + m ≤ height v at h
    omega
  · -- Existence of DownPath of length height v
    intro v
    refine ⟨fun i => downChain v i.val (Nat.le_of_lt_succ i.isLt), downChain_zero v, ?_⟩
    intro i
    exact parent_downChain v i.val i.isLt
  · -- Disjoint shorter paths of every length < height v
    intro v
    let paths : (m : Fin v.h) → Fin (m.val + 1) → Vertex := fun m i =>
      if hi : i.val = 0 then v
      else downChain (child v m.val m.isLt) (i.val - 1) (by
        change i.val - 1 ≤ m.val
        have := i.isLt
        omega)
    have hdown : ∀ m : Fin v.h, OMA.S_mo_426574.DownPath parent v (paths m) := by
      intro m
      refine ⟨dif_pos rfl, ?_⟩
      intro i
      by_cases hi : i.val = 0
      · have lhs_eq : paths m i.succ = downChain (child v m.val m.isLt) 0 (Nat.zero_le _) := by
          dsimp only [paths]
          have hs : i.succ.val ≠ 0 := by simp
          rw [dif_neg hs]
          simp [hi]
        have rhs_eq : paths m i.castSucc = v := by
          dsimp only [paths]
          exact dif_pos hi
        rw [lhs_eq, rhs_eq, downChain_zero, parent_child]
      · have lhs_eq : paths m i.succ =
            downChain (child v m.val m.isLt) i.val (Nat.le_of_lt i.isLt) := by
          dsimp only [paths]
          have hs : i.succ.val ≠ 0 := by simp
          rw [dif_neg hs]
          simp
        have rhs_eq : paths m i.castSucc =
            downChain (child v m.val m.isLt) (i.val - 1) (by
              change i.val - 1 ≤ m.val
              have := i.isLt
              omega) := by
          dsimp only [paths]
          exact dif_neg hi
        rw [lhs_eq, rhs_eq]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
        have hstep := parent_downChain (child v m.val m.isLt) k (by
          change k + 1 ≤ m.val
          have := i.isLt
          omega)
        have h1 : i.val = k + 1 := hk
        simp only [h1]
        exact hstep
    refine ⟨paths, hdown, ?_⟩
    intro m n hmn i j hi hj hEq
    have hci : (paths m i).S.card + i.val = v.S.card := by
      have hiter := downPath_iter (hdown m) i.val (Nat.le_of_lt_succ i.isLt)
      have hcard := congrArg (fun x => x.S.card) hiter
      rw [iter_card] at hcard
      simpa using hcard
    have hcj : (paths n j).S.card + j.val = v.S.card := by
      have hiter := downPath_iter (hdown n) j.val (Nat.le_of_lt_succ j.isLt)
      have hcard := congrArg (fun x => x.S.card) hiter
      rw [iter_card] at hcard
      simpa using hcard
    have hij : i.val = j.val := by
      rw [hEq] at hci
      omega
    have hm1 : 1 < m.val + 1 := by
      have := i.isLt
      omega
    have hn1 : 1 < n.val + 1 := by
      have := j.isLt
      omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    have hpi : (parent^[r]) (paths m i) = paths m ⟨1, hm1⟩ := by
      have h1 := downPath_iter_pred (hdown m) r (by
        have := i.isLt
        omega)
      have hi_eq : (⟨r + 1, Nat.lt_succ_of_le (by have := i.isLt; omega)⟩ : Fin (m.val + 1)) = i :=
        Fin.ext hr.symm
      rw [← hi_eq]
      exact h1
    have hpj : (parent^[r]) (paths n j) = paths n ⟨1, hn1⟩ := by
      have h1 := downPath_iter_pred (hdown n) r (by
        have := j.isLt
        omega)
      have hjr : j.val = r + 1 := by omega
      have hj_eq : (⟨r + 1, Nat.lt_succ_of_le (by have := j.isLt; omega)⟩ : Fin (n.val + 1)) = j :=
        Fin.ext hjr.symm
      rw [← hj_eq]
      exact h1
    have h1eq : paths m ⟨1, hm1⟩ = paths n ⟨1, hn1⟩ := by
      rw [← hpi, ← hpj, hEq]
    have hmh : (paths m ⟨1, hm1⟩).h = m.val := by
      dsimp only [paths]
      rw [dif_neg (by decide)]
      rfl
    have hnh : (paths n ⟨1, hn1⟩).h = n.val := by
      dsimp only [paths]
      rw [dif_neg (by decide)]
      rfl
    have hval : m.val = n.val := by
      rw [← hmh, ← hnh, h1eq]
    exact hmn (Fin.ext hval)
  · -- Height surjectivity
    intro n
    refine ⟨{ h := n, S := Finset.range (n + 1), le_mem := fun x hx => Finset.mem_range.mpr (by omega) }, rfl⟩
  · -- Powerset condition
    intro v
    change ZFSet.powerset^[(parent v).S.card] (∅ : ZFSet.{0}) =
      (ZFSet.powerset^[v.S.card] (∅ : ZFSet.{0})).powerset
    rw [parent_card, Function.iterate_succ_apply']
  · -- Separation characterization
    intro v n
    constructor
    · intro hn
      change n ∉ v.S at hn
      let M : ℕ := max (v.S.sup id) n + 1
      have hsub : v.S ⊆ Finset.range M := by
        intro x hx
        rw [Finset.mem_range]
        have hle : x ≤ v.S.sup id := Finset.le_sup (f := id) hx
        omega
      have hnR : n ∈ Finset.range M := Finset.mem_range.mpr (by omega)
      rw [← iter_S_eq_range M (M - v.S.card) v rfl hsub] at hnR
      exact exists_height_of_not_mem_of_mem_iter hn (M - v.S.card) hnR
    · rintro ⟨i, hi, hEq⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
      rw [Function.iterate_succ_apply'] at hEq
      change nextFree (((parent^[k]) v).S) = n at hEq
      change n ∉ v.S
      intro hmem
      have hmemk := subset_iter_S v k hmem
      rw [← hEq] at hmemk
      exact nextFree_not_mem (((parent^[k]) v).S) hmemk

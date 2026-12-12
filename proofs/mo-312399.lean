import OMAStatements.S_mo_312399
import Mathlib

open OMA.S_mo_312399
namespace GraphProof

variable {n m : ℕ}

def push (q : Fin n → Fin m) (f : Fin n → ℕ) (y : Fin m) :=
  ∑ x, if q x = y then f x else 0

lemma total (q : Fin n → Fin m) (f : Fin n → ℕ) :
    ∑ y, push q f y = ∑ x, f x := by
  unfold push
  rw [Finset.sum_comm]
  simp

lemma degree (G : DualGraph) (v : Fin G.n) :
    G.deg v = push G.s (fun _ => 1) v + push G.t (fun _ => 1) v := by
  simp only [DualGraph.deg, push, Finset.card_filter]

lemma mass (G : DualGraph) :
    ∑ v, G.deg v = G.m + G.m := by
  simp_rw [degree, Finset.sum_add_distrib, total]
  simp

lemma bounds {g : ℕ} (G : DualGraph) (h : G.IsStable g) :
    G.n ≤ 2 * g - 2 ∧ G.m ≤ 3 * g - 3 := by
  have H := Finset.sum_le_sum (s := Finset.univ)
    (fun v _ => show 3 ≤ 2 * G.w v + G.deg v from h.2.2.2 v)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass] at H
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at H
  have := h.2.2.1
  omega

lemma comp (q : Fin n → Fin m) {k : ℕ} (s : Fin k → Fin n) (y : Fin m) :
    push q (push s (fun _ => 1)) y = push (q ∘ s) (fun _ => 1) y := by
  unfold push
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (s i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

variable {G H : DualGraph} {e : Fin G.m}

lemma dropEdge (p : Fin G.m → Fin m) (r : Fin H.m → Fin m)
    (E : {i // i ≠ e} ≃ Fin H.m) (hr : ∀ i, r (E i) = p i.val) (y : Fin m) :
    push p (fun _ => 1) y = (if p e = y then 1 else 0) + push r (fun _ => 1) y := by
  unfold push
  rw [Fintype.sum_eq_add_sum_subtype_ne _ e, ← Equiv.sum_comp E]
  simp_rw [hr]

def Adj (A : DualGraph) (x y : Fin A.n) :=
  ∃ i, (A.s i = x ∧ A.t i = y) ∨ (A.s i = y ∧ A.t i = x)

lemma preserve {g : ℕ} (h : G.IsStable g)
    (q : Fin G.n → Fin H.n) (E : {i // i ≠ e} ≃ Fin H.m)
    (sur : Function.Surjective q) (eq : q (G.s e) = q (G.t e))
    (ends : ∀ i, H.s (E i) = q (G.s i.val) ∧ H.t (E i) = q (G.t i.val))
    (weights : ∀ y, H.w y + push q (fun _ => 1) y =
      push q G.w y + 1 + (if q (G.s e) = y then 1 else 0)) :
    H.IsStable g ∧ H.m + 1 = G.m := by
  have count := Fintype.sum_eq_add_sum_subtype_ne (fun _ : Fin G.m => (1 : ℕ)) e
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_congr E, Fintype.card_fin] at count
  have conn (x y : Fin G.n) (path : Relation.ReflTransGen (Adj G) x y) :
      Relation.ReflTransGen (Adj H) (q x) (q y) := by
    induction path with
    | refl => exact .refl
    | tail _ step ih =>
      obtain ⟨i, hi⟩ := step
      by_cases he : i = e
      · subst i
        rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rw [← eq]; exact ih
        · rw [eq]; exact ih
      · obtain ⟨hs,ht⟩ := ends ⟨i,he⟩
        apply ih.tail
        exact ⟨E ⟨i,he⟩, by rw [hs,ht]; rcases hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp⟩
  refine ⟨⟨(q ⟨0,h.1⟩).isLt.trans_le' (Nat.zero_le _), ?_, ?_, ?_⟩, by omega⟩
  · intro a b
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    exact conn x y (h.2.1 x y)
  · have hw := Finset.sum_congr (s₁ := Finset.univ) rfl (fun y _ => weights y)
    simp only [Finset.sum_add_distrib, total, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hw
    have := h.2.2.1
    omega
  · intro y
    have hd : push q G.deg y = (if q (G.s e) = y then 1 else 0) * 2 + H.deg y := by
      have add (f k : Fin G.n → ℕ) :
          push q (fun x => f x + k x) y = push q f y + push q k y := by
        simp only [push, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        split <;> simp
      rw [show G.deg = _ from funext (degree G), add, comp, comp,
        dropEdge _ H.s E (fun i => (ends i).1), dropEdge _ H.t E (fun i => (ends i).2),
        degree H, Function.comp_apply, Function.comp_apply, ← eq]
      omega
    have hs : 2 * push q (fun _ => 1) y + 1 ≤ 2 * push q G.w y + push q G.deg y := by
      obtain ⟨v,hv⟩ := sur y
      have a : 2 * push q (fun _ => 1) y + push q (fun _ => 1) y ≤
          2 * push q G.w y + push q G.deg y := by
        simp only [push, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        have := h.2.2.2 x
        split <;> omega
      have b : 1 ≤ push q (fun _ => 1) y := by
        unfold push
        rw [Fintype.sum_eq_add_sum_subtype_ne _ v, if_pos hv]
        exact Nat.le_add_right _ _
      omega
    have := weights y
    omega

lemma single (q : Fin n → Fin m) (x : Fin n)
    (hx : ∀ z, q z = q x → z = x) (f : Fin n → ℕ) :
    push q f (q x) = f x := by
  unfold push
  simp_rw [show ∀ z, q z = q x ↔ z = x from fun z => ⟨hx z, by rintro rfl; rfl⟩]
  simp

lemma pair (q : Fin n → Fin m) (x y : Fin n) (hne : x ≠ y)
    (eq : q x = q y) (hx : ∀ z, q z = q x → z = x ∨ z = y) (f : Fin n → ℕ) :
    push q f (q x) = f x + f y := by
  unfold push
  have aux (z) : (if q z = q x then f z else 0) =
      (if z = x then f z else 0) + (if z = y then f z else 0) := by
    by_cases h : q z = q x
    · rcases hx z h with rfl | rfl
      · simp [hne]
      · simp [hne.symm, eq]
    · have a : z ≠ x := by rintro rfl; exact h rfl
      have b : z ≠ y := by rintro rfl; exact h eq.symm
      simp [h,a,b]
  simp_rw [aux, Finset.sum_add_distrib]
  simp

lemma step {g : ℕ} (h : G.IsStable g) (c : G.ContractsTo H) :
    (H.IsStable g ∧ H.m + 1 = G.m) ∧
    ((∀ v, 1 ≤ G.w v) → ∀ v, 1 ≤ H.w v) := by
  obtain ⟨i, ⟨he,V,E,ends,w⟩ | ⟨he,q,E,sur,eq,ker,ends,w,rest⟩⟩ := c
  · constructor
    · apply preserve h V E V.surjective (congrArg V he) ends
      intro y
      obtain ⟨x,rfl⟩ := V.surjective y
      simp only [single (⇑V) x (fun _ hq => V.injective hq), w, V.apply_eq_iff_eq]
      split_ifs <;> omega
    · intro hw y
      obtain ⟨x,rfl⟩ := V.surjective y
      rw [w]
      have := hw x
      split <;> omega
  · constructor
    · apply preserve h q E sur eq ends
      intro y
      by_cases hy : q (G.s i) = y
      · subst y
        have aux (z) (hz : q z = q (G.s i)) : z = G.s i ∨ z = G.t i := by
          rcases ker _ _ hz with a | a | a
          · exact .inl a
          · exact .inl a.1
          · exact .inr a.1
        simp only [pair q _ _ he eq aux, w, if_true]
      · obtain ⟨x,rfl⟩ := sur y
        have a : x ≠ G.s i := by rintro rfl; exact hy rfl
        have b : x ≠ G.t i := by rintro rfl; exact hy eq
        have aux (z) (hz : q z = q x) : z = x := by
          rcases ker _ _ hz with c | c | c
          · exact c
          · exact (b c.2).elim
          · exact (a c.2).elim
        simp [single q x aux, rest x a b, hy]
    · intro hw y
      obtain ⟨x,rfl⟩ := sur y
      by_cases a : x = G.s i
      · rw [a,w]
        exact (hw _).trans (Nat.le_add_right _ _)
      by_cases b : x = G.t i
      · rw [b,← eq,w]
        exact (hw _).trans (Nat.le_add_right _ _)
      rw [rest x a b]
      exact hw x

lemma contract (G : DualGraph) (i : Fin G.m) : ∃ H, G.ContractsAt i H := by
  let E := Fintype.equivFin {j : Fin G.m // j ≠ i}
  let make {k : ℕ} (q : Fin G.n → Fin k) (w : Fin k → ℕ) : DualGraph :=
    ⟨k, _, fun j => q (G.s (E.symm j).val), fun j => q (G.t (E.symm j).val), w⟩
  by_cases h : G.s i = G.t i
  · refine ⟨make id (fun x => if x = G.s i then G.w x + 1 else G.w x),
      .inl ⟨h, Equiv.refl _, E, ?_, fun _ => rfl⟩⟩
    intro j
    simp [make]
  · let V := Fintype.equivFin {x : Fin G.n // x ≠ G.t i}
    let r (x : Fin G.n) : {x // x ≠ G.t i} :=
      if hx : x = G.t i then ⟨G.s i,h⟩ else ⟨x,hx⟩
    let q := fun x => V (r x)
    let w := fun y => if (V.symm y).val = G.s i then G.w (G.s i) + G.w (G.t i)
      else G.w (V.symm y).val
    refine ⟨make q w, .inr ⟨h, q, E, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro y
      obtain ⟨x,rfl⟩ := V.surjective y
      exact ⟨x.val, by simp [q,r,x.property]⟩
    · simp [q,r,h]
    · intro x y he
      have hh := congrArg Subtype.val (V.injective he)
      dsimp [r] at hh
      split_ifs at hh <;> simp only at hh <;> grind
    · intro j
      simp [make]
    · simp [make,w,q,r,h]
    · intro x a b
      simp [make,w,q,r,a,b]

lemma sharp (g : ℕ) (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 2 ∧ ∃ v, G.w v = 0 := by
  let A : DualGraph := ⟨2,2,fun _ => 0,id,fun x => if x = 0 then 0 else g - 1⟩
  refine ⟨A, ⟨Nat.zero_lt_succ _, ?_, ?_, ?_⟩, rfl, 0, rfl⟩
  · intro x y
    change Fin 2 at x y
    fin_cases x <;> fin_cases y
    · exact .refl
    · exact .single ⟨1, .inl ⟨rfl,rfl⟩⟩
    · exact .single ⟨1, .inr ⟨rfl,rfl⟩⟩
    · exact .refl
  · simp [A, Fin.sum_univ_two]
    omega
  · intro x
    change Fin 2 at x
    fin_cases x
    · change 2 < 2 * 0 + 3
      decide
    · change 2 < 2 * (g - 1) + 1
      omega

lemma smooth (g : ℕ) (hg : 2 ≤ g) :
    ∃ G : DualGraph, G.IsStable g ∧ G.m = 0 ∧ ∀ v, 1 ≤ G.w v := by
  let A : DualGraph := ⟨1,0,Fin.elim0,Fin.elim0, fun _ => g⟩
  refine ⟨A, ⟨Nat.zero_lt_succ _, ?_, ?_, ?_⟩, rfl, fun _ => Nat.le_trans (by decide : 1 ≤ 2) hg⟩
  · intro x y
    rw [Subsingleton.elim x y]
  · simp [A, add_comm]
  · intro x
    change 2 < 2 * g + A.deg x
    omega

end GraphProof

open GraphProof

theorem OMA.solution : type_of% @OMA.S_mo_312399.main := by
  intro g hg
  refine ⟨fun G h => bounds G h, fun G h => ⟨contract G, fun _ c => (step h c).1⟩,
    ?_, ?_, sharp g hg, smooth g hg⟩
  · intro G H h path hw
    have aux : H.IsStable g ∧ ∀ v, 1 ≤ H.w v := by
      induction path with
      | refl => exact ⟨h,hw⟩
      | tail _ c ih =>
        have a := step ih.1 c
        exact ⟨a.1.1,a.2 ih.2⟩
    exact aux.2
  · intro G h hv
    obtain ⟨v,hv⟩ := hv
    have a := h.2.2.2 v
    rw [hv, DualGraph.deg] at a
    have b := Finset.card_filter_le (Finset.univ : Finset (Fin G.m)) (fun e => G.s e = v)
    have c := Finset.card_filter_le (Finset.univ : Finset (Fin G.m)) (fun e => G.t e = v)
    rw [Finset.card_univ, Fintype.card_fin] at b c
    omega

import OMAStatements.S_mo_485587

/-!
Source: https://mathoverflow.net/questions/485587
Credit: @Kay0k1

Tarski-Vaught test for the Sigma^1_k classes, plus a dovetailed omitting construction.
-/

namespace OMA.S_mo_485587

deriving instance Countable for NTerm
deriving instance Countable for Form

lemma val_congr (t : NTerm) : ∃ b, ∀ e e' : ℕ → ℕ, (∀ i < b, e i = e' i) → t.val e = t.val e' := by
  induction t with
  | var i => exact ⟨i + 1, fun e e' h => h i (Nat.lt_succ_self i)⟩
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun e e' h => by simp [NTerm.val, hb e e' h]⟩
  | add s t ihs iht =>
    obtain ⟨b, hb⟩ := ihs
    obtain ⟨c, hc⟩ := iht
    refine ⟨max b c, fun e e' h => ?_⟩
    simp only [NTerm.val]
    rw [hb e e' (fun i hi => h i (lt_max_of_lt_left hi)),
      hc e e' (fun i hi => h i (lt_max_of_lt_right hi))]
  | mul s t ihs iht =>
    obtain ⟨b, hb⟩ := ihs
    obtain ⟨c, hc⟩ := iht
    refine ⟨max b c, fun e e' h => ?_⟩
    simp only [NTerm.val]
    rw [hb e e' (fun i hi => h i (lt_max_of_lt_left hi)),
      hc e e' (fun i hi => h i (lt_max_of_lt_right hi))]

lemma upd_agree {α : Type*} {b : ℕ} {e e' : ℕ → α} (h : ∀ i < b, e i = e' i) (j : ℕ) (x : α) :
    ∀ i < b, Function.update e j x i = Function.update e' j x i := by
  intro i hi
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij, h i hi]

lemma sat_congr (φ : Form) : ∃ b, ∀ (N : Set (Set ℕ)) (e e' : ℕ → ℕ) (E E' : ℕ → Set ℕ),
    (∀ i < b, e i = e' i) → (∀ i < b, E i = E' i) → (Sat N φ e E ↔ Sat N φ e' E') := by
  induction φ with
  | eq s t =>
    obtain ⟨b, hb⟩ := val_congr s
    obtain ⟨c, hc⟩ := val_congr t
    refine ⟨max b c, fun N e e' E E' h _ => ?_⟩
    simp only [Sat]
    rw [hb e e' (fun i hi => h i (lt_max_of_lt_left hi)),
      hc e e' (fun i hi => h i (lt_max_of_lt_right hi))]
  | mem t j =>
    obtain ⟨b, hb⟩ := val_congr t
    refine ⟨max b (j + 1), fun N e e' E E' h h' => ?_⟩
    simp only [Sat]
    rw [hb e e' (fun i hi => h i (lt_max_of_lt_left hi)),
      h' j (lt_max_of_lt_right (Nat.lt_succ_self j))]
  | neg φ ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨b, fun N e e' E E' h h' => not_congr (hb N e e' E E' h h')⟩
  | and φ ψ ih1 ih2 =>
    obtain ⟨b, hb⟩ := ih1
    obtain ⟨c, hc⟩ := ih2
    refine ⟨max b c, fun N e e' E E' h h' => ?_⟩
    exact and_congr
      (hb N e e' E E' (fun i hi => h i (lt_max_of_lt_left hi))
        (fun i hi => h' i (lt_max_of_lt_left hi)))
      (hc N e e' E E' (fun i hi => h i (lt_max_of_lt_right hi))
        (fun i hi => h' i (lt_max_of_lt_right hi)))
  | allN i φ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b, fun N e e' E E' h h' => ?_⟩
    simp only [Sat]
    exact forall_congr' fun n => hb N _ _ E E' (upd_agree h i n) h'
  | exR j φ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b, fun N e e' E E' h h' => ?_⟩
    simp only [Sat]
    exact exists_congr fun X => and_congr Iff.rfl (hb N e e' _ _ h (upd_agree h' j X))

lemma arith_abs (φ : Form) (h : Arith φ) (N N' : Set (Set ℕ)) :
    ∀ e E, Sat N φ e E ↔ Sat N' φ e E := by
  induction φ with
  | eq s t => intro e E; rfl
  | mem t j => intro e E; rfl
  | neg φ ih => intro e E; exact not_congr (ih h e E)
  | and φ ψ ih1 ih2 => intro e E; exact and_congr (ih1 h.1 e E) (ih2 h.2 e E)
  | allN i φ ih => intro e E; exact forall_congr' fun n => ih h _ E
  | exR j φ _ => exact h.elim

lemma isSigma_mono {k k' : ℕ} {φ : Form} (h : IsSigma k φ) (hk : k ≤ k') : IsSigma k' φ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.up

/-- closure under witnesses -/
def Clo (k : ℕ) (N : Set (Set ℕ)) : Prop :=
  ∀ (φ : Form) (j : ℕ) (e : ℕ → ℕ) (E : ℕ → Set ℕ), IsSigma k φ → (∀ i, E i ∈ N) →
    (DefSet φ j e E).Nonempty → (DefSet φ j e E ∩ N).Nonempty

lemma upd_mem {N : Set (Set ℕ)} {E : ℕ → Set ℕ} (hE : ∀ i, E i ∈ N) (j : ℕ) {X : Set ℕ}
    (hX : X ∈ N) : ∀ i, Function.update E j X i ∈ N := by
  intro i
  by_cases hij : i = j
  · subst hij; simpa using hX
  · simpa [Function.update_of_ne hij] using hE i

lemma elem_of_clo {k : ℕ} {N : Set (Set ℕ)} (hN : N.Nonempty) (hc : Clo k N) : Elem k N := by
  refine ⟨hN, ?_⟩
  have key : ∀ k' φ, IsSigma k' φ → k' ≤ k → ∀ (e : ℕ → ℕ) (E : ℕ → Set ℕ), (∀ j, E j ∈ N) →
      (Sat N φ e E ↔ Sat Set.univ φ e E) := by
    intro k' φ h
    induction h with
    | arith h => intro _ e E _; exact arith_abs _ h _ _ e E
    | up _ ih => intro hk; exact ih (by omega)
    | neg _ ih => intro hk e E hE; exact not_congr (ih (by omega) e E hE)
    | @ex k₁ j φ h ih =>
      intro hk e E hE
      simp only [Sat]
      constructor
      · rintro ⟨X, hX, hs⟩
        exact ⟨X, Set.mem_univ _, (ih hk e _ (upd_mem hE j hX)).1 hs⟩
      · rintro ⟨X, _, hs⟩
        obtain ⟨Y, hY, hYN⟩ := hc φ j e E (isSigma_mono h hk) hE ⟨X, hs⟩
        exact ⟨Y, hYN, (ih hk e _ (upd_mem hE j hYN)).2 hY⟩
  exact fun φ h => key k φ h le_rfl

lemma clo_of_elem {k : ℕ} (hk : 1 ≤ k) {N : Set (Set ℕ)} (h : Elem k N) : Clo k N := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  intro φ j e E hφ hE hne
  obtain ⟨X, hX⟩ := hne
  have h1 : Sat Set.univ (.exR j φ) e E := ⟨X, Set.mem_univ _, hX⟩
  obtain ⟨Y, hY, hs⟩ := (h.2 _ (IsSigma.ex hφ) e E hE).2 h1
  exact ⟨Y, (h.2 φ hφ e _ (upd_mem hE j hY)).1 hs, hY⟩

/-- the formula saying that real 0 is empty -/
def emp : Form := .allN 0 (.neg (.mem (.var 0) 0))

lemma emp_sigma (k : ℕ) : IsSigma k emp := IsSigma.arith (by simp [emp, Arith])

lemma emp_def (e : ℕ → ℕ) (E : ℕ → Set ℕ) : DefSet emp 0 e E = {∅} := by
  ext X
  simp [DefSet, emp, Sat, NTerm.val, Set.eq_empty_iff_forall_notMem]

lemma empty_mem {k : ℕ} (hk : 1 ≤ k) {N : Set (Set ℕ)} (h : Elem k N) : ∅ ∈ N := by
  obtain ⟨Z, hZ⟩ := h.1
  obtain ⟨Y, hY, hYN⟩ := clo_of_elem hk h emp 0 (fun _ => 0) (fun _ => Z) (emp_sigma k)
    (fun _ => hZ) (by rw [emp_def]; exact ⟨∅, rfl⟩)
  rw [emp_def] at hY
  rw [← Set.mem_singleton_iff.1 hY]; exact hYN

lemma realEnv_mem {N : Set (Set ℕ)} (h0 : ∅ ∈ N) {l : List (Set ℕ)} (hl : ∀ Y ∈ l, Y ∈ N) :
    ∀ i, realEnv l i ∈ N := by
  intro i
  unfold realEnv
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hl _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; exact h0

lemma sound {k : ℕ} (hk : 1 ≤ k) {x : Set ℕ} {s : List (Set ℕ)} (h : Forced k x s) :
    ∀ N, Elem k N → (∀ Y ∈ s, Y ∈ N) → x ∈ N := by
  induction h with
  | hit h => intro N _ hs; exact hs _ h
  | step φ j m l hφ hl hne _ ih =>
    intro N hN hs
    obtain ⟨X, hX, hXN⟩ := clo_of_elem hk hN φ j (numEnv m) (realEnv l) hφ
      (realEnv_mem (empty_mem hk hN) (fun Y hY => hs Y (hl Y hY))) hne
    refine ih X hX N hN ?_
    intro Y hY
    rcases List.mem_cons.1 hY with rfl | hY
    · exact hXN
    · exact hs Y hY

lemma avoid {k : ℕ} {x : Set ℕ} {s : List (Set ℕ)} (h : ¬ Forced k x s) {φ : Form} {j : ℕ}
    {m : List ℕ} {l : List (Set ℕ)} (hφ : IsSigma k φ) (hl : ∀ Y ∈ l, Y ∈ s)
    (hne : (DefSet φ j (numEnv m) (realEnv l)).Nonempty) :
    ∃ X ∈ DefSet φ j (numEnv m) (realEnv l), ¬ Forced k x (X :: s) := by
  by_contra hc
  push Not at hc
  exact h (Forced.step φ j m l hφ hl hne hc)

/-- real parameters read off a position through a list of indices -/
def pick (s : List (Set ℕ)) (r : List ℕ) : List (Set ℕ) := r.map (fun q => s.reverse.getD q ∅)

lemma complete {k : ℕ} {x : Set ℕ} (h : ¬ Forced k x []) :
    ∃ N : Set (Set ℕ), N.Countable ∧ Elem k N ∧ x ∉ N := by
  classical
  have h0 : ¬ Forced k x [∅] := by
    obtain ⟨X, hX, hF⟩ := avoid (φ := emp) (j := 0) (m := []) (l := []) h (emp_sigma k) (by simp)
      (by rw [emp_def]; exact ⟨∅, rfl⟩)
    rw [emp_def] at hX
    rwa [Set.mem_singleton_iff.1 hX] at hF
  haveI : Nonempty Form := ⟨emp⟩
  obtain ⟨task, htask⟩ := exists_surjective_nat (Form × ℕ × List ℕ × List ℕ)
  have step : ∀ (n : ℕ) (s : {s : List (Set ℕ) // ¬ Forced k x s}),
      ∃ s' : {s : List (Set ℕ) // ¬ Forced k x s}, (∃ t, s'.1 = t ++ s.1) ∧
        ∀ φ j m r, task (Nat.unpair n).2 = (φ, j, m, r) → IsSigma k φ →
          (∀ Y ∈ pick s.1 r, Y ∈ s.1) →
          (DefSet φ j (numEnv m) (realEnv (pick s.1 r))).Nonempty →
          ∃ X ∈ s'.1, X ∈ DefSet φ j (numEnv m) (realEnv (pick s.1 r)) := by
    intro n s
    rcases ht : task (Nat.unpair n).2 with ⟨φ, j, m, r⟩
    by_cases hc : IsSigma k φ ∧ (∀ Y ∈ pick s.1 r, Y ∈ s.1) ∧
        (DefSet φ j (numEnv m) (realEnv (pick s.1 r))).Nonempty
    · obtain ⟨X, hX, hF⟩ := avoid s.2 hc.1 hc.2.1 hc.2.2
      refine ⟨⟨X :: s.1, hF⟩, ⟨[X], rfl⟩, ?_⟩
      intro φ' j' m' r' he _ _ _
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨X, by simp, hX⟩
    · refine ⟨s, ⟨[], rfl⟩, ?_⟩
      intro φ' j' m' r' he h1 h2 h3
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact (hc ⟨h1, h2, h3⟩).elim
  choose nxt hnxt1 hnxt2 using step
  let S : ℕ → {s : List (Set ℕ) // ¬ Forced k x s} := fun n => Nat.rec ⟨[∅], h0⟩ nxt n
  have hS : ∀ n, S (n + 1) = nxt n (S n) := fun n => rfl
  have ext : ∀ a b, a ≤ b → ∃ t, (S b).1 = t ++ (S a).1 := by
    intro a b hab
    induction hab with
    | refl => exact ⟨[], rfl⟩
    | @step b _ ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨u, hu⟩ := hnxt1 b (S b)
      exact ⟨u ++ t, by rw [hS, hu, ht, List.append_assoc]⟩
  have hsub : ∀ a b, a ≤ b → ∀ Y ∈ (S a).1, Y ∈ (S b).1 := by
    intro a b hab Y hY
    obtain ⟨t, ht⟩ := ext a b hab
    rw [ht]; exact List.mem_append_right _ hY
  have hidx : ∀ a b, a ≤ b → ∀ q, q < (S a).1.length →
      (S b).1.reverse.getD q ∅ = (S a).1.reverse.getD q ∅ := by
    intro a b hab q hq
    obtain ⟨t, ht⟩ := ext a b hab
    rw [ht, List.reverse_append, List.getD_append _ _ _ _ (by simpa using hq)]
  let N : Set (Set ℕ) := ⋃ n, {Y | Y ∈ (S n).1}
  have hNm : ∀ Y, Y ∈ N ↔ ∃ n, Y ∈ (S n).1 := by intro Y; simp [N]
  refine ⟨N, Set.countable_iUnion fun n => (List.finite_toSet _).countable, ?_, ?_⟩
  · refine elem_of_clo ⟨∅, (hNm _).2 ⟨0, by simp [S]⟩⟩ ?_
    intro φ j e E hφ hE hne
    obtain ⟨b, hb⟩ := sat_congr φ
    have hp : ∀ i, ∃ p : ℕ × ℕ, p.2 < (S p.1).1.length ∧
        (S p.1).1.reverse.getD p.2 ∅ = E i := by
      intro i
      obtain ⟨n, hn⟩ := (hNm _).1 (hE i)
      obtain ⟨q, hq, hq'⟩ := List.getElem_of_mem (List.mem_reverse.2 hn)
      exact ⟨(n, q), by simpa using hq, by rw [List.getD_eq_getElem _ _ hq]; exact hq'⟩
    choose p hp1 hp2 using hp
    let M := (Finset.range b).sup fun i => (p i).1
    obtain ⟨c, hc⟩ := htask (φ, j, (List.range b).map e, (List.range b).map fun i => (p i).2)
    let n := Nat.pair M c
    have hMn : M ≤ n := Nat.left_le_pair M c
    have hpick : ∀ i < b, (S n).1.reverse.getD (p i).2 ∅ = E i := by
      intro i hi
      rw [hidx (p i).1 n (le_trans (Finset.le_sup (f := fun i => (p i).1)
        (Finset.mem_range.2 hi)) hMn) _ (hp1 i), hp2]
    have hl : ∀ Y ∈ pick (S n).1 ((List.range b).map fun i => (p i).2), Y ∈ (S n).1 := by
      intro Y hY
      simp only [pick, List.map_map, List.mem_map, List.mem_range, Function.comp] at hY
      obtain ⟨i, hi, rfl⟩ := hY
      have hi' : (p i).2 < (S n).1.reverse.length := by
        rw [List.length_reverse]
        obtain ⟨t, ht⟩ := ext (p i).1 n (le_trans (Finset.le_sup (f := fun i => (p i).1)
          (Finset.mem_range.2 hi)) hMn)
        have := hp1 i
        rw [ht, List.length_append]; omega
      rw [List.getD_eq_getElem _ _ hi']
      exact List.mem_reverse.1 (List.getElem_mem hi')
    have hnum : ∀ i < b, numEnv ((List.range b).map e) i = e i := by
      intro i hi
      simp [numEnv, List.getD_eq_getElem, hi]
    have hreal : ∀ i < b, realEnv (pick (S n).1 ((List.range b).map fun i => (p i).2)) i = E i := by
      intro i hi
      rw [← hpick i hi]
      unfold realEnv
      rw [List.getD_eq_getElem _ _ (by simpa [pick] using hi)]
      simp [pick]
    have hD : DefSet φ j (numEnv ((List.range b).map e))
        (realEnv (pick (S n).1 ((List.range b).map fun i => (p i).2))) = DefSet φ j e E := by
      ext X
      exact hb Set.univ _ _ _ _ hnum (upd_agree hreal j X)
    obtain ⟨X, hX, hXD⟩ := hnxt2 n (S n) φ j _ _
      (by simp only [n, Nat.unpair_pair]; exact hc) hφ hl (by rw [hD]; exact hne)
    rw [hD] at hXD
    exact ⟨X, hXD, (hNm _).2 ⟨n + 1, by rw [hS]; exact hX⟩⟩
  · intro hx
    obtain ⟨n, hn⟩ := (hNm _).1 hx
    exact (S n).2 (Forced.hit hn)

lemma core_iff {k : ℕ} (hk : 1 ≤ k) (x : Set ℕ) : x ∈ core k ↔ Forced k x [] := by
  constructor
  · intro h
    by_contra hF
    obtain ⟨N, _, hN, hx⟩ := complete hF
    exact hx (h N hN)
  · intro h N hN
    exact sound hk h N hN (by simp)

end OMA.S_mo_485587

open OMA.S_mo_485587 in
theorem OMA.solution : type_of% @OMA.S_mo_485587.main := by
  intro k hk
  refine ⟨core_iff hk, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      by_contra hF
      obtain ⟨N, hc, hN, hx⟩ := complete hF
      exact hx (h N hc hN)
    · intro h N _ hN
      exact sound hk h N hN (by simp)
  · intro x φ j e hφ hD N hN
    obtain ⟨Y, hY, hYN⟩ := clo_of_elem hk hN φ j e (fun _ => ∅) hφ
      (fun _ => empty_mem hk hN) (by rw [hD]; exact ⟨x, rfl⟩)
    rw [hD] at hY
    rw [← Set.mem_singleton_iff.1 hY]; exact hYN
  · constructor
    · intro h φ j e E hφ hE hne
      exact clo_of_elem hk h φ j e E hφ hE hne
    · intro h
      exact elem_of_clo ⟨∅, fun N hN => empty_mem hk hN⟩ h

import OMAStatements.S_mo_351519

/-!
Proof of the exact number of directed vertex cuts in noncrossing layered graphs:
1. The greedy routine `solve` covers any noncrossing strip and matches an independent
   subset of edges of size at least the number of cuts, establishing `Minimum`.
2. Worst-case optimality over layer populations is bounded above via the monotonicity
   and unit-Lipschitz property of `score`, and attained by diagonal matchings.
3. Each recursive step of `solve` scans at most the current list length twice,
   yielding the quadratic `scanBudget` bound.
-/

namespace MO351519Proof

open OMA.S_mo_351519

lemma scanBudget_le_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length = n →
    scanBudget xs ≤ xs.length * (xs.length + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [scanBudget]
    | cons e es =>
      simp only [scanBudget, List.length_cons]
      have hr : (remainder e es).length ≤ es.length := List.length_filter_le _ _
      have hlt : (remainder e es).length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_of_le hr
      have hih := ih (remainder e es).length hlt (remainder e es) rfl
      have hmul : (remainder e es).length * ((remainder e es).length + 1) ≤
          es.length * (es.length + 1) := Nat.mul_le_mul hr (Nat.succ_le_succ hr)
      nlinarith

lemma pairwise_mem_or_mem {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y ∨ R y x
  | [], _, _, _, hx, _, _ => by cases hx
  | a :: l, hpw, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · exact Or.inl (hpw.1 y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (hpw.1 x hx')
      · exact pairwise_mem_or_mem hpw.2 hx' hy' hne

lemma covers_solve_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length = n →
    xs.Pairwise Precedes → Covers (solve xs).1 xs := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen hpw
    cases xs with
    | nil =>
      intro e he
      cases he
    | cons e es =>
      rw [List.pairwise_cons] at hpw
      have hrpw : (remainder e es).Pairwise Precedes := hpw.2.filter _
      have hlt : (remainder e es).length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      have hih := ih (remainder e es).length hlt (remainder e es) rfl hrpw
      intro f hf
      simp only [solve, Finset.mem_insert]
      rcases List.mem_cons.mp hf with rfl | hfes
      · dsimp only [chosen]
        split_ifs
        · left; left; rfl
        · right; left; rfl
      · by_cases h1 : f.1 = e.1
        · by_cases h2 : f.2 = e.2
          · have hfe : f = e := Prod.ext h1 h2
            subst hfe
            dsimp only [chosen]
            split_ifs
            · left; left; rfl
            · right; left; rfl
          · have hany : (es.any fun g => decide (g.1 = e.1 ∧ g.2 ≠ e.2)) = true :=
              List.any_eq_true.mpr ⟨f, hfes, by simp [h1, h2]⟩
            left; left; rw [chosen, hany]; simp [h1]
        · by_cases h2 : f.2 = e.2
          · have hany : (es.any fun g => decide (g.1 = e.1 ∧ g.2 ≠ e.2)) = false := by
              by_contra hne
              have hany' : (es.any fun g => decide (g.1 = e.1 ∧ g.2 ≠ e.2)) = true :=
                Bool.eq_true_of_not_eq_false hne
              rcases List.any_eq_true.mp hany' with ⟨g, hges, hg⟩
              simp only [decide_eq_true_eq] at hg
              have hne_fg : f ≠ g := fun hfg => h1 (by rw [hfg, hg.1])
              have hef : Precedes e f := hpw.1 f hfes
              have heg : Precedes e g := hpw.1 g hges
              rcases pairwise_mem_or_mem hpw.2 hfes hges hne_fg with hfg | hgf
              · exact h1 (Nat.le_antisymm (hfg.1.trans hg.1.le) hef.1)
              · exact hg.2 (Nat.le_antisymm (hgf.2.trans h2.le) heg.2)
            right; left; rw [chosen, hany]; simp [h2]
          · have hfr : f ∈ remainder e es := by
              rw [remainder, List.mem_filter]
              exact ⟨hfes, by simp [h1, h2]⟩
            rcases hih f hfr with hcov | hcov
            · left; right; exact hcov
            · right; right; exact hcov

lemma solve_snd_subset_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length = n →
    ∀ f ∈ (solve xs).2, f ∈ xs := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen f hf
    cases xs with
    | nil => simp [solve] at hf
    | cons e es =>
      simp only [solve, List.mem_cons] at hf
      rcases hf with rfl | hf'
      · exact List.mem_cons_self
      · have hlt : (remainder e es).length < n := by
          rw [← hlen, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
        have hmem := ih (remainder e es).length hlt (remainder e es) rfl f hf'
        rw [remainder, List.mem_filter] at hmem
        exact List.mem_cons_of_mem e hmem.1

lemma solve_snd_disjoint_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length = n →
    (solve xs).2.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [solve]
    | cons e es =>
      simp only [solve]
      rw [List.pairwise_cons]
      have hlt : (remainder e es).length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      refine ⟨?_, ih (remainder e es).length hlt (remainder e es) rfl⟩
      intro f hf
      have hmem := solve_snd_subset_aux (remainder e es).length (remainder e es) rfl f hf
      rw [remainder, List.mem_filter, decide_eq_true_eq] at hmem
      exact ⟨hmem.2.1.symm, hmem.2.2.symm⟩

lemma solve_card_le_length_aux : ∀ n : ℕ, ∀ xs : List Edge, xs.length = n →
    (solve xs).1.card ≤ (solve xs).2.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hlen
    cases xs with
    | nil => simp [solve]
    | cons e es =>
      simp only [solve, List.length_cons]
      have hlt : (remainder e es).length < n := by
        rw [← hlen, List.length_cons]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      have hih := ih (remainder e es).length hlt (remainder e es) rfl
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hih)

lemma length_le_card_of_covers :
    ∀ M : List Edge, M.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) →
      ∀ cs : Finset Cut, Covers cs M → M.length ≤ cs.card
  | [], _, _, _ => by simp
  | e :: M', hpw, cs, hcov => by
    rw [List.pairwise_cons] at hpw
    have he : Sum.inl e.1 ∈ cs ∨ Sum.inr e.2 ∈ cs := hcov e List.mem_cons_self
    rcases he with hinl | hinr
    · have hcov' : Covers (cs.erase (Sum.inl e.1)) M' := by
        intro f hf
        have hne := hpw.1 f hf
        rcases hcov f (List.mem_cons_of_mem e hf) with h1 | h2
        · left
          exact Finset.mem_erase.mpr ⟨fun heq => hne.1 (Sum.inl.inj heq).symm, h1⟩
        · right
          exact Finset.mem_erase.mpr ⟨by simp, h2⟩
      have hih := length_le_card_of_covers M' hpw.2 (cs.erase (Sum.inl e.1)) hcov'
      rw [Finset.card_erase_of_mem hinl] at hih
      have hpos : 1 ≤ cs.card := Finset.card_pos.mpr ⟨_, hinl⟩
      rw [List.length_cons]
      omega
    · have hcov' : Covers (cs.erase (Sum.inr e.2)) M' := by
        intro f hf
        have hne := hpw.1 f hf
        rcases hcov f (List.mem_cons_of_mem e hf) with h1 | h2
        · left
          exact Finset.mem_erase.mpr ⟨by simp, h1⟩
        · right
          exact Finset.mem_erase.mpr ⟨fun heq => hne.2 (Sum.inr.inj heq).symm, h2⟩
      have hih := length_le_card_of_covers M' hpw.2 (cs.erase (Sum.inr e.2)) hcov'
      rw [Finset.card_erase_of_mem hinr] at hih
      have hpos : 1 ≤ cs.card := Finset.card_pos.mpr ⟨_, hinr⟩
      rw [List.length_cons]
      omega

lemma solve_card_le_of_covers {xs : List Edge} {cs : Finset Cut}
    (hcov : Covers cs xs) : (solve xs).1.card ≤ cs.card := by
  have h1 : (solve xs).1.card ≤ (solve xs).2.length :=
    solve_card_le_length_aux xs.length xs rfl
  have h2 : Covers cs (solve xs).2 := fun f hf =>
    hcov f (solve_snd_subset_aux xs.length xs rfl f hf)
  have h3 : (solve xs).2.length ≤ cs.card :=
    length_le_card_of_covers (solve xs).2 (solve_snd_disjoint_aux xs.length xs rfl) cs h2
  exact h1.trans h3

lemma successful_plan {p : Population} {ps : List Population} :
    ∀ g : Diagram p ps, successful g (plan g)
  | .nil _ => rfl
  | .cons es hpw _ t => ⟨covers_solve_aux es.length es rfl hpw, successful_plan t⟩

lemma count_plan_le {p : Population} {ps : List Population} :
    ∀ (g : Diagram p ps) (cs : Plan), successful g cs → count (plan g) ≤ count cs
  | .nil _, cs, h => by
    simp [successful] at h
    subst h
    simp [plan, count]
  | .cons es _ _ t, [], h => by
    simp [successful] at h
  | .cons es _ _ t, c :: cs, h => by
    rcases h with ⟨hcov, ht⟩
    have hhead : (solve es).1.card ≤ c.card := solve_card_le_of_covers hcov
    have htail : count (plan t) ≤ count cs := count_plan_le t cs ht
    simp only [plan, count, List.map_cons, List.sum_cons]
    exact Nat.add_le_add hhead htail

lemma minimum_plan {p : Population} {ps : List Population} (g : Diagram p ps) :
    Minimum g (count (plan g)) := by
  refine ⟨⟨plan g, successful_plan g, rfl⟩, ?_⟩
  rintro u ⟨cs, hcs, rfl⟩
  exact count_plan_le g cs hcs

lemma score_step : ∀ (bs : List ℕ) (u : ℕ),
    score u bs ≤ score (u + 1) bs ∧ score (u + 1) bs ≤ score u bs + 1
  | [], _ => by simp [score]
  | b :: bs, u => by
    simp only [score]
    by_cases h : u < b
    · have hm1 : min u b = u := min_eq_left h.le
      have hm2 : min (u + 1) b = u + 1 := min_eq_left h
      rw [hm1, hm2]
      have hw : b - u = (b - (u + 1)) + 1 := by omega
      rw [hw]
      have hih := score_step bs (b - (u + 1))
      omega
    · have hle : b ≤ u := Nat.le_of_not_lt h
      have hm1 : min u b = b := min_eq_right hle
      have hm2 : min (u + 1) b = b := min_eq_right (Nat.le_succ_of_le hle)
      rw [hm1, hm2]
      omega

lemma score_mono {bs : List ℕ} {u v : ℕ} (huv : u ≤ v) : score u bs ≤ score v bs := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
  clear huv
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := (score_step bs (u + d)).1
    rw [← Nat.add_assoc]
    exact ih.trans h1

lemma score_add_le {bs : List ℕ} (u d : ℕ) : score (u + d) bs ≤ score u bs + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := (score_step bs (u + d)).2
    rw [← Nat.add_assoc]
    omega

def cap : Population → List Population → ℕ
  | _, [] => 0
  | p, q :: qs => min p.1 q.2 + cap q qs

lemma solve_card_le_bounds {es : List Edge} {p q : Population}
    (hw : ∀ e ∈ es, e.1 < p.1 ∧ e.2 < q.2) :
    (solve es).1.card ≤ min p.1 q.2 := by
  have h1 : (solve es).1.card ≤ p.1 := by
    have hcov : Covers ((Finset.range p.1).image Sum.inl) es := by
      intro e he
      left
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hw e he).1)
    exact (solve_card_le_of_covers hcov).trans
      ((Finset.card_image_le).trans (by simp))
  have h2 : (solve es).1.card ≤ q.2 := by
    have hcov : Covers ((Finset.range q.2).image Sum.inr) es := by
      intro e he
      right
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (hw e he).2)
    exact (solve_card_le_of_covers hcov).trans
      ((Finset.card_image_le).trans (by simp))
  exact le_min h1 h2

lemma count_plan_le_cap {p : Population} {ps : List Population} :
    ∀ g : Diagram p ps, count (plan g) ≤ cap p ps
  | .nil _ => by simp [plan, count, cap]
  | .cons es _ hw t => by
    simp only [plan, count, List.map_cons, List.sum_cons, cap]
    exact Nat.add_le_add (solve_card_le_bounds hw) (count_plan_le_cap t)

lemma cap_le_score : ∀ (ps : List Population) (p : Population),
    cap p ps ≤ score p.1 (ps.map (fun q : Population => q.1 + q.2))
  | [], _ => by simp [cap, score]
  | q :: qs, p => by
    simp only [cap, List.map_cons, score]
    have hih := cap_le_score qs q
    by_cases h1 : p.1 ≤ q.2
    · have hm1 : min p.1 q.2 = p.1 := min_eq_left h1
      have hm2 : min p.1 (q.1 + q.2) = p.1 := min_eq_left (h1.trans (Nat.le_add_left _ _))
      rw [hm1, hm2]
      have hmono : score q.1 (qs.map fun q => q.1 + q.2) ≤
          score (q.1 + q.2 - p.1) (qs.map fun q => q.1 + q.2) :=
        score_mono (by omega)
      omega
    · have h2 : q.2 < p.1 := Nat.lt_of_not_ge h1
      by_cases h3 : p.1 ≤ q.1 + q.2
      · have hm1 : min p.1 q.2 = q.2 := min_eq_right h2.le
        have hm2 : min p.1 (q.1 + q.2) = p.1 := min_eq_left h3
        rw [hm1, hm2]
        have heq : q.1 = (q.1 + q.2 - p.1) + (p.1 - q.2) := by omega
        have hadd := score_add_le (bs := qs.map fun q => q.1 + q.2) (q.1 + q.2 - p.1) (p.1 - q.2)
        rw [← heq] at hadd
        omega
      · have h4 : q.1 + q.2 < p.1 := Nat.lt_of_not_ge h3
        have hm1 : min p.1 q.2 = q.2 := min_eq_right h2.le
        have hm2 : min p.1 (q.1 + q.2) = q.1 + q.2 := min_eq_right h4.le
        rw [hm1, hm2, Nat.sub_self]
        have hadd := score_add_le (bs := qs.map fun q => q.1 + q.2) 0 q.1
        rw [Nat.zero_add] at hadd
        omega

def diagEdges (k : ℕ) : List Edge :=
  (List.range k).map (fun i => (i, i))

lemma diagEdges_pairwise_precedes (k : ℕ) : (diagEdges k).Pairwise Precedes := by
  rw [diagEdges, List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro a b hab
  exact ⟨hab.le, hab.le⟩

lemma diagEdges_pairwise_disjoint (k : ℕ) :
    (diagEdges k).Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
  rw [diagEdges, List.pairwise_map]
  refine List.pairwise_lt_range.imp ?_
  intro a b hab
  exact ⟨hab.ne, hab.ne⟩

lemma diagEdges_within (k : ℕ) : ∀ e ∈ diagEdges k, e.1 < k ∧ e.2 < k := by
  intro e he
  rw [diagEdges, List.mem_map] at he
  rcases he with ⟨i, hi, rfl⟩
  rw [List.mem_range] at hi
  exact ⟨hi, hi⟩

lemma solve_diagEdges_card (k : ℕ) : (solve (diagEdges k)).1.card = k := by
  have hcov : Covers (solve (diagEdges k)).1 (diagEdges k) :=
    covers_solve_aux (diagEdges k).length (diagEdges k) rfl (diagEdges_pairwise_precedes k)
  have hlo : k ≤ (solve (diagEdges k)).1.card := by
    have hlen : (diagEdges k).length = k := by simp [diagEdges]
    calc k = (diagEdges k).length := hlen.symm
      _ ≤ (solve (diagEdges k)).1.card :=
        length_le_card_of_covers (diagEdges k) (diagEdges_pairwise_disjoint k) _ hcov
  have hhi : (solve (diagEdges k)).1.card ≤ k := by
    have h := solve_card_le_bounds (es := diagEdges k) (p := (k, 0)) (q := (0, k))
      (diagEdges_within k)
    simpa using h
  exact le_antisymm hhi hlo

lemma exists_diagram_attaining_score : ∀ (ns : List ℕ) (p : Population),
    ∃ (ps : List Population) (g : Diagram p ps),
      ps.map (fun q : Population => q.1 + q.2) = ns ∧ count (plan g) = score p.1 ns
  | [], p => ⟨[], Diagram.nil p, rfl, rfl⟩
  | b :: bs, p => by
    let k := min p.1 b
    let q : Population := (b - k, k)
    obtain ⟨ps, t, hmap, hcnt⟩ := exists_diagram_attaining_score bs q
    have hwithin : ∀ e ∈ diagEdges k, e.1 < p.1 ∧ e.2 < q.2 := by
      intro e he
      have h := diagEdges_within k e he
      exact ⟨lt_of_lt_of_le h.1 (min_le_left _ _), h.2⟩
    refine ⟨q :: ps, Diagram.cons (diagEdges k) (diagEdges_pairwise_precedes k) hwithin t, ?_, ?_⟩
    · simp only [List.map_cons, hmap, q]
      have hkq : b - k + k = b := Nat.sub_add_cancel (min_le_right _ _)
      rw [hkq]
    · simp only [plan, count, List.map_cons, List.sum_cons, solve_diagEdges_card, score] at *
      rw [hcnt]

end MO351519Proof

theorem OMA.solution : type_of% @OMA.S_mo_351519.main := by
  open OMA.S_mo_351519 MO351519Proof in
  refine ⟨?_, ?_, ?_⟩
  · intro n ns
    refine ⟨?_, ?_⟩
    · obtain ⟨ps, g, hmap, hcnt⟩ := exists_diagram_attaining_score ns (n, 0)
      refine ⟨(n, 0), ps, rfl, hmap, g, ?_⟩
      simpa [hcnt] using minimum_plan g
    · rintro k ⟨p, ps, rfl, rfl, g, hmin⟩
      have heq : k = count (plan g) := hmin.unique (minimum_plan g)
      rw [heq]
      have h1 : count (plan g) ≤ cap p ps := count_plan_le_cap g
      have h2 : cap p ps ≤ score p.1 (ps.map fun q : Population => q.1 + q.2) := cap_le_score ps p
      have h3 : score p.1 (ps.map fun q : Population => q.1 + q.2) ≤
          score (p.1 + p.2) (ps.map fun q : Population => q.1 + q.2) :=
        score_mono (Nat.le_add_right _ _)
      exact h1.trans (h2.trans h3)
  · intro p ps g
    exact ⟨successful_plan g, minimum_plan g⟩
  · intro xs
    exact scanBudget_le_aux xs.length xs rfl

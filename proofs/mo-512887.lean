import OMAStatements.S_mo_512887

/-!
The counterexample is the Schreier graph of the neighborhood stabilizer of the
all-ones ray (Vorobets, *Notes on the Schreier graphs of the Grigorchuk group*,
arXiv:1112.4574, Lemma 7.10 and Figure 4).
-/

namespace OMA.Mo512887

open OMA.S_mo_512887

private abbrev Perm := Equiv.Perm (List Bool)

private theorem gen_inv (s : Gen) : (gen s)⁻¹ = gen s := by
  ext w
  rfl

private theorem gen_sq (s : Gen) : gen s * gen s = 1 := by
  calc
    gen s * gen s = (gen s)⁻¹ * gen s := congrArg (· * gen s) (gen_inv s).symm
    _ = 1 := inv_mul_cancel _

private theorem genElt_sq (s : Gen) : genElt s * genElt s = 1 :=
  Subtype.ext (gen_sq s)

private theorem generator_induction {P : grigorchuk → Prop}
    (h₁ : P 1) (hs : ∀ s g, P g → P (genElt s * g)) (g : grigorchuk) : P g := by
  apply Subgroup.closure_induction_left (s := Set.range gen)
    (p := fun g hg => P ⟨g, hg⟩) h₁ ?_ ?_ g.property
  · rintro _ ⟨s, rfl⟩ g hg ih
    exact hs s ⟨g, hg⟩ ih
  · rintro _ ⟨s, rfl⟩ g hg ih
    change P ((genElt s)⁻¹ * ⟨g, hg⟩)
    rw [show (genElt s)⁻¹ = genElt s from Subtype.ext (gen_inv s)]
    exact hs s ⟨g, hg⟩ ih

private def spine (n : ℕ) : List Bool := List.replicate n true

private theorem spine_add (m n : ℕ) : spine (m + n) = spine m ++ spine n :=
  List.replicate_add _ _ _

private def tail : Fin 4 → Perm
  | 0 => 1
  | 1 => gen .b
  | 2 => gen .c
  | 3 => gen .d

private theorem tail_mem (i : Fin 4) : tail i ∈ grigorchuk := by
  fin_cases i
  · exact one_mem _
  all_goals exact Subgroup.subset_closure (Set.mem_range_self _)

private def tailElt (i : Fin 4) : grigorchuk := ⟨tail i, tail_mem i⟩

private theorem tail_nil (i : Fin 4) : tail i [] = [] := by
  fin_cases i <;> rfl

private theorem tail_injective : Function.Injective tail := by
  intro i j h
  have h₀ := congrArg (fun f : Perm => f [false, false]) h
  have h₁ := congrArg (fun f : Perm => f [true, false, false]) h
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

private theorem gen_cycles :
    gen .b * gen .c = gen .d ∧ gen .c * gen .d = gen .b ∧ gen .d * gen .b = gen .c := by
  have step (w : List Bool) :
      act .b (act .c w) = act .d w ∧
      act .c (act .d w) = act .b w ∧
      act .d (act .b w) = act .c w := by
    induction w with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons x w ih =>
        rcases ih with ⟨hb, hc, hd⟩
        have ha : act .a (act .a w) = w :=
          DFunLike.congr_fun (gen_sq .a) w
        cases x <;> simp [act, ha, hb, hc, hd]
  exact ⟨Equiv.ext fun w => (step w).1, Equiv.ext fun w => (step w).2.1,
    Equiv.ext fun w => (step w).2.2⟩

private theorem tail_mul (i j : Fin 4) : ∃ k, tail i * tail j = tail k := by
  have ⟨hb, hc, hd⟩ := gen_cycles
  have hb' : gen .c * gen .b = gen .d := by
    simpa only [mul_inv_rev, gen_inv] using congrArg Inv.inv hb
  have hc' : gen .d * gen .c = gen .b := by
    simpa only [mul_inv_rev, gen_inv] using congrArg Inv.inv hc
  have hd' : gen .b * gen .d = gen .c := by
    simpa only [mul_inv_rev, gen_inv] using congrArg Inv.inv hd
  fin_cases i <;> fin_cases j <;>
    simp only [tail, gen_sq, hb, hc, hd, hb', hc', hd', one_mul, mul_one] <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

private theorem tail_spine_three (i : Fin 4) (w : List Bool) :
    tail i (spine 3 ++ w) = spine 3 ++ tail i w := by
  fin_cases i <;> rfl

private theorem tail_spine (i : Fin 4) (n : ℕ) (w : List Bool) :
    tail i (spine (3 * n) ++ w) = spine (3 * n) ++ tail i w := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show 3 * (n + 1) = 3 + 3 * n by omega, spine_add, List.append_assoc,
        tail_spine_three, ih, ← List.append_assoc]

private theorem act_append_of_false (p : List Bool) (hp : false ∈ p)
    (x : Bool) (s : Gen) (w : List Bool) :
    act s ((p ++ [x]) ++ w) = act s (p ++ [x]) ++ w := by
  induction p generalizing s with
  | nil => cases hp
  | cons y p ih =>
      cases y
      · cases p <;> cases s <;> rfl
      · have hp' : false ∈ p := by simpa using hp
        have h (s : Gen) : act s (p ++ x :: w) = act s (p ++ [x]) ++ w := by
          simpa only [List.append_assoc, List.singleton_append] using ih hp' s
        cases s <;> simp [act, h]

private theorem not_mem_false_eq_spine (p : List Bool) (h : false ∉ p) :
    p = spine p.length := by
  induction p with
  | nil => rfl
  | cons x p ih =>
      cases x
      · exact (h (by simp)).elim
      · have hp : false ∉ p := fun hp => h (List.mem_cons_of_mem _ hp)
        change true :: p = true :: spine p.length
        exact congrArg (true :: ·) (ih hp)

/-- The action on a cylinder is a prefix replacement followed by one of the
four possible sections. The input prefix has length divisible by three. -/
private def SectionAt (g : Perm) (n : ℕ) (p : List Bool) (i : Fin 4) : Prop :=
  p.length = 3 * n ∧ ∀ w, g (spine (3 * n) ++ w) = p ++ tail i w

private theorem SectionAt.extend {g : Perm} {n : ℕ} {p : List Bool} {i : Fin 4}
    (h : SectionAt g n p i) (m : ℕ) : SectionAt g (n + m) (p ++ spine (3 * m)) i := by
  refine ⟨by simp [spine, h.1, Nat.mul_add], ?_⟩
  intro w
  rw [Nat.mul_add, spine_add, List.append_assoc, h.2, tail_spine, List.append_assoc]

private theorem act_length (s : Gen) (u : List Bool) : (act s u).length = u.length := by
  induction u generalizing s with
  | nil => cases s <;> rfl
  | cons x u ih => cases s <;> cases x <;> simp [act, ih]

private theorem SectionAt.left_gen_of_false {g : Perm} {n : ℕ} {p : List Bool} {i : Fin 4}
    (h : SectionAt g n p i) (hp : false ∈ p) (s : Gen) :
    SectionAt (gen s * g) (n + 1) (act s (p ++ spine 3)) i := by
  have he := h.extend 1
  refine ⟨(act_length _ _).trans he.1, ?_⟩
  intro w
  change act s (g _) = _
  rw [he.2]
  change act s ((p ++ [true, true, true]) ++ tail i w) =
    act s (p ++ [true, true, true]) ++ tail i w
  rw [show [true, true, true] = [true] ++ [true, true] by rfl, ← List.append_assoc,
    List.append_assoc (p ++ [true]), act_append_of_false p hp,
    act_append_of_false p hp, List.append_assoc]

private theorem SectionAt.left_gen {g : Perm} {n : ℕ} {p : List Bool} {i : Fin 4}
    (h : SectionAt g n p i) (s : Gen) : ∃ m q j, SectionAt (gen s * g) m q j := by
  by_cases hp : false ∈ p
  · exact ⟨_, _, i, h.left_gen_of_false hp s⟩
  · have hp' : p = spine (3 * n) := (not_mem_false_eq_spine p hp).trans (congrArg spine h.1)
    have he' : SectionAt g (n + 1) (spine (3 * (n + 1))) i := by
      simpa only [hp', Nat.mul_add, Nat.mul_one, spine_add] using h.extend 1
    have ht (j : Fin 4) : ∃ m q k, SectionAt (tail j * g) m q k := by
      obtain ⟨k, hk⟩ := tail_mul j i
      refine ⟨n + 1, spine (3 * (n + 1)), k, by simp [spine], ?_⟩
      intro w
      rw [Equiv.Perm.mul_apply, he'.2, tail_spine, ← Equiv.Perm.mul_apply, hk]
    cases s
    · have hsp : spine (3 * (n + 1)) = true :: spine (3 * n + 2) := by
        rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega]
        rfl
      refine ⟨n + 1, act .a (spine (3 * (n + 1))), i, (act_length _ _).trans he'.1, ?_⟩
      intro w
      change act .a (g _) = _
      rw [he'.2, hsp]
      rfl
    · exact ht 1
    · exact ht 2
    · exact ht 3

private theorem exists_section (g : grigorchuk) : ∃ n p i, SectionAt g.val n p i := by
  induction g using generator_induction with
  | h₁ => exact ⟨0, [], 0, rfl, fun _ => rfl⟩
  | hs s g ih =>
      obtain ⟨n, p, i, h⟩ := ih
      exact h.left_gen s

private def AgreeAt (g h : Perm) (n : ℕ) : Prop :=
  ∀ w, g (spine (3 * n) ++ w) = h (spine (3 * n) ++ w)

private theorem AgreeAt.extend {g h : Perm} {n : ℕ} (e : AgreeAt g h n) (m : ℕ) :
    AgreeAt g h (n + m) := by
  intro w
  rw [Nat.mul_add, spine_add, List.append_assoc]
  exact e _

/-- The subgroup fixing a cylinder about the all-ones ray pointwise. -/
private def neighborhoodStabilizer : Subgroup grigorchuk where
  carrier := {g | ∃ n, AgreeAt g.val 1 n}
  one_mem' := ⟨0, fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, fun w => ?_⟩
    have hg := hm.extend n w
    have hh := hn.extend m w
    rw [Nat.add_comm n m] at hh
    change g.val (h.val (spine (3 * (m + n)) ++ w)) = spine (3 * (m + n)) ++ w
    rw [hh]
    exact hg
  inv_mem' := by
    rintro g ⟨n, hn⟩
    refine ⟨n, fun w => ?_⟩
    change g.val.symm (spine (3 * n) ++ w) = spine (3 * n) ++ w
    apply g.val.injective
    rw [Equiv.apply_symm_apply]
    exact (hn w).symm

private abbrev Vertex := grigorchuk ⧸ neighborhoodStabilizer

private abbrev graph : SimpleGraph Vertex := schreier neighborhoodStabilizer

private abbrev coset (g : grigorchuk) : Vertex := QuotientGroup.mk g

private theorem coset_eq {g h : grigorchuk} :
    coset g = coset h ↔ ∃ n, AgreeAt g.val h.val n := by
  rw [QuotientGroup.eq]
  change (∃ n, AgreeAt (g⁻¹ * h).val 1 n) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun w => ?_⟩
    have e := hn w
    change g.val.symm (h.val (spine (3 * n) ++ w)) = spine (3 * n) ++ w at e
    simpa only [Equiv.apply_symm_apply] using (congrArg g.val e).symm
  · rintro ⟨n, hn⟩
    refine ⟨n, fun w => ?_⟩
    change g.val.symm (h.val (spine (3 * n) ++ w)) = spine (3 * n) ++ w
    rw [← hn w, Equiv.symm_apply_apply]

private theorem SectionAt.outputs_eq_of_agree {g h : Perm} {n m r : ℕ} {p q : List Bool}
    {i j : Fin 4} (hg : SectionAt g n p i) (hh : SectionAt h m q j) (e : AgreeAt g h r) (w : List Bool) :
    (p ++ spine (3 * (m + r))) ++ tail i w =
      (q ++ spine (3 * (n + r))) ++ tail j w := by
  have hg' := hg.extend (m + r)
  have hh' := hh.extend (n + r)
  have e' := e.extend (n + m)
  have hrad₁ : m + (n + r) = n + (m + r) := by omega
  have hrad₂ : r + (n + m) = n + (m + r) := by omega
  rw [hrad₁] at hh'
  rw [hrad₂] at e'
  exact (hg'.2 w).symm.trans ((e' w).trans (hh'.2 w))

private theorem SectionAt.prefixes_eq_of_agree {g h : Perm} {n m r : ℕ} {p q : List Bool}
    {i j : Fin 4} (hg : SectionAt g n p i) (hh : SectionAt h m q j) (e : AgreeAt g h r) :
    p ++ spine (3 * (m + r)) = q ++ spine (3 * (n + r)) := by
  simpa only [tail_nil, List.append_nil] using hg.outputs_eq_of_agree hh e []

private theorem SectionAt.index_eq_of_agree {g h : Perm} {n m r : ℕ} {p q : List Bool}
    {i j : Fin 4} (hg : SectionAt g n p i) (hh : SectionAt h m q j) (e : AgreeAt g h r) :
    i = j := by
  apply tail_injective
  apply Equiv.ext
  intro w
  exact List.append_cancel_left (hg.prefixes_eq_of_agree hh e ▸ hg.outputs_eq_of_agree hh e w)

private theorem SectionAt.coset_eq_tail {g : grigorchuk} {n : ℕ} {i : Fin 4}
    (h : SectionAt g.val n (spine (3 * n)) i) : coset g = coset (tailElt i) :=
  coset_eq.mpr ⟨n, fun w => (h.2 w).trans (tail_spine i n w).symm⟩

private theorem exists_sectionIndex (g : grigorchuk) :
    ∃ i, ∃ n p, SectionAt g.val n p i := by
  obtain ⟨n, p, i, h⟩ := exists_section g
  exact ⟨i, n, p, h⟩

private noncomputable def sectionIndex (g : grigorchuk) : Fin 4 :=
  Classical.choose (exists_sectionIndex g)

private theorem sectionIndex_spec (g : grigorchuk) :
    ∃ n p, SectionAt g.val n p (sectionIndex g) :=
  Classical.choose_spec (exists_sectionIndex g)

private noncomputable def label : Vertex → Fin 4 :=
  Quotient.lift sectionIndex fun g h e => by
    obtain ⟨n, p, hg⟩ := sectionIndex_spec g
    obtain ⟨m, q, hh⟩ := sectionIndex_spec h
    obtain ⟨_, he⟩ := coset_eq.mp (Quotient.sound e)
    exact hg.index_eq_of_agree hh he

private theorem label_of_section {g : grigorchuk} {n : ℕ} {p : List Bool} {i : Fin 4}
    (h : SectionAt g.val n p i) : label (coset g) = i := by
  change sectionIndex g = i
  obtain ⟨m, q, hg⟩ := sectionIndex_spec g
  exact hg.index_eq_of_agree h (n := m) (r := 0) (fun _ => rfl)

/-- The four cosets over the all-ones ray. -/
private def cut : Set Vertex := Set.range fun i : Fin 4 => coset (tailElt i)

private theorem cut_finite : cut.Finite := Set.finite_range _

private theorem label_smul {v : Vertex} (hv : v ∉ cut) (s : Gen) :
    label (genElt s • v) = label v := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨n, p, i, h⟩ := exists_section g
  have hp : false ∈ p := by
    by_contra hp
    have e : p = spine (3 * n) := (not_mem_false_eq_spine p hp).trans (congrArg spine h.1)
    exact hv ⟨i, (SectionAt.coset_eq_tail (e ▸ h)).symm⟩
  change label (coset (genElt s * g)) = label (coset g)
  rw [label_of_section (h.left_gen_of_false hp s), label_of_section h]

/-- Every group element is the section of some element at the first letter 1. -/
private theorem exists_lift (g : grigorchuk) :
    ∃ h : grigorchuk, ∀ w, h.val (true :: w) = true :: g.val w := by
  have hl (s : Gen) : ∃ h : grigorchuk, ∀ w, h.val (true :: w) = true :: gen s w := by
    cases s
    · exact ⟨genElt .a * genElt .b * genElt .a, fun _ => rfl⟩
    · exact ⟨genElt .d, fun _ => rfl⟩
    · exact ⟨genElt .b, fun _ => rfl⟩
    · exact ⟨genElt .c, fun _ => rfl⟩
  induction g using generator_induction with
  | h₁ => exact ⟨1, fun _ => rfl⟩
  | hs s g ih =>
      obtain ⟨h, hh⟩ := ih
      obtain ⟨k, hk⟩ := hl s
      refine ⟨k * h, fun w => ?_⟩
      change k.val (h.val (true :: w)) = true :: gen s (g.val w)
      rw [hh, hk]

private theorem exists_mover (n : ℕ) :
    ∃ g : grigorchuk, ∀ w, g.val (spine n ++ true :: w) = spine n ++ false :: w := by
  induction n with
  | zero => exact ⟨genElt .a, fun _ => rfl⟩
  | succ n ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨h, hh⟩ := exists_lift g
      refine ⟨h, fun w => ?_⟩
      change h.val (true :: (spine n ++ true :: w)) = true :: (spine n ++ false :: w)
      rw [hh, hg]

private noncomputable def mover (n : ℕ) : grigorchuk :=
  Classical.choose (exists_mover n)

private theorem mover_apply (n : ℕ) (w : List Bool) :
    (mover n).val (spine n ++ true :: w) = spine n ++ false :: w :=
  Classical.choose_spec (exists_mover n) w

private noncomputable def witness (i : Fin 4) (n : ℕ) : Vertex :=
  coset (mover (3 * n) * tailElt i)

private theorem witness_section (i : Fin 4) (n : ℕ) :
    SectionAt (mover (3 * n) * tailElt i).val (n + 1) (spine (3 * n) ++ [false, true, true]) i := by
  refine ⟨by simp [spine, Nat.mul_add], fun w => ?_⟩
  change (mover (3 * n)).val (tail i (spine (3 * (n + 1)) ++ w)) = _
  rw [tail_spine, Nat.mul_add, spine_add, List.append_assoc]
  rw [show spine (3 * 1) = [true, true, true] from rfl]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    mover_apply (3 * n) (true :: true :: tail i w)

private theorem witness_label (i : Fin 4) (n : ℕ) : label (witness i n) = i :=
  label_of_section (witness_section i n)

private theorem witness_notMem_cut (i : Fin 4) (n : ℕ) : witness i n ∉ cut := by
  rintro ⟨j, hj⟩
  obtain ⟨r, hr⟩ := coset_eq.mp hj.symm
  have ht : SectionAt (tailElt j).val 0 [] j := ⟨rfl, fun _ => rfl⟩
  have he := (witness_section i n).prefixes_eq_of_agree ht hr
  have hm : false ∈ (spine (3 * n) ++ [false, true, true]) ++ spine (3 * (0 + r)) := by simp
  rw [he] at hm
  simp [spine] at hm

private theorem first_false (n : ℕ) (w : List Bool) :
    (spine n ++ false :: w).idxOf false = n := by
  induction n with
  | zero => exact List.idxOf_cons_self
  | succ n ih =>
      change (true :: (spine n ++ false :: w)).idxOf false = n + 1
      rw [List.idxOf_cons_ne _ (by decide), ih]

private theorem witness_injective (i : Fin 4) : Function.Injective (witness i) := by
  intro n m h
  obtain ⟨r, hr⟩ := coset_eq.mp h
  have he := (witness_section i n).prefixes_eq_of_agree (witness_section i m) hr
  simp only [List.append_assoc, List.cons_append, List.nil_append] at he
  have hidx := congrArg (List.idxOf false) he
  rw [first_false, first_false] at hidx
  omega

private theorem adj_generator {v w : Vertex} :
    graph.Adj v w ↔ v ≠ w ∧ ∃ s : Gen, w = genElt s • v := by
  change (v ≠ w ∧ ((∃ s : Gen, w = genElt s • v) ∨ ∃ s : Gen, v = genElt s • w)) ↔ _
  constructor
  · rintro ⟨hne, h | ⟨s, hs⟩⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, s, by rw [hs, ← mul_smul, genElt_sq, one_smul]⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

private theorem generator_reachable (s : Gen) (v : Vertex) :
    graph.Reachable v (genElt s • v) := by
  by_cases h : v = genElt s • v
  · rw [← h]
  · exact (adj_generator.mpr ⟨h, s, rfl⟩).reachable

private theorem graph_preconnected : graph.Preconnected := by
  intro v w
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq grigorchuk v w
  induction g using generator_induction with
  | h₁ => rw [one_smul]
  | hs s g ih =>
      rw [mul_smul]
      exact ih.trans (generator_reachable s (g • v))

local instance : Fact graph.Preconnected := ⟨graph_preconnected⟩

private theorem finite_gen : Finite Gen := by
  let enumerate : Fin 4 → Gen
    | 0 => .a
    | 1 => .b
    | 2 => .c
    | 3 => .d
  apply Finite.of_surjective enumerate
  intro s
  cases s <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

noncomputable local instance : graph.LocallyFinite := by
  letI : Finite Gen := finite_gen
  intro v
  apply Set.Finite.fintype
  apply (Set.finite_range (fun s : Gen => genElt s • v)).subset
  intro w hw
  obtain ⟨_, s, hs⟩ := adj_generator.mp hw
  exact ⟨s, hs.symm⟩

private noncomputable def cutFinset : Finset Vertex := cut_finite.toFinset

private theorem coe_cutFinset : (cutFinset : Set Vertex) = cut :=
  cut_finite.coe_toFinset

private noncomputable def componentLabel :
    graph.ComponentCompl (cutFinset : Set Vertex) → Fin 4 := by
  refine SimpleGraph.ComponentCompl.lift (fun {v} _ => label v) ?_
  intro v w hv _ h
  obtain ⟨_, s, rfl⟩ := adj_generator.mp h
  exact (label_smul (by simpa only [coe_cutFinset] using hv) s).symm

private theorem exists_infinite_component (i : Fin 4) :
    ∃ C : graph.ComponentCompl (cutFinset : Set Vertex),
      C.supp.Infinite ∧ componentLabel C = i := by
  have hw (n : ℕ) : witness i n ∉ (cutFinset : Set Vertex) := by
    rw [coe_cutFinset]
    exact witness_notMem_cut i n
  let c (n : ℕ) : graph.ComponentCompl (cutFinset : Set Vertex) :=
    graph.componentComplMk (hw n)
  obtain ⟨C, hC⟩ := Finite.exists_infinite_fiber c
  have hC' : Set.Infinite {n : ℕ | c n = C} := Set.infinite_coe_iff.mp hC
  refine ⟨C, ?_, ?_⟩
  · have hinf := hC'.image (witness_injective i).injOn
    apply hinf.mono
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨hw n, hn⟩
  · obtain ⟨n, hn⟩ := hC'.nonempty
    change c n = C at hn
    rw [← hn]
    exact witness_label i n

open CategoryTheory

/-- Every infinite component outside a finite cut is selected by some end. -/
private theorem exists_end_through {V : Type} (G : SimpleGraph V)
    [G.LocallyFinite] [Fact G.Preconnected] {K : Finset V}
    (C : G.ComponentCompl (K : Set V)) (hC : C.supp.Infinite) :
    ∃ e : G.end, e.val (Opposite.op K) = C := by
  let F := G.componentComplFunctor
  let s : Set (F.obj (Opposite.op K)) := {C}
  let E := F.toPreimages s
  let : ∀ L, Nonempty (E.obj L) := fun L => by
    obtain ⟨v, hv, hvL⟩ := (hC.sdiff L.unop.finite_toSet).nonempty
    refine ⟨⟨G.componentComplMk hvL, ?_⟩⟩
    change G.componentComplMk hvL ∈ ⋂ f : L ⟶ Opposite.op K, F.map f ⁻¹' s
    apply Set.mem_iInter.mpr
    intro f
    change (G.componentComplMk hvL).hom (le_of_op_hom f) = C
    obtain ⟨_, he⟩ := hv
    exact he
  obtain ⟨σ, hσ⟩ := nonempty_sections_of_finite_inverse_system E
  refine ⟨⟨fun L => (σ L).val, ?_⟩, ?_⟩
  · intro L M f
    exact congrArg Subtype.val (hσ f)
  · have hs : (σ (Opposite.op K)).val ∈
        ⋂ f : Opposite.op K ⟶ Opposite.op K, F.map f ⁻¹' s :=
      (σ (Opposite.op K)).property
    have he := Set.mem_iInter.mp hs (𝟙 _)
    change F.map (𝟙 _) (σ (Opposite.op K)).val ∈ s at he
    rw [F.map_id_apply] at he
    exact Set.mem_singleton_iff.mp he

private theorem four_le_ends : (4 : Cardinal) ≤ Cardinal.mk graph.end := by
  have hend (i : Fin 4) :
      ∃ e : graph.end, componentLabel (e.val (Opposite.op cutFinset)) = i := by
    obtain ⟨C, hC, hi⟩ := exists_infinite_component i
    obtain ⟨e, he⟩ := exists_end_through graph C hC
    exact ⟨e, he.symm ▸ hi⟩
  choose e he using hend
  have hinj : Function.Injective e := by
    intro i j hij
    rw [← he i, ← he j, hij]
  simpa using Cardinal.mk_le_of_injective hinj

private theorem counterexample :
    ∃ H : Subgroup grigorchuk, (4 : Cardinal) ≤ Cardinal.mk (schreier H).end :=
  ⟨neighborhoodStabilizer, four_le_ends⟩

end OMA.Mo512887

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512887.main) := by
  intro h
  obtain ⟨H, hH⟩ := OMA.Mo512887.counterexample
  have hm : Cardinal.mk (OMA.S_mo_512887.schreier H).end ∈ ({0, 1, 2} : Set Cardinal) := by
    rw [← h]
    exact ⟨H, rfl⟩
  have hle : Cardinal.mk (OMA.S_mo_512887.schreier H).end ≤ 2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with he | he | he <;> rw [he] <;> norm_num
  exact (by norm_num : ¬ (4 : Cardinal) ≤ 2) (hH.trans hle)

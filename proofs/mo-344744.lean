import OMAStatements.S_mo_344744
import Mathlib.Tactic

namespace OMA.Mo344744Helper

open OMA.S_mo_344744

private theorem eqAux {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightEqAux u v n hn = true ↔ ∀ i : Fin g, i.val < n → u i = v i
  | 0, _ => by simp [weightEqAux]
  | n + 1, hn => by
    simp only [weightEqAux, Bool.and_eq_true, decide_eq_true_eq, eqAux u v n (by omega)]
    constructor
    · rintro ⟨h, hn'⟩ i hi
      by_cases hlt : i.val < n
      · exact h i hlt
      · have hval : i.val = n := by omega
        have he : i = ⟨n, hn⟩ := Fin.ext hval
        simpa only [he] using hn'
    · intro h
      exact ⟨fun i hi => h i (by omega), h ⟨n, hn⟩ (Nat.lt_succ_self n)⟩

private theorem eqb_iff {g : Nat} (u v : Weight g) :
    weightEqb u v = true ↔ u = v := by
  rw [weightEqb, eqAux]
  exact ⟨fun h => funext (fun i => h i i.isLt), fun h i _ => congrFun h i⟩

private theorem rev_rev {g : Nat} (i : Fin g) : revFin (revFin i) = i := by
  apply Fin.ext
  have := i.isLt
  simp only [revFin]
  omega

private theorem rev_eq {g : Nat} (i j : Fin g) : revFin i = j ↔ i = revFin j := by
  constructor <;> intro h
  · rw [← h, rev_rev]
  · rw [h, rev_rev]

private theorem rev_lt {g : Nat} {i j : Fin g} (h : i.val < j.val) :
    (revFin j).val < (revFin i).val := by
  have := j.isLt
  simp only [revFin]
  omega

private theorem dual_dom {g : Nat} {k : Weight g} (h : IsMDominant k) :
    IsMDominant (dualWeight k) := by
  intro i j hij
  have := h (revFin j) (revFin i) (rev_lt hij)
  unfold dualWeight
  omega

private def rel (g : Nat) : WeylCg g :=
  ⟨fun _ => false, revFin, revFin, rev_rev, rev_rev⟩

private def neg (g : Nat) : WeylCg g :=
  ⟨fun _ => false, id, id, fun _ => rfl, fun _ => rfl⟩

private theorem dual_dual {g : Nat} (u : Weight g) : dualWeight (dualWeight u) = u := by
  funext i
  simp [dualWeight, rev_rev]

private theorem dual_add {g : Nat} (u v : Weight g) :
    dualWeight (addWeight u v) = addWeight (dualWeight u) (dualWeight v) := by
  funext i
  simp only [dualWeight, addWeight]
  omega

private theorem dual_sub {g : Nat} (u v : Weight g) :
    dualWeight (subWeight u v) = subWeight (dualWeight u) (dualWeight v) := by
  funext i
  simp only [dualWeight, subWeight]
  omega

private theorem dual_levi {g : Nat} {α : Weight g} (h : IsLeviPosRoot α) :
    IsLeviPosRoot (dualWeight α) := by
  rcases h with ⟨i, j, hij, rfl⟩
  refine ⟨revFin j, revFin i, rev_lt hij, ?_⟩
  funext x
  simp only [dualWeight, subWeight, basisWeight, rev_eq x i, rev_eq x j]
  omega

private theorem reverse_siegel {g : Nat} {α : Weight g} (h : IsSiegelPosRoot α) :
    IsSiegelPosRoot (dualWeight (negWeight α)) := by
  rcases h with ⟨i, j, hij, rfl⟩
  refine ⟨revFin j, revFin i, ?_, ?_⟩
  · simp only [revFin]
    omega
  · funext x
    simp only [dualWeight, negWeight, addWeight, basisWeight, rev_eq x i, rev_eq x j]
    omega

private theorem rel_roots {g : Nat} (k : Weight g) :
    ∃ w : WeylCg g, weylAct w k = dualWeight k ∧
      (∀ α : Weight g, IsLeviPosRoot (weylAct w α) ↔ IsLeviPosRoot α) ∧
      (∀ α : Weight g, IsSiegelPosRoot (weylAct w α) ↔ IsSiegelPosRoot (negWeight α)) := by
  refine ⟨rel g, rfl, ?_, ?_⟩
  · intro α
    change IsLeviPosRoot (dualWeight α) ↔ IsLeviPosRoot α
    exact ⟨fun h => dual_dual α ▸ dual_levi h, dual_levi⟩
  · intro α
    change IsSiegelPosRoot (dualWeight α) ↔ IsSiegelPosRoot (negWeight α)
    constructor <;> intro h
    · have he : dualWeight (negWeight (dualWeight α)) = negWeight α := by
        funext i
        simp [dualWeight, negWeight, rev_rev]
      exact he ▸ reverse_siegel h
    · have he : negWeight (negWeight α) = α := by
        funext i
        simp [negWeight]
      simpa only [he] using reverse_siegel h

private theorem gdual {g : Nat} {k : Weight g} (V : GWeightModule g k) (u : Weight g) :
    V.mult (dualWeight u) = V.mult u := V.weyl_inv (rel g) u

private theorem gneg {g : Nat} {k : Weight g} (V : GWeightModule g k) (u : Weight g) :
    V.mult (negWeight u) = V.mult u := V.weyl_inv (neg g) u

private theorem sub_self {g : Nat} (u : Weight g) : subWeight u u = zeroWeight g := by
  funext i
  simp [subWeight, zeroWeight]

private theorem zero_add {g : Nat} (u : Weight g) : addWeight (zeroWeight g) u = u := by
  funext i
  simp [addWeight, zeroWeight]

private theorem mroot {g : Nat} {α : Weight g} (h : IsLeviPosRoot α) : InMPosCone α := by
  simpa only [zero_add] using InMPosCone.add InMPosCone.zero h

private theorem groot {g : Nat} {α : Weight g} (h : IsGPosRoot α) : InGPosCone α := by
  simpa only [zero_add] using InGPosCone.add InGPosCone.zero h

private theorem m_to_g {g : Nat} {u : Weight g} (h : InMPosCone u) : InGPosCone u := by
  induction h with
  | zero => exact InGPosCone.zero
  | add _ h ih => exact InGPosCone.add ih (Or.inl h)

private theorem dual_mcone {g : Nat} {u : Weight g} (h : InMPosCone u) :
    InMPosCone (dualWeight u) := by
  induction h with
  | zero =>
    have he : dualWeight (zeroWeight g) = zeroWeight g := by
      funext i
      simp [dualWeight, zeroWeight]
    rw [he]
    exact InMPosCone.zero
  | add _ h ih => rw [dual_add]; exact InMPosCone.add ih (dual_levi h)

private theorem prefix_zero {g : Nat} :
    ∀ (n : Nat) (hn : n ≤ g), weightSumAux (zeroWeight g) n hn = 0
  | 0, _ => rfl
  | n + 1, hn => by simp [weightSumAux, zeroWeight, prefix_zero (g := g) n (by omega)]

private theorem prefix_add {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (addWeight u v) n hn = weightSumAux u n hn + weightSumAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [weightSumAux, addWeight, prefix_add u v n (by omega)]
    omega

private theorem prefix_sub {g : Nat} (u v : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (subWeight u v) n hn = weightSumAux u n hn - weightSumAux v n hn
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [weightSumAux, subWeight, prefix_sub u v n (by omega)]
    omega

private theorem prefix_neg {g : Nat} (u : Weight g) :
    ∀ (n : Nat) (hn : n ≤ g),
      weightSumAux (negWeight u) n hn = -weightSumAux u n hn
  | 0, _ => rfl
  | n + 1, hn => by
    simp only [weightSumAux, negWeight, prefix_neg u n (by omega)]
    omega

private theorem prefix_basis {g : Nat} (i : Fin g) :
    ∀ (n : Nat) (hn : n ≤ g), weightSumAux (basisWeight i) n hn = if i.val < n then 1 else 0
  | 0, _ => by simp [weightSumAux]
  | n + 1, hn => by
    have he : (⟨n, hn⟩ : Fin g) = i ↔ n = i.val :=
      ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp only [weightSumAux, prefix_basis i n (by omega), basisWeight, he]
    split_ifs <;> omega

private theorem gcone {g : Nat} {δ : Weight g} (h : InGPosCone δ) :
    (∀ n hn, 0 ≤ weightSumAux δ n hn) ∧ weightSum δ % 2 = 0 := by
  induction h with
  | zero => simp [weightSum, prefix_zero]
  | @add δ α _ hr ih =>
    have root : (∀ n hn, 0 ≤ weightSumAux α n hn) ∧ weightSum α % 2 = 0 := by
      rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, _, rfl⟩
      · constructor
        · intro n hn
          rw [prefix_sub, prefix_basis, prefix_basis]
          split_ifs <;> omega
        · simp [weightSum, prefix_sub, prefix_basis, i.isLt, j.isLt]
      · constructor
        · intro n hn
          rw [prefix_add, prefix_basis, prefix_basis]
          split_ifs <;> omega
        · simp [weightSum, prefix_add, prefix_basis, i.isLt, j.isLt]
    constructor
    · intro n hn
      rw [prefix_add]
      exact Int.add_nonneg (ih.1 n hn) (root.1 n hn)
    · unfold weightSum at *
      rw [prefix_add]
      omega

private theorem opposite {g : Nat} {u v : Weight g}
    (hu : InGPosCone (subWeight u v)) (hv : InMPosCone (subWeight v u)) : u = v := by
  have h (n : Nat) (hn : n ≤ g) : weightSumAux u n hn = weightSumAux v n hn := by
    have ha := (gcone hu).1 n hn
    have hb := (gcone (m_to_g hv)).1 n hn
    rw [prefix_sub] at ha hb
    omega
  funext i
  have ha := h (i.val + 1) i.isLt
  have hb := h i.val (by omega)
  change weightSumAux u i.val _ + u i = weightSumAux v i.val _ + v i at ha
  omega

private theorem no_up {g : Nat} {k : Weight g} (V : GWeightModule g k)
    {α : Weight g} (h : IsLeviPosRoot α) : V.mult (addWeight k α) = 0 := by
  by_contra hn
  have hc := (gcone (V.support_le _ (Nat.pos_of_ne_zero hn))).1
  rcases h with ⟨i, j, hij, rfl⟩
  have hp := hc (i.val + 1) i.isLt
  have hj : ¬ j.val < i.val + 1 := by omega
  simp [prefix_sub, prefix_add, prefix_basis, hj] at hp

private theorem dual_ne {g : Nat} {k : Weight g} (hk : IsGDominant k)
    (h : k ≠ zeroWeight g) : dualWeight k ≠ k := by
  intro he
  apply h
  funext i
  have hi := congrFun he i
  have h1 := hk.2 i
  have h2 := hk.2 (revFin i)
  simp only [dualWeight] at hi
  change k i = 0
  omega

private theorem mem_le_sum {α : Type*} (f : α → Nat) {c : α} {cs : List α}
    (h : c ∈ cs) : f c ≤ (cs.map f).sum := by
  induction cs with
  | nil => simp at h
  | cons d ds ih =>
    simp only [List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h
      omega

private theorem constituent_support {g : Nat} {k : Weight g} {V : GWeightModule g k}
    (D : LeviDecomposition V) {c : MConstituent g} (hc : c ∈ D.constituents) :
    0 < V.mult c.hw := by
  have h := mem_le_sum (fun d : MConstituent g => d.mod.mult c.hw) hc
  rw [← D.sum_mult, c.mod.mult_highest] at h
  exact h

private theorem count_eq_mult {g : Nat} {k : Weight g} {V : GWeightModule g k}
    (D : LeviDecomposition V) (t : Weight g)
    (ht : ∀ c ∈ D.constituents, 0 < c.mod.mult t → c.hw = t) :
    constituentCount D.constituents t = V.mult t := by
  rw [D.sum_mult]
  generalize D.constituents = cs at *
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have htail := ih (fun d hd => ht d (List.mem_cons_of_mem _ hd))
    have hhead : (if weightEqb c.hw t then 1 else 0) = c.mod.mult t := by
      by_cases he : c.hw = t
      · have hb := (eqb_iff _ _).mpr he
        simp only [hb, if_true]
        rw [← he, c.mod.mult_highest]
      · have hb : weightEqb c.hw t ≠ true := fun h => he ((eqb_iff _ _).mp h)
        have hz : c.mod.mult t = 0 := by
          by_contra hn
          exact he (ht c (by simp) (Nat.pos_of_ne_zero hn))
        simp [hb, hz]
    simp only [constituentCount, List.map_cons, List.sum_cons, htail, hhead]

private theorem counts {g : Nat} {k : Weight g} {V : GWeightModule g k}
    (D : LeviDecomposition V) :
    constituentCount D.constituents k = 1 ∧
      constituentCount D.constituents (dualWeight k) = 1 := by
  constructor
  · rw [count_eq_mult D k, V.mult_highest]
    intro c hc hp
    exact (opposite (V.support_le _ (constituent_support D hc)) (c.mod.support_le _ hp)).symm
  · rw [count_eq_mult D (dualWeight k), gdual, V.mult_highest]
    intro c hc hp
    have hg := V.support_le (dualWeight c.hw) (by
      rw [gdual]
      exact constituent_support D hc)
    have hm := dual_mcone (c.mod.support_le _ hp)
    rw [dual_sub, dual_dual] at hm
    have he := congrArg dualWeight (opposite hg hm)
    simpa only [dual_dual] using he.symm

private theorem length_two {g : Nat} (cs : List (MConstituent g)) {u v : Weight g}
    (hne : u ≠ v) (hu : constituentCount cs u = 1) (hv : constituentCount cs v = 1) :
    2 ≤ cs.length := by
  cases cs with
  | nil => simp [constituentCount] at hu
  | cons c cs =>
    cases cs with
    | nil =>
      have h (t : Weight g) (ht : constituentCount [c] t = 1) : c.hw = t := by
        apply (eqb_iff _ _).mp
        by_contra hn
        simp [constituentCount, hn] at ht
      exact False.elim (hne ((h u hu).symm.trans (h v hv)))
    | cons d ds => simp

private theorem all_modules {g : Nat} {k : Weight g} (hk : IsGDominant k)
    (V : GWeightModule g k) (D : LeviDecomposition V) :
    constituentCount D.constituents k = 1 ∧
      constituentCount D.constituents (dualWeight k) = 1 ∧
      (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight k α) = 0) ∧
      (∀ α : Weight g, IsLeviPosRoot α → V.mult (addWeight (dualWeight k) α) = 0) ∧
      (∀ μ : Weight g, 0 < V.mult μ →
        -weightSum k ≤ weightSum μ ∧ weightSum μ ≤ weightSum k ∧
          (weightSum k - weightSum μ) % 2 = 0) ∧
      (∀ μ : Weight g, V.mult (negWeight μ) = V.mult μ) ∧
      (k ≠ zeroWeight g → dualWeight k ≠ k ∧ 2 ≤ D.constituents.length) := by
  obtain ⟨h1, h2⟩ := counts D
  refine ⟨h1, h2, fun _ => no_up V, ?_, ?_, gneg V, ?_⟩
  · intro α hr
    rw [← gdual V (addWeight (dualWeight k) α), dual_add, dual_dual]
    exact no_up V (dual_levi hr)
  · intro μ h
    obtain ⟨hp, he⟩ := gcone (V.support_le μ h)
    have hneg : 0 < V.mult (negWeight μ) := by rwa [gneg]
    have hn := (gcone (V.support_le _ hneg)).1 g (Nat.le_refl g)
    specialize hp g (Nat.le_refl g)
    rw [prefix_sub, prefix_neg] at hn
    rw [prefix_sub] at hp
    unfold weightSum at he ⊢
    rw [prefix_sub] at he
    exact ⟨by omega, by omega, he⟩
  · intro h
    exact ⟨dual_ne hk h, length_two _ (dual_ne hk h).symm h1 h2⟩

private def PosBasis {g : Nat} (u : Weight g) : Prop := ∃ i, u = basisWeight i

private def NegBasis {g : Nat} (u : Weight g) : Prop := ∃ i, u = negWeight (basisWeight i)

private theorem basis_disjoint {g : Nat} {u : Weight g} (hp : PosBasis u) (hn : NegBasis u) :
    False := by
  rcases hp with ⟨i, rfl⟩
  rcases hn with ⟨j, h⟩
  have he := congrFun h i
  simp only [basisWeight, negWeight] at he
  split_ifs at he <;> omega

private theorem basis_image {g : Nat} (w : WeylCg g) (i : Fin g) :
    weylAct w (basisWeight i) = basisWeight (w.perm i) ∨
      weylAct w (basisWeight i) = negWeight (basisWeight (w.perm i)) := by
  have he (x : Fin g) : w.invPerm x = i ↔ x = w.perm i :=
    ⟨fun h => by rw [← h, w.right_inv], fun h => by rw [h, w.left_inv]⟩
  cases hs : w.signs (w.perm i)
  · right
    funext x
    by_cases hx : x = w.perm i
    · subst x
      simp [weylAct, basisWeight, negWeight, w.left_inv, hs]
    · simp [weylAct, basisWeight, negWeight, he, hx]
  · left
    funext x
    by_cases hx : x = w.perm i
    · subst x
      simp [weylAct, basisWeight, w.left_inv, hs]
    · simp [weylAct, basisWeight, he, hx]

private theorem act_neg {g : Nat} (w : WeylCg g) (u : Weight g) :
    weylAct w (negWeight u) = negWeight (weylAct w u) := by
  funext i
  cases hs : w.signs i <;> simp [weylAct, negWeight, hs]

private theorem signed_basis_image {g : Nat} (w : WeylCg g) {u : Weight g} :
    PosBasis u ∨ NegBasis u → PosBasis (weylAct w u) ∨ NegBasis (weylAct w u) := by
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rcases basis_image w i with h | h
    · exact Or.inl ⟨w.perm i, h⟩
    · exact Or.inr ⟨w.perm i, h⟩
  · rw [act_neg]
    rcases basis_image w i with h | h
    · exact Or.inr ⟨w.perm i, congrArg negWeight h⟩
    · refine Or.inl ⟨w.perm i, ?_⟩
      rw [h]
      funext x
      simp [negWeight]

private def inv {g : Nat} (w : WeylCg g) : WeylCg g :=
  ⟨fun i => w.signs (w.perm i), w.invPerm, w.perm, w.right_inv, w.left_inv⟩

private theorem inv_act {g : Nat} (w : WeylCg g) (u : Weight g) :
    weylAct (inv w) (weylAct w u) = u := by
  funext i
  cases hs : w.signs (w.perm i) <;> simp [weylAct, inv, w.left_inv, hs]

private noncomputable def indicator (P : Prop) : Nat := by
  classical
  exact if P then 1 else 0

private theorem indicator_pos (P : Prop) : 0 < indicator P ↔ P := by
  classical
  by_cases h : P <;> simp [indicator, h]

private theorem basis_dom {g : Nat} (z : Fin g) (hz : z.val = 0) :
    IsGDominant (basisWeight z) := by
  constructor
  · intro i j hij
    have hj : j ≠ z := by
      intro he
      rw [he, hz] at hij
      omega
    simp [basisWeight, hj]
    split_ifs <;> omega
  · intro i
    unfold basisWeight
    split_ifs <;> omega

private theorem basis_diff {g : Nat} (i j : Fin g) (h : i.val ≤ j.val) :
    InMPosCone (subWeight (basisWeight i) (basisWeight j)) := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact mroot ⟨i, j, h, rfl⟩
  · have he : i = j := Fin.ext h
    rw [he, sub_self]
    exact InMPosCone.zero

private theorem dual_basis {g : Nat} (i : Fin g) :
    dualWeight (basisWeight i) = negWeight (basisWeight (revFin i)) := by
  funext x
  simp only [dualWeight, negWeight, basisWeight, rev_eq x i]

private noncomputable def stdG {g : Nat} (z : Fin g) (hz : z.val = 0) :
    GWeightModule g (basisWeight z) where
  mult u := indicator (PosBasis u ∨ NegBasis u)
  mult_highest := by
    have h : PosBasis (basisWeight z) ∨ NegBasis (basisWeight z) := Or.inl ⟨z, rfl⟩
    simp [indicator, h]
  support_le := by
    intro u hu
    rcases (indicator_pos _).mp hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact m_to_g (basis_diff z i (by omega))
    · have he : subWeight (basisWeight z) (negWeight (basisWeight i)) =
          addWeight (basisWeight z) (basisWeight i) := by
        funext x
        simp [subWeight, negWeight, addWeight]
      rw [he]
      exact groot (Or.inr ⟨z, i, by omega, rfl⟩)
  weyl_inv := by
    intro w u
    congr 1
    apply propext
    exact ⟨fun h => inv_act w u ▸ signed_basis_image (inv w) h, signed_basis_image w⟩

private noncomputable def stdPos {g : Nat} (z : Fin g) (hz : z.val = 0) :
    MConstituent g where
  hw := basisWeight z
  dom := (basis_dom z hz).1
  mod :=
    { mult := fun u => indicator (PosBasis u)
      mult_highest := by
        have h : PosBasis (basisWeight z) := ⟨z, rfl⟩
        simp [indicator, h]
      support_le := by
        intro u hu
        rcases (indicator_pos _).mp hu with ⟨i, rfl⟩
        exact basis_diff z i (by omega) }

private noncomputable def stdNeg {g : Nat} (z : Fin g) (hz : z.val = 0) :
    MConstituent g where
  hw := dualWeight (basisWeight z)
  dom := dual_dom (basis_dom z hz).1
  mod :=
    { mult := fun u => indicator (NegBasis u)
      mult_highest := by
        have h : NegBasis (dualWeight (basisWeight z)) := ⟨revFin z, dual_basis z⟩
        simp [indicator, h]
      support_le := by
        intro u hu
        rcases (indicator_pos _).mp hu with ⟨i, rfl⟩
        have he : subWeight (dualWeight (basisWeight z)) (negWeight (basisWeight i)) =
            subWeight (basisWeight i) (basisWeight (revFin z)) := by
          rw [dual_basis]
          funext x
          simp only [subWeight, negWeight]
          omega
        have hi := i.isLt
        rw [he]
        apply basis_diff
        simp only [revFin, hz]
        omega }

private noncomputable def stdDecomp {g : Nat} (z : Fin g) (hz : z.val = 0) :
    LeviDecomposition (stdG z hz) where
  constituents := [stdPos z hz, stdNeg z hz]
  sum_mult := by
    intro u
    change indicator (PosBasis u ∨ NegBasis u) = indicator (PosBasis u) + (indicator (NegBasis u) + 0)
    by_cases hp : PosBasis u <;> by_cases hn : NegBasis u
    · exact (basis_disjoint hp hn).elim
    all_goals simp [indicator, hp, hn]

end OMA.Mo344744Helper

open OMA.S_mo_344744 OMA.Mo344744Helper

theorem OMA.solution : type_of% @OMA.S_mo_344744.main := by
  constructor
  · intro g k hk
    exact ⟨hk.1, dual_dom hk.1, rel_roots k, all_modules hk⟩
  · intro g hg
    let z : Fin g := ⟨0, hg⟩
    have hz : z.val = 0 := rfl
    obtain ⟨h1, h2⟩ := counts (stdDecomp z hz)
    exact ⟨basis_dom z hz, stdG z hz, stdDecomp z hz, rfl, h1, h2⟩

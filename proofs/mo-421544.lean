import OMAStatements.S_mo_421544
import Mathlib.Tactic.Ring

namespace OMA.Sol_mo_421544

open OMA.S_mo_421544

private theorem tri_succ (k : Nat) :
    (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + k + 1 := by
  have h : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h]
  omega

private def unpairStep (p : Nat × Nat) : Nat × Nat :=
  match p.1 with
  | 0 => (p.2 + 1, 0)
  | m + 1 => (m, p.2 + 1)

private theorem pair_step (p : Nat × Nat) :
    cantorPair (unpairStep p).1 (unpairStep p).2 = cantorPair p.1 p.2 + 1 := by
  obtain ⟨m, n⟩ := p
  cases m with
  | zero =>
    simpa [unpairStep, cantorPair] using tri_succ n
  | succ m =>
    change
      (m + (n + 1)) * (m + (n + 1) + 1) / 2 + (n + 1) =
        (m + 1 + n) * (m + 1 + n + 1) / 2 + n + 1
    rw [show m + (n + 1) = m + 1 + n by omega]
    omega

private theorem pair_unpair (z : Nat) :
    cantorPair (cantorUnpair z).1 (cantorUnpair z).2 = z := by
  induction z with
  | zero => rfl
  | succ z ih =>
    change cantorPair (unpairStep (cantorUnpair z)).1 (unpairStep (cantorUnpair z)).2 = z + 1
    rw [pair_step, ih]

private theorem pair_lt_of_sum_lt {a b c d : Nat} (h : a + b < c + d) :
    cantorPair a b < cantorPair c d := by
  have h₁ : cantorPair a b < (a + b + 1) * (a + b + 2) / 2 := by
    rw [tri_succ]
    unfold cantorPair
    omega
  have h₂ : (a + b + 1) * (a + b + 2) / 2 ≤ (c + d) * (c + d + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))
  unfold cantorPair at ⊢
  exact Nat.lt_of_lt_of_le h₁ (Nat.le_trans h₂ (Nat.le_add_right _ _))

private theorem pair_inj {a b c d : Nat} (h : cantorPair a b = cantorPair c d) :
    a = c ∧ b = d := by
  have hs : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · exact (Nat.ne_of_lt (pair_lt_of_sum_lt hlt) h).elim
    · exact heq
    · exact (Nat.ne_of_lt (pair_lt_of_sum_lt hgt) h.symm).elim
  simp only [cantorPair, hs] at h
  exact ⟨by omega, by omega⟩

private theorem unpair_pair (m n : Nat) : cantorUnpair (cantorPair m n) = (m, n) := by
  obtain ⟨hm, hn⟩ := pair_inj (pair_unpair (cantorPair m n))
  exact Prod.ext hm hn

private theorem sat_subst (M : Type) (E : M → M → Prop)
    (φ : SetFormula) (σ : Nat → Nat) (ρ : Nat → M) :
    Sat M E (substVar φ σ) ρ ↔ Sat M E φ (fun i => ρ (σ i)) := by
  induction φ generalizing σ ρ with
  | mem i j => rfl
  | eq i j => rfl
  | neg φ ih => simp only [substVar, Sat, ih]
  | imp φ ψ ihφ ihψ => simp only [substVar, Sat, ihφ, ihψ]
  | ex φ ih =>
    simp only [substVar, Sat]
    apply exists_congr
    intro a
    rw [ih]
    apply Iff.of_eq
    apply congrArg (Sat M E φ)
    funext i
    cases i <;> rfl

private theorem sat_rename {M : Type} {E : M → M → Prop}
    (φ : SetFormula) (σ : Nat → Nat) (ρ τ : Nat → M)
    (h : ∀ i, ρ (σ i) = τ i) :
    Sat M E (substVar φ σ) ρ ↔ Sat M E φ τ :=
  (sat_subst M E φ σ ρ).trans (Iff.of_eq (congrArg (Sat M E φ) (funext h)))

private theorem sat_diag {M : Type} {E : M → M → Prop}
    (φ : SetFormula) (x : M) (params : Nat → M) :
    Sat M E (diagFormula φ) (envCons x params) ↔
      ¬ Sat M E φ (envCons x (envCons x params)) := by
  simp only [diagFormula, Sat]
  apply not_congr
  apply sat_rename
  rintro (_ | _ | i) <;> rfl

private theorem diag_refutes_gap (M : Type) (E : M → M → Prop) (natEmb : Nat → M)
    (φ : SetFormula) (params : Nat → M)
    (henum : ∀ a : M, ∃ n : Nat, ∀ m : Nat,
      realOfElem E natEmb a m ↔
        Sat M E φ (envCons (natEmb n) (envCons (natEmb m) params))) :
    IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula φ) (envCons (natEmb n) params)) ∧
    (∀ a : M, ¬ ∀ n : Nat,
      Sat M E (diagFormula φ) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n) ∧
    ¬ IsGapOrdinal M E natEmb := by
  have hdef : IsDefinableReal M E natEmb
      (fun n => Sat M E (diagFormula φ) (envCons (natEmb n) params)) :=
    ⟨diagFormula φ, params, fun _ => Iff.rfl⟩
  have hnot (a : M) : ¬ ∀ n : Nat,
      Sat M E (diagFormula φ) (envCons (natEmb n) params) ↔
        realOfElem E natEmb a n := by
    intro hrep
    obtain ⟨n, hn⟩ := henum a
    have h := (sat_diag φ (natEmb n) params).symm.trans ((hrep n).trans (hn n))
    have hneg : ¬ Sat M E φ (envCons (natEmb n) (envCons (natEmb n) params)) :=
      fun hp => (h.mpr hp) hp
    exact hneg (h.mp hneg)
  refine ⟨hdef, hnot, ?_⟩
  intro hgap
  obtain ⟨a, ha⟩ := hgap _ hdef
  exact hnot a ha

private def fAnd (φ ψ : SetFormula) : SetFormula :=
  .neg (.imp φ (.neg ψ))

private theorem sat_and {M : Type} {E : M → M → Prop} (φ ψ : SetFormula) (ρ : Nat → M) :
    Sat M E (fAnd φ ψ) ρ ↔ Sat M E φ ρ ∧ Sat M E ψ ρ := by
  simp only [fAnd, Sat]
  constructor
  · intro h
    exact ⟨Classical.byContradiction (fun hφ => h (fun h' => (hφ h').elim)),
      Classical.byContradiction (fun hψ => h (fun _ => hψ))⟩
  · rintro ⟨hφ, hψ⟩ h
    exact h hφ hψ

private def natTest (φ : SetFormula) (j : Nat) : SetFormula :=
  substVar φ (envCons j (fun i => i + 4))

private def codeTest (φ : SetFormula) (j : Nat) : SetFormula :=
  substVar φ (envCons 1 (envCons 0 (envCons j (fun i => i + 4))))

private def enumeration (L : ConstructibleLevel) (tree : SetFormula) : SetFormula :=
  .ex (.ex (fAnd (natTest L.natPred 1) (fAnd (natTest L.natPred 0)
    (fAnd (codeTest L.pairForm 2) (codeTest tree 3)))))

private theorem sat_enumeration (L : ConstructibleLevel) (tree : SetFormula) (n m : Nat) :
    Sat L.M L.E (enumeration L tree) (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)) ↔
      ∃ k e : Nat, cantorPair k e = n ∧
        Sat L.M L.E tree
          (envCons (L.natEmb k) (envCons (L.natEmb e) (envCons (L.natEmb m) L.baseParams))) := by
  simp only [enumeration, Sat, sat_and]
  let ρ (x y : L.M) :=
    envCons y (envCons x (envCons (L.natEmb n) (envCons (L.natEmb m) L.baseParams)))
  have hk (x y : L.M) : Sat L.M L.E (natTest L.natPred 1) (ρ x y) ↔
      ∃ k : Nat, x = L.natEmb k :=
    (sat_rename _ _ _ _ (by rintro (_ | i) <;> rfl)).trans (L.natPred_spec x)
  have he (x y : L.M) : Sat L.M L.E (natTest L.natPred 0) (ρ x y) ↔
      ∃ e : Nat, y = L.natEmb e :=
    (sat_rename _ _ _ _ (by rintro (_ | i) <;> rfl)).trans (L.natPred_spec y)
  have hp (k e : Nat) : Sat L.M L.E (codeTest L.pairForm 2) (ρ (L.natEmb k) (L.natEmb e)) ↔
      cantorPair k e = n :=
    (sat_rename _ _ _ _ (by rintro (_ | _ | _ | i) <;> rfl)).trans (L.pairForm_spec k e n)
  have ht (x y : L.M) : Sat L.M L.E (codeTest tree 3) (ρ x y) ↔
      Sat L.M L.E tree (envCons x (envCons y (envCons (L.natEmb m) L.baseParams))) :=
    sat_rename _ _ _ _ (by rintro (_ | _ | _ | i) <;> rfl)
  constructor
  · rintro ⟨x, y, hx, hy, hpair, htree⟩
    obtain ⟨k, rfl⟩ := (hk x y).mp hx
    obtain ⟨e, rfl⟩ := (he (L.natEmb k) y).mp hy
    exact ⟨k, e, (hp k e).mp hpair, (ht _ _).mp htree⟩
  · rintro ⟨k, e, hpair, htree⟩
    exact ⟨L.natEmb k, L.natEmb e, (hk _ _).mpr ⟨k, rfl⟩,
      (he _ _).mpr ⟨e, rfl⟩, (hp k e).mpr hpair, (ht _ _).mpr htree⟩

private theorem gap_forbids_embedding (L : ConstructibleLevel)
    (hgap : IsGapOrdinal L.M L.E L.natEmb)
    (x : L.M) (hwo : IsRealWellOrder (realOfElem L.E L.natEmb x))
    (emb : StageOrderEmbedding L.Stage L.stageLt (realOfElem L.E L.natEmb x)) : False := by
  obtain ⟨tree, htree⟩ := L.treeCoding x hwo emb
  apply (diag_refutes_gap L.M L.E L.natEmb (enumeration L tree) L.baseParams ?_).2.2 hgap
  intro a
  obtain ⟨e, he⟩ := htree a
  let k := emb.toFun (L.stageOf a)
  refine ⟨cantorPair k e, fun m => ?_⟩
  rw [sat_enumeration]
  constructor
  · intro ha
    exact ⟨k, e, rfl, (he m).mp ha⟩
  · rintro ⟨k', e', hpair, ht⟩
    obtain ⟨rfl, rfl⟩ := pair_inj hpair
    exact (he m).mpr ht

private theorem concrete_witness :
    ∃ (M : Type) (E : M → M → Prop) (natEmb : Nat → M) (xω : M),
      IsRealWellOrder (realOfElem E natEmb xω) ∧
      Nonempty (StageOrderEmbedding Nat (fun a b => a < b) (realOfElem E natEmb xω)) ∧
      ¬ IsGapOrdinal M E natEmb := by
  let E : Option Nat → Option Nat → Prop := fun u v =>
    match u, v with
    | some n, none => (cantorUnpair n).1 < (cantorUnpair n).2
    | _, _ => False
  have hr (m n : Nat) : relOfReal (realOfElem E Option.some none) m n ↔ m < n := by
    change (cantorUnpair (cantorPair m n)).1 < (cantorUnpair (cantorPair m n)).2 ↔ m < n
    rw [unpair_pair]
  refine ⟨Option Nat, E, Option.some, none, ?_, ?_, ?_⟩
  · refine ⟨fun m hm => Nat.lt_irrefl m ((hr m m).mp hm), ?_, ?_, ?_⟩
    · intro a b c hab hbc
      exact (hr a c).mpr (Nat.lt_trans ((hr a b).mp hab) ((hr b c).mp hbc))
    · intro a b _ _
      rw [hr, hr]
      exact Nat.lt_trichotomy a b
    · exact Subrelation.wf (fun h => (hr _ _).mp h) Nat.lt_wfRel.wf
  · exact ⟨⟨id, fun s => ⟨s + 1, Or.inl ((hr s (s + 1)).mpr (Nat.lt_succ_self s))⟩,
      fun s t h => (hr s t).mpr h⟩⟩
  · intro hgap
    have hdef : IsDefinableReal (Option Nat) E Option.some (fun _ => True) :=
      ⟨.eq 0 0, fun _ => none, fun _ => by simp [Sat]⟩
    obtain ⟨a, ha⟩ := hgap _ hdef
    have hzero := (ha 0).mp trivial
    cases a with
    | none => exact Nat.lt_irrefl 0 hzero
    | some k => exact hzero

end OMA.Sol_mo_421544

theorem OMA.solution : type_of% @OMA.S_mo_421544.main :=
  ⟨⟨OMA.Sol_mo_421544.unpair_pair, OMA.Sol_mo_421544.pair_unpair⟩,
    OMA.Sol_mo_421544.sat_subst,
    OMA.Sol_mo_421544.diag_refutes_gap,
    OMA.Sol_mo_421544.gap_forbids_embedding,
    OMA.Sol_mo_421544.concrete_witness⟩

import OMAStatements.S_mo_156150
import Mathlib

namespace RibbonProof

open OMA.S_mo_156150

local instance asGroup (G : Grp) : Group G.Carrier where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

variable (G : Grp) {m : ℕ}

private lemma eval_append (ρ : Fin m → G.Carrier) (v w : Word m) :
    evalWord G ρ (v ++ w) = evalWord G ρ v * evalWord G ρ w := by
  induction v with
  | nil => exact (G.one_mul _).symm
  | cons p v ih =>
    rcases p with ⟨i, b⟩
    cases b <;> simp only [List.cons_append, evalWord, ih] <;> exact (G.mul_assoc _ _ _).symm

private lemma eval_inv (ρ : Fin m → G.Carrier) (w : Word m) :
    evalWord G ρ (invertWord w) = (evalWord G ρ w)⁻¹ := by
  have hm : G.mul = (· * ·) := rfl
  have hi : G.inv = (·⁻¹) := rfl
  have ho : G.one = (1 : G.Carrier) := rfl
  induction w with
  | nil => simp [invertWord, evalWord, ho]
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    cases b <;> simp [invertWord, eval_append, evalWord, ih, hm, hi, ho]

private lemma eval_lift (σ : Fin (m + 1) → G.Carrier) (w : Word m) :
    evalWord G σ (w.map fun p => (p.1.castSucc, p.2)) =
      evalWord G (fun i => σ i.castSucc) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i, b⟩
    cases b <;> simp only [List.map_cons, evalWord, ih]

private abbrev Reps (P : RibbonPres) := {ρ // IsRibbonRep P G ρ}

private def value (ρ : Fin m → G.Carrier) (a : Fin m) (w : Word m) :=
  evalWord G ρ w * ρ a * (evalWord G ρ w)⁻¹

private lemma stab_iff (P : RibbonPres) (a : Fin (P.numDisks + 1))
    (w : Word (P.numDisks + 1)) (σ : Fin (P.numDisks + 1 + 1) → G.Carrier) :
    IsRibbonRep (stabilize P a w) G σ ↔
      value G (fun i => σ i.castSucc) a w = σ (Fin.last _) ∧
      IsRibbonRep P G (fun i => σ i.castSucc) := by
  unfold stabilize
  simp only [IsRibbonRep, List.forall_mem_cons, List.forall_mem_map, eval_lift]
  rfl

private def stabEquiv (P : RibbonPres) (a : Fin (P.numDisks + 1))
    (w : Word (P.numDisks + 1)) : Reps G P ≃ Reps G (stabilize P a w) where
  toFun x := ⟨Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier) x.val (value G x.val a w), by
    apply (stab_iff G P a w _).2
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, eq_self_iff_true, true_and] using x.property⟩
  invFun y := ⟨fun i => y.val i.castSucc, ((stab_iff G P a w _).1 y.property).2⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact Fin.snoc_castSucc (α := fun _ => G.Carrier) _ _ _
  right_inv y := by
    apply Subtype.ext
    change Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier) (fun i => y.val i.castSucc)
      (value G (fun i => y.val i.castSucc) a w) = y.val
    exact (congrArg (Fin.snoc (n := P.numDisks + 1) (α := fun _ => G.Carrier)
      (fun i => y.val i.castSucc)) ((stab_iff G P a w _).1 y.property).1).trans
      (Fin.snoc_init_self (α := fun _ => G.Carrier) y.val)

private lemma rep_iff (P : RibbonPres) (ρ : Fin (P.numDisks + 1) → G.Carrier) :
    IsRibbonRep P G ρ ↔ ∀ b ∈ P.bands, value G ρ b.src b.conj = ρ b.dst := Iff.rfl

private lemma reverse_eq (ρ : Fin m → G.Carrier) (b : BandRel m) :
    value G ρ (invertBand b).src (invertBand b).conj = ρ (invertBand b).dst ↔
      value G ρ b.src b.conj = ρ b.dst := by
  simp only [invertBand, value, eval_inv, inv_inv]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, inv_mul_eq_iff_eq_mul]
  exact eq_comm

private lemma slide_eq (ρ : Fin m → G.Carrier) (b : BandRel m) :
    value G ρ b.src (b.conj ++ [(b.src, true)]) = value G ρ b.src b.conj := by
  unfold value
  rw [eval_append, evalWord, evalWord, G.mul_one, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel_right]

private lemma stable (P Q : RibbonPres) (h : StableEquiv P Q) :
    Nonempty (Reps G P ≃ Reps G Q) := by
  induction h with
  | refl P => exact ⟨Equiv.refl _⟩
  | symm _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ ih jk => exact ⟨ih.some.trans jk.some⟩
  | stab P a w => exact ⟨stabEquiv G P a w⟩
  | invBand P pre post b hb =>
    refine ⟨Equiv.subtypeEquivRight fun ρ => ?_⟩
    simp only [rep_iff, hb, List.forall_mem_append, List.forall_mem_cons, reverse_eq]
  | swapBands P pre post b c hb =>
    refine ⟨Equiv.subtypeEquivRight fun ρ => ?_⟩
    simp only [rep_iff, hb, List.forall_mem_append, List.forall_mem_cons]
    exact and_congr_right fun _ => and_left_comm
  | selfSlide P pre post b hb =>
    refine ⟨Equiv.subtypeEquivRight fun ρ => ?_⟩
    simp only [rep_iff, hb, List.forall_mem_append, List.forall_mem_cons, slide_eq]

private lemma bij {P Q : RibbonPres} (e : Reps G P ≃ Reps G Q) : RepBijection P Q G :=
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply⟩

private lemma comm_value (hc : ∀ x y, G.mul x y = G.mul y x)
    (ρ : Fin m → G.Carrier) (a : Fin m) (w : Word m) : value G ρ a w = ρ a := by
  change G.mul (G.mul _ _) (G.inv _) = _
  rw [hc (evalWord G ρ w) (ρ a), G.mul_assoc, G.mul_right_inv, G.mul_one]

private lemma connected (P : RibbonPres) (hp : IsConnectedRibbon P)
    (H : Grp) (hc : ∀ x y, H.mul x y = H.mul y x)
    (ρ : Fin (P.numDisks + 1) → H.Carrier) (hr : IsRibbonRep P H ρ)
    (i : Fin (P.numDisks + 1)) : ρ i = ρ ⟨0, Nat.zero_lt_succ _⟩ := by
  have edge : ∀ b ∈ P.bands, ρ b.src = ρ b.dst := by
    simpa only [comm_value H hc] using (rep_iff H P ρ).mp hr
  have reach : ∀ {j k}, BandReach P j k → ρ j = ρ k := by
    intro j k h
    induction h with
    | refl => rfl
    | step_fwd hb _ ih => exact (edge _ hb).trans ih
    | step_bwd hb _ ih => exact (edge _ hb).symm.trans ih
  exact (reach (hp.2 i)).symm

private abbrev pair (w : Word 2) : RibbonPres := ⟨1, [⟨0, 1, w⟩]⟩

private lemma pair_connected (w : Word 2) : IsConnectedRibbon (pair w) := by
  refine ⟨rfl, ?_⟩
  change ∀ i : Fin 2, BandReach (pair w) 0 i
  intro i
  fin_cases i
  · exact BandReach.refl _
  · exact BandReach.step_fwd (P := pair w) (b := ⟨0, 1, w⟩)
      (List.Mem.head _) (BandReach.refl _)

private lemma pair_iff (w : Word 2) (ρ : Fin 2 → G.Carrier) :
    IsRibbonRep (pair w) G ρ ↔ value G ρ 0 w = ρ 1 := by
  rw [rep_iff]
  simp [pair]

private def braid : Word 2 := [(0, true), (1, true)]

private lemma abelian (H : Grp) (hc : ∀ x y, H.mul x y = H.mul y x) :
    RepBijection (pair []) (pair braid) H := by
  apply bij
  refine Equiv.subtypeEquivRight fun ρ => ?_
  rw [pair_iff, pair_iff, comm_value H hc, comm_value H hc]

private lemma trivial_eq (x : Reps G (pair [])) : x.val 0 = x.val 1 := by
  have hx := (pair_iff G [] x.val).mp x.property
  have ho : G.one = (1 : G.Carrier) := rfl
  simpa only [value, evalWord, ho, one_mul, inv_one, mul_one] using hx

private def constant (g : G.Carrier) : Reps G (pair braid) :=
  ⟨fun _ => g, by
    rw [pair_iff]
    have hm : G.mul = (· * ·) := rfl
    simp only [value, braid, evalWord, G.mul_one, hm]
    rw [mul_inv_eq_iff_eq_mul, mul_assoc]⟩

private def perms : Grp where
  Carrier := Equiv.Perm (Fin 3)
  one := 1
  mul := (· * ·)
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_left_inv := inv_mul_cancel
  mul_right_inv := mul_inv_cancel

private def coloring : Fin 2 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, Equiv.swap 1 2]

private def extra : Reps perms (pair braid) :=
  ⟨coloring, by
    refine (pair_iff perms braid coloring).mpr ?_
    apply Equiv.ext
    intro i
    fin_cases i <;> rfl⟩

private lemma separated : ¬ StableEquiv (pair []) (pair braid) := by
  intro h
  obtain ⟨e⟩ := stable perms _ _ h
  let f : Reps perms (pair braid) → perms.Carrier := fun y => (e.symm y).val 0
  have hf : Function.Injective f := by
    intro x y he
    change (e.symm x).val 0 = (e.symm y).val 0 at he
    apply e.symm.injective
    apply Subtype.ext
    change (e.symm x).val = (e.symm y).val
    funext i
    change Fin 2 at i
    fin_cases i
    · exact he
    · exact (trivial_eq perms (e.symm x)).symm.trans (he.trans (trivial_eq perms (e.symm y)))
  have hi : Function.Injective (constant perms) := by
    intro a b hab
    exact congrArg (fun r : Reps perms (pair braid) => r.val 0) hab
  letI : Finite perms.Carrier := inferInstanceAs (Finite (Equiv.Perm (Fin 3)))
  obtain ⟨g, hg⟩ := Finite.surjective_of_injective (hf.comp hi) (f extra)
  have he : constant perms g = extra := hf hg
  have hc : coloring 0 = coloring 1 := by
    change extra.val 0 = extra.val 1
    rw [← he]
    rfl
  have bad : (1 : Fin 3) = 0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) hc
  exact one_ne_zero bad

end RibbonProof

open RibbonProof in
theorem OMA.solution : type_of% @OMA.S_mo_156150.main := by
  refine ⟨fun P Q h G => bij G (stable G P Q h).some, connected, ?_⟩
  exact ⟨pair [], pair braid, rfl, rfl, pair_connected _, pair_connected _, abelian, separated⟩

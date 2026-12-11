import OMAStatements.S_mo_195987
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Abel

namespace OMA.S_mo_195987.Helpers

open OMA.S_mo_195987

private lemma part1 {X Y : Type} (f : X → Y) (s : Y → X) (hsec : ∀ y, f (s y) = y) :
    (∀ y : Y, fiberSPProj (fiberSPZero f s hsec y) = y) ∧
    (∀ (y : Y) (n : ℕ),
      Quot.mk (FiberSPRel f s hsec) ⟨y, n, fun _ => ⟨s y, hsec y⟩⟩ =
        fiberSPZero f s hsec y) ∧
    (∀ (M : Y → Type) [∀ y, AddCommMonoid (M y)]
        (φ : ∀ y : Y, Fiber f y → M y),
      (∀ y : Y, φ y ⟨s y, hsec y⟩ = 0) →
      ∃! Φ : FiberSP f s hsec → Σ y : Y, M y,
        (∀ (y : Y) (n : ℕ) (v : Fin n → Fiber f y),
          Φ (Quot.mk _ ⟨y, n, v⟩) = ⟨y, ∑ i : Fin n, φ y (v i)⟩) ∧
        (∀ y : Y, Φ (fiberSPZero f s hsec y) = ⟨y, 0⟩) ∧
        (∀ (y : Y) (x : Fiber f y), Φ (fiberSPSingle f s hsec y x) = ⟨y, φ y x⟩)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro y n
    induction n with
    | zero =>
      have h : (fun _ : Fin 0 => (⟨s y, hsec y⟩ : Fiber f y)) = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      rw [h]
      rfl
    | succ n ih =>
      have h : (fun _ : Fin (n + 1) => (⟨s y, hsec y⟩ : Fiber f y)) =
          Fin.snoc (fun _ : Fin n => ⟨s y, hsec y⟩) ⟨s y, hsec y⟩ := by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      rw [h, ← Quot.sound (FiberSPRel.snoc_base y n _), ih]
  · intro M _ φ hφ
    let Φ : FiberSP f s hsec → Σ y : Y, M y :=
      Quot.lift (fun p => ⟨p.1, ∑ i : Fin p.2.1, φ p.1 (p.2.2 i)⟩) (by
        intro a b h
        cases h with
        | perm y n v σ =>
          dsimp
          congr 1
          exact Equiv.sum_comp σ (fun i => φ y (v i))
        | snoc_base y n v =>
          dsimp
          congr 1
          rw [Fin.sum_univ_castSucc]
          simp [hφ y])
    refine ⟨Φ, ⟨fun _ _ _ => rfl, ?_, ?_⟩, ?_⟩
    · intro y
      change (⟨y, ∑ i : Fin 0, φ y (Fin.elim0 i)⟩ : Σ y, M y) = ⟨y, 0⟩
      simp
    · intro y x
      change (⟨y, ∑ _ : Fin 1, φ y x⟩ : Σ y, M y) = ⟨y, φ y x⟩
      rw [Fin.sum_univ_one]
    · intro Φ' hΦ'
      funext z
      refine Quot.inductionOn z ?_
      rintro ⟨y, n, v⟩
      exact hΦ'.1 y n v

private lemma part2 (F : Type) :
    ∃ deg : FiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) → ℕ,
      deg (fiberSPZero (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) ()) = 0 ∧
      (∀ (n : ℕ) (v : Fin n → Fiber (disjointBaseProj F) ()),
        deg (Quot.mk _ ⟨(), n, v⟩) =
          ∑ i : Fin n, match (v i).1 with | none => 0 | some _ => 1) ∧
      (∀ (n : ℕ) (v w : Fin n → Fiber (disjointBaseProj F) ()),
        (∀ i : Fin n, (v i).1 = none ↔ (w i).1 = none) →
        deg (Quot.mk _ ⟨(), n, v⟩) = deg (Quot.mk _ ⟨(), n, w⟩)) ∧
      (Nonempty F → ∀ k : ℕ, ∃ z, deg z = k) := by
  let optionWeight : Option F → ℕ
    | none => 0
    | some _ => 1
  let weight (y : Unit) (x : Fiber (disjointBaseProj F) y) : ℕ := optionWeight x.1
  obtain ⟨Φ, hΦ, _⟩ :=
    (part1 (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl)).2.2
      (fun _ => ℕ) weight (fun _ => rfl)
  let deg : FiberSP (disjointBaseProj F) (disjointBaseSec F) (fun _ => rfl) → ℕ :=
    fun z => (Φ z).2
  have heval (n : ℕ) (v : Fin n → Fiber (disjointBaseProj F) ()) :
      deg (Quot.mk _ ⟨(), n, v⟩) = ∑ i, weight () (v i) :=
    congrArg (fun p : Σ _ : Unit, ℕ => p.2) (hΦ.1 () n v)
  refine ⟨deg, congrArg (fun p : Σ _ : Unit, ℕ => p.2) (hΦ.2.1 ()), heval, ?_, ?_⟩
  · intro n v w hvw
    rw [heval, heval]
    refine Finset.sum_congr rfl fun i _ => ?_
    have aux (a b : Option F) (h : a = none ↔ b = none) :
        optionWeight a = optionWeight b := by
      cases a <;> cases b <;> simp [optionWeight] at h ⊢
    exact aux _ _ (hvw i)
  · rintro ⟨f₀⟩ k
    refine ⟨Quot.mk _ ⟨(), k, fun _ => ⟨some f₀, rfl⟩⟩, ?_⟩
    rw [heval]
    simp [weight, optionWeight]

private lemma heap_left_id {H : Type} (Z : ZerolessAbGroup H) (y a : H) :
    Z.tern y y a = a :=
  (Z.tern_comm y y a).trans (Z.tern_right_id a y)

private lemma heap_inv {H : Type} (Z : ZerolessAbGroup H) (y a : H) :
    Z.tern a y (Z.tern y a y) = y := by
  rw [← Z.tern_assoc, Z.tern_right_id, Z.tern_comm, Z.tern_right_id]

private lemma part3a {H : Type} (Z : ZerolessAbGroup H) :
    (∀ y : H,
      (∀ a b c : H, Z.tern (Z.tern a y b) y c = Z.tern a y (Z.tern b y c)) ∧
      (∀ a b : H, Z.tern a y b = Z.tern b y a) ∧
      (∀ a : H, Z.tern a y y = a ∧ Z.tern y y a = a) ∧
      (∀ a : H, Z.tern a y (Z.tern y a y) = y ∧ Z.tern (Z.tern y a y) y a = y)) ∧
    (∀ y₁ y₂ : H,
      (∀ x : H, Z.tern (Z.tern x y₁ y₂) y₂ y₁ = x) ∧
      (∀ x : H, Z.tern (Z.tern x y₂ y₁) y₁ y₂ = x) ∧
      Z.tern y₁ y₁ y₂ = y₂ ∧
      (∀ a b : H,
        Z.tern (Z.tern a y₁ b) y₁ y₂ =
          Z.tern (Z.tern a y₁ y₂) y₂ (Z.tern b y₁ y₂))) := by
  refine ⟨fun y => ⟨fun a b c => Z.tern_assoc a y b y c, fun a b => Z.tern_comm a y b,
    fun a => ⟨Z.tern_right_id a y, heap_left_id Z y a⟩, ?_⟩, ?_⟩
  · intro a
    exact ⟨heap_inv Z y a, (Z.tern_comm _ _ _).trans (heap_inv Z y a)⟩
  · intro y₁ y₂
    refine ⟨?_, ?_, heap_left_id Z y₁ y₂, ?_⟩
    · intro x
      rw [Z.tern_assoc, heap_left_id, Z.tern_right_id]
    · intro x
      rw [Z.tern_assoc, heap_left_id, Z.tern_right_id]
    · intro a b
      symm
      rw [← Z.tern_assoc, Z.tern_assoc a y₁ y₂ y₂ b, heap_left_id]

private abbrev groupOfHeap {H : Type} (Z : ZerolessAbGroup H) (o : H) : AddCommGroup H where
  add a b := Z.tern a o b
  zero := o
  neg a := Z.tern o a o
  add_assoc a b c := Z.tern_assoc a o b o c
  zero_add a := heap_left_id Z o a
  add_zero a := Z.tern_right_id a o
  neg_add_cancel a := (Z.tern_comm _ _ _).trans (heap_inv Z o a)
  add_comm a b := Z.tern_comm a o b
  sub a b := Z.tern a o (Z.tern o b o)
  sub_eq_add_neg _ _ := rfl
  nsmul := @nsmulRec H ⟨o⟩ ⟨fun a b => Z.tern a o b⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec H ⟨o⟩ ⟨fun a b => Z.tern a o b⟩ ⟨fun a => Z.tern o a o⟩
    (@nsmulRec H ⟨o⟩ ⟨fun a b => Z.tern a o b⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

private lemma group_sub_add {H : Type} (Z : ZerolessAbGroup H) (o x y z : H) :
    letI := groupOfHeap Z o
    x - y + z = Z.tern x y z := by
  let _ := groupOfHeap Z o
  change Z.tern (Z.tern x o (Z.tern o y o)) o z = Z.tern x y z
  rw [← Z.tern_assoc x o o y o, Z.tern_right_id, Z.tern_assoc, heap_left_id]

private def groupHeap (A : Type) [AddCommGroup A] : ZerolessAbGroup A where
  tern x y z := x - y + z
  tern_right_id := fun x y => by abel
  tern_comm := fun x y z => by abel
  tern_assoc := fun x y z t u => by abel

private abbrev mkHeap {F : Type} {n : ℕ} (x : Fin (n + 1) → F) (y : Fin n → F) :
    FreeZerolessAb F :=
  Quot.mk (FreeHeapRel F) ⟨n, x, y⟩

private noncomputable def weights {F : Type} {n : ℕ} (v : Fin n → F) : F →₀ ℤ :=
  ∑ i, Finsupp.single (v i) 1

private lemma weights_perm {F : Type} {n : ℕ} (v : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    weights (v ∘ σ) = weights v :=
  Equiv.sum_comp σ (fun i => Finsupp.single (v i) (1 : ℤ))

private lemma weights_last {F : Type} {n : ℕ} (v : Fin (n + 1) → F) :
    weights v = weights (v ∘ Fin.castSucc) + Finsupp.single (v (Fin.last n)) 1 :=
  Fin.sum_univ_castSucc _

private lemma weights_snoc {F : Type} {n : ℕ} (v : Fin n → F) (a : F) :
    weights (Fin.snoc v a) = weights v + Finsupp.single a 1 := by
  rw [weights_last]
  simp [Function.comp_def]

private lemma weights_append {F : Type} {m n : ℕ} (v : Fin m → F) (w : Fin n → F) :
    weights (Fin.append v w) = weights v + weights w := by
  simp [weights, Fin.sum_univ_add]

private noncomputable def code {F : Type} : FreeZerolessAb F → (F →₀ ℤ) :=
  Quot.lift (fun p => weights p.2.1 - weights p.2.2) (by
    intro a b h
    cases h with
    | perm_pos n x y σ =>
      change weights (x ∘ σ) - weights y = weights x - weights y
      rw [weights_perm]
    | perm_neg n x y σ =>
      change weights x - weights (y ∘ σ) = weights x - weights y
      rw [weights_perm]
    | snoc_pair n x y a =>
      change weights x - weights y = weights (Fin.snoc x a) - weights (Fin.snoc y a)
      rw [weights_snoc, weights_snoc]
      abel)

private lemma code_mk {F : Type} {n : ℕ} (x : Fin (n + 1) → F) (y : Fin n → F) :
    code (mkHeap x y) = weights x - weights y := rfl

private lemma code_pure {F : Type} (a : F) :
    code (freeHeapPure a) = Finsupp.single a 1 := by
  change weights (fun _ : Fin 1 => a) - weights (Fin.elim0 : Fin 0 → F) = _
  simp only [weights, Fin.sum_univ_one, Fin.sum_univ_zero, sub_zero]

private lemma perm_of_weights_eq {F : Type} {m : ℕ} (u v : Fin m → F)
    (h : weights u = weights v) :
    ∃ σ : Equiv.Perm (Fin m), u ∘ σ = v := by
  classical
  have hcard : ∀ a : F,
      Fintype.card {i // u i = a} = Fintype.card {i // v i = a} := by
    intro a
    have ha := congrArg (fun f : F →₀ ℤ => f a) h
    simp only [weights, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finset.sum_boole, Nat.cast_inj] at ha
    simpa [Fintype.card_subtype, eq_comm] using ha
  let e (a : F) : {i // v i = a} ≃ {i // u i = a} :=
    Fintype.equivOfCardEq (hcard a).symm
  let σ : Equiv.Perm (Fin m) :=
    (Equiv.sigmaFiberEquiv v).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine ⟨σ, funext fun i => ?_⟩
  exact (e (v i) ⟨i, rfl⟩).2

private lemma mk_eq_of_weights {F : Type} {n m : ℕ} (h : n = m)
    (x : Fin (n + 1) → F) (y : Fin n → F) (u : Fin (m + 1) → F) (v : Fin m → F)
    (hp : weights x = weights u) (hn : weights y = weights v) :
    mkHeap x y = mkHeap u v := by
  subst m
  obtain ⟨σ, rfl⟩ := perm_of_weights_eq x u hp
  obtain ⟨τ, rfl⟩ := perm_of_weights_eq y v hn
  calc
    mkHeap x y = mkHeap (x ∘ σ) y := (Quot.sound (FreeHeapRel.perm_pos n x y σ)).symm
    _ = mkHeap (x ∘ σ) (y ∘ τ) := (Quot.sound (FreeHeapRel.perm_neg n _ y τ)).symm

private lemma extend_pairs {F : Type} {n : ℕ} (x : Fin (n + 1) → F) (y : Fin n → F)
    (k : ℕ) (w : Fin k → F) :
    ∃ (u : Fin (n + k + 1) → F) (v : Fin (n + k) → F),
      mkHeap x y = mkHeap u v ∧ weights u = weights x + weights w ∧
        weights v = weights y + weights w := by
  induction k with
  | zero => exact ⟨x, y, rfl, by simp [weights], by simp [weights]⟩
  | succ k ih =>
    obtain ⟨u, v, he, hu, hv⟩ := ih (w ∘ Fin.castSucc)
    refine ⟨Fin.snoc u (w (Fin.last k)), Fin.snoc v (w (Fin.last k)),
      he.trans (Quot.sound (FreeHeapRel.snoc_pair (n + k) u v _)), ?_, ?_⟩
    · rw [weights_snoc, hu, weights_last w, add_assoc]
    · rw [weights_snoc, hv, weights_last w, add_assoc]

private lemma code_injective {F : Type} : Function.Injective (@code F) := by
  intro a b
  refine Quot.inductionOn a ?_
  rintro ⟨n, x, y⟩
  refine Quot.inductionOn b ?_
  rintro ⟨m, u, v⟩ h
  change weights x - weights y = weights u - weights v at h
  obtain ⟨x', y', ha, hx, hy⟩ := extend_pairs x y m v
  obtain ⟨u', v', hb, hu, hv⟩ := extend_pairs u v n y
  change mkHeap x y = mkHeap u v
  rw [ha, hb]
  apply mk_eq_of_weights (Nat.add_comm n m)
  · rw [hx, hu]
    exact sub_eq_sub_iff_add_eq_add.mp h
  · rw [hy, hv, add_comm]

private lemma code_of_pair {F : Type} {m n : ℕ} (x : Fin m → F) (y : Fin n → F)
    (h : m = n + 1) : ∃ q : FreeZerolessAb F, code q = weights x - weights y := by
  subst m
  exact ⟨mkHeap x y, rfl⟩

private lemma code_tern_exists {F : Type} (a b c : FreeZerolessAb F) :
    ∃ q : FreeZerolessAb F, code q = code a - code b + code c := by
  refine Quot.inductionOn a ?_
  rintro ⟨n, x, y⟩
  refine Quot.inductionOn b ?_
  rintro ⟨m, u, v⟩
  refine Quot.inductionOn c ?_
  rintro ⟨k, s, t⟩
  obtain ⟨q, hq⟩ := code_of_pair (Fin.append (Fin.append x v) s)
    (Fin.append (Fin.append y u) t) (by omega)
  refine ⟨q, ?_⟩
  rw [hq]
  change weights (Fin.append (Fin.append x v) s) - weights (Fin.append (Fin.append y u) t) =
    (weights x - weights y) - (weights u - weights v) + (weights s - weights t)
  simp only [weights_append]
  abel

private noncomputable def heapTern {F : Type} (a b c : FreeZerolessAb F) : FreeZerolessAb F :=
  Classical.choose (code_tern_exists a b c)

private lemma code_heapTern {F : Type} (a b c : FreeZerolessAb F) :
    code (heapTern a b c) = code a - code b + code c :=
  Classical.choose_spec (code_tern_exists a b c)

private noncomputable def freeHeap (F : Type) : ZerolessAbGroup (FreeZerolessAb F) where
  tern := heapTern
  tern_right_id x y := code_injective (by rw [code_heapTern]; abel)
  tern_comm x y z := code_injective (by simp only [code_heapTern]; abel)
  tern_assoc x y z t u := code_injective (by simp only [code_heapTern]; abel)

private lemma mk_zero {F : Type} (x : Fin 1 → F) (y : Fin 0 → F) :
    mkHeap x y = freeHeapPure (x 0) := by
  apply code_injective
  rw [code_mk, code_pure]
  simp [weights]

private lemma mk_succ {F : Type} (n : ℕ) (x : Fin (n + 2) → F) (y : Fin (n + 1) → F) :
    mkHeap x y =
      (freeHeap F).tern (mkHeap (x ∘ Fin.castSucc) (y ∘ Fin.castSucc))
        (freeHeapPure (y (Fin.last n))) (freeHeapPure (x (Fin.last (n + 1)))) := by
  apply code_injective
  change code (mkHeap x y) = code (heapTern _ _ _)
  rw [code_heapTern, code_mk, code_mk, code_pure, code_pure, weights_last x, weights_last y]
  abel

private noncomputable def eval {F A : Type} [AddCommGroup A] (g : F → A) : (F →₀ ℤ) →+ A :=
  Finsupp.liftAddHom fun x => zmultiplesHom A (g x)

private lemma eval_single {F A : Type} [AddCommGroup A] (g : F → A) (a : F) :
    eval g (Finsupp.single a 1) = g a := by
  simp [eval]

private lemma eval_mk {F A : Type} [AddCommGroup A] (g : F → A)
    {n : ℕ} (x : Fin (n + 1) → F) (y : Fin n → F) :
    eval g (code (mkHeap x y)) = (∑ i, g (x i)) - ∑ j, g (y j) := by
  rw [code_mk, map_sub]
  simp only [weights, map_sum, eval_single]

private lemma free_univ {F : Type} (H : Type) (ZH : ZerolessAbGroup H) (g : F → H) :
    ∃! Φ : FreeZerolessAb F → H,
      (∀ a b c, Φ ((freeHeap F).tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c)) ∧
      (∀ x, Φ (freeHeapPure x) = g x) := by
  classical
  by_cases hF : Nonempty F
  · obtain ⟨o⟩ := hF
    let _ : AddCommGroup H := groupOfHeap ZH (g o)
    let Φ : FreeZerolessAb F → H := fun z => eval g (code z)
    have hhom (a b c : FreeZerolessAb F) :
        Φ ((freeHeap F).tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c) := by
      change eval g (code (heapTern a b c)) = ZH.tern (Φ a) (Φ b) (Φ c)
      rw [code_heapTern, map_add, map_sub]
      exact group_sub_add ZH (g o) (Φ a) (Φ b) (Φ c)
    have hpure (x : F) : Φ (freeHeapPure x) = g x :=
      (congrArg (eval g) (code_pure x)).trans (eval_single g x)
    refine ⟨Φ, ⟨hhom, hpure⟩, ?_⟩
    rintro Φ' ⟨hhom', hpure'⟩
    funext z
    refine Quot.inductionOn z ?_
    rintro ⟨n, x, y⟩
    change Φ' (mkHeap x y) = Φ (mkHeap x y)
    induction n with
    | zero => rw [mk_zero, hpure', hpure]
    | succ n ih =>
      rw [mk_succ n x y, hhom', hhom, hpure', hpure', hpure, hpure, ih]
  · have hempty (z : FreeZerolessAb F) : False :=
      Quot.inductionOn z fun p => hF ⟨p.2.1 0⟩
    refine ⟨fun z => (hempty z).elim, ⟨fun a => (hempty a).elim, ?_⟩, ?_⟩
    · intro x
      exact (hF ⟨x⟩).elim
    · intro Φ' _
      funext z
      exact (hempty z).elim

private lemma part3b (F : Type) :
    ∃ Z : ZerolessAbGroup (FreeZerolessAb F),
      (∀ (H : Type) (ZH : ZerolessAbGroup H) (g : F → H),
        ∃! Φ : FreeZerolessAb F → H,
          (∀ a b c, Φ (Z.tern a b c) = ZH.tern (Φ a) (Φ b) (Φ c)) ∧
          (∀ x, Φ (freeHeapPure x) = g x)) ∧
      (∀ (f₀ : F) (A : Type) [AddCommGroup A] (g : F → A),
        g f₀ = 0 →
        ∃! Ψ : FreeZerolessAb F → A,
          Ψ (freeHeapPure f₀) = 0 ∧
          (∀ a b, Ψ (Z.tern a (freeHeapPure f₀) b) = Ψ a + Ψ b) ∧
          (∀ x, Ψ (freeHeapPure x) = g x) ∧
          (∀ (n : ℕ) (x : Fin (n + 1) → F) (y : Fin n → F),
            Ψ (mkHeap x y) = (∑ i, g (x i)) - ∑ j, g (y j))) := by
  refine ⟨freeHeap F, free_univ, ?_⟩
  intro f₀ A _ g hg
  let Ψ : FreeZerolessAb F → A := fun z => eval g (code z)
  have hpure (x : F) : Ψ (freeHeapPure x) = g x :=
    (congrArg (eval g) (code_pure x)).trans (eval_single g x)
  refine ⟨Ψ, ⟨(hpure f₀).trans hg, ?_, hpure, fun _ => eval_mk g⟩, ?_⟩
  · intro a b
    change eval g (code (heapTern a (freeHeapPure f₀) b)) = _
    rw [code_heapTern, map_add, map_sub, code_pure, eval_single, hg, sub_zero]
  · rintro Ψ' ⟨_, _, _, h⟩
    funext z
    refine Quot.inductionOn z ?_
    rintro ⟨n, x, y⟩
    exact (h n x y).trans (eval_mk g x y).symm

end OMA.S_mo_195987.Helpers

open OMA.S_mo_195987.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_195987.main :=
  ⟨part1, part2, fun _ => part3a,
    fun A _ => ⟨(groupHeap A).tern_right_id, (groupHeap A).tern_comm, (groupHeap A).tern_assoc⟩,
    part3b⟩

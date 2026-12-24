import OMAStatements.S_mo_486037
import Mathlib

open scoped unitInterval
open Topology OMA.S_mo_486037
noncomputable section
namespace OMA_Helpers

theorem cont_q {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] (s : Setoid A)
    (H : I × Quotient s → Y)
    (h : Continuous fun p : I × A => H (p.1, Quotient.mk s p.2)) : Continuous H :=
  isQuotientMap_quotient_mk'.continuous_lift_prod_right h

theorem cont_sigma {A : ℕ → Type} [∀ k, TopologicalSpace (A k)] (s : ∀ k, Setoid (A k))
    {Y : Type} [TopologicalSpace Y] (H : I × (Σ k, Quotient (s k)) → Y)
    (h : ∀ k, Continuous fun p : I × A k => H (p.1, ⟨k, Quotient.mk (s k) p.2⟩)) :
    Continuous H := by
  have hc : Continuous fun p : (Σ k, Quotient (s k) × I) => H (p.2.2, ⟨p.1, p.2.1⟩) := by
    refine continuous_sigma fun k => ?_
    exact (cont_q (s k) (fun p => H (p.1, ⟨k, p.2⟩)) (h k)).comp continuous_swap
  exact hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)

theorem seg_ext {m k l : ℕ} (h : k = l) (p : BoundedOrderedConf m k)
    (q : BoundedOrderedConf m l) (h1 : p.val.1 = q.val.1)
    (h2 : ∀ i, p.val.2 i = q.val.2 (Fin.cast h i)) :
    (⟨k, Quotient.mk (boundedPermSetoid m k) p⟩ : SegalMonoid m) =
      ⟨l, Quotient.mk (boundedPermSetoid m l) q⟩ := by
  subst l
  exact congrArg (Sigma.mk k) (Quotient.sound ⟨h1, Equiv.refl _, h2⟩)

theorem assoc (m : ℕ) (a b c : SegalMonoid m) :
    segalMul (segalMul a b) c = segalMul a (segalMul b c) := by
  obtain ⟨k, a⟩ := a
  obtain ⟨l, b⟩ := b
  obtain ⟨n, c⟩ := c
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  induction c using Quotient.inductionOn
  rename_i a b c
  refine seg_ext (Nat.add_assoc k l n) (concatBounded (concatBounded a b) c)
    (concatBounded a (concatBounded b c)) (add_assoc _ _ _) ?_
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · have : Fin.cast (Nat.add_assoc k l n) (Fin.castAdd n (Fin.castAdd l i)) =
        Fin.castAdd (l + n) i := by ext; simp
      rw [this]; simp [concatBounded]
    · have : Fin.cast (Nat.add_assoc k l n) (Fin.castAdd n (Fin.natAdd k j)) =
        Fin.natAdd k (Fin.castAdd n j) := by ext; simp
      rw [this]; simp [concatBounded]
  · have : Fin.cast (Nat.add_assoc k l n) (Fin.natAdd (k + l) j) =
        Fin.natAdd k (Fin.natAdd l j) := by ext; simp [Nat.add_assoc]
    rw [this]
    ext x
    simp only [concatBounded, Fin.addCases_right, shiftFirstCoord]
    split_ifs <;> ring

def emptyBd (m : ℕ) : BoundedOrderedConf m 0 :=
  ⟨(0, Fin.elim0), le_rfl, fun i => i.elim0, fun i => i.elim0⟩

theorem leftUnit (m : ℕ) (a : SegalMonoid m) : segalMul (segalOne m) a = a := by
  obtain ⟨k, a⟩ := a
  induction a using Quotient.inductionOn
  rename_i a
  refine seg_ext (Nat.zero_add k) (concatBounded (emptyBd m) a) a (zero_add _) ?_
  intro i
  refine Fin.addCases (fun i => i.elim0) (fun j => ?_) i
  have : Fin.cast (Nat.zero_add k) (Fin.natAdd 0 j) = j := by ext; simp
  rw [this]
  simp only [concatBounded, Fin.addCases_right]
  ext x
  by_cases hx : x = 0 <;> simp [shiftFirstCoord, emptyBd, hx]

theorem rightUnit (m : ℕ) (a : SegalMonoid m) : segalMul a (segalOne m) = a := by
  obtain ⟨k, a⟩ := a
  induction a using Quotient.inductionOn
  rename_i a
  refine seg_ext (Nat.add_zero k) (concatBounded a (emptyBd m)) a (add_zero _) ?_
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => j.elim0) i
  have : Fin.cast (Nat.add_zero k) (Fin.castAdd 0 i) = i := by ext; simp
  rw [this]
  simp only [concatBounded, Fin.addCases_left]

def mapQ {A B : ℕ → Type} [∀ k, TopologicalSpace (A k)] [∀ k, TopologicalSpace (B k)]
    (s : ∀ k, Setoid (A k)) (r : ∀ k, Setoid (B k)) (f : ∀ k, A k → B k)
    (hf : ∀ k, Continuous (f k)) (hr : ∀ k a b, (s k).r a b → (r k).r (f k a) (f k b)) :
    C((Σ k, Quotient (s k)), (Σ k, Quotient (r k))) where
  toFun x := ⟨x.1, Quotient.lift (fun a => Quotient.mk (r x.1) (f x.1 a))
    (fun a b h => Quotient.sound (hr x.1 a b h)) x.2⟩
  continuous_toFun := by
    refine continuous_sigma fun k => ?_
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_sigmaMk.comp (continuous_quotient_mk'.comp (hf k))

def confHomeo (n : ℕ) : LabeledConfSpace n sphereZero ≃ₜ ConfSpace n := by
  let f := mapQ (labeledPermSetoid n sphereZero) (confPermSetoid n)
    (fun _ p => ⟨p.val.1, p.property.1⟩)
    (fun _ => (continuous_fst.comp continuous_subtype_val).subtype_mk _)
    (by rintro k a b ⟨π₀, h, _⟩; exact ⟨π₀, h⟩)
  let g := mapQ (confPermSetoid n) (labeledPermSetoid n sphereZero)
    (fun _ p => ⟨(p.val, fun _ => true), p.property, fun _ => show true ≠ false by decide⟩)
    (fun _ => (continuous_subtype_val.prodMk continuous_const).subtype_mk _)
    (by rintro k a b ⟨π₀, h⟩; exact ⟨π₀, h, fun _ => rfl⟩)
  refine ⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    rename_i a
    refine congrArg (Sigma.mk k) (Quotient.sound ⟨Equiv.refl _, fun _ => rfl, fun i => ?_⟩)
    exact (Bool.eq_true_of_not_eq_false (a.property.2 i)).symm
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    rfl

def segHomeo (m : ℕ) : LabeledSegalMonoid m sphereZero ≃ₜ SegalMonoid m := by
  let f := mapQ (labeledBoundedPermSetoid m sphereZero) (boundedPermSetoid m)
    (fun _ p => ⟨(p.val.1, p.val.2.1), p.property.1, p.property.2.1, p.property.2.2.1⟩)
    (fun _ => (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.fst).subtype_mk _)
    (by rintro k a b ⟨h0, π₀, h, _⟩; exact ⟨h0, π₀, h⟩)
  let g := mapQ (boundedPermSetoid m) (labeledBoundedPermSetoid m sphereZero)
    (fun _ p => ⟨(p.val.1, p.val.2, fun _ => true),
      p.property.1, p.property.2.1, p.property.2.2, fun _ => show true ≠ false by decide⟩)
    (fun _ => (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.prodMk continuous_const)).subtype_mk _)
    (by rintro k a b ⟨h0, π₀, h⟩; exact ⟨h0, π₀, h, fun _ => rfl⟩)
  refine ⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    rename_i a
    refine congrArg (Sigma.mk k) (Quotient.sound ⟨rfl, Equiv.refl _, fun _ => rfl, fun i => ?_⟩)
    exact (Bool.eq_true_of_not_eq_false (a.property.2.2.2 i)).symm
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    rfl

theorem segHomeo_mul (m : ℕ) (a b : LabeledSegalMonoid m sphereZero) :
    segHomeo m (labeledSegalMul a b) = segalMul (segHomeo m a) (segHomeo m b) := by
  obtain ⟨k, a⟩ := a
  obtain ⟨l, b⟩ := b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rfl

theorem segHomeo_one (m : ℕ) : segHomeo m (labeledSegalOne m sphereZero) = segalOne m := by
  refine congrArg (Sigma.mk 0) (Quotient.sound ⟨rfl, Equiv.refl _, fun i => i.elim0⟩)

theorem deform {A : ℕ → Type} [∀ k, TopologicalSpace (A k)] (s : ∀ k, Setoid (A k))
    (F : C((Σ k, Quotient (s k)), (Σ k, Quotient (s k))))
    (d : ∀ k, I → A k → A k) (hc : ∀ k, Continuous fun p : I × A k => d k p.1 p.2)
    (hr : ∀ k t a b, (s k).r a b → (s k).r (d k t a) (d k t b))
    (hz : ∀ k a, d k 0 a = a)
    (ho : ∀ k a, (⟨k, Quotient.mk (s k) (d k 1 a)⟩ : Σ k, Quotient (s k)) =
      F ⟨k, Quotient.mk (s k) a⟩) :
    F.Homotopic (ContinuousMap.id _) := by
  let H : I × (Σ k, Quotient (s k)) → Σ k, Quotient (s k) := fun p =>
    ⟨p.2.1, Quotient.lift (fun a => Quotient.mk (s p.2.1) (d p.2.1 p.1 a))
      (fun a b h => Quotient.sound (hr _ _ a b h)) p.2.2⟩
  have hH : Continuous H := cont_sigma s H fun k =>
    continuous_sigmaMk.comp (continuous_quotient_mk'.comp (hc k))
  refine ContinuousMap.Homotopic.symm ⟨⟨⟨H, hH⟩, ?_, ?_⟩⟩
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    rename_i a
    exact congrArg (fun x => (⟨k, Quotient.mk (s k) x⟩ : Σ k, Quotient (s k))) (hz k a)
  · rintro ⟨k, a⟩
    induction a using Quotient.inductionOn
    exact ho k _

theorem cvx (t : I) {a b c d : ℝ} (h1 : a < b) (h2 : c < d) :
    (1 - (t : ℝ)) * a + t * c < (1 - (t : ℝ)) * b + t * d := by
  rcases t.2.1.eq_or_lt with h | h
  · rw [← h]; simpa using h1
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr t.2.2))
      (mul_lt_mul_of_pos_left h2 h)

def sh {m : ℕ} (t : I) (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun j => if j = 0 then (1 - (t : ℝ)) * v 0 + t * Real.sigmoid (v 0) else v j

theorem sh_inj {m : ℕ} (t : I) : Function.Injective (sh (m := m) t) := by
  intro v w h
  funext j
  by_cases hj : j = 0
  · subst j
    have hh := congrFun h 0
    simp only [sh, if_true] at hh
    exact (show StrictMono (fun x : ℝ => (1 - (t : ℝ)) * x + t * Real.sigmoid x)
      from fun _ _ h => cvx t h (Real.sigmoid_strictMono h)).injective hh
  · simpa [sh, hj] using congrFun h j

theorem sh_zero {m : ℕ} (v : Fin (m + 1) → ℝ) : sh 0 v = v := by
  funext j
  by_cases hj : j = 0 <;> simp [sh, hj]

theorem sh_cont {m : ℕ} : Continuous fun p : I × (Fin (m + 1) → ℝ) => sh p.1 p.2 := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = 0 <;> simp only [sh, hj, if_true, if_false] <;> fun_prop

def bd {m k : ℕ} (t : I) (f : BoundedOrderedConf m k) : BoundedOrderedConf m k :=
  ⟨((1 - (t : ℝ)) * f.val.1 + t * 1, fun i => sh t (f.val.2 i)),
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) f.property.1) (mul_nonneg t.2.1 zero_le_one),
    (sh_inj t).comp f.property.2.1, fun i => by
      have ha := f.property.2.2 i
      simp only [sh, if_true]
      exact ⟨by simpa using cvx t ha.1 (Real.sigmoid_pos (f.val.2 i 0)),
        cvx t ha.2 (Real.sigmoid_lt_one (f.val.2 i 0))⟩⟩

theorem bd_cont {m k : ℕ} : Continuous fun p : I × BoundedOrderedConf m k => bd p.1 p.2 := by
  unfold bd
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous fun p : I × BoundedOrderedConf m k => p.2.val :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
  · have ht : Continuous fun p : I × BoundedOrderedConf m k => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul hv.fst).add (ht.mul continuous_const)
  · exact sh_cont.comp (continuous_fst.prodMk ((continuous_apply i).comp hv.snd))

theorem part1 (m : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (SegalMonoid m) (ConfSpace (m + 1))) := by
  let f := mapQ (boundedPermSetoid m) (confPermSetoid (m + 1))
    (fun _ p => ⟨p.val.2, p.property.2.1⟩)
    (fun _ => continuous_subtype_val.snd.subtype_mk _)
    (by rintro k a b ⟨_, π₀, h⟩; exact ⟨π₀, h⟩)
  let g := mapQ (confPermSetoid (m + 1)) (boundedPermSetoid m)
    (fun _ p => ⟨(1, fun i => sh 1 (p.val i)), zero_le_one, (sh_inj 1).comp p.property,
      fun i => by simp [sh, Real.sigmoid_pos, Real.sigmoid_lt_one]⟩)
    (fun _ => (continuous_const.prodMk (continuous_pi fun i =>
      sh_cont.comp (continuous_const.prodMk ((continuous_apply i).comp continuous_subtype_val)))).subtype_mk _)
    (by rintro k a b ⟨π₀, h⟩; exact ⟨rfl, π₀, fun i => congrArg (sh 1) (h i)⟩)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine deform (boundedPermSetoid m) (g.comp f) (fun _ => bd) (fun _ => bd_cont) ?_ ?_ ?_
    · rintro k t a b ⟨h0, π₀, h⟩
      exact ⟨by simp only [bd, h0], π₀, fun i => congrArg (sh t) (h i)⟩
    · intro k a
      apply Subtype.ext
      simp [bd, sh_zero]
    · intro k a
      refine congrArg (Sigma.mk k) (Quotient.sound ⟨?_, Equiv.refl _, fun i => rfl⟩)
      change (1 - ((1 : I) : ℝ)) * a.val.1 + ((1 : I) : ℝ) * 1 = 1
      simp
  · refine deform (confPermSetoid (m + 1)) (f.comp g)
      (fun _ t a => ⟨fun i => sh t (a.val i), (sh_inj t).comp a.property⟩) ?_ ?_ ?_ ?_
    · intro k
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      exact sh_cont.comp (continuous_fst.prodMk
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
    · rintro k t a b ⟨π₀, h⟩
      exact ⟨π₀, fun i => congrArg (sh t) (h i)⟩
    · exact fun k a => Subtype.ext (funext fun i => sh_zero _)
    · intro k a
      rfl

open Filter

variable {k : ℕ}

def line (f : OrderedConf 1 k) (i : Fin k) := f.val i 0

theorem line_inj (f : OrderedConf 1 k) : Function.Injective (line f) := by
  intro a b h
  apply f.property
  funext j
  rw [Subsingleton.elim j 0]
  exact h

theorem line_strict (f : OrderedConf 1 k) : StrictMono (line f ∘ Tuple.sort (line f)) :=
  (Tuple.monotone_sort _).strictMono_of_injective ((line_inj f).comp (Tuple.sort _).injective)

def sorted (k : ℕ) : C(UnorderedConf 1 k, Fin k → ℝ) where
  toFun := Quotient.lift (s := confPermSetoid 1 k) (fun f => line f ∘ Tuple.sort (line f)) (by
    rintro f g ⟨π₀, h⟩
    have e : line g = line f ∘ π₀ := funext fun i => congrFun (h i).symm 0
    rw [e, Tuple.comp_perm_comp_sort_eq_comp_sort])
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    have hc (i : Fin k) : Continuous fun f : OrderedConf 1 k => line f i :=
      (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)
    rw [continuous_iff_continuousAt]
    intro f
    let r := Tuple.sort (line f)
    have he : ∀ᶠ g in 𝓝 f, ∀ i j, i < j → line g (r i) < line g (r j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i < j
      · exact (ContinuousAt.eventually_lt (hc (r i)).continuousAt
          (hc (r j)).continuousAt (line_strict f h)).mono fun _ hg _ => hg
      · exact Eventually.of_forall fun _ h' => (h h').elim
    have ht : Continuous fun g => line g ∘ r := continuous_pi fun i => hc (r i)
    refine ht.continuousAt.congr ?_
    exact he.mono fun g hg => Tuple.unique_monotone
      (show StrictMono (line g ∘ r) from fun i j => hg i j).monotone (Tuple.monotone_sort _)

theorem sorted_strict (x : UnorderedConf 1 k) : StrictMono (sorted k x) := by
  induction x using Quotient.inductionOn
  exact line_strict _

def std (k : ℕ) : OrderedConf 1 k :=
  ⟨fun i _ => ((i : ℕ) : ℝ), fun _ _ h => Fin.ext (Nat.cast_injective (congrFun h 0))⟩

def ct (p : I × UnorderedConf 1 k) : OrderedConf 1 k :=
  ⟨fun i _ => (1 - (p.1 : ℝ)) * sorted k p.2 i + p.1 * ((i : ℕ) : ℝ), by
    have hs : StrictMono fun i : Fin k =>
        (1 - (p.1 : ℝ)) * sorted k p.2 i + p.1 * ((i : ℕ) : ℝ) :=
      fun _ _ h => cvx p.1 (sorted_strict p.2 h) (Nat.cast_lt.mpr h)
    exact fun _ _ h => hs.injective (congrFun h 0)⟩

theorem ct_cont : Continuous (ct (k := k)) := by
  unfold ct
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun _ => ?_) _
  have ht : Continuous fun p : I × UnorderedConf 1 k => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).mul
    ((continuous_apply i).comp ((sorted k).continuous.comp continuous_snd))).add (ht.mul continuous_const)

theorem part3.{u} (k : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 1 k) PUnit.{u+1}) := by
  refine ⟨⟨ContinuousMap.const _ PUnit.unit,
    ContinuousMap.const _ (Quotient.mk (confPermSetoid 1 k) (std k)), ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => Quotient.mk (confPermSetoid 1 k) (ct p),
      continuous_quotient_mk'.comp ct_cont⟩, ?_, ?_⟩⟩
    · intro a
      induction a using Quotient.inductionOn
      rename_i a
      symm
      refine Quotient.sound ⟨Tuple.sort (line a), fun i => ?_⟩
      funext j
      rw [Subsingleton.elim j 0]
      simp [ct]
      rfl
    · intro a
      refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
      funext j
      simp [ct, std]
  · exact ContinuousMap.Homotopic.refl _

theorem two_inj {A : Type} {f : Fin 2 → A} (h : f 0 ≠ f 1) : Function.Injective f := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact fun _ => rfl
  · exact fun e => (h e).elim
  · exact fun e => (h e.symm).elim
  · exact fun _ => rfl

def dd (f : OrderedConf 2 2) : ℂ := ⟨f.val 0 0 - f.val 1 0, f.val 0 1 - f.val 1 1⟩

theorem dd_ne (f : OrderedConf 2 2) : dd f ≠ 0 := by
  intro h
  apply (show (0 : Fin 2) ≠ 1 by decide)
  apply f.property
  funext j
  fin_cases j
  · exact sub_eq_zero.mp (congrArg Complex.re h)
  · exact sub_eq_zero.mp (congrArg Complex.im h)

def dir (f : OrderedConf 2 2) : Circle :=
  ⟨dd f / ((‖dd f‖ : ℝ) : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (dd_ne f))])⟩

theorem dir_cont : Continuous dir := by
  have hc : ∀ i j, Continuous fun p : OrderedConf 2 2 => p.val i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hd : Continuous dd := Complex.equivRealProdCLM.symm.continuous.comp
    (((hc 0 0).sub (hc 1 0)).prodMk ((hc 0 1).sub (hc 1 1)))
  unfold dir
  refine Continuous.subtype_mk ?_ _
  exact hd.div (Complex.continuous_ofReal.comp hd.norm)
    fun f => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (dd_ne f))

theorem dir_rel (f g : OrderedConf 2 2) (r : Equiv.Perm (Fin 2)) (h : ∀ i, f.val (r i) = g.val i) :
    (r 0 = 0 ∧ r 1 = 1 ∧ (dir g : ℂ) = dir f) ∨ (r 0 = 1 ∧ r 1 = 0 ∧ (dir g : ℂ) = - dir f) := by
  have h0 := h 0
  have h1 := h 1
  have hr : (r 0 = 0 ∧ r 1 = 1) ∨ (r 0 = 1 ∧ r 1 = 0) := by
    have := r.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    omega
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩
  · refine Or.inl ⟨a, b, ?_⟩
    rw [a] at h0; rw [b] at h1
    have : dd g = dd f := by simp [dd, h0, h1]
    simp only [dir, this]
  · refine Or.inr ⟨a, b, ?_⟩
    rw [a] at h0; rw [b] at h1
    have : dd g = - dd f := by apply Complex.ext <;> simp [dd, h0, h1]
    simp only [dir, this, norm_neg, neg_div]

def F4 : C(UnorderedConf 2 2, Circle) where
  toFun := Quotient.lift (s := confPermSetoid 2 2) (fun f => dir f ^ 2) (by
    rintro f g ⟨r, h⟩
    apply Circle.ext
    rcases dir_rel f g r h with ⟨_, _, he⟩ | ⟨_, _, he⟩ <;> simp [he])
  continuous_toFun := (dir_cont.pow 2).quotient_lift _

def sign2 (i : Fin 2) : ℝ := if i = 0 then 1 else -1
def coord (j : Fin 2) (z : ℂ) : ℝ := if j = 0 then z.re else z.im

theorem coord_cont (j : Fin 2) : Continuous (coord j) := by
  change Continuous fun z => coord j z
  by_cases hj : j = 0
  · simpa [coord, hj] using Complex.continuous_re
  · simpa [coord, hj] using Complex.continuous_im

theorem coord_neg (j : Fin 2) (z : ℂ) : coord j (-z) = - coord j z := by
  unfold coord
  split_ifs <;> simp

theorem coord_dir (j : Fin 2) (f : OrderedConf 2 2) :
    coord j (dir f) = (f.val 0 j - f.val 1 j) / ‖dd f‖ := by
  change coord j (dd f / ((‖dd f‖ : ℝ) : ℂ)) = _
  fin_cases j <;> simp [coord, dd, Complex.div_ofReal_re, Complex.div_ofReal_im]

def pair (w : Circle) : OrderedConf 2 2 := ⟨fun i j => sign2 i * coord j w, by
  apply two_inj
  intro h
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  simp [sign2, coord] at h1 h2
  apply Circle.coe_ne_zero w
  apply Complex.ext
  · simp only [Complex.zero_re]; linarith
  · simp only [Complex.zero_im]; linarith⟩

theorem pair_cont : Continuous pair := by
  unfold pair
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  exact continuous_const.mul ((coord_cont j).comp continuous_subtype_val)

theorem pair_neg (w v : Circle) (h : (v : ℂ) = - w) :
    Quotient.mk (confPermSetoid 2 2) (pair w) = Quotient.mk (confPermSetoid 2 2) (pair v) := by
  refine Quotient.sound ⟨Equiv.swap 0 1, fun i => ?_⟩
  funext j
  simp only [pair, h, coord_neg]
  fin_cases i <;> simp [sign2]

theorem dir_pair (w : Circle) : dir (pair w) = w := by
  have h : dd (pair w) = 2 * (w : ℂ) := by
    apply Complex.ext <;> simp [dd, pair, sign2, coord] <;> ring
  apply Circle.ext
  change dd (pair w) / ((‖dd (pair w)‖ : ℝ) : ℂ) = w
  rw [h, norm_mul, Circle.norm_coe]
  norm_num

def sqm : C(Circle, Circle) := ⟨fun w => w ^ 2, continuous_pow 2⟩

theorem sqm_surj : Function.Surjective sqm := by
  intro z
  refine ⟨Circle.exp (Complex.arg z / 2), ?_⟩
  change Circle.exp (Complex.arg z / 2) ^ 2 = z
  rw [pow_two, ← Circle.exp_add, add_halves, Circle.exp_arg]

theorem sqm_q : IsQuotientMap sqm :=
  IsQuotientMap.of_surjective_continuous sqm_surj sqm.continuous

def pairs : C(Circle, UnorderedConf 2 2) :=
  ⟨fun w => Quotient.mk (confPermSetoid 2 2) (pair w), continuous_quotient_mk'.comp pair_cont⟩

theorem factors : Function.FactorsThrough pairs sqm := by
  intro a b h
  have he : (a : ℂ) ^ 2 = (b : ℂ) ^ 2 := congrArg (fun z : Circle => (z : ℂ)) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · rw [Circle.ext he]
  · exact (pair_neg b a he).symm

def G4 : C(Circle, UnorderedConf 2 2) := sqm_q.lift pairs factors

theorem G4_sq (w : Circle) : G4 (w ^ 2) = Quotient.mk (confPermSetoid 2 2) (pair w) :=
  congrArg (fun f : C(Circle, UnorderedConf 2 2) => f w) (sqm_q.lift_comp pairs factors)

def c4 (t : I) (f : OrderedConf 2 2) : OrderedConf 2 2 :=
  ⟨fun i j => (1 - (t : ℝ)) * f.val i j + t * (sign2 i * coord j (dir f)), by
    apply two_inj
    intro h
    have hn : 0 < ‖dd f‖ := norm_pos_iff.mpr (dd_ne f)
    have hc : 0 < (1 - (t : ℝ)) + t * (2 / ‖dd f‖) := by
      simpa using cvx t one_pos (show 0 < 2 / ‖dd f‖ by positivity)
    apply (show (0 : Fin 2) ≠ 1 by decide)
    apply f.property
    funext j
    have hj := congrFun h j
    simp [coord_dir, sign2] at hj
    have he : ((1 - (t : ℝ)) + t * (2 / ‖dd f‖)) * (f.val 0 j - f.val 1 j) = 0 := by
      linear_combination hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc.ne')⟩

theorem c4_cont : Continuous fun p : I × OrderedConf 2 2 => c4 p.1 p.2 := by
  unfold c4
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have ht : Continuous fun p : I × OrderedConf 2 2 => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous fun p : I × OrderedConf 2 2 => p.2.val i j :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_const.sub ht).mul hf).add (ht.mul (continuous_const.mul
    ((coord_cont j).comp (continuous_subtype_val.comp (dir_cont.comp continuous_snd)))))

def h4 (p : I × UnorderedConf 2 2) : UnorderedConf 2 2 :=
  Quotient.lift (s := confPermSetoid 2 2) (fun f => Quotient.mk (confPermSetoid 2 2) (c4 p.1 f))
    (by
      rintro f g ⟨r, h⟩
      refine Quotient.sound ⟨r, fun i => ?_⟩
      funext j
      simp only [c4, h i]
      rcases dir_rel f g r h with ⟨a, b, he⟩ | ⟨a, b, he⟩
      · rw [he]
        fin_cases i <;> simp [a, b]
      · rw [he, coord_neg]
        fin_cases i <;> simp [a, b, sign2]) p.2

theorem h4_cont : Continuous h4 := by
  refine cont_q (confPermSetoid 2 2) _ ?_
  exact continuous_quotient_mk'.comp c4_cont

theorem F4_G4 : F4.comp G4 = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨w, rfl⟩ := sqm_surj z
  simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply]
  have hw : sqm w = w ^ 2 := rfl
  rw [hw, G4_sq]
  exact congrArg (fun z : Circle => z ^ 2) (dir_pair w)

theorem part4 : Nonempty (ContinuousMap.HomotopyEquiv (UnorderedConf 2 2) Circle) := by
  refine ⟨⟨F4, G4, ?_, ?_⟩⟩
  · refine ContinuousMap.Homotopic.symm ⟨⟨⟨h4, h4_cont⟩, ?_, ?_⟩⟩
    · intro a
      induction a using Quotient.inductionOn
      rename_i a
      refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
      funext j
      simp [c4]
    · intro a
      induction a using Quotient.inductionOn
      rename_i a
      refine Eq.trans ?_ (G4_sq (dir a)).symm
      refine Quotient.sound ⟨Equiv.refl _, fun i => ?_⟩
      funext j
      simp [c4, pair]
  · rw [F4_G4]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_486037.main := by
  exact ⟨fun m => ⟨OMA_Helpers.assoc m, leftUnit m, rightUnit m, part1 m⟩,
    ⟨fun n => ⟨confHomeo n⟩, fun m => ⟨segHomeo m, segHomeo_one m, segHomeo_mul m⟩⟩,
    fun k => part3 k, part4⟩

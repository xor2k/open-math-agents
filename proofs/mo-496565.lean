import OMAStatements.S_mo_496565
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_496565.Helper

open Monoid Monoid.PushoutI

section Alternation

variable {A : Type} [Group A] (B : Subgroup A) (F : Bool → Subgroup A)

private inductive Path : Bool → A → Prop
  | stop {i x} : x ∈ B → Path i x
  | step {i g x} : g ∈ F i → g ∉ B → Path (!i) x → Path i (g * x)

variable {B F}

private lemma pushBase (sub : ∀ i, B ≤ F i) {b x : A} (hb : b ∈ B)
    {i} (hx : Path B F i x) : Path B F i (b * x) := by
  cases hx with
  | stop h => exact .stop (B.mul_mem hb h)
  | @step i g t hg hn ht =>
    rw [← mul_assoc]
    refine .step ((F i).mul_mem (sub i hb) hg) ?_ ht
    intro h
    exact hn (by simpa using B.mul_mem (B.inv_mem hb) h)

private lemma pushLetter (sub : ∀ i, B ≤ F i) {g x : A} {i}
    (hg : g ∈ F i) (hx : ∃ j, Path B F j x) :
    ∃ j, Path B F j (g * x) := by
  obtain ⟨j, hx⟩ := hx
  by_cases hb : g ∈ B
  · exact ⟨j, pushBase sub hb hx⟩
  by_cases e : j = !i
  · subst j
    exact ⟨i, .step hg hb hx⟩
  have eq : j = i := by cases i <;> cases j <;> simp_all
  subst j
  cases hx with
  | stop h => exact ⟨_, .step hg hb (.stop h)⟩
  | @step k a t ha _ ht =>
    rw [← mul_assoc]
    by_cases h : g * a ∈ B
    · exact ⟨_, pushBase sub h ht⟩
    exact ⟨_, .step ((F i).mul_mem hg ha) h ht⟩

private lemma dichotomy
    (sub : ∀ i, B ≤ F i)
    (mal : ∀ g ∈ F false, g ∉ B → ∀ y ∈ B, g * y * g⁻¹ ∈ B → y = 1)
    (R : Bool → A → Prop)
    (single : ∀ i g, g ∈ F i → g ∉ B → R i g)
    (wrap : ∀ i g, g ∈ F i → g ∉ B → ∀ t, R (!i) t → R i (g * t * g⁻¹))
    {x : A} (hx : x ∈ B) (hn : x ≠ 1)
    {i w} (hw : Path B F i w) :
    (w ∈ F true ∧ w * x * w⁻¹ ∈ B) ∨ R i (w * x * w⁻¹) := by
  induction hw with
  | @stop i w h =>
    exact .inl ⟨sub true h, B.mul_mem (B.mul_mem h hx) (B.inv_mem h)⟩
  | @step i g t hg hng _ ih =>
    rw [show g * t * x * (g * t)⁻¹ = g * (t * x * t⁻¹) * g⁻¹ by group]
    rcases ih with ⟨ht, hy⟩ | h
    · by_cases hb : g * (t * x * t⁻¹) * g⁻¹ ∈ B
      · cases i
        · have e := mal g hg hng _ hy hb
          exact (hn (by rw [mul_inv_eq_one, mul_eq_left] at e; exact e)).elim
        · exact .inl ⟨(F true).mul_mem hg ht, hb⟩
      · exact .inr (single i _ ((F i).mul_mem ((F i).mul_mem hg (sub i hy))
          ((F i).inv_mem hg)) hb)
    · exact .inr (wrap i g hg hng _ h)

end Alternation

section Words

variable {D : Bool → Type} [∀ i, Group (D i)] {C : Type} [Group C]
    (φ : ∀ i, C →* D i)

private abbrev fac (i : Bool) := (of (φ := φ) i).range

private def Block (i : Bool) (x : PushoutI φ) : Prop :=
  ∀ w : CoprodI.Word D, Reduced φ w → w.fstIdx ≠ some i →
    ∃ v : CoprodI.Word D, Reduced φ v ∧ v.fstIdx = some i ∧
      (ofCoprodI v.prod : PushoutI φ) = x * ofCoprodI w.prod

variable {φ}

private lemma blockLetter (i : Bool) (x : PushoutI φ) (hx : x ∈ fac φ i)
    (hn : x ∉ (base φ).range) : Block φ i x := by
  obtain ⟨g, rfl⟩ := hx
  have hg : g ∉ (φ i).range := by
    rintro ⟨c, rfl⟩
    exact hn ⟨c, (of_apply_eq_base φ i c).symm⟩
  have h1 : g ≠ 1 := fun e => hg (e.symm ▸ (φ i).range.one_mem)
  intro w hw hi
  refine ⟨CoprodI.Word.cons g w hi h1, ?_, CoprodI.Word.fstIdx_cons .., ?_⟩
  · intro a ha
    rw [CoprodI.Word.cons_toList, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hg
    exact hw a ha
  · rw [CoprodI.Word.prod_cons, map_mul, ofCoprodI_of]

private lemma blockWrap (i : Bool) (x : PushoutI φ) (hx : x ∈ fac φ i)
    (hn : x ∉ (base φ).range) (t : PushoutI φ) (ht : Block φ (!i) t) :
    Block φ i (x * t * x⁻¹) := by
  intro w hw hi
  obtain ⟨v, hv, iv, ev⟩ := blockLetter i x⁻¹ ((fac φ i).inv_mem hx)
    (by simpa using hn) w hw hi
  obtain ⟨u, hu, iu, eu⟩ := ht v hv (by rw [iv]; cases i <;> decide)
  obtain ⟨z, hz, iz, ez⟩ := blockLetter i x hx hn u hu (by rw [iu]; cases i <;> decide)
  exact ⟨z, hz, iz, by rw [ez, eu, ev, mul_assoc, mul_assoc]⟩

private lemma blockOutside (inj : ∀ i, Function.Injective (φ i))
    {i x} (h : Block φ i x) : x ∉ (base φ).range := by
  intro hx
  obtain ⟨v, hv, iv, ev⟩ := h .empty (by intro a ha; simp [CoprodI.Word.empty] at ha)
    (by exact nofun)
  rw [CoprodI.Word.prod_empty, map_one, mul_one] at ev
  rw [Reduced.eq_empty_of_mem_range inj hv (ev.symm ▸ hx)] at iv
  cases iv

private lemma subFac (φ : ∀ i, C →* D i) (i : Bool) : (base φ).range ≤ fac φ i := by
  rintro _ ⟨c, rfl⟩
  exact ⟨_, of_apply_eq_base φ i c⟩

private lemma allPaths (w : PushoutI φ) : ∃ i, Path (base φ).range (fac φ) i w := by
  have aux : ∀ x : PushoutI φ, (∃ i, Path (base φ).range (fac φ) i x) →
      ∃ i, Path (base φ).range (fac φ) i (w * x) := by
    induction w using PushoutI.induction_on with
    | of i g => exact fun _ h => pushLetter (subFac φ) (i := i) ⟨g, rfl⟩ h
    | base c => exact fun _ h => pushLetter (subFac φ) (subFac φ true ⟨c, rfl⟩) h
    | mul a b ha hb =>
      intro x hx
      rw [mul_assoc]
      exact ha _ (hb _ hx)
  simpa only [mul_one] using aux 1 ⟨false, .stop (base φ).range.one_mem⟩

private lemma pushReduction (inj : ∀ i, Function.Injective (φ i))
    (mal : IsMalnormal (φ false).range) (w x : PushoutI φ)
    (hx : x ∈ (base φ).range) (hn : x ≠ 1)
    (hy : w * x * w⁻¹ ∈ (base φ).range) : w ∈ fac φ true := by
  have hm : ∀ g ∈ fac φ false, g ∉ (base φ).range → ∀ y ∈ (base φ).range,
      g * y * g⁻¹ ∈ (base φ).range → y = 1 := by
    rintro _ ⟨g, rfl⟩ hg _ ⟨c, rfl⟩ ⟨d, hd⟩
    have hg' : g ∉ (φ false).range := by
      rintro ⟨a, rfl⟩
      exact hg ⟨a, (of_apply_eq_base φ false a).symm⟩
    have h : g * φ false c * g⁻¹ ∈ (φ false).range := by
      refine ⟨d, of_injective inj false ?_⟩
      rw [map_mul, map_mul, map_inv, of_apply_eq_base, of_apply_eq_base, hd]
    rw [← of_apply_eq_base φ false c, mal g hg' _ ⟨c, rfl⟩ h, map_one]
  obtain ⟨i, hw⟩ := allPaths w
  exact (dichotomy (subFac φ) hm (Block φ) blockLetter blockWrap hx hn hw).elim
    And.left (fun h => (blockOutside inj h hy).elim)

end Words

section Amalgam

private abbrev Fam (G H : Type) : Bool → Type
  | false => G
  | true => H

private instance famGroup (G H : Type) [g : Group G] [h : Group H] :
    ∀ i : Bool, Group (Fam G H i)
  | false => g
  | true => h

variable {G H C : Type} [Group G] [Group H] [Group C] (a : C →* G) (b : C →* H)

private def phi : ∀ i, C →* Fam G H i
  | false => a
  | true => b

private lemma phiInj (ha : Function.Injective a) (hb : Function.Injective b) :
    ∀ i, Function.Injective (phi a b i)
  | false => ha
  | true => hb

private lemma agree (c : C) : amalgamInl a b (a c) = amalgamInr a b (b c) := by
  apply mul_inv_eq_one.mp
  unfold amalgamInl amalgamInr
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨c, rfl⟩)

private abbrev left : G →* PushoutI (phi a b) := of (φ := phi a b) false
private abbrev right : H →* PushoutI (phi a b) := of (φ := phi a b) true

private def forward : AmalgamProd a b →* PushoutI (phi a b) :=
  QuotientGroup.lift _ (Coprod.lift (left a b) (right a b)) (by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨c, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Coprod.lift_apply_inl,
      Coprod.lift_apply_inr, mul_inv_eq_one]
    exact (of_apply_eq_base (phi a b) false c).trans (of_apply_eq_base (phi a b) true c).symm)

private lemma forwardL (g : G) : forward a b (amalgamInl a b g) = left a b g :=
  Coprod.lift_apply_inl (left a b) (right a b) g

private lemma forwardR (h : H) : forward a b (amalgamInr a b h) = right a b h :=
  Coprod.lift_apply_inr (left a b) (right a b) h

private def inc : ∀ i, Fam G H i →* AmalgamProd a b
  | false => amalgamInl a b
  | true => amalgamInr a b

private def back : PushoutI (phi a b) →* AmalgamProd a b :=
  PushoutI.lift (inc a b) ((amalgamInl a b).comp a) (φ := phi a b) (by
    intro i
    cases i
    · rfl
    · exact MonoidHom.ext fun c => (agree a b c).symm)

private lemma backL (g : G) : back a b (left a b g) = amalgamInl a b g := by
  unfold back left
  rw [lift_of]
  rfl

private lemma backR (h : H) : back a b (right a b h) = amalgamInr a b h := by
  unfold back right
  rw [lift_of]
  rfl

private lemma forwardInj : Function.Injective (forward a b) := by
  suffices Function.LeftInverse (back a b) (forward a b) from this.injective
  intro w
  obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective (amalgamRel a b) w
  induction v using Coprod.induction_on with
  | inl g =>
    change back a b (forward a b (amalgamInl a b g)) = amalgamInl a b g
    rw [forwardL, backL]
  | inr h =>
    change back a b (forward a b (amalgamInr a b h)) = amalgamInr a b h
    rw [forwardR, backR]
  | mul u v hu hv => rw [map_mul, map_mul, map_mul, hu, hv]

variable {a b}

private lemma injL (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (amalgamInl a b) := by
  intro g h e
  apply of_injective (phiInj a b ha hb) false
  exact (forwardL a b g).symm.trans ((congrArg (forward a b) e).trans (forwardL a b h))

private lemma injR (ha : Function.Injective a) (hb : Function.Injective b) :
    Function.Injective (amalgamInr a b) := by
  intro g h e
  apply of_injective (phiInj a b ha hb) true
  exact (forwardR a b g).symm.trans ((congrArg (forward a b) e).trans (forwardR a b h))

private lemma forwardC (c : C) :
    forward a b (amalgamInl a b (a c)) = base (phi a b) c :=
  (forwardL a b _).trans (of_apply_eq_base (phi a b) false c)

private lemma interEq (ha : Function.Injective a) (hb : Function.Injective b) :
    (amalgamInl a b).range ⊓ (amalgamInr a b).range = amalgamSubgroup a b := by
  apply le_antisymm
  · intro x hx
    have h : forward a b x ∈ (base (phi a b)).range := by
      rw [← inf_of_range_eq_base_range (phiInj a b ha hb) (show false ≠ true by decide)]
      obtain ⟨⟨g, hg⟩, ⟨k, hk⟩⟩ := hx
      exact ⟨⟨g, (forwardL a b g).symm.trans (congrArg (forward a b) hg)⟩,
        ⟨k, (forwardR a b k).symm.trans (congrArg (forward a b) hk)⟩⟩
    obtain ⟨c, hc⟩ := h
    exact ⟨c, forwardInj a b ((forwardC c).trans hc)⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨a c, rfl⟩, ⟨b c, (agree a b c).symm⟩⟩

private lemma reduction (ha : Function.Injective a) (hb : Function.Injective b)
    (mal : IsMalnormal a.range) (w : AmalgamProd a b)
    (hw : ∃ x ∈ amalgamSubgroup a b, x ≠ 1 ∧ w * x * w⁻¹ ∈ amalgamSubgroup a b) :
    w ∈ (amalgamInr a b).range := by
  obtain ⟨x, hx, hn, hy⟩ := hw
  have send : ∀ z ∈ amalgamSubgroup a b, forward a b z ∈ (base (phi a b)).range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, (forwardC c).symm⟩
  have h := send _ hy
  rw [map_mul, map_mul, map_inv] at h
  have ne : forward a b x ≠ 1 :=
    fun e => hn (forwardInj a b (e.trans (map_one _).symm))
  obtain ⟨k, hk⟩ := pushReduction (phiInj a b ha hb) mal _ _ (send _ hx) ne h
  exact ⟨k, forwardInj a b ((forwardR a b k).trans hk)⟩

end Amalgam

section Height

variable {A H : Type} [Group A] [Group H]

private lemma shift (a b x : A) :
    (a⁻¹ * b)⁻¹ * (a⁻¹ * x * a) * (a⁻¹ * b) = b⁻¹ * x * b := by group

private lemma transferHeight (K : Subgroup A) (L : Subgroup H) (f : H →* A)
    (mem : ∀ y, f y ∈ K ↔ y ∈ L) (sub : K ≤ f.range)
    (red : ∀ w : A, (∃ x ∈ K, x ≠ 1 ∧ w * x * w⁻¹ ∈ K) → w ∈ f.range)
    {m : ℕ} (ht : HasHeightLe L m) : HasHeightLe K m := by
  intro g sep
  by_cases h : ∃ x : A, (∀ i, (g i)⁻¹ * x * g i ∈ K) ∧ x ≠ 1
  · obtain ⟨x, hx, hn⟩ := h
    have hr : ∀ i, ∃ y, f y = (g 0)⁻¹ * g i := by
      intro i
      refine red _ ⟨_, hx i, ?_, ?_⟩
      · intro e
        apply hn
        calc
          x = g i * ((g i)⁻¹ * x * g i) * (g i)⁻¹ := by group
          _ = 1 := by rw [e]; group
      · rw [show (g 0)⁻¹ * g i * ((g i)⁻¹ * x * g i) * ((g 0)⁻¹ * g i)⁻¹ =
          (g 0)⁻¹ * x * g 0 by group]
        exact hx 0
    choose k hk using hr
    have sk : ∀ i j, i ≠ j → (k i)⁻¹ * k j ∉ L := by
      intro i j hij hm
      apply sep i j hij
      have hh := (mem _).mpr hm
      rw [map_mul, map_inv, hk, hk, show ((g 0)⁻¹ * g i)⁻¹ * ((g 0)⁻¹ * g j) =
        (g i)⁻¹ * g j by group] at hh
      exact hh
    apply ((ht k sk).image (fun y => g 0 * f y * (g 0)⁻¹)).subset
    intro z hz
    obtain ⟨y, hy⟩ := sub (hz 0)
    refine ⟨y, ?_, ?_⟩
    · intro i
      apply (mem _).mp
      rw [map_mul, map_mul, map_inv, hk, hy, shift]
      exact hz i
    · dsimp
      rw [hy]
      group
  · apply (Set.finite_singleton (1 : A)).subset
    intro x hx
    exact show x = 1 from Classical.byContradiction fun hn => h ⟨x, hx, hn⟩

private lemma amalgamHeight {G C : Type} [Group G] [Group C]
    {a : C →* G} {b : C →* H} {m : ℕ}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (mal : IsMalnormal a.range) (ht : HasHeightLe b.range m) :
    HasHeightLe (amalgamSubgroup a b) m := by
  refine transferHeight _ _ (amalgamInr a b) ?_ ?_ (reduction ha hb mal) ht
  · intro y
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, injR ha hb ((agree a b c).symm.trans hc)⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, agree a b c⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨b c, (agree a b c).symm⟩

private lemma basicHeight (K : Subgroup A) :
    ((K : Set A).Finite → HasHeightLe K 0) ∧
    (IsMalnormal K → HasHeightLe K 1) ∧
    (HasHeightLe K 1 → ∀ g : A, g ∉ K →
      ({x : A | x ∈ K ∧ g⁻¹ * x * g ∈ K}).Finite) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hf g _
    apply (hf.image (fun x => g 0 * x * (g 0)⁻¹)).subset
    intro x hx
    exact ⟨_, hx 0, by dsimp; group⟩
  · intro hm g sep
    apply (Set.finite_singleton (1 : A)).subset
    intro x hx
    have e := hm _ (sep 1 0 (by decide)) _ (hx 0) (by
      rw [show (g 1)⁻¹ * g 0 * ((g 0)⁻¹ * x * g 0) * ((g 1)⁻¹ * g 0)⁻¹ =
        (g 1)⁻¹ * x * g 1 by group]
      exact hx 1)
    change x = 1
    calc
      x = g 0 * ((g 0)⁻¹ * x * g 0) * (g 0)⁻¹ := by group
      _ = 1 := by rw [e]; group
  · intro ht g hg
    let u : Fin (1 + 1) → A := fun i => if i = 0 then 1 else g
    have sep : ∀ i j, i ≠ j → (u i)⁻¹ * u j ∉ K := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [u]
    apply (ht u sep).subset
    intro x hx i
    dsimp [u]
    split
    · simpa using hx.1
    exact hx.2

end Height

end OMA.S_mo_496565.Helper

open OMA.S_mo_496565.Helper

theorem OMA.solution : type_of% @OMA.S_mo_496565.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H C _ _ _ a b ha hb
    exact ⟨injL ha hb, injR ha hb, agree a b, interEq ha hb⟩
  · intro G H C _ _ _ a b ha hb mal
    exact reduction ha hb mal
  · intro G H C _ _ _ a b m ha hb mal ht
    exact amalgamHeight ha hb mal ht
  · intro A _ K
    exact basicHeight K

import OMAStatements.S_mo_499544

open OMA.S_mo_499544

namespace Reduction499544

variable {R : Type} [CommRing R] {σ : R →+* R} {r p : ℕ}
  {X Y Z : Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
  {F : FilteredFrobenius σ r X} {A : FilteredFrobenius σ r Y}
  {D : FilteredFrobenius σ r Z} (P : PeriodMaps p A D)

lemma assemble (u : ℕ → Hom F D) (h0 : p • u 0 = 0)
    (ht : ∀ n, p • u (n+1) = u n) :
    ∃ f : Hom F A, ∀ n, postcompose (P.j n) f = u n := by
  have hk (n : ℕ) : p ^ (n+1) • u n = 0 := by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [pow_succ, mul_smul, ht, ih]
  have hx (x : X) : ∃ a, ∀ n, (P.j n).val a = (u n).val x := by
    apply P.complete (fun n => homEval x (u n))
    · intro n
      rw [← map_nsmul, hk, map_zero]
    · intro n
      rw [← map_nsmul, ht]
  choose b hb using hx
  let f : X →ₗ[R] Y :=
    { toFun := b
      map_add' := by
        intro x y
        apply P.separated
        funext n
        simp only [hb, map_add]
      map_smul' := by
        intro c x
        apply P.separated
        funext n
        simp only [hb, map_smul, RingHom.id_apply] }
  have hf : Preserves F A f := by
    intro i x
    have hm : b x ∈ A.fil i := by
      apply P.fil_reflect
      intro n
      rw [hb]
      exact ((u n).property i x).choose
    refine ⟨hm, ?_⟩
    apply P.separated
    funext n
    obtain ⟨hy, ey⟩ := (P.j n).property i ⟨b x, hm⟩
    obtain ⟨hz, ez⟩ := (u n).property i x
    exact ey.symm.trans ((congrArg (D.phi i) (Subtype.ext (hb x n))).trans
      (ez.trans (hb _ n).symm))
  exact ⟨⟨f, hf⟩, fun n => Subtype.ext (LinearMap.ext fun x => hb x n)⟩

lemma step (f : Hom F A) (n : ℕ) :
    p • postcompose (P.j (n+1)) f = postcompose (P.j n) f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change homEval x (p • postcompose (P.j (n+1)) f) = (P.j n).val (f.val x)
  rw [map_nsmul]
  exact P.transition n _

lemma kernel :
    (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
  ext f
  constructor
  · rintro ⟨g, rfl⟩
    change compare P (p • g) = 0
    rw [map_nsmul]
    apply Subtype.ext
    exact (compare P g).property
  · intro hf
    have h : postcompose (P.j 0) f = 0 :=
      congrArg Subtype.val (show compare P f = 0 from hf)
    obtain ⟨g, hg⟩ := assemble P (fun n => postcompose (P.j (n+1)) f)
      ((step P f 0).trans h) (fun n => step P f (n+1))
    refine ⟨g, ?_⟩
    change p • g = f
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply P.separated
    funext n
    have e : postcompose (P.j n) (p • g) = postcompose (P.j n) f := by
      rw [map_nsmul, hg, step]
    exact congrArg (homEval x) e

lemma onto (hExact : ∀ (n : ℕ) (f : Hom F D), p ^ (n + 1) • f = 0 →
    ∃ f' : Hom F D, p • f' = f) :
    Function.Surjective (compare (F := F) P) := by
  intro t
  let B := fun n : ℕ => {f : Hom F D // p ^ (n+1) • f = 0}
  have nextLevel (n : ℕ) (f : B n) : ∃ g : B (n+1), p • g.val = f.val := by
    obtain ⟨g, hg⟩ := hExact n f.val f.property
    exact ⟨⟨g, by rw [pow_succ, mul_smul, hg]; exact f.property⟩, hg⟩
  choose s hs using nextLevel
  have ht : p • t.val = 0 := t.property
  let u : ∀ n, B n := Nat.rec (motive := B) ⟨t.val, by simpa using ht⟩ s
  obtain ⟨f, hf⟩ := assemble P (fun n => (u n).val) ht (fun n => hs n (u n))
  exact ⟨f, Subtype.ext (hf 0)⟩

end Reduction499544

open Reduction499544

theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  intro p hp k hk hfin hchar r hr M L V G m l v mM mL mV free finite grp
    F hF A D P gA gD hA hD hG hExact
  let e := (QuotientAddGroup.quotientAddEquivOfEq (kernel (F := F) P)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (compare P) (onto P hExact))
  have he (f : Hom F A) : e (QuotientAddGroup.mk f) = compare P f := rfl
  refine ⟨e, he, ?_⟩
  intro g f
  rw [he, he]
  exact Subtype.ext (Subtype.ext (LinearMap.ext fun x => hG 0 g (f.val x)))

import OMAStatements.S_mo_234616
import Mathlib.Tactic.Ring

open OMA.S_mo_234616

namespace DescentProof

universe w

variable {G X R : Type*} {Y U : Type w} [Group G] [CommGroup U] [CommRing R]

private lemma criterion {A : GroupAction G X} (q : OrbitQuotient A Y)
    (c : LineBundleCocycle A U) : DescendsAlong q c ↔ StabilizersActTrivially c := by
  constructor
  · rintro ⟨u, _, hu⟩ x g hx
    rw [← hu, hx, mul_inv_cancel]
  intro hs
  have same (x : X) (a b : G) (h : A.act a x = A.act b x) :
      c.val a x = c.val b x := by
    have fix : A.act (b⁻¹ * a) x = x := by
      rw [A.act_mul, h, ← A.act_mul, inv_mul_cancel, A.act_one]
    calc
      c.val a x = c.val (b * (b⁻¹ * a)) x := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = c.val b x := by rw [c.val_mul, fix, hs x _ fix, mul_one]
  let s := fun y => Classical.choose (q.proj_surj y)
  have ex (x : X) : ∃ a, A.act a (s (q.proj x)) = x :=
    (q.proj_eq_iff _ _).mp (Classical.choose_spec (q.proj_surj (q.proj x)))
  let t := fun x => Classical.choose (ex x)
  have ht (x : X) : A.act (t x) (s (q.proj x)) = x := Classical.choose_spec (ex x)
  have hq (g : G) (x : X) : q.proj (A.act g x) = q.proj x :=
    ((q.proj_eq_iff _ _).mpr ⟨g, rfl⟩).symm
  refine ⟨fun x => c.val (t x) (s (q.proj x)), hq, ?_⟩
  intro g x
  have h := ht (A.act g x)
  rw [hq] at h
  dsimp only
  rw [hq, same (s (q.proj x)) (t (A.act g x)) (g * t x) (by rw [h, A.act_mul, ht]),
    c.val_mul, ht, mul_inv_cancel_right]

private lemma inertia {α : RingGroupAction G R} (χ : RingCocycle α)
    (I : RingIdeal R) (gen : GeneratedByInvariants χ) (g : G)
    (hg : InInertiaGroup α I g) : I.mem (χ.val g - 1) := by
  obtain ⟨l, hl, he⟩ := gen
  suffices I.mem ((l.foldr (fun p acc => p.1 * p.2 + acc) 0) * (χ.val g - 1)) by
    rwa [he, one_mul] at this
  clear he
  induction l with
  | nil => simpa using I.zero_mem
  | cons p l ih =>
    have hp := hl p (by simp) g
    have hm := I.mul_mem_left (-χ.val g) (hg p.2)
    have eq : -χ.val g * (α.act g p.2 - p.2) = p.2 * (χ.val g - 1) := by
      calc
        _ = p.2 * χ.val g - α.act g p.2 * χ.val g := by ring
        _ = _ := by rw [hp, mul_sub, mul_one]
    rw [eq] at hm
    rw [List.foldr_cons, add_mul, mul_assoc]
    exact I.add_mem (I.mul_mem_left p.1 hm) (ih fun a ha => hl a (List.mem_cons_of_mem _ ha))

end DescentProof

open DescentProof

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ X Y U _ A q c
    exact criterion q c
  · intro G _ X Y U _ A q c e he
    suffices h : StabilizersActTrivially (cocyclePow c e) from
      ⟨h, (criterion q _).mpr h⟩
    intro x g hx
    have h1 : c.val 1 x = 1 := by
      apply mul_right_cancel (b := c.val 1 x)
      calc
        _ = c.val (1 * 1) x := by rw [c.val_mul, A.act_one]
        _ = _ := by rw [one_mul, one_mul]
    have hp (n : Nat) : grpPow (c.val g x) n = c.val (grpPow g n) x := by
      induction n with
      | zero => exact h1.symm
      | succ n ih => rw [grpPow, grpPow, c.val_mul, hx, ih]
    change grpPow (c.val g x) e = 1
    rw [hp, he, h1]
  · intro G _ R _ α χ
    refine ⟨?_, ⟨?_, ?_, ?_⟩, inertia χ⟩
    · refine ⟨⟨fun g b => α.act g b * χ.val g, ?_, ?_⟩, fun _ _ => rfl⟩
      · intro b
        have h := χ.val_mul 1 1
        rw [one_mul, α.act_one] at h
        have h1 := congrArg (fun r => r * χ.inv 1) h
        rw [χ.val_inv, mul_assoc, χ.val_inv, mul_one] at h1
        rw [α.act_one, ← h1, mul_one]
      · intro g h b
        rw [α.act_mul, χ.val_mul, α.act_ring_mul]
        ring
    · intro g
      have h := α.act_add g 0 0
      rw [zero_add] at h
      have hz : α.act g 0 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
      rw [hz, zero_mul]
    · intro a b ha hb g
      rw [α.act_add, add_mul, ha g, hb g]
    · intro r b hr hb g
      rw [α.act_ring_mul, hr g, mul_assoc, hb g]
  · have hf : InInertiaGroup conjAction ramifiedIdeal C2.flip := by
      intro r
      exact ⟨0, show r.re - r.re = 3 * 0 by omega⟩
    refine ⟨hf, ?_, ?_⟩
    · intro gen
      obtain ⟨k, hk⟩ := inertia signCocycle ramifiedIdeal gen C2.flip hf
      change (-1 : Int) - 1 = 3 * k at hk
      omega
    · refine ⟨[(1, 1)], ?_, by simp⟩
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      intro g
      cases g <;> rfl

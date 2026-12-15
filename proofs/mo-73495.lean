import OMAStatements.S_mo_73495
import Mathlib.Data.Countable.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_73495

namespace Six

lemma related {P : DirPoset} (D : DirSys P) {x y : Σ i, D.G i}
    (h : Quot.mk (DirEquiv D) x = Quot.mk (DirEquiv D) y) : DirEquiv D x y := by
  let s : Setoid (Σ i, D.G i) := {
    r := DirEquiv D
    iseqv := by
      constructor
      · intro a
        exact ⟨_, P.le_refl a.1, P.le_refl a.1, rfl⟩
      · rintro a b ⟨k, u, v, e⟩
        exact ⟨k, v, u, e.symm⟩
      · rintro a b c ⟨i, u, v, e⟩ ⟨j, w, t, l⟩
        obtain ⟨k, p, q⟩ := P.directed i j
        refine ⟨k, P.le_trans u p, P.le_trans t q, ?_⟩
        rw [← D.map_trans u p, ← D.map_trans t q, e, ← l, D.map_trans, D.map_trans] }
  exact @Quotient.exact _ s x y h

lemma direct {P : DirPoset} {A B C : DirSys P} (f : DirSysHom A B) (g : DirSysHom B C)
    (h : ∀ i, let _ := C.inst i
              ∀ y, g.hom i y = 0 ↔ ∃ x, f.hom i x = y) : IsDirColimExactAt f g := by
  intro y
  constructor
  · refine Quot.inductionOn y ?_
    rintro ⟨i, b⟩ e
    let _ := C.inst P.base
    obtain ⟨k, u, v, l⟩ := related C (x := ⟨i, g.hom i b⟩) (y := ⟨P.base, 0⟩) e
    change C.map u (g.hom i b) = _ at l
    rw [g.comm, C.map_zero] at l
    obtain ⟨a, ha⟩ := (h k _).mp l
    refine ⟨Quot.mk (DirEquiv A) ⟨k, a⟩, ?_⟩
    change Quot.mk (DirEquiv B) ⟨k, f.hom k a⟩ = _
    apply Quot.sound
    exact ⟨k, P.le_refl k, u, (B.map_refl k _).trans ha⟩
  · rintro ⟨x, rfl⟩
    refine Quot.inductionOn x ?_
    rintro ⟨i, a⟩
    obtain ⟨k, u, v⟩ := P.directed i P.base
    unfold dirZero
    change Quot.mk (DirEquiv C) ⟨i, g.hom i (f.hom i a)⟩ = _
    apply Quot.sound
    refine ⟨k, u, v, ?_⟩
    dsimp
    rw [(h i _).mpr ⟨a, rfl⟩, C.map_zero, C.map_zero]

lemma liftSeq {A B C : NatInvSys} (f : NatInvHom A B) (g : NatInvHom B C)
    (h : ∀ n y, let _ := C.inst n; g.hom n y = 0 ↔ ∃ x, f.hom n x = y)
    (s : ∀ n z, ∃ y, g.hom n y = z) (t : ∀ n a, ∃ a', A.t n a' = a)
    (z : InvLim C) : ∃ y : InvLim B, invLimMap g y = z := by
  let F := fun n => { b : B.G n // g.hom n b = z.val n }
  have step (n : Nat) (b : F n) : ∃ c : F (n+1), B.t n c.val = b.val := by
    let _ := B.inst n
    let _ := B.inst (n+1)
    let _ := C.inst n
    let _ := C.inst (n+1)
    obtain ⟨y, hy⟩ := s (n+1) (z.val (n+1))
    have hz : g.hom n (b.val - B.t n y) = 0 := by
      apply add_right_cancel (b := g.hom n (B.t n y))
      rw [← g.hom_add, sub_add_cancel, zero_add, b.property, ← g.comm, hy, z.property]
    obtain ⟨a, ha⟩ := (h n _).mp hz
    obtain ⟨u, hu⟩ := t n a
    refine ⟨⟨f.hom (n+1) u + y, ?_⟩, ?_⟩
    · rw [g.hom_add, (h (n+1) _).mpr ⟨u, rfl⟩, zero_add, hy]
    · dsimp
      rw [B.t_add, f.comm, hu, ha, sub_add_cancel]
  obtain ⟨b, hb⟩ := s 0 (z.val 0)
  let y : ∀ n, F n := Nat.rec (motive := F) ⟨b, hb⟩ fun n x => (step n x).choose
  exact ⟨⟨fun n => (y n).val, fun n => (step n (y n)).choose_spec⟩,
    Subtype.ext (funext fun n => (y n).property)⟩

lemma powCast (n : Nat) : twoPowInt n = ((2 ^ n : Nat) : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [twoPowInt, ih, Nat.pow_succ, Int.natCast_mul, Int.mul_comm]; rfl

lemma residue (n : Nat) (b : Int) :
    ((modTwoPow n b).val : Int) = b % (2 ^ n : Nat) := by
  have hp : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma avoid (n : Nat) (x : Fin (2 ^ n)) (b : Int) :
    ∃ y : Fin (2 ^ (n+1)), projTwoPow n y = x ∧ modTwoPow (n+1) b ≠ y := by
  have hp := x.isLt
  have e : 2 ^ (n+1) = 2 ^ n * 2 := Nat.pow_succ _ _
  let u : Fin (2 ^ (n+1)) := ⟨x.val, by omega⟩
  let v : Fin (2 ^ (n+1)) := ⟨x.val + 2 ^ n, by omega⟩
  by_cases h : modTwoPow (n+1) b = u
  · refine ⟨v, Fin.ext ?_, ?_⟩
    · exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt hp)
    · rw [h]
      intro he
      have hh := congrArg Fin.val he
      change x.val = x.val + 2 ^ n at hh
      omega
  · exact ⟨u, Fin.ext (Nat.mod_eq_of_lt hp), h⟩

lemma diagonal : ∃ c : ∀ n : Nat, Fin (2 ^ n),
    (∀ n, projTwoPow n (c (n + 1)) = c n) ∧
    ¬ ∃ b : Int, ∀ n, modTwoPow n b = c n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat Int
  let c : ∀ n : Nat, Fin (2 ^ n) := Nat.rec (motive := fun n => Fin (2 ^ n))
    ⟨0, by decide⟩ fun n x => (avoid n x (f n)).choose
  refine ⟨c, fun n => (avoid n (c n) (f n)).choose_spec.1, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨n, rfl⟩ := hf b
  exact (avoid n (c n) (f n)).choose_spec.2 (hb (n+1))

end Six

open Six

theorem OMA.solution : type_of% @OMA.S_mo_73495.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B C D E F G _ _ _ _ _ _ _ i p d j q e β γ r l h a b c u v
    refine ⟨?_, a, b, c, u, ?_⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := (h (γ.toFun y)).mp (by rw [r, hy])
        exact ⟨x, (congrArg β.toFun hx).trans (r y)⟩
      · rintro ⟨x, rfl⟩
        exact (h _).mpr ⟨x, rfl⟩
    · intro y
      change β.toFun (e.toFun y) = 0 ↔ _
      rw [← v y]
      constructor
      · intro hy
        rw [← l (e.toFun y), hy, γ.map_zero]
      · intro hy
        rw [hy, β.map_zero]
  · intro P A B C D E F i p d j q e h
    exact ⟨direct e i fun k => (h k).1,
      direct i p fun k => (h k).2.1,
      direct p d fun k => (h k).2.2.1,
      direct d j fun k => (h k).2.2.2.1,
      direct j q fun k => (h k).2.2.2.2.1,
      direct q e fun k => (h k).2.2.2.2.2⟩
  · intro A B C f g inj h
    refine ⟨?_, ?_, liftSeq f g h⟩
    · intro x y he
      exact Subtype.ext (funext fun n => inj n _ _
        (congrArg (fun w : InvLim B => w.val n) he))
    · intro y
      constructor
      · intro he
        have pre (n : Nat) : ∃ a, f.hom n a = y.val n :=
          (h n _).mp (congrArg (fun w : InvLim C => w.val n) he)
        refine ⟨⟨fun n => (pre n).choose, ?_⟩, Subtype.ext (funext fun n => (pre n).choose_spec)⟩
        intro n
        apply inj n
        rw [← f.comm, (pre (n+1)).choose_spec, y.property, (pre n).choose_spec]
      · rintro ⟨x, rfl⟩
        exact Subtype.ext (funext fun n => (h n _).mpr ⟨x.val n, rfl⟩)
  · refine ⟨?_, ?_, ?_, ?_, ?_, diagonal⟩
    · intro n a b he
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
      rw [powCast] at he
      exact Int.eq_of_mul_eq_mul_left (by omega) he
    · intro n b
      rw [powCast]
      have hd := Int.dvd_iff_emod_eq_zero (b := b) (a := ((2 ^ n : Nat) : Int))
      have hr := residue n b
      constructor
      · intro he
        obtain ⟨a, ha⟩ := hd.mpr (by omega)
        exact ⟨a, ha.symm⟩
      · rintro ⟨a, ha⟩
        have hm := hd.mp ⟨a, ha.symm⟩
        omega
    · intro n c
      refine ⟨c.val, Fin.ext ?_⟩
      have he := residue n c.val
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
      omega
    · intro n a
      rw [twoPowInt, Int.mul_comm 2 (twoPowInt n), Int.mul_assoc]
    · intro n b
      apply Fin.ext
      apply Int.ofNat_inj.mp
      unfold projTwoPow
      dsimp only
      rw [Int.natCast_mod, residue, residue]
      apply Int.emod_emod_of_dvd
      exact ⟨2, by rw [Nat.pow_succ, Int.natCast_mul]; rfl⟩

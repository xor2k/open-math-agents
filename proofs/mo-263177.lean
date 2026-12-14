import OMAStatements.S_mo_263177
import Mathlib

open OMA.S_mo_263177

namespace ABProof

variable {R : CommRingObj} {L M N : ModObj R}

lemma cancel (M : ModObj R) (x y : M.carrier)
    (h : M.add (M.neg x) y = M.zero) : x = y := by
  calc
    x = M.add x M.zero := by rw [M.add_comm, M.zero_add]
    _ = y := by rw [← h, ← M.add_assoc, M.add_comm x, M.add_left_neg, M.zero_add]

lemma mz (f : ModHom M N) : f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have e := congrArg (N.add (N.neg (f.toFun M.zero))) h
  rw [← N.add_assoc, N.add_left_neg, N.zero_add] at e
  exact e.symm

lemma inj (f : ModHom M N) (h : ∀ x, f.toFun x = N.zero → x = M.zero) :
    IsInj f := by
  intro x y he
  apply cancel
  apply h
  rw [f.map_add, ← he, ← f.map_add, M.add_left_neg, mz]

lemma kill {f : ModHom L M} {g : ModHom M N} (e : IsExact f g)
    {S : MultSet R} (t : IsSTorsion S L) (x) (hx : g.toFun x = N.zero) :
    ∃ s, S.mem s ∧ M.smul s x = M.zero := by
  obtain ⟨y, rfl⟩ := e.2 x hx
  obtain ⟨s, hs, hy⟩ := t y
  exact ⟨s, hs, by rw [← f.map_smul, hy, mz]⟩

variable (F : OrbitFiltration R)

lemma square (i q x) :
    (abDiff F (i+1) (q+1)).toFun ((abDiff F i q).toFun x) =
      (F.H_rel (i+2) (q+2)).zero := by
  simp only [abDiff, (F.exact_rel (i+1) (q+1)).1, mz]

lemma sur (i q) (h : IsInj (F.γ i (q+1))) : IsSurj (F.δ i q) := by
  intro y
  apply (F.exact_conn i q).2
  apply h
  rw [(F.exact_pair i (q+1)).1, mz]

lemma equivAB (k : Nat) :
    (∀ j q, j ≤ k+1 → IsInj (F.γ j (q+j))) ↔
    (∀ q, IsInj (F.γ 0 q) ∧ IsExact (F.γ 0 q) (abDiff F 0 q) ∧
      (∀ i, i < k → IsExact (abDiff F i (q+i)) (abDiff F (i+1) (q+i+1)))) := by
  constructor
  · intro h q
    refine ⟨h 0 q (by omega), ⟨?_, ?_⟩, ?_⟩
    · intro x
      simp only [abDiff, (F.exact_rel 0 q).1, mz]
    · intro y hy
      apply (F.exact_rel 0 q).2
      apply h 1 q (by omega)
      rw [mz]
      exact hy
    · intro i hi
      refine ⟨square F i (q+i), ?_⟩
      intro y hy
      have e : (F.δ (i+1) (q+i+1)).toFun y = (F.H_pair (i+2) (q+i+2)).zero := by
        apply h (i+2) q (by omega)
        exact hy.trans (mz (F.γ (i+2) (q+i+2))).symm
      obtain ⟨z, hz⟩ := (F.exact_rel _ _).2 y e
      have hi' := h i (q+1) (by omega)
      rw [show q+1+i = q+i+1 by omega] at hi'
      obtain ⟨x, rfl⟩ := sur F i (q+i) hi' z
      exact ⟨x, hz⟩
  · intro h j
    induction j with
    | zero => exact fun q _ => (h q).1
    | succ j ih =>
      intro q hj
      apply inj
      intro x hx
      have hi := ih (q+1) (by omega)
      rw [show q+1+j = q+j+1 by omega] at hi
      obtain ⟨y, rfl⟩ := sur F j (q+j) hi x
      have hy : (abDiff F j (q+j)).toFun y = (F.H_rel (j+1) (q+j+1)).zero := hx
      cases j with
      | zero =>
        obtain ⟨z, rfl⟩ := (h q).2.1.2 y hy
        exact (F.exact_rel 0 q).1 z
      | succ i =>
        obtain ⟨z, rfl⟩ := ((h q).2.2 i (by omega)).2 y hy
        exact (F.exact_rel (i+1) (q+i+1)).1 _

abbrev Z : CommRingObj where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

def zm (A : Type) [AddCommGroup A] : ModObj Z where
  carrier := A
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := fun (n : ℤ) x => n • x
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  one_smul := one_smul ℤ
  mul_smul := fun (r s : ℤ) x => mul_smul r s x
  smul_add := fun (r : ℤ) x y => smul_add r x y
  add_smul := fun (r s : ℤ) x => add_smul r s x

abbrev V := freeMod4 Z
abbrev W := zm (ZMod 4 × ZMod 2)
abbrev U := zm (ZMod 2)

def ident : ModHom V V := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def scale : ModHom V V where
  toFun x := ((4 : ℤ) * x.1, x.2)
  map_add x y := by simp [V, freeMod4, Z, mul_add]
  map_smul r x := by simp [V, freeMod4, Z, mul_left_comm]

def reduce : ModHom V W where
  toFun x := (((x.1 : ℤ) : ZMod 4), (0 : ZMod 2))
  map_add x y := by simp [V, W, freeMod4, Z, zm]
  map_smul r x := by simp [V, W, freeMod4, Z, zm, zsmul_eq_mul]

def proj : ModHom W U where
  toFun x := x.2
  map_add _ _ := rfl
  map_smul _ _ := rfl

lemma exact₀ : IsExact scale reduce := by
  constructor
  · intro x
    change ((((4 : ℤ) * x.1 : ℤ) : ZMod 4), (0 : ZMod 2)) = (0, 0)
    exact Prod.ext ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 ⟨x.1, rfl⟩) rfl
  · intro y h
    have e : ((y.1 : ℤ) : ZMod 4) = 0 := congrArg Prod.fst h
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 e
    exact ⟨(a, y.2), Prod.ext ha.symm rfl⟩

lemma exact₁ : IsExact reduce proj := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨a,b⟩ h
  refine ⟨((a.val : ℤ), 0, 0, 0), Prod.ext ?_ (Eq.symm h)⟩
  change ((a.val : ℤ) : ZMod 4) = a
  simp

lemma reg (x : V.carrier) (h : V.smul (2 : ℤ) x = V.zero) : x = V.zero := by
  simp [V, freeMod4, Z, Prod.ext_iff] at h ⊢
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

lemma scaleInj : IsInj scale := by
  intro x y h
  simp [scale, Prod.ext_iff, V, freeMod4, Z] at h ⊢
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2))

lemma ann : ∀ y, W.smul (Z.mul (2 : ℤ) (2 : ℤ)) y = W.zero := by
  change ∀ y : ZMod 4 × ZMod 2, (2 * 2 : ℤ) • y = 0
  decide

lemma nonann : ∃ y, W.smul (2 : ℤ) y ≠ W.zero := by
  exact ⟨((1 : ZMod 4), (0 : ZMod 2)), by change (2 : ℤ) • ((1 : ZMod 4), (0 : ZMod 2)) ≠ 0; decide⟩

lemma lastAnn : ∀ y, U.smul (2 : ℤ) y = U.zero := by
  change ∀ y : ZMod 2, (2 : ℤ) • y = 0
  decide

end ABProof

open ABProof

theorem OMA.solution : type_of% @OMA.S_mo_263177.main := by
  refine ⟨?_, fun _ F k => equivAB F k, ?_⟩
  · intro R C F
    refine ⟨fun k _ h S hs => h S (C.mono k S hs), square F, ?_, ?_, ?_⟩
    · intro i q h h' S hs
      refine ⟨kill (F.exact_pair i q) (h S hs), ?_⟩
      intro y
      obtain ⟨s, he, ht⟩ := h' S hs ((F.δ i q).toFun y)
      exact ⟨s, he, (F.exact_rel i q).2 _ (by rw [(F.δ i q).map_smul, ht])⟩
    · intro i q h S hs y hy
      obtain ⟨s, he, ht⟩ := kill (F.exact_pair (i+1) (q+1)) (h S hs)
        ((F.δ i q).toFun y) hy
      exact ⟨s, he, (F.exact_rel i q).2 _ (by rw [(F.δ i q).map_smul, ht])⟩
    · intro k h t
      apply (equivAB F k).mp
      intro j q hj
      apply inj
      intro x hx
      obtain ⟨y, rfl⟩ := (F.exact_pair j (q+j)).2 x hx
      exact t j q hj _ (F.β j (q+j)) (h j q hj) y
  · intro _
    refine ⟨Z, (2 : ℤ), (2 : ℤ), V, V, W, U, ident, ident, scale, reduce, proj,
      fun _ => rfl, fun _ => rfl, scaleInj, exact₀, exact₁,
      fun y => ⟨((0 : ZMod 4), y), rfl⟩, reg, reg, ann, nonann, nonann,
      ⟨(1 : ZMod 2), ?_⟩, lastAnn, lastAnn⟩
    exact one_ne_zero (α := ZMod 2)

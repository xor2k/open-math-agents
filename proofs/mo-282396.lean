import OMAStatements.S_mo_282396
import Mathlib

namespace OMA.Mo282396

open OMA.S_mo_282396

variable {G Gamma : Type} {GG : GaloisGroup G Gamma}

private lemma dc_refl (P : KParabolic GG) (n : G) : InDoubleCoset P n n :=
  ⟨GG.grpG.one, GG.grpG.one, P.one_mem, P.one_mem, by
    rw [GG.grpG.one_mul, GG.grpG.mul_one]⟩

private lemma dc_trans {P : KParabolic GG} {n x y : G}
    (hnx : InDoubleCoset P n x) (hxy : InDoubleCoset P x y) : InDoubleCoset P n y := by
  rcases hnx with ⟨p, q, hp, hq, rfl⟩
  rcases hxy with ⟨a, b, ha, hb, rfl⟩
  refine ⟨GG.grpG.mul a p, GG.grpG.mul q b, P.mul_mem ha hp, P.mul_mem hq hb, ?_⟩
  simp only [GG.grpG.mul_assoc]

private lemma dc_symm {P : KParabolic GG} {n x : G}
    (h : InDoubleCoset P n x) : InDoubleCoset P x n := by
  rcases h with ⟨p, q, hp, hq, rfl⟩
  refine ⟨GG.grpG.inv p, GG.grpG.inv q, P.inv_mem hp, P.inv_mem hq, ?_⟩
  rw [← GG.grpG.mul_assoc (GG.grpG.inv p) (GG.grpG.mul p n) q,
    ← GG.grpG.mul_assoc (GG.grpG.inv p) p n, GG.grpG.mul_left_inv, GG.grpG.one_mul,
    GG.grpG.mul_assoc n q (GG.grpG.inv q), GG.grpG.mul_right_inv, GG.grpG.mul_one]

private lemma dc_act {P : KParabolic GG} {n x : G} (γ : Gamma)
    (h : InDoubleCoset P n x) : InDoubleCoset P (GG.act γ n) (GG.act γ x) := by
  rcases h with ⟨p, q, hp, hq, rfl⟩
  exact ⟨GG.act γ p, GG.act γ q, P.galois_stable γ hp, P.galois_stable γ hq, by
    simp only [GG.act_op_mul]⟩

private lemma defined_iff {P : KParabolic GG} {n : G} :
    DoubleCosetDefinedOverK P n ↔ ∀ γ, InDoubleCoset P n (GG.act γ n) :=
  ⟨fun h γ => h γ n (dc_refl P n), fun h γ _ hx => dc_trans (h γ) (dc_act γ hx)⟩

private lemma point_defined {P : KParabolic GG} {n : G}
    (h : DoubleCosetHasKPoint P n) : DoubleCosetDefinedOverK P n := by
  rcases h with ⟨g, hg, hng⟩
  apply defined_iff.mpr
  intro γ
  have hgn := dc_act γ (dc_symm hng)
  rw [hg γ] at hgn
  exact dc_trans hng hgn

private lemma borel_tits (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (W : G → Prop) (h : HasBorelTitsDecomp P W) (n : G) :
    DoubleCosetHasKPoint P n ↔
      ∃ w, W w ∧ ∀ x, InDoubleCoset P n x ↔ InDoubleCoset P w x := by
  constructor
  · rintro ⟨g, hg, hng⟩
    rcases h.2 g hg with ⟨w, p, q, hw, hp, _, hq, _, he⟩
    have hwg : InDoubleCoset P w g := ⟨p, q, hp, hq, he⟩
    have hwn := dc_trans hwg (dc_symm hng)
    exact ⟨w, hw, fun _ => ⟨dc_trans hwn, dc_trans (dc_symm hwn)⟩⟩
  · rintro ⟨w, hw, he⟩
    exact ⟨w, h.1 w hw, (he w).mpr (dc_refl P w)⟩

private lemma cocycle_point (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (hH : HasTrivialH1 P) (n : G) (h : AdmitsCocycleShift P n) :
    DoubleCosetHasKPoint P n := by
  rcases h with ⟨c, d, hc, hd, hn⟩
  rcases hH c hc with ⟨a, ha, hca⟩
  rcases hH d hd with ⟨b, hb, hdb⟩
  refine ⟨GG.grpG.mul (GG.grpG.mul a n) (GG.grpG.inv b), ?_,
    ⟨a, GG.grpG.inv b, ha, P.inv_mem hb, rfl⟩⟩
  intro γ
  have hac : GG.grpG.mul a (c γ) = GG.act γ a := by
    rw [hca γ, ← GG.grpG.mul_assoc, GG.grpG.mul_right_inv, GG.grpG.one_mul]
  have hleft : GG.grpG.mul (GG.act γ a) (GG.grpG.inv (c γ)) = a := by
    rw [← hac, GG.grpG.mul_assoc, GG.grpG.mul_right_inv, GG.grpG.mul_one]
  have hright : GG.grpG.mul (d γ) (GG.grpG.inv (GG.act γ b)) = GG.grpG.inv b := by
    rw [hdb γ, GG.grpG.mul_assoc, GG.grpG.mul_right_inv, GG.grpG.mul_one]
  rw [GG.act_op_mul, GG.act_op_mul, GG.act_op_inv, hn γ,
    ← GG.grpG.mul_assoc (GG.act γ a) (GG.grpG.mul (GG.grpG.inv (c γ)) n) (d γ),
    ← GG.grpG.mul_assoc (GG.act γ a) (GG.grpG.inv (c γ)) n, hleft,
    GG.grpG.mul_assoc (GG.grpG.mul a n) (d γ) (GG.grpG.inv (GG.act γ b)), hright]

private lemma dc_mem {P : KParabolic GG} (Q : IntermediateParabolic P) {n g : G}
    (hn : Q.mem n) (h : InDoubleCoset P n g) : Q.mem g := by
  rcases h with ⟨p, q, hp, hq, rfl⟩
  exact Q.mul_mem (Q.mul_mem (Q.contains_P hp) hn) (Q.contains_P hq)

private lemma descend (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (h : ∀ n, DoubleCosetDefinedOverK P n → DoubleCosetHasKPoint P n)
    (Q : IntermediateParabolic P) (n : G) (hn : Q.mem n)
    (hd : DoubleCosetDefinedOverK P n) :
    ∃ g, IsKPoint GG g ∧ Q.mem g ∧ InDoubleCoset P n g := by
  rcases h n hd with ⟨g, hg, hng⟩
  exact ⟨g, hg, dc_mem Q hn hng, hng⟩

private lemma rank_one (GG : GaloisGroup G Gamma) (P : KParabolic GG)
    (Q : IntermediateParabolic P) (s : G) (h : HasSplitRankOneDecomp Q s)
    (n : G) (hn : Q.mem n) (_ : DoubleCosetDefinedOverK P n) :
    DoubleCosetHasKPoint P n ↔ InDoubleCoset P GG.grpG.one n ∨ InDoubleCoset P s n := by
  constructor
  · rintro ⟨g, hg, hng⟩
    have hgn := dc_symm hng
    exact (h.2.2.2 g hg (dc_mem Q hn hng)).imp
      (fun hw => dc_trans hw hgn) (fun hw => dc_trans hw hgn)
  · rintro (he | hs)
    · exact ⟨GG.grpG.one, GG.act_op_one, dc_symm he⟩
    · exact ⟨s, h.1, dc_symm hs⟩

private def low (i : Fin 4) : Prop := i.val < 2

private lemma low_cases (i : Fin 4) : low i → i = 0 ∨ i = 1 :=
  (show ∀ j : Fin 4, j.val < 2 → j = 0 ∨ j = 1 by decide) i

private lemma perm_ext {a b : Perm4} (h : ∀ i, a.toFun i = b.toFun i) : a = b := by
  have hf : a.toFun = b.toFun := funext h
  have hg : a.invFun = b.invFun := funext fun i => by
    rw [← b.left_inv (a.invFun i), ← h (a.invFun i), a.right_inv]
  cases a
  cases b
  simp_all

private lemma perm_low_forward {p : Perm4} {i : Fin 4} (hp : P_S2xS2.mem p)
    (hi : low i) : low (p.toFun i) := by
  rcases low_cases i hi with rfl | rfl
  · exact hp.1
  · exact hp.2

private lemma perm_low {p : Perm4} (hp : P_S2xS2.mem p) (i : Fin 4) :
    low (p.toFun i) ↔ low i := by
  constructor
  · intro hi
    have hh := perm_low_forward (P_S2xS2.inv_mem hp) hi
    change low (p.invFun (p.toFun i)) at hh
    simpa only [p.left_inv] using hh
  · exact perm_low_forward hp

private lemma block_pair {p : Perm4} (hp : P_S2xS2.mem p) :
    (p.toFun 0 = 0 ∧ p.toFun 1 = 1) ∨ (p.toFun 0 = 1 ∧ p.toFun 1 = 0) := by
  have hne : p.toFun 0 ≠ p.toFun 1 := by
    intro he
    have hh := congrArg p.invFun he
    rw [p.left_inv, p.left_inv] at hh
    exact (by decide : (0 : Fin 4) ≠ 1) hh
  rcases low_cases _ hp.1 with h0 | h0 <;> rcases low_cases _ hp.2 with h1 | h1
  · exact (hne (h0.trans h1.symm)).elim
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact (hne (h0.trans h1.symm)).elim

private lemma fixed_low {g : Perm4} (hg : IsKPoint S4Galois g) :
    low (g.toFun 0) ↔ low (g.toFun 1) := by
  have he := congrArg (fun p : Perm4 => p.toFun 1) (hg true)
  change quatConj.toFun (g.toFun 0) = g.toFun 1 at he
  rw [← he]
  exact ((show ∀ i : Fin 4, (quatConj.toFun i).val < 2 ↔ i.val < 2 by decide)
    (g.toFun 0)).symm

private lemma permutation_witness :
    HasSplitRankOneDecomp Q_full sSwap ∧
    DoubleCosetDefinedOverK P_S2xS2 nMid ∧
    ¬ DoubleCosetHasKPoint P_S2xS2 nMid := by
  refine ⟨⟨?_, trivial, ?_, ?_⟩, defined_iff.mpr ?_, ?_⟩
  · intro γ
    cases γ
    · rfl
    · apply perm_ext
      exact (by decide : ∀ i : Fin 4,
        quatConj.toFun (sSwap.toFun (quatConj.toFun i)) = sSwap.toFun i)
  · intro hp
    exact (by decide : ¬ (sSwap.toFun 0).val < 2) hp.1
  · intro g hg _
    have he := fixed_low hg
    by_cases h0 : low (g.toFun 0)
    · left
      exact ⟨g, perm4Id, ⟨h0, he.mp h0⟩, P_S2xS2.one_mem, perm_ext (fun _ => rfl)⟩
    · right
      have hswap : ∀ i : Fin 4, ¬ low i → low (sSwap.toFun i) :=
        (by decide : ∀ i : Fin 4, ¬ i.val < 2 → (sSwap.toFun i).val < 2)
      have hp : P_S2xS2.mem (perm4Comp sSwap g) :=
        ⟨hswap _ h0, hswap _ (fun h1 => h0 (he.mpr h1))⟩
      refine ⟨perm4Id, perm4Comp sSwap g, P_S2xS2.one_mem, hp, perm_ext (fun i => ?_)⟩
      exact ((by decide : ∀ j : Fin 4, sSwap.toFun (sSwap.toFun j) = j) (g.toFun i)).symm
  · intro γ
    cases γ
    · exact dc_refl P_S2xS2 nMid
    · have hp : P_S2xS2.mem quatConj := ⟨by decide, by decide⟩
      exact ⟨quatConj, quatConj, hp, hp, rfl⟩
  · rintro ⟨g, hg, p, q, hp, hq, rfl⟩
    have he := fixed_low hg
    change low (p.toFun (nMid.toFun (q.toFun 0))) ↔
      low (p.toFun (nMid.toFun (q.toFun 1))) at he
    simp only [perm_low hp] at he
    have hmid : ¬ (low (nMid.toFun 0) ↔ low (nMid.toFun 1)) :=
      (by decide : ¬ ((nMid.toFun 0).val < 2 ↔ (nMid.toFun 1).val < 2))
    rcases block_pair hq with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at he
    · exact hmid he
    · exact hmid he.symm

private lemma pair_zero (a b x y : Qi) (ha : a ≠ zeroQi)
    (h₁ : mulQi a (negQi (conjQi y)) = mulQi b x)
    (h₂ : mulQi a (conjQi x) = mulQi b y) : x = zeroQi ∧ y = zeroQi := by
  rcases a with ⟨ar, ai⟩
  rcases b with ⟨br, bi⟩
  rcases x with ⟨xr, xi⟩
  rcases y with ⟨yr, yi⟩
  have h₁r := congrArg Qi.re h₁
  have h₁i := congrArg Qi.im h₁
  have h₂r := congrArg Qi.re h₂
  have h₂i := congrArg Qi.im h₂
  dsimp [mulQi, negQi, conjQi] at h₁r h₁i h₂r h₂i
  let N := xr * xr + xi * xi + yr * yr + yi * yi
  have hr : ar * N = 0 := by
    dsimp only [N]
    linear_combination xr * h₂r - xi * h₂i - yr * h₁r + yi * h₁i
  have hi : ai * N = 0 := by
    dsimp only [N]
    linear_combination xr * h₂i + xi * h₂r - yr * h₁i - yi * h₁r
  have hz : N = 0 := by
    by_contra hn
    have har := (mul_eq_zero.mp hr).resolve_right hn
    have hai := (mul_eq_zero.mp hi).resolve_right hn
    exact ha (by rw [har, hai]; rfl)
  have hxr := mul_self_nonneg xr
  have hxi := mul_self_nonneg xi
  have hyr := mul_self_nonneg yr
  have hyi := mul_self_nonneg yi
  dsimp only [N] at hz
  have exr : xr = 0 := eq_zero_of_mul_self_eq_zero (by omega)
  have exi : xi = 0 := eq_zero_of_mul_self_eq_zero (by omega)
  have eyr : yr = 0 := eq_zero_of_mul_self_eq_zero (by omega)
  have eyi : yi = 0 := eq_zero_of_mul_self_eq_zero (by omega)
  rw [exr, exi, eyr, eyi]
  exact ⟨rfl, rfl⟩

private lemma quaternionic_witness :
    (∀ v : Qi4, quatTau (quatTau v) = negQi4 v) ∧
    ∀ (v : Qi4) (a b : Qi), v ≠ zeroQi4 → a ≠ zeroQi →
      smulQi4 a (quatTau v) ≠ smulQi4 b v := by
  constructor
  · rintro ⟨⟨r₁, i₁⟩, ⟨r₂, i₂⟩, ⟨r₃, i₃⟩, ⟨r₄, i₄⟩⟩
    simp [quatTau, negQi4, negQi, conjQi]
  · rintro ⟨x, y, z, w⟩ a b hv ha he
    rcases pair_zero a b x y ha (congrArg Qi4.z1 he) (congrArg Qi4.z2 he) with ⟨rfl, rfl⟩
    rcases pair_zero a b z w ha (congrArg Qi4.z3 he) (congrArg Qi4.z4 he) with ⟨rfl, rfl⟩
    exact hv rfl

end OMA.Mo282396

open OMA.S_mo_282396 OMA.Mo282396 in
theorem OMA.solution : type_of% @OMA.S_mo_282396.main :=
  ⟨fun _ _ _ => ⟨defined_iff, point_defined⟩,
   borel_tits,
   fun _ P h n => ⟨n, fun γ => h γ n, dc_refl P n⟩,
   cocycle_point,
   descend,
   rank_one,
   permutation_witness,
   quaternionic_witness⟩

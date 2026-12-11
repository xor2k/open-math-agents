import OMAStatements.S_mo_263147
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.S_mo_263147_Helper

open OMA.S_mo_263147

local instance (priority := 2000) (k : Nat) (M : Type) [AddCommGroup M] :
    AddCommGroup (Fin k → M) := finFunGroup k M

local instance (priority := 2000) (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (A × B) := prodGroup A B

private def actionHom {G M : Type} [Group G] [AddCommGroup M]
    (M₀ : GaloisModule G M) (g : G) : M →+ M :=
  AddMonoidHom.mk' (M₀.act g) (M₀.act_add g)

private def additiveHom {G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
    {GM : GaloisModule G M} {GN : GaloisModule G N} (f : GaloisHom GM GN) : M →+ N :=
  AddMonoidHom.mk' f.toFun f.map_add

private theorem actSub {G M : Type} [Group G] [AddCommGroup M]
    (M₀ : GaloisModule G M) (g : G) (x y : M) :
    M₀.act g (x - y) = M₀.act g x - M₀.act g y :=
  map_sub (actionHom M₀ g) x y

private theorem homSub {G M N : Type} [Group G] [AddCommGroup M] [AddCommGroup N]
    {GM : GaloisModule G M} {GN : GaloisModule G N} (f : GaloisHom GM GN) (x y : M) :
    f.toFun (x - y) = f.toFun x - f.toFun y :=
  map_sub (additiveHom f) x y

private theorem actInv {G M : Type} [Group G] [AddCommGroup M]
    (M₀ : GaloisModule G M) (g : G) (x : M) : M₀.act g (M₀.act g⁻¹ x) = x := by
  rw [← M₀.act_mul, mul_inv_cancel, M₀.act_one]

private theorem invAct {G M : Type} [Group G] [AddCommGroup M]
    (M₀ : GaloisModule G M) (g : G) (x : M) : M₀.act g⁻¹ (M₀.act g x) = x := by
  rw [← M₀.act_mul, inv_mul_cancel, M₀.act_one]

private theorem addMapExt {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
    {f h : AddMap Q K} (he : ∀ q, f.toFun q = h.toFun q) : f = h := by
  cases f
  cases h
  congr 1
  exact funext he

private theorem liftToKernel {G K E Q : Type} [Group G]
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) (d : AddMap Q E)
    (hd : ∀ q, S.proj.toFun (d.toFun q) = 0) :
    ∃ b : AddMap Q K, ∀ q, S.inj.toFun (b.toFun q) = d.toFun q := by
  choose b hb using fun q => (S.exact_im_ker (d.toFun q)).mp (hd q)
  refine ⟨⟨b, ?_⟩, hb⟩
  intro x y
  apply S.inj_injective
  rw [S.inj.map_add, hb, hb, hb, d.map_add]

private theorem generalCriterion {G K E Q : Type} [Group G]
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    {GK : GaloisModule G K} {GE : GaloisModule G E} {GQ : GaloisModule G Q}
    (S : GaloisSES GK GE GQ) (s : AbelianSection S) :
    ∃ c : G → AddMap Q K,
      IsCocycle (homGaloisModule GQ GK) c ∧
      (IsGaloisSplit S ↔ IsCoboundary (homGaloisModule GQ GK) c) := by
  let d (g : G) : AddMap Q E :=
    ⟨fun q => GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q, fun x y => by
      rw [GQ.act_add, s.sec_add, GE.act_add, s.sec_add]
      abel⟩
  have hd (g : G) (q : Q) : S.proj.toFun ((d g).toFun q) = 0 := by
    change S.proj.toFun (GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q) = 0
    rw [homSub, S.proj.map_act, s.proj_sec, s.proj_sec, actInv, sub_self]
  choose c hc using fun g => liftToKernel S (d g) (hd g)
  change ∀ g q, S.inj.toFun ((c g).toFun q) =
    GE.act g (s.sec (GQ.act g⁻¹ q)) - s.sec q at hc
  refine ⟨c, ?_, ?_⟩
  · intro g h
    apply addMapExt
    intro q
    apply S.inj_injective
    change S.inj.toFun ((c (g * h)).toFun q) =
      S.inj.toFun (GK.act g ((c h).toFun (GQ.act g⁻¹ q)) + (c g).toFun q)
    rw [S.inj.map_add, S.inj.map_act, hc, hc, hc, mul_inv_rev, GQ.act_mul,
      GE.act_mul, actSub, sub_add_sub_cancel]
  · constructor
    · rintro ⟨t, ht⟩
      let b : AddMap Q E :=
        ⟨fun q => s.sec q - t.toFun q, fun x y => by
          rw [s.sec_add, t.map_add]
          abel⟩
      have hb (q : Q) : S.proj.toFun (b.toFun q) = 0 := by
        change S.proj.toFun (s.sec q - t.toFun q) = 0
        rw [homSub, s.proj_sec, ht, sub_self]
      obtain ⟨m, hm⟩ := liftToKernel S b hb
      change ∀ q, S.inj.toFun (m.toFun q) = s.sec q - t.toFun q at hm
      refine ⟨m, fun g => ?_⟩
      apply addMapExt
      intro q
      apply S.inj_injective
      rw [sub_eq_add_neg]
      change S.inj.toFun ((c g).toFun q) =
        S.inj.toFun (GK.act g (m.toFun (GQ.act g⁻¹ q)) + -m.toFun q)
      rw [← sub_eq_add_neg, hc, homSub, S.inj.map_act, hm, hm, actSub, ← t.map_act, actInv]
      abel
    · rintro ⟨m, hm⟩
      refine ⟨{
        toFun := fun q => s.sec q - S.inj.toFun (m.toFun q)
        map_add := fun x y => by
          rw [s.sec_add, m.map_add, S.inj.map_add]
          abel
        map_act := fun g q => by
          have h := congrArg (fun f : AddMap Q K => S.inj.toFun (f.toFun (GQ.act g q))) (hm g)
          rw [sub_eq_add_neg] at h
          change S.inj.toFun ((c g).toFun (GQ.act g q)) =
            S.inj.toFun (GK.act g (m.toFun (GQ.act g⁻¹ (GQ.act g q))) +
              -m.toFun (GQ.act g q)) at h
          rw [← sub_eq_add_neg, hc, invAct, homSub, S.inj.map_act] at h
          rw [actSub]
          calc
            s.sec (GQ.act g q) - S.inj.toFun (m.toFun (GQ.act g q)) =
                s.sec (GQ.act g q) - GE.act g (S.inj.toFun (m.toFun q)) +
                  (GE.act g (S.inj.toFun (m.toFun q)) -
                    S.inj.toFun (m.toFun (GQ.act g q))) := by abel
            _ = GE.act g (s.sec q) - GE.act g (S.inj.toFun (m.toFun q)) := by
              rw [← h]
              abel
      }, fun q => ?_⟩
      change S.proj.toFun (s.sec q - S.inj.toFun (m.toFun q)) = q
      have h0 := (S.exact_im_ker (S.inj.toFun (m.toFun q))).mpr ⟨m.toFun q, rfl⟩
      rw [homSub, s.proj_sec, h0, sub_zero]

private theorem jacobianCriterion {G E μ : Type} [Group G] [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat)
    (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    IsGaloisSplit (genJacSES W k κ hκ) ↔ ∀ j, IsCoboundary GE (κ j) := by
  constructor
  · rintro ⟨s, hs⟩ j
    let f : AddMap E μ :=
      ⟨fun x => (s.toFun x).1 j, fun x y =>
        congrArg (fun p : GenJacTotal μ E k => p.1 j) (s.map_add x y)⟩
    obtain ⟨y, hy⟩ := W.nondeg_surj f
    change ∀ x, W.pair x y = (s.toFun x).1 j at hy
    refine ⟨-y, fun g => ?_⟩
    have h : y = GE.act g y + κ j g := by
      apply W.nondeg_inj
      intro x
      let z := GE.act g⁻¹ x
      have hz : GE.act g z = x := actInv GE g x
      have hp : (s.toFun z).2 = z := hs z
      have he := congrArg (fun p : GenJacTotal μ E k => p.1 j) (s.map_act g z)
      change (s.toFun (GE.act g z)).1 j =
        Gμ.act g ((s.toFun z).1 j) + W.pair (GE.act g (s.toFun z).2) (κ j g) at he
      rw [hp, hz, ← hy x, ← hy z, W.pair_equiv, hz, ← W.pair_add_right] at he
      exact he
    have hneg : GE.act g (-y) = -GE.act g y := map_neg (actionHom GE g) y
    rw [hneg]
    calc
      κ j g = (GE.act g y + κ j g) - GE.act g y := by abel
      _ = -GE.act g y - -y := by rw [← h]; abel
  · intro hc
    choose m hm using hc
    refine ⟨{
      toFun := fun x => (fun j => W.pair x (-m j), x)
      map_add := fun x y => Prod.ext (funext fun j => W.pair_add_left x y (-m j)) rfl
      map_act := fun g x => by
        apply Prod.ext
        · funext j
          change W.pair (GE.act g x) (-m j) =
            Gμ.act g (W.pair x (-m j)) + W.pair (GE.act g x) (κ j g)
          have hneg : GE.act g (-m j) = -GE.act g (m j) := map_neg (actionHom GE g) (m j)
          rw [W.pair_equiv, ← W.pair_add_right, hm j g, hneg]
          exact congrArg (W.pair (GE.act g x)) (by abel)
        · rfl
    }, fun _ => rfl⟩

private theorem jacobian {G E μ : Type} [Group G] [AddCommGroup E] [AddCommGroup μ]
    {GE : GaloisModule G E} {Gμ : GaloisModule G μ}
    (W : WeilPairingSystem GE Gμ) (k : Nat)
    (κ : Fin k → G → E) (hκ : ∀ j, IsCocycle GE (κ j)) :
    Nonempty (AbelianSection (genJacSES W k κ hκ)) ∧
      (k = 0 → IsGaloisSplit (genJacSES W k κ hκ)) ∧
      (IsGaloisSplit (genJacSES W k κ hκ) ↔ ∀ j, IsCoboundary GE (κ j)) := by
  refine ⟨⟨⟨fun x => (0, x), fun _ _ => Prod.ext (zero_add 0).symm rfl, fun _ => rfl⟩⟩,
    ?_, jacobianCriterion W k κ hκ⟩
  rintro rfl
  exact (jacobianCriterion W 0 κ hκ).mpr (fun j => j.elim0)

private theorem natMulZero {T : Type} [AddCommGroup T] (n : Nat) :
    natMul n (0 : T) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [natMul, ih, add_zero]

private theorem divisible (s : Nat) (T : Type) [AddCommGroup T] (M : Nat) (hM : 0 < M)
    (hT : ∀ t : T, natMul M t = 0) (p : (Fin s → Int) × T) :
    (∀ n : Nat, 0 < n → ∃ q : (Fin s → Int) × T,
      (∀ i, p.1 i = (n : Int) * q.1 i) ∧ p.2 = natMul n q.2) ↔
    (∀ i, p.1 i = 0) ∧ p.2 = 0 := by
  constructor
  · intro h
    constructor
    · intro i
      let n := (p.1 i).natAbs + 1
      obtain ⟨q, hq, _⟩ := h n (Nat.succ_pos _)
      have ha := congrArg Int.natAbs (hq i)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
      rcases Nat.eq_zero_or_pos (q.1 i).natAbs with hz | hp
      · rw [hz, Nat.mul_zero] at ha
        exact Int.natAbs_eq_zero.mp ha
      · have hb := Nat.le_mul_of_pos_right n hp
        omega
    · obtain ⟨q, _, hq⟩ := h M hM
      rw [hq, hT]
  · rintro ⟨h₁, h₂⟩ n _
    exact ⟨(fun _ => 0, 0), fun i => by rw [h₁ i, mul_zero], h₂.trans (natMulZero n).symm⟩

private abbrev F := ZMod 2
private abbrev V := F × F
private abbrev C := Multiplicative F

private def trivialAction (M : Type) [AddCommGroup M] : GaloisModule C M :=
  ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private def pairing (x y : V) : F := x.1 * y.2 - x.2 * y.1

private theorem binary (x : F) : x = 0 ∨ x = 1 := by
  revert x
  decide

private def weil : WeilPairingSystem (trivialAction V) (trivialAction F) where
  pair := pairing
  pair_add_left x y z := by
    change (x.1 + y.1) * z.2 - (x.2 + y.2) * z.1 = pairing x z + pairing y z
    unfold pairing
    ring
  pair_add_right x y z := by
    change x.1 * (y.2 + z.2) - x.2 * (y.1 + z.1) = pairing x y + pairing x z
    unfold pairing
    ring
  pair_alt x := by
    unfold pairing
    rw [mul_comm x.1 x.2, sub_self]
  pair_equiv _ _ _ := rfl
  nondeg_inj y z h := by
    have h₂ := h (1, 0)
    have h₁ := h (0, 1)
    apply Prod.ext
    · simpa [pairing] using h₁
    · simpa [pairing] using h₂
  nondeg_surj f := by
    let a := f.toFun (1, 0)
    let b := f.toFun (0, 1)
    have h₀ : f.toFun (0, 0) = 0 :=
      map_zero (AddMonoidHom.mk' f.toFun f.map_add)
    have h₁ : f.toFun (1, 1) = a + b := by
      simpa only [Prod.mk_add_mk, add_zero, zero_add] using f.map_add (1, 0) (0, 1)
    refine ⟨(-b, a), ?_⟩
    rintro ⟨x, y⟩
    rcases binary x with rfl | rfl <;> rcases binary y with rfl | rfl
    · simpa [pairing] using h₀.symm
    · simp [pairing, b]
    · simp [pairing, a]
    · simpa [pairing, sub_eq_add_neg] using h₁.symm

private theorem witnesses :
    ∃ (G : Type) (_ : Group G)
      (E : Type) (_ : AddCommGroup E)
      (μ : Type) (_ : AddCommGroup μ)
      (GE : GaloisModule G E) (Gμ : GaloisModule G μ)
      (W : WeilPairingSystem GE Gμ)
      (κ₁ κ₀ : Fin 1 → G → E)
      (h₁ : ∀ j, IsCocycle GE (κ₁ j))
      (h₀ : ∀ j, IsCocycle GE (κ₀ j)),
      ¬ IsGaloisSplit (genJacSES W 1 κ₁ h₁) ∧
      IsGaloisSplit (genJacSES W 1 κ₀ h₀) := by
  let κ₁ : Fin 1 → C → V := fun _ g => (g.toAdd, 0)
  let κ₀ : Fin 1 → C → V := fun _ _ => 0
  have h₁ : ∀ j, IsCocycle (trivialAction V) (κ₁ j) := by
    intro j g h
    change (g.toAdd + h.toAdd, (0 : F)) = (h.toAdd + g.toAdd, 0 + 0)
    rw [add_comm g.toAdd, add_zero]
  have h₀ : ∀ j, IsCocycle (trivialAction V) (κ₀ j) := by
    intro j g h
    change (0 : V) = 0 + 0
    rw [add_zero]
  refine ⟨C, inferInstance, V, inferInstance, F, inferInstance,
    trivialAction V, trivialAction F, weil, κ₁, κ₀, h₁, h₀, ?_, ?_⟩
  · intro hs
    obtain ⟨m, hm⟩ := (jacobianCriterion weil 1 κ₁ h₁).mp hs 0
    have h := hm (Multiplicative.ofAdd 1)
    have hz := @sub_self V (prodGroup F F).toAddGroup m
    have hzero : ((1 : F), (0 : F)) = (0 : V) := h.trans hz
    exact one_ne_zero (congrArg Prod.fst hzero)
  · apply (jacobianCriterion weil 1 κ₀ h₀).mpr
    intro j
    exact ⟨0, fun _ => (@sub_self V (prodGroup F F).toAddGroup 0).symm⟩

end OMA.S_mo_263147_Helper

open OMA.S_mo_263147_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_263147.main :=
  ⟨fun S s => generalCriterion S s,
   fun W k κ hκ => jacobian W k κ hκ,
   fun s T _ M hM hT p => divisible s T M hM hT p,
   witnesses⟩

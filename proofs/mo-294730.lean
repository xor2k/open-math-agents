import OMAStatements.S_mo_294730
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

namespace OMA.S_mo_294730.Proof

private def disc {X : Type} (A : AbGroup X) : TopAbGroup X where
  grp := A
  top := discreteTop X
  continuous_add := by
    intro W _ p hp
    refine ⟨fun x => x = p.1, fun y => y = p.2, trivial, trivial, rfl, rfl, ?_⟩
    intro q h₁ h₂
    rw [show q = p from Prod.ext h₁ h₂]
    exact hp
  continuous_neg := fun _ _ => trivial

private theorem discHaus (X : Type) : IsHausdorff (discreteTop X) := by
  intro x y h
  exact ⟨fun z => z = x, fun z => z = y, trivial, trivial, rfl, rfl,
    fun _ hz => h (hz.1.symm.trans hz.2)⟩

private theorem discLocal (X : Type) : IsLocallyCompact (discreteTop X) := by
  intro x
  refine ⟨fun y => y = x, fun y => y = x, trivial, rfl, fun _ h => h, ?_⟩
  intro F _ cover
  obtain ⟨U, hU, hx⟩ := cover x rfl
  refine ⟨[U], ?_, ?_⟩
  · intro V hV
    exact List.mem_singleton.mp hV ▸ hU
  · intro y hy
    exact ⟨U, List.Mem.head _, hy ▸ hx⟩

private theorem part1 : Part1DiscreteTopologyAlwaysWorks := by
  intro G H A B f _
  exact ⟨disc A, disc B, rfl, rfl, discHaus G, discLocal G, discHaus H, discLocal H,
    fun _ _ => trivial, fun x => ⟨fun y => y = f x, trivial, rfl, fun _ h => h⟩⟩

private theorem localOfCompact {X : Type} {t : TopSpace X}
    (h : IsCompact t (fun _ => True)) : IsLocallyCompact t :=
  fun _ => ⟨fun _ => True, fun _ => True, t.isOpen_univ, trivial, fun _ _ => trivial, h⟩

private theorem compactOfOpen {X : Type} [TopologicalSpace X] [CompactSpace X]
    (t : TopSpace X) (ho : ∀ U, t.IsOpen U → IsOpen (U : Set X)) :
    IsCompact t (fun _ => True) := by
  classical
  intro F hF cover
  let S := { U : X → Prop // F U }
  let sets : S → Set X := fun U => U.val
  have hc : Set.univ ⊆ ⋃ i, sets i := by
    intro x _
    obtain ⟨U, hU, hx⟩ := cover x trivial
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover sets
    (fun i => ho _ (hF _ i.property)) hc
  refine ⟨s.toList.map Subtype.val, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    exact i.property
  · intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨his, hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨i.val, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr his, rfl⟩, hx⟩

private def cyl {D : Type} (n : Nat) (x y : Nat → D) : Prop :=
  ∀ k, k < n → y k = x k

private def prefixOpen {D : Type} (U : (Nat → D) → Prop) : Prop :=
  ∀ x, U x → ∃ n, ∀ y, cyl n x y → U y

private theorem openPrefix {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (U : (Nat → D) → Prop) (h : prefixOpen U) : IsOpen (U : Set (Nat → D)) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  let C : Fin n → Set (Nat → D) := fun i => {y | y i.val = x i.val}
  refine ⟨⋂ i, C i, ?_, isOpen_iInter_of_finite ?_, Set.mem_iInter.mpr (fun _ => rfl)⟩
  · intro y hy
    exact hn y (fun k hk => Set.mem_iInter.mp hy ⟨k, hk⟩)
  · intro i
    exact (isOpen_discrete {x i.val}).preimage
      (continuous_apply i.val : _root_.Continuous (fun y : Nat → D => y i.val))

private theorem prefixHaus {D : Type} (t : TopSpace (Nat → D))
    (ho : ∀ U, prefixOpen U → t.IsOpen U) : IsHausdorff t := by
  intro x y h
  obtain ⟨k, hk⟩ := not_forall.mp (show ¬ ∀ k, x k = y k from fun he => h (funext he))
  have op : ∀ a : D, t.IsOpen (fun z => z k = a) :=
    fun a => ho _ (fun z hz => ⟨k + 1, fun w hw => (hw k (Nat.lt_succ_self k)).trans hz⟩)
  exact ⟨_, _, op (x k), op (y k), rfl, rfl, fun _ hz => hk (hz.1.symm.trans hz.2)⟩

private theorem hausB : IsHausdorff topB := prefixHaus topB (fun _ h => h)

private theorem compactB : IsCompact topB (fun _ => True) :=
  compactOfOpen topB openPrefix

private theorem subHaus {X : Type} {t : TopSpace X} (h : IsHausdorff t) (P : X → Prop) :
    IsHausdorff (subtypeTop t P) := by
  intro x y hxy
  obtain ⟨U, V, hu, hv, hx, hy, hd⟩ := h x.val y.val (fun e => hxy (Subtype.ext e))
  exact ⟨fun z => U z.val, fun z => V z.val, ⟨U, hu, fun _ => Iff.rfl⟩,
    ⟨V, hv, fun _ => Iff.rfl⟩, hx, hy, fun z => hd z.val⟩

private theorem compactInv (H : OpenSubgroupG) :
    IsCompact (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) (fun _ => True) := by
  have ha (g : ProfiniteG) : _root_.Continuous (actB g) := by
    apply continuous_pi
    intro k
    exact (continuous_of_discreteTopology
      (f := fun x : Fin 4 => if g k then negZ4 x else x)).comp (continuous_apply k)
  have hc : IsClosed {b : SheafB | ∀ g, H.mem g → actB g b = b} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq (ha g) continuous_id
  letI : CompactSpace (InvB H) := isCompact_iff_compactSpace.mp hc.isCompact
  apply compactOfOpen
  intro V hV
  obtain ⟨U, hu, he⟩ := hV
  have e : (V : Set (InvB H)) = Subtype.val ⁻¹' (U : Set SheafB) := Set.ext he
  rw [e]
  exact (openPrefix U hu).preimage continuous_subtype_val

private def zeroA : SheafA := ⟨fun _ => 0, 0, fun _ _ => rfl⟩

private def groupA : AbGroup SheafA where
  add := addA
  zero := zeroA
  neg a := ⟨fun k => -a.val k, by
    obtain ⟨n, hn⟩ := a.property
    exact ⟨n, fun k hk => by simp [hn k hk]⟩⟩
  add_assoc a b c := Subtype.ext (funext fun k => Int.add_assoc _ _ _)
  add_comm a b := Subtype.ext (funext fun k => Int.add_comm _ _)
  zero_add a := Subtype.ext (funext fun k => Int.zero_add _)
  add_left_neg a := Subtype.ext (funext fun k => Int.add_left_neg _)

private def groupB : AbGroup SheafB where
  add := addB
  zero := zeroB
  neg := negB
  add_assoc a b c := by
    have h : ∀ x y z, addZ4 (addZ4 x y) z = addZ4 x (addZ4 y z) := by decide
    exact funext fun k => h (a k) (b k) (c k)
  add_comm a b := by
    have h : ∀ x y, addZ4 x y = addZ4 y x := by decide
    exact funext fun k => h (a k) (b k)
  zero_add a := by
    have h : ∀ x, addZ4 zeroZ4 x = x := by decide
    exact funext fun k => h (a k)
  add_left_neg a := by
    have h : ∀ x, addZ4 (negZ4 x) x = zeroZ4 := by decide
    exact funext fun k => h (a k)

private theorem openCyl (n : Nat) (x : SheafB) : topB.IsOpen (cyl n x) :=
  fun _ h => ⟨n, fun _ he k hk => (he k hk).trans (h k hk)⟩

private def topGroupB : TopAbGroup SheafB where
  grp := groupB
  top := topB
  continuous_add := by
    intro W hW p hp
    obtain ⟨n, hn⟩ := hW (addB p.1 p.2) hp
    refine ⟨cyl n p.1, cyl n p.2, openCyl _ _, openCyl _ _, fun _ _ => rfl,
      fun _ _ => rfl, ?_⟩
    intro q hq hr
    exact hn (addB q.1 q.2) (fun k hk => congrArg₂ addZ4 (hq k hk) (hr k hk))
  continuous_neg := by
    intro W hW x hx
    obtain ⟨n, hn⟩ := hW (negB x) hx
    exact ⟨n, fun y hy => hn (negB y) (fun k hk => congrArg negZ4 (hy k hk))⟩

private theorem phiAct (g : ProfiniteG) (a : SheafA) : actB g (phi a) = phi (actA g a) := by
  funext k
  dsimp [actB, phi, actA]
  cases g k
  · rfl
  · apply Fin.ext
    dsimp [negZ4, intMod4]
    omega

private def onInv (H : OpenSubgroupG) (x : InvA H) : InvB H :=
  ⟨phi x.val, fun g hg => (phiAct g x.val).trans (congrArg phi (x.property g hg))⟩

private theorem invDiscrete (H : OpenSubgroupG) :
    HasDiscreteImage (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) (onInv H) := by
  obtain ⟨n, hn⟩ := H.contains_cylinder
  have vanish (y : InvA H) (k : Nat) (hk : n ≤ k) : y.val.val k = 0 := by
    have hm : H.mem (basisG k) := hn _ (fun j hj => by
      simp [basisG, Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hk)])
    have hf := congrArg (fun a => a.val k) (y.property (basisG k) hm)
    simp [actA, basisG] at hf
    omega
  intro x
  refine ⟨fun b => cyl n (phi x.val) b.val, ⟨_, openCyl n (phi x.val), fun _ => Iff.rfl⟩,
    fun _ _ => rfl, ?_⟩
  intro y hy
  apply Subtype.ext
  funext k
  by_cases hk : k < n
  · exact hy k hk
  · exact congrArg intMod4 ((vanish y k (Nat.le_of_not_lt hk)).trans
      (vanish x k (Nat.le_of_not_lt hk)).symm)

private def digit (a b : Bool) : Int := if a && b then 1 else 0

private theorem digitAdd (a b c : Bool) :
    digit a (xor b c) = digit a b + (if b then -digit a c else digit a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private def cut (n : Nat) (y : ProfiniteG) : Z1ContA where
  fn g := ⟨fun k => digit (if k < n then y k else false) (g k),
    n, fun k hk => by simp [Nat.not_lt_of_ge hk, digit]⟩
  cocycle g h := Subtype.ext (funext fun k =>
    digitAdd (if k < n then y k else false) (g k) (h k))
  locally_const := by
    refine ⟨n, fun g h e => Subtype.ext (funext fun k => ?_)⟩
    by_cases hk : k < n
    · exact congrArg (digit (if k < n then y k else false)) (e k hk)
    · simp [hk, digit]

private def origin : Z1ContA where
  fn _ := zeroA
  cocycle g h := Subtype.ext (funext fun k => by
    dsimp [zeroA, addA, actA]
    cases g k <;> rfl)
  locally_const := ⟨0, fun _ _ _ => rfl⟩

private theorem originEq : phiToH1B origin = zeroH1B := rfl

private theorem evalCut (n : Nat) (y : ProfiniteG) (k : Nat) (hk : k < n) :
    evalH1B (phiToH1B (cut n y)) k = y k := by
  change decide ((intMod4 (digit (if k < n then y k else false) (basisG k k))).val % 2 = 1) = y k
  rw [if_pos hk, show basisG k k = true by simp [basisG]]
  cases y k <;> rfl

private def pulse (n : Nat) := cut (n + 1) (basisG n)

private theorem detected (n : Nat) :
    evalH1B (phiToH1B (pulse n)) ≠ evalH1B zeroH1B := by
  intro e
  have he := congrFun e n
  change evalH1B (phiToH1B (cut (n + 1) (basisG n))) n = false at he
  rw [evalCut _ _ _ (Nat.lt_succ_self n)] at he
  simp [basisG] at he

private theorem tendsZero (V : H1B → Prop) (hV : quotTopH1B.IsOpen V) (hz : V zeroH1B) :
    ∃ N, ∀ n, N ≤ n → V (phiToH1B (pulse n)) := by
  obtain ⟨N, hN⟩ := hV zeroZ1B hz
  refine ⟨N, fun n hn => ?_⟩
  unfold phiToH1B
  apply hN
  intro g k hk
  have hkn := Nat.lt_of_lt_of_le hk hn
  change intMod4 (digit (if k < n + 1 then basisG n k else false) (g k)) = zeroZ4
  simp [basisG, Nat.ne_of_lt hkn, digit]
  <;> rfl

private theorem nonDiscrete {X : Type} {t : TopSpace X} {f : H1B → X}
    (hc : Continuous quotTopH1B t f)
    (hne : ∀ n, f (phiToH1B (pulse n)) ≠ f zeroH1B) :
    ¬ HasDiscreteImage t (fun z => f (phiToH1B z)) := by
  intro hd
  obtain ⟨V, hV, hz, hiso⟩ := hd origin
  change V (f (phiToH1B origin)) at hz
  rw [originEq] at hz
  obtain ⟨N, hN⟩ := tendsZero _ (hc V hV) hz
  exact hne N ((hiso (pulse N) (hN N (Nat.le_refl N))).trans (congrArg f originEq))

private theorem part2 : Part2CanonicalProfiniteCounterexample := by
  have hn : ∀ n, phiToH1B (pulse n) ≠ zeroH1B :=
    fun n e => detected n (congrArg evalH1B e)
  refine ⟨⟨disc groupA, rfl, discHaus _, discLocal _⟩,
    ⟨topGroupB, rfl, hausB, compactB, localOfCompact compactB⟩, ?_,
    ⟨pulse, hn, tendsZero⟩, nonDiscrete (f := id) (fun _ h => h) hn⟩
  intro H
  exact ⟨onInv H, fun _ => rfl, subHaus hausB _, localOfCompact (compactInv H),
    fun _ _ => trivial, invDiscrete H⟩

private theorem evalContinuous : Continuous quotTopH1B topCantor evalH1B := by
  intro U hU c hc
  obtain ⟨n, hn⟩ := hU (evalH1B (Quot.mk CohomEqB c)) hc
  refine ⟨n, fun d hd => hn _ ?_⟩
  intro k hk
  exact congrArg (fun x : Fin 4 => decide (x.val % 2 = 1)) (hd (basisG k) k hk)

private theorem part3 : Part3DenseInCompactHausdorffQuotient := by
  have hc : IsCompact topCantor (fun _ => True) := compactOfOpen topCantor openPrefix
  refine ⟨prefixHaus topCantor (fun _ h => h), hc, localOfCompact hc, evalContinuous,
    ?_, nonDiscrete evalContinuous detected⟩
  intro U hU ⟨y, hy⟩
  obtain ⟨n, hn⟩ := hU y hy
  exact ⟨cut n y, hn _ (evalCut n y)⟩

end OMA.S_mo_294730.Proof

open OMA.S_mo_294730.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_294730.main :=
  ⟨part1, part2, part3⟩

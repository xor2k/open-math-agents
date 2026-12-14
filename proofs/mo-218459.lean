import OMAStatements.S_mo_218459

namespace OMA.Mo218459.Helpers

open OMA.S_mo_218459

private lemma add_zero {G : Type} (A : AbGroup G) (x : G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma add_right_neg {G : Type} (A : AbGroup G) (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma sub_self {G : Type} (A : AbGroup G) (x : G) : A.sub x x = A.zero :=
  add_right_neg A x

private lemma sub_add_cancel {G : Type} (A : AbGroup G) (x y : G) : A.add (A.sub x y) y = x := by
  unfold AbGroup.sub
  rw [A.add_assoc, A.add_left_neg, add_zero]

private lemma add_right_cancel {G : Type} (A : AbGroup G) {x y z : G}
    (h : A.add x z = A.add y z) : x = y := by
  have he := congrArg (fun t => A.add t (A.neg z)) h
  change A.add (A.add x z) (A.neg z) = A.add (A.add y z) (A.neg z) at he
  rwa [A.add_assoc, A.add_assoc, add_right_neg, add_zero, add_zero] at he

private lemma neg_unique {G : Type} (A : AbGroup G) {x y : G}
    (h : A.add x y = A.zero) : y = A.neg x := by
  apply add_right_cancel A (z := x)
  rw [A.add_comm y x, h, A.add_left_neg]

private lemma sub_eq_zero_iff {G : Type} (A : AbGroup G) (x y : G) :
    A.sub x y = A.zero ↔ x = y := by
  constructor
  · intro h
    calc
      x = A.add (A.sub x y) y := (sub_add_cancel A x y).symm
      _ = A.add A.zero y := by rw [h]
      _ = y := A.zero_add y
  · intro h
    subst h
    exact sub_self A x

private lemma sub_sub_cancel_left {G : Type} (A : AbGroup G) (y z : G) :
    A.sub y (A.sub y z) = z := by
  apply add_right_cancel A (z := A.sub y z)
  rw [sub_add_cancel, A.add_comm, sub_add_cancel]

private lemma map_zero {G H : Type} {A : AbGroup G} {B : AbGroup H}
    (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply add_right_cancel B (z := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.zero_add]

private lemma map_neg {G H : Type} {A : AbGroup G} {B : AbGroup H}
    (f : AbHom A B) (x : G) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply neg_unique B
  rw [← f.map_add, add_right_neg, map_zero]

private lemma map_sub {G H : Type} {A : AbGroup G} {B : AbGroup H}
    (f : AbHom A B) (x y : G) : f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  unfold AbGroup.sub
  rw [f.map_add, map_neg]

private lemma hom_inj_of_ker {G H : Type} {A : AbGroup G} {B : AbGroup H}
    (f : AbHom A B) (hker : ∀ x : G, f.toFun x = B.zero → x = A.zero) :
    ∀ x y : G, f.toFun x = f.toFun y → x = y := by
  intro x y h
  apply (sub_eq_zero_iff A x y).mp
  apply hker
  rw [map_sub, h, sub_self]

private lemma proj_incl {G' G G'' : Type} {A' : AbGroup G'} {A : AbGroup G} {A'' : AbGroup G''}
    (S : ShortExact A' A A'') (x' : G') : S.proj.toFun (S.incl.toFun x') = A''.zero :=
  (S.exact_mid (S.incl.toFun x')).mpr ⟨x', rfl⟩

private lemma part1 {A't At A''t B't Bt B''t Ct : Type}
    {A' : AbGroup A't} {A : AbGroup At} {A'' : AbGroup A''t}
    {B' : AbGroup B't} {B : AbGroup Bt} {B'' : AbGroup B''t} {C : AbGroup Ct}
    (Δ : InductionDiagram A' A A'' B' B B'' C) :
    (ExactAt Δ.dPrev Δ.normPrev →
      (∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
      ExactAt Δ.dCurr Δ.norm) ∧
    ((∀ x y : A't, Δ.dPrev.toFun x = Δ.dPrev.toFun y → x = y) →
      (∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
      (∀ x y : At, Δ.dCurr.toFun x = Δ.dCurr.toFun y → x = y)) ∧
    ((∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) →
      ∀ y : Bt, ∃ y' : B't, ∃ x : At, B.sub y (Δ.bot.incl.toFun y') = Δ.dCurr.toFun x) ∧
    ((∀ w₁ w₂ : A''t, Δ.dGrad.toFun w₁ = Δ.dGrad.toFun w₂ → w₁ = w₂) →
      ∀ y' : B't, (∃ x : At, Δ.dCurr.toFun x = Δ.bot.incl.toFun y') ↔
                  (∃ x' : A't, Δ.dPrev.toFun x' = y')) := by
  have lift (hs : ∀ z : B''t, ∃ w : A''t, Δ.dGrad.toFun w = z) (y : Bt) :
      ∃ x : At, ∃ y' : B't, Δ.bot.incl.toFun y' = B.sub y (Δ.dCurr.toFun x) := by
    obtain ⟨w, hw⟩ := hs (Δ.bot.proj.toFun y)
    obtain ⟨x, hx⟩ := Δ.top.proj_surj w
    refine ⟨x, (Δ.bot.exact_mid _).mp ?_⟩
    rw [map_sub, Δ.comm_right, hx, hw, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hPrev hSurj y
    constructor
    · intro hy
      obtain ⟨x₁, y', hy'⟩ := lift hSurj y
      have hnorm : Δ.normPrev.toFun y' = C.zero := by
        change Δ.norm.toFun (Δ.bot.incl.toFun y') = C.zero
        rw [hy', map_sub, hy, Δ.weil_recip, sub_self]
      obtain ⟨x', hx'⟩ := (hPrev y').mp hnorm
      refine ⟨A.add (Δ.top.incl.toFun x') x₁, ?_⟩
      rw [Δ.dCurr.map_add, Δ.comm_left, hx', hy', sub_add_cancel]
    · rintro ⟨x, rfl⟩
      exact Δ.weil_recip x
  · intro hPrevInj hGradInj
    apply hom_inj_of_ker
    intro x hx
    have hgrad : Δ.dGrad.toFun (Δ.top.proj.toFun x) = Δ.dGrad.toFun A''.zero := by
      rw [← Δ.comm_right, hx, map_zero, map_zero]
    have htop : Δ.top.proj.toFun x = A''.zero := hGradInj _ _ hgrad
    obtain ⟨x', hx'⟩ := (Δ.top.exact_mid x).mp htop
    have hincl : Δ.bot.incl.toFun (Δ.dPrev.toFun x') = Δ.bot.incl.toFun B'.zero := by
      rw [← Δ.comm_left, hx', hx, map_zero]
    have hprev : Δ.dPrev.toFun x' = Δ.dPrev.toFun A'.zero := by
      rw [map_zero]
      exact Δ.bot.incl_inj _ _ hincl
    have hx'0 : x' = A'.zero := hPrevInj _ _ hprev
    rw [← hx', hx'0, map_zero]
  · intro hSurj y
    obtain ⟨x, y', hy'⟩ := lift hSurj y
    refine ⟨y', x, ?_⟩
    rw [hy', sub_sub_cancel_left]
  · intro hGradInj y'
    constructor
    · rintro ⟨x, hx⟩
      have hgrad : Δ.dGrad.toFun (Δ.top.proj.toFun x) = Δ.dGrad.toFun A''.zero := by
        rw [← Δ.comm_right, hx, proj_incl, map_zero]
      have htop : Δ.top.proj.toFun x = A''.zero := hGradInj _ _ hgrad
      obtain ⟨x', hx'⟩ := (Δ.top.exact_mid x).mp htop
      refine ⟨x', Δ.bot.incl_inj _ _ ?_⟩
      rw [← Δ.comm_left, hx', hx]
    · rintro ⟨x', hx'⟩
      refine ⟨Δ.top.incl.toFun x', ?_⟩
      rw [Δ.comm_left, hx']

private lemma part2 {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
    (Φ : MerkurjevFiltration M D F) (n : Nat) :
    (∀ x : Mt, (Φ.Mfilt n).mem x → (Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x)) ∧
    (∀ y : Dt, (Φ.Dfilt n).mem y →
      (Φ.norm.toFun y = F.zero ↔ ∃ x : Mt, (Φ.Mfilt n).mem x ∧ Φ.boundary.toFun x = y)) := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      exact ⟨fun _ => hx, fun h0 => Φ.boundary_zero_M0 x h0⟩
    · intro y hy
      constructor
      · intro hnorm
        have hy0 : y = D.zero := Φ.D0_exact y hy hnorm
        refine ⟨M.zero, (Φ.Mfilt 0).zero_mem, ?_⟩
        rw [hy0, map_zero]
      · rintro ⟨x, _, rfl⟩
        exact Φ.weil_recip x
  | succ n ih =>
    obtain ⟨ihM, ihD⟩ := ih
    constructor
    · intro x hx
      constructor
      · intro hbx
        have hDn : (Φ.Dfilt n).mem (Φ.boundary.toFun x) := by
          rw [hbx]
          exact (Φ.Dfilt n).zero_mem
        have hMn : (Φ.Mfilt n).mem x := Φ.prop46_4_inj n x hx hDn
        exact (ihM x hMn).mp hbx
      · intro hx0
        exact Φ.boundary_zero_M0 x hx0
    · intro y hy
      constructor
      · intro hnorm
        obtain ⟨x, hxM, hyD⟩ := Φ.prop46_4_surj n y hy
        have hnorm' : Φ.norm.toFun (D.sub y (Φ.boundary.toFun x)) = F.zero := by
          rw [map_sub, hnorm, Φ.weil_recip, sub_self]
        obtain ⟨x', hx'M, hx'b⟩ := (ihD _ hyD).mp hnorm'
        refine ⟨M.add x' x, (Φ.Mfilt (n + 1)).add_mem (Φ.M_mono n x' hx'M) hxM, ?_⟩
        rw [Φ.boundary.map_add, hx'b, sub_add_cancel]
      · rintro ⟨x, _, rfl⟩
        exact Φ.weil_recip x

private lemma part3 {Mt Dt Ft : Type} {M : AbGroup Mt} {D : AbGroup Dt} {F : AbGroup Ft}
    (Φ : MerkurjevFiltration M D F)
    (hMexh : ∀ x : Mt, ∃ n : Nat, (Φ.Mfilt n).mem x)
    (hDexh : ∀ y : Dt, ∃ n : Nat, (Φ.Dfilt n).mem y) :
    (∀ x : Mt, Φ.boundary.toFun x = D.zero ↔ (Φ.Mfilt 0).mem x) ∧
    ExactAt Φ.boundary Φ.norm := by
  constructor
  · intro x
    obtain ⟨n, hn⟩ := hMexh x
    exact (part2 Φ n).1 x hn
  · intro y
    obtain ⟨n, hn⟩ := hDexh y
    constructor
    · intro hnorm
      obtain ⟨x, _, hx⟩ := ((part2 Φ n).2 y hn).mp hnorm
      exact ⟨x, hx⟩
    · rintro ⟨x, rfl⟩
      exact Φ.weil_recip x

private def intGroup : AbGroup Int where
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

private def prodSeqGroup : AbGroup (Int × (Nat → Int)) where
  zero := (0, fun _ => 0)
  add x y := (x.1 + y.1, fun k => x.2 k + y.2 k)
  neg x := (-x.1, fun k => -x.2 k)
  add_assoc x y z := by
    apply Prod.ext
    · exact Int.add_assoc x.1 y.1 z.1
    · funext k
      exact Int.add_assoc (x.2 k) (y.2 k) (z.2 k)
  zero_add x := by
    apply Prod.ext
    · exact Int.zero_add x.1
    · funext k
      exact Int.zero_add (x.2 k)
  add_left_neg x := by
    apply Prod.ext
    · exact Int.add_left_neg x.1
    · funext k
      exact Int.add_left_neg (x.2 k)
  add_comm x y := by
    apply Prod.ext
    · exact Int.add_comm x.1 y.1
    · funext k
      exact Int.add_comm (x.2 k) (y.2 k)

private def concreteFiltration : MerkurjevFiltration prodSeqGroup prodSeqGroup intGroup where
  Mfilt n :=
    { mem := fun x => ∀ k : Nat, n < k → x.2 k = 0
      zero_mem := fun _ _ => rfl
      add_mem := fun hx hy k hk => by
        show _ + _ = 0
        rw [hx k hk, hy k hk]
        rfl
      neg_mem := fun hx k hk => by
        show - _ = 0
        rw [hx k hk]
        rfl }
  Dfilt n :=
    { mem := fun y => y.2 0 = 0 ∧ ∀ k : Nat, n < k → y.2 k = 0
      zero_mem := ⟨rfl, fun _ _ => rfl⟩
      add_mem := fun hx hy => ⟨by
        show _ + _ = 0
        rw [hx.1, hy.1]
        rfl, fun k hk => by
        show _ + _ = 0
        rw [hx.2 k hk, hy.2 k hk]
        rfl⟩
      neg_mem := fun hx => ⟨by
        show - _ = 0
        rw [hx.1]
        rfl, fun k hk => by
        show - _ = 0
        rw [hx.2 k hk]
        rfl⟩ }
  M_mono n _ hx k hk := hx k (Nat.lt_of_succ_lt hk)
  D_mono n _ hy := ⟨hy.1, fun k hk => hy.2 k (Nat.lt_of_succ_lt hk)⟩
  boundary :=
    { toFun := fun x => (0, fun k => if k = 0 then 0 else x.2 k)
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext k
          by_cases hk : k = 0 <;> simp [prodSeqGroup, hk] }
  norm :=
    { toFun := fun y => y.1
      map_add := fun _ _ => rfl }
  boundary_preserves n x hx := by
    refine ⟨rfl, fun k hk => ?_⟩
    have hne : k ≠ 0 := by omega
    simp [hne, hx k hk]
  boundary_zero_M0 x hx := by
    apply Prod.ext
    · rfl
    · funext k
      by_cases hk : k = 0
      · simp [prodSeqGroup, hk]
      · have hpos : 0 < k := by omega
        simp [prodSeqGroup, hk, hx k hpos]
  weil_recip _ := rfl
  D0_exact y hy hnorm := by
    apply Prod.ext
    · exact hnorm
    · funext k
      by_cases hk : k = 0
      · subst hk
        exact hy.1
      · exact hy.2 k (by omega)
  prop46_4_inj n x _ hb k hk := by
    have hne : k ≠ 0 := by omega
    have hbk := hb.2 k hk
    simp [hne] at hbk
    exact hbk
  prop46_4_surj n y hy := by
    refine ⟨(0, y.2), fun k hk => hy.2 k hk, ?_⟩
    refine ⟨?_, fun k _ => ?_⟩
    · show y.2 0 + -(if (0 : Nat) = 0 then (0 : Int) else y.2 0) = 0
      simp [hy.1]
    · show y.2 k + -(if k = 0 then (0 : Int) else y.2 k) = 0
      by_cases hk : k = 0
      · subst hk
        simp [hy.1]
      · rw [if_neg hk, Int.add_right_neg]

private lemma part4 :
    ∃ (M : AbGroup (Int × (Nat → Int))) (D : AbGroup (Int × (Nat → Int))) (F : AbGroup Int)
       (Φ : MerkurjevFiltration M D F),
      (∃ y : Int × (Nat → Int), Φ.norm.toFun y ≠ F.zero) ∧
      (∃ x : Int × (Nat → Int), (Φ.Mfilt 0).mem x ∧ x ≠ M.zero) := by
  refine ⟨prodSeqGroup, prodSeqGroup, intGroup, concreteFiltration, ?_, ?_⟩
  · refine ⟨(1, fun _ => 0), ?_⟩
    intro h
    cases h
  · refine ⟨(1, fun _ => 0), fun _ _ => rfl, ?_⟩
    intro h
    have h1 := congrArg Prod.fst h
    cases h1

end OMA.Mo218459.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_218459.main :=
  ⟨fun Δ => OMA.Mo218459.Helpers.part1 Δ,
   fun Φ n => OMA.Mo218459.Helpers.part2 Φ n,
   fun Φ hM hD => OMA.Mo218459.Helpers.part3 Φ hM hD,
   OMA.Mo218459.Helpers.part4⟩

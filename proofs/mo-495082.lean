import OMAStatements.S_mo_495082
open OMA.S_mo_495082
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA.Mo495082

universe u v
variable {C : Type u} [Category.{v} C]
variable {I D W : MorphismProperty C}

lemma pushW (w : IsSchlichtingWeakEquivalence I D W)
    {A B X P : C} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ P} {j : X ⟶ P}
    (hi : I i) (h : IsPushout i f g j) (hf : W f) : W g := by
  have := w.pushouts hi
  exact MorphismProperty.IsStableUnderCobaseChangeAlong.of_isPushout h hf

variable [Preadditive C]

lemma pushI (e : IsQuillenExact I D)
    {A B X P : C} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ P} {j : X ⟶ P}
    (hi : I i) (h : IsPushout i f g j) : I j := by
  have := e.inflations_cobase_change
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout h.flip hi

lemma pushPair (e : IsQuillenExact I D)
    {A B X P Q : C} {i : A ⟶ B} {f : A ⟶ X} {g : B ⟶ P} {j : X ⟶ P}
    {q : B ⟶ Q} {h : i ≫ q = 0}
    (hi : I i) (s : IsPushout i f g j)
    (cq : IsColimit (CokernelCofork.ofπ q h)) :
    ∃ r : P ⟶ Q, g ≫ r = q ∧ D r ∧ IsKernelCokernelPair j r := by
  obtain ⟨R, r₀, hr₀, hz, ⟨kr₀⟩, ⟨cr₀⟩⟩ := e.inflation_has_pair (pushI e hi s)
  let r := s.desc q 0 (by simpa using h)
  have gr : g ≫ r = q := by simp [r]
  have jr : j ≫ r = 0 := by simp [r]
  have cr : IsColimit (CokernelCofork.ofπ r jr) := by
    refine CokernelCofork.IsColimit.ofπ _ _ (fun k hk =>
      (CokernelCofork.IsColimit.desc' cq (g ≫ k)
        (by rw [← Category.assoc, s.w, Category.assoc, hk, comp_zero])).1) ?_ ?_
    · intro Z k hk
      apply s.hom_ext
      · rw [← Category.assoc, gr]
        exact (CokernelCofork.IsColimit.desc' cq _ _).2
      · rw [← Category.assoc, jr, zero_comp, hk]
    · intro Z k hk m hm
      have : Epi q := Cofork.IsColimit.epi cq
      apply (cancel_epi q).mp
      calc
        q ≫ m = g ≫ k := by rw [← gr, Category.assoc, hm]
        _ = _ := (CokernelCofork.IsColimit.desc' cq _ _).2.symm
  let z := (CokernelCofork.IsColimit.desc' cr r₀ hz).1
  let z' := (CokernelCofork.IsColimit.desc' cr₀ r jr).1
  have rz : r ≫ z = r₀ := (CokernelCofork.IsColimit.desc' cr _ _).2
  have rz' : r₀ ≫ z' = r := (CokernelCofork.IsColimit.desc' cr₀ _ _).2
  have : Epi r := Cofork.IsColimit.epi cr
  have : Epi r₀ := Cofork.IsColimit.epi cr₀
  let ez : Q ≅ R := ⟨z, z', by apply (cancel_epi r).mp; simp [← Category.assoc, rz, rz'],
    by apply (cancel_epi r₀).mp; simp [← Category.assoc, rz, rz']⟩
  have := e.deflations_respect_iso
  have : IsIso ez.hom := ez.isIso_hom
  have hd : D r := by
    have hh : D (r ≫ ez.hom) := by change D (r ≫ z); rwa [rz]
    exact (D.cancel_right_of_respectsIso r ez.hom).mp hh
  refine ⟨r, gr, hd, jr, ⟨?_⟩, ⟨cr⟩⟩
  refine KernelFork.IsLimit.ofι _ _ (fun k hk =>
    (KernelFork.IsLimit.lift' kr₀ k
      (by rw [← rz, ← Category.assoc, hk, zero_comp])).1) ?_ ?_
  · intro Z k hk
    exact (KernelFork.IsLimit.lift' kr₀ _ _).2
  · intro Z k hk m hm
    have : Mono j := Fork.IsLimit.mono kr₀
    apply (cancel_mono j).mp
    rw [hm]
    exact (KernelFork.IsLimit.lift' kr₀ _ _).2.symm

lemma sameKernelPullback (e : IsQuillenExact I D)
    {A B B' Q Q' : C} {i : A ⟶ B} {i' : A ⟶ B'}
    {q : B ⟶ Q} {q' : B' ⟶ Q'} {b : B ⟶ B'} {d : Q ⟶ Q'}
    (hq : D q) (pair : IsKernelCokernelPair i q)
    (pair' : IsKernelCokernelPair i' q')
    (ib : i ≫ b = i') (qb : q ≫ d = b ≫ q') :
    IsPullback q b d q' := by
  obtain ⟨hi, ⟨ki⟩, ⟨_⟩⟩ := pair
  obtain ⟨hi', ⟨ki'⟩, ⟨_⟩⟩ := pair'
  have : Mono i' := Fork.IsLimit.mono ki'
  have unique : ∀ {T : C} {x y : T ⟶ B},
      x ≫ q = y ≫ q → x ≫ b = y ≫ b → x = y := by
    intro T x y hq₀ hb₀
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' ki (x - y)
      (by rw [Preadditive.sub_comp, hq₀, sub_self])
    change l ≫ i = x - y at hl
    have hzero : l = 0 := by
      apply (cancel_mono i').mp
      rw [← ib, ← Category.assoc, hl, Preadditive.sub_comp, hb₀, sub_self, zero_comp]
    exact sub_eq_zero.mp (by simpa [hzero] using hl.symm)
  have existsLift : ∀ {T : C} (x : T ⟶ Q) (y : T ⟶ B'),
      x ≫ d = y ≫ q' → ∃ l : T ⟶ B, l ≫ q = x ∧ l ≫ b = y := by
    intro T x y hxy
    obtain ⟨U, s, t, pb⟩ := e.pullback_exists x hq
    have ht : D t := by
      have := e.deflations_base_change
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hq
    obtain ⟨K, k, _, hk, ⟨_⟩, ⟨ct⟩⟩ := e.deflation_has_pair ht
    obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' ki' (t ≫ y - s ≫ b) (by
      rw [Preadditive.sub_comp, Category.assoc, ← hxy, Category.assoc, ← qb,
        ← Category.assoc, ← Category.assoc, pb.w, sub_self])
    change a ≫ i' = t ≫ y - s ≫ b at ha
    let m := s + a ≫ i
    have mq : m ≫ q = t ≫ x := by simp [m, Preadditive.add_comp, Category.assoc, hi, pb.w]
    have mb : m ≫ b = t ≫ y := by
      rw [Preadditive.add_comp, Category.assoc, ib, ha, add_sub_cancel]
    have km : k ≫ m = 0 := by
      apply unique
      · simp [Category.assoc, mq, ← Category.assoc k t x, hk]
      · simp [Category.assoc, mb, ← Category.assoc k t y, hk]
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' ct m km
    change t ≫ l = m at hl
    have : Epi t := Cofork.IsColimit.epi ct
    exact ⟨l, (cancel_epi t).mp (by rw [← Category.assoc, hl, mq]),
      (cancel_epi t).mp (by rw [← Category.assoc, hl, mb])⟩
  classical
  refine IsPullback.of_isLimit (c := PullbackCone.mk q b qb) ?_
  refine PullbackCone.IsLimit.mk _ (fun s => (existsLift s.fst s.snd s.condition).choose) ?_ ?_ ?_
  · intro s
    exact (existsLift s.fst s.snd s.condition).choose_spec.1
  · intro s
    exact (existsLift s.fst s.snd s.condition).choose_spec.2
  · intro s m hx hy
    exact unique (hx.trans (existsLift s.fst s.snd s.condition).choose_spec.1.symm)
      (hy.trans (existsLift s.fst s.snd s.condition).choose_spec.2.symm)

lemma quotientSplit
    {A B B' Q M : C} {i : A ⟶ B} {i' : A ⟶ B'} {q : B ⟶ Q}
    {k : B ⟶ M} {l : B' ⟶ M} {b : B ⟶ B'} {h : i ≫ q = 0}
    (cq : IsColimit (CokernelCofork.ofπ q h))
    (s : IsPushout i i' k l) (hb : i ≫ b = i') :
    ∃ (m : Q ⟶ M) (r : M ⟶ Q),
      q ≫ m = k - b ≫ l ∧ k ≫ r = q ∧ l ≫ r = 0 ∧ m ≫ r = 𝟙 Q := by
  obtain ⟨m, hm⟩ := CokernelCofork.IsColimit.desc' cq (k - b ≫ l)
    (by rw [Preadditive.comp_sub, ← Category.assoc, hb, s.w, sub_self])
  change q ≫ m = k - b ≫ l at hm
  let r := s.desc q 0 (by simpa using h)
  have kr : k ≫ r = q := by simp [r]
  have lr : l ≫ r = 0 := by simp [r]
  refine ⟨m, r, hm, kr, lr, ?_⟩
  have : Epi q := Cofork.IsColimit.epi cq
  apply (cancel_epi q).mp
  rw [← Category.assoc, hm, Preadditive.sub_comp, Category.assoc, kr, lr,
    comp_zero, sub_zero, Category.comp_id]

lemma quotientW (e : IsQuillenExact I D) (w : IsSchlichtingWeakEquivalence I D W)
    {A B B' Q Q' : C} {i : A ⟶ B} {i' : A ⟶ B'}
    {q : B ⟶ Q} {q' : B' ⟶ Q'} {b : B ⟶ B'} {d : Q ⟶ Q'}
    {h : i ≫ q = 0} {h' : i' ≫ q' = 0}
    (cq : IsColimit (CokernelCofork.ofπ q h))
    (cq' : IsColimit (CokernelCofork.ofπ q' h'))
    (hi' : I i') (ib : i ≫ b = i') (qb : q ≫ d = b ≫ q') (wb : W b) :
    W d := by
  obtain ⟨M, l, k, sm⟩ := e.pushout_exists i hi'
  obtain ⟨N, k', l', sn⟩ := e.pushout_exists i' hi'
  let n := sm.flip.desc (b ≫ k') l' (by rw [← Category.assoc, ib, sn.w])
  have kn : k ≫ n = b ≫ k' := by simp [n]
  have ln : l ≫ n = l' := by simp [n]
  have hp : IsPushout k b n k' := by
    refine IsPushout.of_isColimit (c := PushoutCocone.mk n k' kn) ?_
    refine PushoutCocone.IsColimit.mk _ (fun t =>
      sn.desc t.inr (l ≫ t.inl) (by
        calc
          i' ≫ t.inr = i ≫ (b ≫ t.inr) := by rw [← Category.assoc, ib]
          _ = i' ≫ (l ≫ t.inl) := by
            rw [← t.condition, ← Category.assoc, ← sm.w, Category.assoc])) ?_ ?_ ?_
    · intro t
      apply sm.flip.hom_ext
      · rw [← Category.assoc, kn, Category.assoc, IsPushout.inl_desc, t.condition]
      · rw [← Category.assoc, ln, IsPushout.inr_desc]
    · intro t
      simp
    · intro t a ha hb
      apply sn.hom_ext
      · simpa using hb
      · simpa [← Category.assoc, ln] using congrArg (fun z => l ≫ z) ha
  have wn : W n := pushW w (pushI e hi' sm) hp wb
  obtain ⟨m, r, qm, kr, lr, mr⟩ := quotientSplit cq sm.flip ib
  obtain ⟨m', r', qm', kr', lr', mr'⟩ := quotientSplit cq' sn (Category.comp_id i')
  have hn : m ≫ n = d ≫ m' := by
    have : Epi q := Cofork.IsColimit.epi cq
    apply (cancel_epi q).mp
    rw [← Category.assoc, qm, Preadditive.sub_comp, Category.assoc, kn, ln,
      ← Category.assoc, qb, Category.assoc, qm', Category.id_comp, Preadditive.comp_sub]
  have hr : r ≫ d = n ≫ r' := by
    apply sm.flip.hom_ext
    · rw [← Category.assoc, kr, qb, ← Category.assoc k n r', kn, Category.assoc, kr']
    · rw [← Category.assoc, lr, zero_comp, ← Category.assoc l n r', ln, lr']
  have := w.retracts
  exact MorphismProperty.IsStableUnderRetracts.of_retract
    (show RetractArrow d n from
      ⟨Arrow.homMk m m' hn, Arrow.homMk r r' hr, by ext <;> assumption⟩) wn

lemma fixedGluing (e : IsQuillenExact I D) (w : IsSchlichtingWeakEquivalence I D W)
    {A B B' X P P' : C}
    {i : A ⟶ B} {i' : A ⟶ B'} {f : A ⟶ X}
    {g : B ⟶ P} {g' : B' ⟶ P'} {j : X ⟶ P} {j' : X ⟶ P'}
    {b : B ⟶ B'} {p : P ⟶ P'}
    (s : IsPushout i f g j) (s' : IsPushout i' f g' j')
    (hi : I i) (hi' : I i') (ib : i ≫ b = i') (gp : g ≫ p = b ≫ g')
    (jp : j ≫ p = j') (wb : W b) : W p := by
  obtain ⟨Q, q, _, h, ⟨_⟩, ⟨cq⟩⟩ := e.inflation_has_pair hi
  obtain ⟨Q', q', _, h', ⟨_⟩, ⟨cq'⟩⟩ := e.inflation_has_pair hi'
  obtain ⟨d, qb⟩ := CokernelCofork.IsColimit.desc' cq (b ≫ q')
    (by rw [← Category.assoc, ib, h'])
  change q ≫ d = b ≫ q' at qb
  have wd : W d := quotientW e w cq cq' hi' ib qb wb
  obtain ⟨r, gr, dr, pr⟩ := pushPair e hi s cq
  obtain ⟨r', gr', dr', pr'⟩ := pushPair e hi' s' cq'
  have rb : r ≫ d = p ≫ r' := by
    obtain ⟨hr, _⟩ := pr
    obtain ⟨hr', _⟩ := pr'
    apply s.hom_ext
    · rw [← Category.assoc, gr, qb, ← Category.assoc g p r', gp, Category.assoc, gr']
    · rw [← Category.assoc, hr, zero_comp, ← Category.assoc j p r', jp, hr']
  have pb := sameKernelPullback e dr pr pr' jp rb
  have := w.pullbacks dr'
  exact MorphismProperty.IsStableUnderBaseChangeAlong.of_isPullback pb wd

lemma gluingProof (e : IsQuillenExact I D) (w : IsSchlichtingWeakEquivalence I D W) :
    Gluing I W := by
  intro A B X P A' B' X' P' i f g j i' f' g' j' a b c p s s' hi hi'
    ib fc gp jp wa wb wc
  obtain ⟨B₀, u, i₀, sa⟩ := e.pushout_exists a hi
  have hi₀ := pushI e hi sa
  have wu := pushW w hi sa wa
  obtain ⟨P₀, g₀, j₀, s₀⟩ := e.pushout_exists f' hi₀
  let b₀ := sa.desc b i' ib
  have ub : u ≫ b₀ = b := by simp [b₀]
  have ib₀ : i₀ ≫ b₀ = i' := by simp [b₀]
  have := w.two_out_of_three
  have wb₀ : W b₀ := W.of_precomp u b₀ wu (by rwa [ub])
  let p₀ := s₀.desc (b₀ ≫ g') j' (by rw [← Category.assoc, ib₀, s'.w])
  have gp₀ : g₀ ≫ p₀ = b₀ ≫ g' := by simp [p₀]
  have jp₀ : j₀ ≫ p₀ = j' := by simp [p₀]
  have wp₀ := fixedGluing e w s₀ s' hi₀ hi' ib₀ gp₀ jp₀ wb₀
  have outer : IsPushout (f ≫ c) i j₀ (u ≫ g₀) := by
    rw [fc]
    exact sa.flip.paste_horiz s₀.flip
  let l := s.desc (u ≫ g₀) (c ≫ j₀) (by simpa only [Category.assoc] using outer.w.symm)
  have gl : g ≫ l = u ≫ g₀ := by simp [l]
  have jl : j ≫ l = c ≫ j₀ := by simp [l]
  have outer' : IsPushout (f ≫ c) i j₀ (g ≫ l) := gl.symm ▸ outer
  have sp : IsPushout j c l j₀ :=
    (IsPushout.of_left (h₁₁ := f) (h₁₂ := c) (h₂₁ := g) (h₂₂ := l)
      outer' jl.symm s.flip).flip
  have wl := pushW w (pushI e hi s) sp wc
  have eq : l ≫ p₀ = p := by
    apply s.hom_ext
    · rw [← Category.assoc, gl, Category.assoc, gp₀, ← Category.assoc u b₀ g', ub, gp]
    · rw [← Category.assoc, jl, Category.assoc, jp₀, jp]
  rw [← eq]
  exact W.comp_mem _ _ wl wp₀

lemma zeroInflation [HasZeroObject C] (e : IsQuillenExact I D) (X : C) : I (0 : (0 : C) ⟶ X) := by
  have := e.deflations_multiplicative
  obtain ⟨A, i, hi, h, ⟨ki⟩, _⟩ := e.deflation_has_pair (D.id_mem X)
  have iz : i = 0 := by simpa using h
  have : Mono i := Fork.IsLimit.mono ki
  have az : (𝟙 A : A ⟶ A) = 0 := by
    apply (cancel_mono i).mp
    simp [iz]
  let z : (0 : C) ≅ A := ⟨0, 0,
    by exact (isZero_zero C).eq_of_src _ _,
    by simpa using az.symm⟩
  have := e.inflations_respect_iso
  have : IsIso z.hom := z.isIso_hom
  have hz : I (z.hom ≫ i) := (I.cancel_left_of_respectsIso z.hom i).mpr hi
  simpa [iz] using hz

end OMA.Mo495082

open OMA.Mo495082

theorem OMA.solution : type_of% @OMA.S_mo_495082.main := by
  intro C _ _ _ _ I D W e w
  have := e.inflations_multiplicative
  have := e.inflations_respect_iso
  have := w.identities
  have := w.respects_iso
  have := w.two_out_of_three
  refine ⟨e.inflations_multiplicative, ?_, zeroInflation e, e.pushout_exists,
    e.inflations_cobase_change, ?_, ?_, gluingProof e w⟩
  · intro X Y f hf
    have : IsIso f := hf
    exact I.of_isIso f
  · exact MorphismProperty.IsMultiplicative.mk
  · intro X Y f hf
    have : IsIso f := hf
    exact W.of_isIso f

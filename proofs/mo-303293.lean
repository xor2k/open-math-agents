import OMAStatements.S_mo_303293

open OMA.S_mo_303293

namespace Lifting

variable {C : CatData} {X Y Z A B : C.Obj}
  {L : ∀ {U V : C.Obj}, C.Hom U V → Prop}

lemma isoRight (f : C.Hom X Y) (hf : IsIso C f) : RightOrtho C L f := by
  obtain ⟨i, hi, hj⟩ := hf
  intro U V e _ u v h
  refine ⟨C.comp i v, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, ← h, ← C.comp_assoc, hi, C.id_comp]
  · rw [← C.comp_assoc, hj, C.id_comp]
  · intro w _ hw
    rw [← hw, ← C.comp_assoc, hi, C.id_comp]

lemma isoLeft (f : C.Hom X Y) (hf : IsIso C f) (m : C.Hom A B) : Ortho C f m := by
  obtain ⟨i, hi, hj⟩ := hf
  intro u v h
  refine ⟨C.comp u i, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc, hi, C.comp_id]
  · rw [← C.comp_assoc, h, C.comp_assoc, hj, C.comp_id]
  · intro w hw _
    rw [← hw, C.comp_assoc, hj, C.comp_id]

lemma selfIso (f : C.Hom X Y) (h : Ortho C f f) : IsIso C f := by
  obtain ⟨i, hi, _⟩ := h (C.id X) (C.id Y) (by rw [C.comp_id, C.id_comp])
  exact ⟨i, hi⟩

lemma compose (f : C.Hom X Y) (g : C.Hom Y Z)
    (hf : RightOrtho C L f) (hg : RightOrtho C L g) :
    RightOrtho C L (C.comp g f) := by
  intro U V e he u v h
  rw [C.comp_assoc] at h
  obtain ⟨k, ⟨hk, hkv⟩, uk⟩ := hg e he (C.comp f u) v h
  obtain ⟨w, ⟨hw, hwk⟩, uw⟩ := hf e he u k hk.symm
  refine ⟨w, ⟨hw, by rw [C.comp_assoc, hwk, hkv]⟩, ?_⟩
  intro t ht ht'
  rw [C.comp_assoc] at ht'
  exact uw t ht (uk _ (by rw [C.comp_assoc, ht]) ht')

lemma splitEff (e : C.Hom A B) (p q : C.Hom X A)
    (hs : IsSplitEpi C e) (hp : IsPullback C p q e e) : IsEffectiveEpi C e := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨X, p, q, hp, hp.1, ?_⟩
  intro T u hu
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := hp.2 (C.comp s e) (C.id A)
    (by rw [← C.comp_assoc, hs, C.id_comp, C.comp_id])
  refine ⟨C.comp u s, ?_, ?_⟩
  · rw [C.comp_assoc, ← hw, ← C.comp_assoc, hu, C.comp_assoc, hw', C.comp_id]
  · intro t ht
    rw [← ht, C.comp_assoc, hs, C.comp_id]

lemma effEpi (e : C.Hom A B) (he : IsEffectiveEpi C e) : IsEpi C e := by
  obtain ⟨K, p, q, _, h, univ⟩ := he
  intro T a b hab
  obtain ⟨w, _, uw⟩ := univ (C.comp a e) (by rw [C.comp_assoc, h, C.comp_assoc])
  exact (uw a rfl).trans (uw b hab.symm).symm

lemma monoRight (m : C.Hom X Y) (hm : IsMono C m) :
    RightOrtho C (IsEffectiveEpi C) m := by
  intro U V e he u v h
  have ep : IsEpi C e := effEpi e he
  obtain ⟨K, p, q, _, eq, univ⟩ := he
  obtain ⟨w, hw, uw⟩ := univ u (hm _ _ (by
    rw [← C.comp_assoc, h, C.comp_assoc, eq, ← C.comp_assoc, ← h, C.comp_assoc]))
  exact ⟨w, ⟨hw, ep _ _ (by rw [C.comp_assoc, hw, h])⟩, fun t ht _ => uw t ht⟩

lemma splitMono (hc : HasBinCoprod C) (m : C.Hom X Y)
    (hm : RightOrtho C (IsSplitEpi C) m) : IsMono C m := by
  intro T a b hab
  obtain ⟨S, i, j, cop⟩ := hc T T
  obtain ⟨e, ⟨ei, ej⟩, _⟩ := cop (C.id T) (C.id T)
  obtain ⟨u, ⟨ui, uj⟩, _⟩ := cop a b
  obtain ⟨w, _, uw⟩ := cop (C.comp m a) (C.comp m b)
  have sq : C.comp m u = C.comp (C.comp m a) e := by
    refine (uw _ (by rw [C.comp_assoc, ui]) (by rw [C.comp_assoc, uj])).trans ?_
    symm
    apply uw
    · rw [C.comp_assoc, ei, C.comp_id]
    · rw [C.comp_assoc, ej, C.comp_id, hab]
  obtain ⟨t, ⟨ht, _⟩, _⟩ := hm e ⟨i, ei⟩ u _ sq
  rw [← ui, ← uj, ← ht, C.comp_assoc, ei, C.comp_assoc, ej]

lemma posExt {P Q : FinPoset} (a b : PosetHom P Q) (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  cases h
  rfl

end Lifting

open Lifting

theorem OMA.solution : type_of% @OMA.S_mo_303293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L
    refine ⟨isoRight, compose, ?_, ?_, ?_⟩
    · intro P A B Y p q f g hp hg U V e he u v h
      obtain ⟨k, ⟨hk, gk⟩, uk⟩ := hg e he (C.comp q u) (C.comp f v)
        (by rw [← C.comp_assoc, ← hp.1, C.comp_assoc, h, C.comp_assoc])
      obtain ⟨w, ⟨pw, qw⟩, uw⟩ := hp.2 v k gk.symm
      refine ⟨w, ⟨?_, pw⟩, ?_⟩
      · obtain ⟨t, _, ut⟩ := hp.2 (C.comp p u) (C.comp q u)
          (by rw [← C.comp_assoc, hp.1, C.comp_assoc])
        exact (ut _ (by rw [← C.comp_assoc, pw, h])
          (by rw [← C.comp_assoc, qw, hk])).trans (ut u rfl rfl).symm
      · intro t ht pt
        exact uw t pt (uk _ (by rw [C.comp_assoc, ht])
          (by rw [← C.comp_assoc, ← hp.1, C.comp_assoc, pt]))
    · intro A B X Y f g hr hg U V e he u v h
      obtain ⟨i, r, j, s, ri, sj, gi, fr⟩ := hr
      obtain ⟨k, ⟨hk, gk⟩, uk⟩ := hg e he (C.comp i u) (C.comp j v)
        (by rw [← C.comp_assoc, gi, C.comp_assoc, h, C.comp_assoc])
      refine ⟨C.comp r k, ⟨?_, ?_⟩, ?_⟩
      · rw [C.comp_assoc, hk, ← C.comp_assoc, ri, C.id_comp]
      · rw [← C.comp_assoc, fr, C.comp_assoc, gk, ← C.comp_assoc, sj, C.id_comp]
      · intro t ht ft
        have eq := uk (C.comp i t) (by rw [C.comp_assoc, ht])
          (by rw [← C.comp_assoc, gi, C.comp_assoc, ft])
        rw [← eq, ← C.comp_assoc, ri, C.id_comp]
    · intro X Y Z f g hf mg U V e he u v h
      obtain ⟨k, ⟨hk, gk⟩, uk⟩ := hf e he u (C.comp g v)
        (by rw [C.comp_assoc, h, C.comp_assoc])
      rw [C.comp_assoc] at gk
      exact ⟨k, ⟨hk, mg _ _ gk⟩, fun t ht ft => uk t ht (by rw [C.comp_assoc, ft])⟩
  · intro C
    refine ⟨splitEff, effEpi, ?_, monoRight, fun hc {_ _} => splitMono hc, ?_⟩
    · intro X Y m hm A B e he u v h
      obtain ⟨Z, f, g, eq, univ⟩ := hm
      obtain ⟨w, hw, _⟩ := univ v (he _ _ (by
        rw [C.comp_assoc, ← h, ← C.comp_assoc, eq, C.comp_assoc, h, C.comp_assoc]))
      obtain ⟨t, _, ut⟩ := univ (C.comp m u) (by rw [← C.comp_assoc, eq, C.comp_assoc])
      have we : C.comp w e = u :=
        (ut _ (by rw [← C.comp_assoc, hw, h])).trans (ut u rfl).symm
      exact ⟨w, ⟨we, hw⟩, fun a ha _ => he _ _ (ha.trans we.symm)⟩
    · intro kp hc X Y m
      refine ⟨?_, monoRight m⟩
      intro hm
      apply splitMono hc m
      intro A B e he
      obtain ⟨K, p, q, hp⟩ := kp e
      exact hm e (splitEff e p q he hp)
  · intro C L R sys
    have both : ∀ {X Y : C.Obj} (f : C.Hom X Y), (L f ∧ R f) ↔ IsIso C f := by
      intro X Y f
      constructor
      · intro h
        exact selfIso f ((sys.1 f).mp h.2 f h.1)
      · intro h
        refine ⟨(sys.2.1 f).mpr ?_, (sys.1 f).mpr (isoRight f h)⟩
        intro A B m _
        exact isoLeft f h m
    refine ⟨both, ?_⟩
    intro hc incl
    have sub : ∀ {X Y : C.Obj} (m : C.Hom X Y), R m → IsMono C m := by
      intro X Y m hm
      apply splitMono hc m
      intro A B e he
      exact (sys.1 m).mp hm e (incl e he)
    refine ⟨sub, ?_, ?_⟩
    · intro eq A B l hl ml
      exact (both l).mp ⟨hl, (eq l).mpr ml⟩
    · intro crit X Y m
      refine ⟨sub m, ?_⟩
      intro hm
      obtain ⟨M, l, r, hl, hr, eq⟩ := sys.2.2 m
      have ml : IsMono C l := by
        intro T a b h
        apply hm
        rw [← eq, C.comp_assoc, h, C.comp_assoc]
      rw [← eq]
      exact (sys.1 _).mpr (compose l r (isoRight l (crit l hl ml)) ((sys.1 r).mp hr))
  · have mono : IsMono finPosetCat discToChain := by
      intro T a b h
      exact posExt a b (congrArg (fun k : PosetHom T boolChain => k.toFun) h)
    have epi : IsEpi finPosetCat discToChain := by
      intro T a b h
      exact posExt a b (congrArg (fun k : PosetHom boolDisc T => k.toFun) h)
    have noiso : ¬ IsIso finPosetCat discToChain := by
      rintro ⟨i, hi, _⟩
      change PosetHom boolChain boolDisc at i
      have eq : i.toFun = fun x => x :=
        congrArg (fun k : PosetHom boolDisc boolDisc => k.toFun) hi
      have bad : i.toFun (0 : Fin 2) = i.toFun (1 : Fin 2) :=
        i.monotone (Nat.zero_le 1)
      rw [eq] at bad
      exact absurd (show (0 : Fin 2) = 1 from bad) (by decide)
    have right : RightOrtho finPosetCat (IsEffectiveEpi finPosetCat) discToChain :=
      monoRight (C := finPosetCat) discToChain mono
    exact ⟨mono, epi, noiso, fun h => noiso (selfIso _ (h _ epi)), right,
      fun h => noiso (selfIso _ (right _ h))⟩

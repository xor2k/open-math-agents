import OMAStatements.S_mo_94657
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Group.Hom.Basic

namespace OMA.S_mo_94657_Helper

open OMA.S_mo_94657

private abbrev group {A : Type} (g : AbGrp A) : AddCommGroup A where
  zero := g.zero
  add := g.add
  neg := g.neg
  sub := sub g
  sub_eq_add_neg _ _ := rfl
  nsmul := @nsmulRec A ⟨g.zero⟩ ⟨g.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec A ⟨g.zero⟩ ⟨g.add⟩ ⟨g.neg⟩ (@nsmulRec A ⟨g.zero⟩ ⟨g.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc := g.add_assoc
  add_comm := g.add_comm
  zero_add := g.zero_add
  add_zero a := (g.add_comm a g.zero).trans (g.zero_add a)
  neg_add_cancel a := (g.add_comm (g.neg a) a).trans (g.add_neg a)

private theorem mapZero {A B : Type} (gA : AbGrp A) (gB : AbGrp B)
    (f : A → B) (hf : ∀ a b, f (gA.add a b) = gB.add (f a) (f b)) :
    f gA.zero = gB.zero := by
  let instA : AddCommGroup A := group gA
  let instB : AddCommGroup B := group gB
  exact map_zero (AddMonoidHom.mk' f hf)

private theorem mapSub {A B : Type} (gA : AbGrp A) (gB : AbGrp B)
    (f : A → B) (hf : ∀ a b, f (gA.add a b) = gB.add (f a) (f b)) (a b : A) :
    f (sub gA a b) = sub gB (f a) (f b) := by
  let instA : AddCommGroup A := group gA
  let instB : AddCommGroup B := group gB
  exact map_sub (AddMonoidHom.mk' f hf) a b

private theorem rightAdd {A : Type} (g : AbGrp A) {a b c : A}
    (h : sub g a b = c) : a = g.add b c := by
  let inst : AddCommGroup A := group g
  change a = b + c
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm c b)

private theorem subEqZero {A : Type} (g : AbGrp A) {a b : A} :
    sub g a b = g.zero ↔ a = b := by
  let inst : AddCommGroup A := group g
  change a - b = 0 ↔ a = b
  exact sub_eq_zero

private theorem subZero {A : Type} (g : AbGrp A) (a : A) : sub g a g.zero = a := by
  let inst : AddCommGroup A := group g
  exact sub_zero a

private theorem subSub {A : Type} (g : AbGrp A) (a b : A) : sub g a (sub g a b) = b := by
  let inst : AddCommGroup A := group g
  change a - (a - b) = b
  abel

private theorem subAddSub {A : Type} (g : AbGrp A) (a b c d : A) :
    g.add (sub g a b) (sub g c d) = sub g (g.add a c) (g.add b d) := by
  let inst : AddCommGroup A := group g
  change (a - b) + (c - d) = (a + c) - (b + d)
  abel

private def edge {A I : Type} (g : AbGrp A) (h : I → A) (i j : I) : A :=
  sub g (h j) (h i)

private def delta {A I : Type} (g : AbGrp A) (b : I → I → A) (i j k : I) : A :=
  sub g (g.add (b i j) (b j k)) (b i k)

private theorem mapDelta {A B I : Type} (gA : AbGrp A) (gB : AbGrp B)
    (f : A → B) (hf : ∀ a b, f (gA.add a b) = gB.add (f a) (f b))
    (p : I → I → A) (i j k : I) :
    f (delta gA p i j k) = delta gB (fun i j => f (p i j)) i j k := by
  simp only [delta, mapSub gA gB f hf, hf]

private theorem deltaSub {A I : Type} (g : AbGrp A) (p q : I → I → A) (i j k : I) :
    delta g (fun i j => sub g (p i j) (q i j)) i j k =
      sub g (delta g p i j k) (delta g q i j k) := by
  let inst : AddCommGroup A := group g
  change (p i j - q i j) + (p j k - q j k) - (p i k - q i k) =
    (p i j + p j k - p i k) - (q i j + q j k - q i k)
  abel

private theorem edgeSub {A I : Type} (g : AbGrp A) (p q : I → A) (i j : I) :
    edge g (fun i => sub g (p i) (q i)) i j = sub g (edge g p i j) (edge g q i j) := by
  let inst : AddCommGroup A := group g
  change (p j - q j) - (p i - q i) = (p j - p i) - (q j - q i)
  abel

private theorem deltaEdge {A I : Type} (g : AbGrp A) (h : I → A) (i j k : I) :
    delta g (edge g h) i j k = g.zero := by
  let inst : AddCommGroup A := group g
  change (h j - h i) + (h k - h j) - (h k - h i) = 0
  abel

private theorem deltaCocycle {A I : Type} (g : AbGrp A) (b : I → I → A) (i j k l : I) :
    g.add (delta g b j k l) (delta g b i j l) =
      g.add (delta g b i k l) (delta g b i j k) := by
  let inst : AddCommGroup A := group g
  change (b j k + b k l - b j l) + (b i j + b j l - b i l) =
    (b i k + b k l - b i l) + (b i j + b j k - b i k)
  abel

private theorem exactness
    {Z C U I : Type} {gZ : AbGrp Z} {gC : AbGrp C} {gU : AbGrp U}
    (seq : ExpExactSeq Z C U gZ gC gU) (cov : CechCover I) (c : I → I → I → C)
    (hc : IsCech2Cocycle gC cov c) :
    (∃ n : I → I → I → Z, IsCech2Cocycle gZ cov n ∧
        Cohomologous2 gC cov c (fun i j k => seq.incl (n i j k))) ↔
      IsCech2Coboundary gU cov (fun i j k => seq.exp (c i j k)) := by
  constructor
  · rintro ⟨n, _, b, hb⟩
    refine ⟨fun i j => seq.exp (b i j), ?_⟩
    intro i j k h
    change seq.exp (c i j k) = delta gU (fun i j => seq.exp (b i j)) i j k
    have hz := (seq.ker_exact (seq.incl (n i j k))).2 ⟨n i j k, rfl⟩
    rw [rightAdd gC (hb i j k h), seq.exp_add, hz, gU.zero_add]
    exact mapDelta gC gU seq.exp seq.exp_add b i j k
  · classical
    rintro ⟨u, hu⟩
    choose b hb using fun i j => seq.exp_surj (u i j)
    have hn (i j k : I) (h : cov.ov3 i j k) :
        ∃ n, sub gC (c i j k) (delta gC b i j k) = seq.incl n := by
      apply (seq.ker_exact _).1
      have he : seq.exp (c i j k) = delta gU u i j k := hu i j k h
      rw [mapSub gC gU seq.exp seq.exp_add, mapDelta gC gU seq.exp seq.exp_add,
        he]
      simp only [delta, hb, gU.add_neg, sub]
    let n (i j k : I) : Z :=
      if h : cov.ov3 i j k then Classical.choose (hn i j k h) else gZ.zero
    have hn' (i j k : I) (h : cov.ov3 i j k) :
        seq.incl (n i j k) = sub gC (c i j k) (delta gC b i j k) := by
      simpa only [n, dif_pos h] using (Classical.choose_spec (hn i j k h)).symm
    refine ⟨n, ?_, b, ?_⟩
    · intro i j k l h
      obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l h
      apply seq.incl_inj
      simp only [seq.incl_add, hn' j k l hjkl, hn' i k l hikl, hn' i j l hijl, hn' i j k hijk]
      rw [subAddSub, subAddSub, hc i j k l h, deltaCocycle]
    · intro i j k h
      change sub gC (c i j k) (seq.incl (n i j k)) = delta gC b i j k
      rw [hn' i j k h, subSub]

section

variable {Z C U A0 A1 A2 F I : Type}
variable {gZ : AbGrp Z} {gC : AbGrp C} {gU : AbGrp U}
variable {g0 : AbGrp A0} {g1 : AbGrp A1} {g2 : AbGrp A2} {gF : AbGrp F}
variable (S : WeilKostantSetup Z C U A0 A1 A2 F gZ gC gU g0 g1 g2 gF)
variable {cov : CechCover I} {K : A2}

private theorem deRhamCocycle (D : CechDeRhamDatum S cov K) :
    IsCech2Cocycle gC cov D.c := by
  intro i j k l h
  obtain ⟨hjkl, hikl, hijl, hijk⟩ := cov.ov4_faces i j k l h
  apply S.constA0_inj
  simp only [S.constA0_add, D.const_c j k l hjkl, D.const_c i k l hikl,
    D.const_c i j l hijl, D.const_c i j k hijk]
  exact deltaCocycle g0 D.f i j k l

private theorem gauge {p q : I → A1}
    (hp : ∀ i, S.d1 (p i) = K) (hq : ∀ i, S.d1 (q i) = K) :
    ∃ h : I → A0, ∀ i, S.d0 (h i) = sub g1 (p i) (q i) := by
  have hh (i : I) : ∃ a : A0, S.d0 a = sub g1 (p i) (q i) := by
    apply S.poincare1
    rw [mapSub g1 g2 S.d1 S.d1_add, hp i, hq i]
    exact g2.add_neg K
  choose h hh using hh
  exact ⟨h, hh⟩

private theorem independence (D E : CechDeRhamDatum S cov K) :
    Cohomologous2 gC cov D.c E.c := by
  obtain ⟨h, hh⟩ := gauge S D.d_alpha E.d_alpha
  let p (i j : I) := sub g0 (sub g0 (D.f i j) (E.f i j)) (edge g0 h i j)
  have hp (i j : I) : ∃ b, p i j = S.constA0 b := by
    apply (S.ker_d0 _).1
    simp only [p, edge, mapSub g0 g1 S.d0 S.d0_add, D.d_f, E.d_f, hh]
    exact (subEqZero g1).2 (edgeSub g1 D.alpha E.alpha i j).symm
  choose b hb using hp
  refine ⟨b, ?_⟩
  intro i j k h3
  change sub gC (D.c i j k) (E.c i j k) = delta gC b i j k
  apply S.constA0_inj
  rw [mapSub gC g0 S.constA0 S.constA0_add, mapDelta gC g0 S.constA0 S.constA0_add]
  have hd : S.constA0 (D.c i j k) = delta g0 D.f i j k := D.const_c i j k h3
  have he : S.constA0 (E.c i j k) = delta g0 E.f i j k := E.const_c i j k h3
  rw [hd, he]
  have hδ : delta g0 (fun i j => S.constA0 (b i j)) i j k = delta g0 p i j k := by
    simp only [delta, hb]
  rw [hδ]
  simp only [p, deltaSub, deltaEdge, subZero]

private theorem factorization (D : CechDeRhamDatum S cov K) {i j k : I}
    (h : cov.ov3 i j k) :
    delta gF (fun i j => S.expFunc (D.f i j)) i j k =
      S.constStar (S.seq.exp (D.c i j k)) := by
  rw [← mapDelta g0 gF S.expFunc S.expFunc_add]
  exact (congrArg S.expFunc (D.const_c i j k h).symm).trans (S.expFunc_const _)

private theorem bundleIff (D : CechDeRhamDatum S cov K) :
    Nonempty (LineBundleWithConnection S cov K) ↔
      IsCech2Coboundary gU cov (fun i j k => S.seq.exp (D.c i j k)) := by
  constructor
  · rintro ⟨L⟩
    choose f hf using fun i j => S.expFunc_surj (L.g i j)
    have hd (i j : I) : S.d0 (f i j) = edge g1 L.alpha i j := by
      rw [← S.dlog_expFunc, hf]
      exact L.conn_compat i j
    have hc (i j k : I) : ∃ c, delta g0 f i j k = S.constA0 c := by
      apply (S.ker_d0 _).1
      rw [mapDelta g0 g1 S.d0 S.d0_add]
      simpa only [delta, hd] using deltaEdge g1 L.alpha i j k
    choose c hc using hc
    let E : CechDeRhamDatum S cov K :=
      ⟨L.alpha, L.curv_eq, f, hd, c, fun i j k _ => (hc i j k).symm⟩
    obtain ⟨b, hb⟩ := independence S D E
    refine ⟨fun i j => S.seq.exp (b i j), ?_⟩
    intro i j k h
    have hz : S.seq.exp (E.c i j k) = gU.zero := by
      apply S.constStar_inj
      rw [← factorization S E h, mapZero gU gF S.constStar S.constStar_add]
      change delta gF (fun i j => S.expFunc (f i j)) i j k = gF.zero
      simpa only [delta, hf, L.cocycle i j k h, sub] using gF.add_neg (L.g i k)
    have he : sub gC (D.c i j k) (E.c i j k) = delta gC b i j k := hb i j k h
    change S.seq.exp (D.c i j k) = delta gU (fun i j => S.seq.exp (b i j)) i j k
    rw [← mapDelta gC gU S.seq.exp S.seq.exp_add, ← he,
      mapSub gC gU S.seq.exp S.seq.exp_add, hz, subZero]
  · rintro ⟨u, hu⟩
    let p (i j : I) := sub gF (S.expFunc (D.f i j)) (S.constStar (u i j))
    refine ⟨⟨p, D.alpha, ?_, ?_, D.d_alpha⟩⟩
    · intro i j k h
      apply (subEqZero gF).1
      change delta gF p i j k = gF.zero
      have he : S.seq.exp (D.c i j k) = delta gU u i j k := hu i j k h
      simp only [p, deltaSub]
      rw [factorization S D h, ← mapDelta gU gF S.constStar S.constStar_add, he]
      exact gF.add_neg _
    · intro i j
      have hz : S.dlog (S.constStar (u i j)) = g1.zero :=
        (S.ker_dlog _).2 ⟨u i j, rfl⟩
      simp only [p, mapSub gF g1 S.dlog S.dlog_add, S.dlog_expFunc, D.d_f, hz, subZero]

private theorem flat (L M : LineBundleWithConnection S cov K) :
    ∃ (h : I → A0) (z : I → I → U), IsCech1Cocycle gU cov z ∧
      (∀ i, M.alpha i = g1.add (L.alpha i) (S.d0 (h i))) ∧
      (∀ i j, M.g i j =
        gF.add (L.g i j) (gF.add (S.expFunc (edge g0 h i j)) (S.constStar (z i j)))) := by
  obtain ⟨h, hh⟩ := gauge S M.curv_eq L.curv_eq
  let p (i j : I) := sub gF (sub gF (M.g i j) (L.g i j)) (S.expFunc (edge g0 h i j))
  have hp (i j : I) : ∃ z, p i j = S.constStar z := by
    apply (S.ker_dlog _).1
    simp only [p, edge, mapSub gF g1 S.dlog S.dlog_add, S.dlog_expFunc, M.conn_compat,
      L.conn_compat, mapSub g0 g1 S.d0 S.d0_add, hh]
    exact (subEqZero g1).2 (edgeSub g1 M.alpha L.alpha i j).symm
  choose z hz using hp
  refine ⟨h, z, ?_, fun i => rightAdd g1 (hh i).symm, ?_⟩
  · intro i j k h3
    apply (subEqZero gU).1
    change delta gU z i j k = gU.zero
    apply S.constStar_inj
    rw [mapDelta gU gF S.constStar S.constStar_add, mapZero gU gF S.constStar S.constStar_add]
    have hδ : delta gF (fun i j => S.constStar (z i j)) i j k = delta gF p i j k := by
      simp only [delta, hz]
    rw [hδ]
    have hL : delta gF L.g i j k = gF.zero := (subEqZero gF).2 (L.cocycle i j k h3)
    have hM : delta gF M.g i j k = gF.zero := (subEqZero gF).2 (M.cocycle i j k h3)
    simp only [p, deltaSub, hL, hM]
    rw [← mapDelta g0 gF S.expFunc S.expFunc_add, deltaEdge,
      mapZero g0 gF S.expFunc S.expFunc_add, subZero]
    exact gF.add_neg _
  · intro i j
    exact rightAdd gF (rightAdd gF (hz i j))

end

private theorem sphere :
    (∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) ∧
      IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2IntegralCocycle i j k)) ∧
      ¬ IsCech2Coboundary boolAbGrp s2Cover (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) ∧
      ¬ (∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
        Cohomologous2 intAbGrp s2Cover s2NonIntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k))) := by
  have intCocycle (c : Fin 4 → Fin 4 → Fin 4 → Int) : IsCech2Cocycle intAbGrp s2Cover c :=
    fun _ _ _ _ h => False.elim h
  have integral : ∃ n : Fin 4 → Fin 4 → Fin 4 → Int, IsCech2Cocycle intAbGrp s2Cover n ∧
      Cohomologous2 intAbGrp s2Cover s2IntegralCocycle (fun i j k => mod2ExpSeq.incl (n i j k)) := by
    refine ⟨s2NonIntegralCocycle, intCocycle _, fun _ _ => 0, ?_⟩
    intro i j k _
    by_cases h : i.val = 0 ∧ j.val = 1 ∧ k.val = 2 <;>
      simp [s2IntegralCocycle, s2NonIntegralCocycle, h, intAbGrp, mod2ExpSeq, sub]
  have nonboundary : ¬ IsCech2Coboundary boolAbGrp s2Cover
      (fun i j k => mod2ExpSeq.exp (s2NonIntegralCocycle i j k)) := by
    rintro ⟨b, hb⟩
    have h012 : delta boolAbGrp b 0 1 2 = true := (hb 0 1 2 rfl).symm
    have h013 : delta boolAbGrp b 0 1 3 = false := (hb 0 1 3 rfl).symm
    have h023 : delta boolAbGrp b 0 2 3 = false := (hb 0 2 3 rfl).symm
    have h123 : delta boolAbGrp b 1 2 3 = false := (hb 1 2 3 rfl).symm
    have h := deltaCocycle boolAbGrp b 0 1 2 3
    rw [h012, h013, h023, h123] at h
    cases h
  exact ⟨integral, (exactness mod2ExpSeq s2Cover _ (intCocycle _)).1 integral,
    nonboundary, fun h => nonboundary ((exactness mod2ExpSeq s2Cover _ (intCocycle _)).1 h)⟩

end OMA.S_mo_94657_Helper

open OMA.S_mo_94657_Helper in
theorem OMA.solution : type_of% @OMA.S_mo_94657.main := by
  refine ⟨?_, ?_, ?_, ?_, sphere⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ _ _ D E
    exact ⟨deRhamCocycle S D, independence S D E, fun _ _ _ h => factorization S D h⟩
  · intro _ _ _ _ _ _ seq _ cov c hc
    exact exactness seq cov c hc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ cov _ D
    have hb := bundleIff S D
    exact ⟨hb.trans (exactness S.seq cov D.c (deRhamCocycle S D)).symm, hb⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ _ _ L M
    exact flat S L M

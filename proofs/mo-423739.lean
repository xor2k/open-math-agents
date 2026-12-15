import OMAStatements.S_mo_423739

open Set Filter Topology unitInterval
noncomputable section
namespace OMA_Helpers
variable {X Y M K E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [TopologicalSpace K] [TopologicalSpace E]
    {G : Type} [Group G]

def down (p : C(X,M)) {x z : X} (l : Path x z) (h : p z = p x) : FundamentalGroup M (p x) :=
  Path.Homotopic.Quotient.mk ((l.map p.continuous).cast rfl h.symm)

lemma rep [MulAction G X] {p : C(X,M)} (hp : IsQuotientCoveringMap p G)
    {x : X} (γ : FundamentalGroup M (p x)) :
    ∃ (g : G) (l : Path x (g • x)) (h : p (g • x) = p x), down p l h = γ := by
  obtain ⟨b,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨a,ha,h₀⟩ := hp.isCoveringMap.exists_path_lifts b.toContinuousMap x b.source
  have h₁ : p (a 1) = p x := (congrFun ha 1).trans b.target
  obtain ⟨g,hg⟩ := hp.apply_eq_iff_mem_orbit.mp h₁
  refine ⟨g, ⟨a,h₀,hg.symm⟩, (congrArg p hg).trans h₁, ?_⟩
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext ha

lemma natural {p : C(X,M)} {d : C(Y,K)} {x z : X} (l : Path x z)
    (h : p z = p x) (r : C(M,K)) (q : C(X,Y)) (hr : ∀ t, r (p t) = d (q t))
    (hd : d (q z) = d (q x)) :
    FundamentalGroup.mapOfEq r (hr x) (down p l h) = down d (l.map q.continuous) hd := by
  rw [FundamentalGroup.mapOfEq_apply]
  unfold down
  change (Path.Homotopic.Quotient.mk _).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_cast]
  apply congrArg Path.Homotopic.Quotient.mk
  exact Path.ext (funext fun t => hr (l t))

lemma closed {p : C(X,M)} (hp : IsCoveringMap p) {x z : X}
    (l : Path x z) (h : p z = p x) (H : down p l h = 1) : z = x := by
  have hn := Path.Homotopic.Quotient.exact H
  obtain ⟨F⟩ := (hp.homotopicRel_iff_comp (f₀ := l.toContinuousMap)
    (f₁ := (Path.refl x).toContinuousMap) (S := {0,1}) ⟨0,Or.inl rfl,l.source⟩).mpr hn
  exact l.target.symm.trans ((F.eq_fst 1 (x := 1) (Or.inr rfl)).symm.trans (F.apply_one 1))

lemma null_iff {p : C(X,M)} (hp : IsCoveringMap p) {x : X} (l : Path x x) :
    down p l rfl = 1 ↔ l.Homotopic (.refl x) := by
  rw [down,FundamentalGroup.one_def]
  exact Path.Homotopic.Quotient.eq.trans (hp.homotopicRel_iff_comp (f₀ := l.toContinuousMap)
    (f₁ := (Path.refl x).toContinuousMap) (S := {0,1}) ⟨0,Or.inl rfl,l.source⟩).symm

lemma circle_iso (e : X ≃ₜ Circle) (x : X) :
    Nonempty (Multiplicative ℤ ≃* FundamentalGroup X x) := by
  have h := Circle.isAddQuotientCoveringMap_exp.homeomorph_comp e.symm
  obtain ⟨z,hz⟩ := h.toIsQuotientMap.surjective x
  let v := h.fundamentalGroupEquiv (x := x) ⟨z,hz⟩
  let a : ℤ ≃+ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddEquiv.ofBijective ((zmultiplesHom ℝ (2 * Real.pi)).codRestrict _
      (fun n => AddSubgroup.mem_zmultiples_iff.mpr ⟨n,rfl⟩)) (by
        constructor
        · intro n m he
          have ht : (n : ℝ) * (2 * Real.pi) = m * (2 * Real.pi) := by
            rw [← zsmul_eq_mul,← zsmul_eq_mul]
            exact congrArg Subtype.val he
          exact_mod_cast mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) ht
        · rintro ⟨y,hy⟩
          obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
          exact ⟨n,rfl⟩)
  exact ⟨(a.toMultiplicative.trans MulOpposite.opMulEquiv).trans v.symm⟩

variable {q : C(X,Y)}
def Reach (q : C(X,Y)) (H : C(I × K,Y)) (a : K → X) (s : K → I) :=
  ∃ b : C(K,X), (∀ k, q (b k) = H (s k,k)) ∧
    ∀ k, (∀ t, H (t,k) = q (a k)) → b k = a k

lemma advance {H : C(I × K,Y)} {a : K → X} {s u : K → I}
    (hu : Continuous u) (hs : Reach q H a s)
    (T : Bundle.Trivialization Circle q) {V : Set K} (hv : IsOpen V)
    (hV : ∀ k ∈ V, H (s k,k) ∈ T.baseSet ∧ H (u k,k) ∈ T.baseSet)
    (hout : ∀ k ∉ V, ∀ᶠ j in 𝓝 k, s j = u j) : Reach q H a u := by
  classical
  obtain ⟨b,hb,hfix⟩ := hs
  let y := fun k => H (u k,k)
  have cy : Continuous y := H.continuous.comp (hu.prodMk continuous_id)
  let c := fun k => if k ∈ V then T.lift (b k) (y k) else b k
  have he (k) (hk : k ∈ V) : q (b k) ∈ T.baseSet := by rw [hb]; exact (hV k hk).1
  have same (k) (h : H (s k,k) = H (u k,k)) : c k = b k := by
    unfold c
    split
    next hv =>
      have hy : y k = q (b k) := h.symm.trans (hb k).symm
      rw [hy]
      exact T.lift_self (he k hv)
    rfl
  have cc : Continuous c := by
    apply continuous_iff_continuousAt.mpr
    intro k
    by_cases hk : k ∈ V
    · have h₁ := T.toOpenPartialHomeomorph.continuousAt (T.mem_source.mpr (he k hk))
      have h₂ := T.toOpenPartialHomeomorph.symm.continuousAt
        (T.mem_target.mpr (show (y k,(T (b k)).2).1 ∈ T.baseSet from (hV k hk).2))
      apply (h₂.comp (x := k) (cy.continuousAt.prodMk_nhds
        (h₁.comp (x := k) b.continuous.continuousAt).snd)).congr
      filter_upwards [hv.mem_nhds hk] with j hj
      exact (if_pos hj : c j = _).symm
    · apply b.continuous.continuousAt.congr
      filter_upwards [hout k hk] with j hj
      exact (same j (by rw [hj])).symm
  refine ⟨⟨c,cc⟩, ?_, ?_⟩
  · intro k
    change q (c k) = _
    by_cases hk : k ∈ V
    · rw [show c k = T.lift (b k) (y k) from if_pos hk]
      exact T.proj_lift (hV k hk).2
    · rw [show c k = b k from if_neg hk,hb,(hout k hk).self_of_nhds]
  · intro k hk
    exact (same k ((hk _).trans (hk _).symm)).trans (hfix k hk)

lemma endpoint [CompactSpace K] [T2Space K]
    (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    (H : C(I × K,Y)) (a : C(K,X)) (ha : ∀ k, q (a k) = H (0,k)) :
    Reach q H a (fun _ => 1) := by
  classical
  have localStep (t : I) : ∃ U ∈ 𝓝 t, ∀ l r : I, l ≤ r → Icc l r ⊆ U →
      Reach q H a (fun _ => l) → Reach q H a (fun _ => r) := by
    have aux (k : K) : ∃ (T : Bundle.Trivialization Circle q) (W : Set I) (V : Set K)
        (f : C(K,I)), W ∈ 𝓝 t ∧ IsOpen V ∧ (∀ s ∈ W, ∀ j ∈ V, H (s,j) ∈ T.baseSet) ∧
        (∀ j ∉ V, ∀ᶠ i in 𝓝 j, f i = 0) ∧ k ∈ interior {j | f j = 1} := by
      obtain ⟨T,ht⟩ := loc (H (t,k))
      obtain ⟨W,hw,V,hv,hsub⟩ := mem_nhds_prod_iff.mp
        ((T.open_baseSet.preimage H.continuous).mem_nhds (x := (t,k)) ht)
      obtain ⟨D,hd,hcd,hdv⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hv)
      obtain ⟨B,hb,hcb,hbd⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr hd)
      obtain ⟨g,hg,hg',hg''⟩ := exists_continuous_zero_one_of_isClosed
        isOpen_interior.isClosed_compl hcb (disjoint_compl_left.mono_right hbd)
      let f : C(K,I) := ⟨fun i => ⟨g i,hg'' i⟩, by fun_prop⟩
      refine ⟨T,W,interior V,f,hw,isOpen_interior,fun s hs j hj =>
        hsub (show (s,j) ∈ W ×ˢ V from ⟨hs,interior_subset hj⟩),?_,?_⟩
      · intro j hj
        filter_upwards [hcd.isOpen_compl.mem_nhds (show j ∈ Dᶜ from
          fun h => hj (hdv h))] with i hi
        exact Subtype.ext (hg (show i ∈ (interior D)ᶜ from fun h => hi (interior_subset h)))
      · exact mem_interior_iff_mem_nhds.mpr (mem_of_superset hb fun i hi => Subtype.ext (hg' hi))
    choose T W V f hw hv hsub hout hin using aux
    obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover
      (fun k => interior {j | f k j = 1}) (fun _ => isOpen_interior)
      (fun k _ => mem_iUnion.mpr ⟨k,hin k⟩)
    refine ⟨⋂ k ∈ S, W k, (biInter_mem S.finite_toSet).mpr (fun k _ => hw k), ?_⟩
    intro l r hl hU hstart
    have go (s : Finset K) (hs : s ⊆ S) :
        ∃ b : C(K,I), Reach q H a b ∧ (∀ j, b j ∈ Icc l r) ∧
          ∀ k ∈ s, ∀ j, f k j = 1 → b j = r := by
      induction s using Finset.induction_on with
      | empty => exact ⟨.const _ l,hstart,fun _ => left_mem_Icc.mpr hl,by simp⟩
      | @insert k s hk ih =>
        obtain ⟨b,hb,hbr,hfin⟩ := ih (Finset.subset_insert _ _ |>.trans hs)
        let c : C(K,I) := ⟨fun j => max (b j) (min r (f k j)), by fun_prop⟩
        have hc (j) : c j ∈ Icc l r :=
          ⟨(hbr j).1.trans (le_max_left ..),max_le (hbr j).2 (min_le_left ..)⟩
        refine ⟨c,advance c.continuous hb (T k) (hv k) ?_ ?_,hc,?_⟩
        · intro j hj
          have h (u) (hu : u ∈ Icc l r) := hsub k u
            (mem_iInter₂.mp (hU hu) k (hs (Finset.mem_insert_self ..))) j hj
          exact ⟨h _ (hbr j),h _ (hc j)⟩
        · intro j hj
          filter_upwards [hout k j hj] with i hi
          change b i = max _ _
          rw [hi,min_eq_right (show (0:I) ≤ _ from bot_le),max_eq_left (show (0:I) ≤ _ from bot_le)]
        · intro m hm j hj
          apply le_antisymm (hc j).2
          rcases Finset.mem_insert.mp hm with rfl|hm
          · change r ≤ max _ _
            rw [hj,min_eq_left (show r ≤ (1:I) from le_top)]
            exact le_max_right ..
          · exact (hfin m hm j hj).ge.trans (le_max_left ..)
    obtain ⟨b,hb,_,hfin⟩ := go S le_rfl
    have he : ⇑b = fun _ => r := by
      funext j
      obtain ⟨k,hk,hj⟩ := mem_iUnion₂.mp (hS (mem_univ j))
      exact hfin k hk j (show j ∈ {j | f k j = 1} from interior_subset hj)
    rwa [he] at hb
  choose U hu hstep using localStep
  obtain ⟨t,h0,ht,⟨n,hn⟩,hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun t => interior (U t)) (fun _ => isOpen_interior)
    (fun t _ => mem_iUnion.mpr ⟨t,mem_interior_iff_mem_nhds.mpr (hu t)⟩)
  suffices hh : ∀ m, Reach q H a (fun _ => t m) by simpa [hn n le_rfl] using hh n
  intro m
  induction m with
  | zero => rw [h0]; exact ⟨a,ha,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨u,h⟩ := hcov m
    exact hstep u _ _ (ht (Nat.le_succ m)) (h.trans interior_subset) ih

lemma lifting [CompactSpace K] [T2Space K]
    (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    (H : C(I × K,Y)) (a : C(K,X)) (ha : ∀ k, q (a k) = H (0,k)) :
    ∃ b : C(I × K,X), (∀ t k, q (b (t,k)) = H (t,k)) ∧ (∀ k, b (0,k) = a k) ∧
      ∀ k, (∀ t, H (t,k) = q (a k)) → ∀ t, b (t,k) = a k := by
  let L : C(I × (I × K),Y) := ⟨fun z => H (min z.1 z.2.1,z.2.2), by fun_prop⟩
  let A : C(I × K,X) := ⟨fun z => a z.2, by fun_prop⟩
  obtain ⟨b,hb,hf⟩ := endpoint loc L A (by
    rintro ⟨t,k⟩
    change q (a k) = H (min 0 t,k)
    rw [min_eq_left (show (0:I) ≤ t from bot_le),ha])
  refine ⟨b,?_,?_,?_⟩
  · intro t k
    exact (hb (t,k)).trans (by change H (min 1 t,k) = _; rw [min_eq_right (show t ≤ (1:I) from le_top)])
  · intro k
    apply hf (0,k)
    intro t
    change H (min t 0,k) = q (a k)
    rw [min_eq_right (show (0:I) ≤ t from bot_le),ha]
  · exact fun k h t => hf (t,k) fun s => h (min s t)

lemma fiber_null (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    (x : X) (hπ : Subsingleton (HomotopyGroup.Pi 2 Y (q x)))
    (l : Path (⟨x,rfl⟩ : {z // q z = q x}) ⟨x,rfl⟩)
    (hn : (l.map continuous_subtype_val).Homotopic (.refl x)) :
    l.Homotopic (.refl _) := by
  obtain ⟨H⟩ := hn
  have bd (s t : I) (h : (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1)) :
      q (H (s,t)) = q x := by
    rcases h with (rfl|rfl)|(rfl|rfl)
    · rw [H.apply_zero]; exact (l t).property
    · rw [H.apply_one]; rfl
    · rw [H.source]
    · rw [H.target]
  let L : GenLoop (Fin 2) Y (q x) := ⟨⟨fun z => q (H (z 0,z 1)),by fun_prop⟩,by
    rintro z ⟨i,hi⟩
    apply bd
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi⟩
  have eq : (Quotient.mk _ L : HomotopyGroup.Pi 2 Y (q x)) = Quotient.mk _ GenLoop.const :=
    hπ.elim _ _
  obtain ⟨P⟩ := (show GenLoop.Homotopic L GenLoop.const from Quotient.exact eq)
  let v : I × I → Fin 2 → I := fun z i => if i = 0 then z.1 else z.2
  have cv : Continuous v := continuous_pi fun i => by
    unfold v
    by_cases h : i = 0 <;> simp [h] <;> fun_prop
  let R : C(I × (I × I),Y) := ⟨fun z => P (z.1,v z.2),by fun_prop⟩
  obtain ⟨b,hb,hfix⟩ := endpoint loc R H.toContinuousMap (by
    intro k
    unfold R
    simp only [ContinuousMap.coe_mk,P.apply_zero]
    rfl)
  have he (k) (hk : v k ∈ Cube.boundary (Fin 2)) : b k = H k := by
    apply hfix
    intro t
    exact P.eq_fst t hk
  let B : C(I × I,{z // q z = q x}) := ⟨fun k => ⟨b k, (hb k).trans (P.apply_one _)⟩,by fun_prop⟩
  refine ⟨⟨⟨B,?_,?_⟩,?_⟩⟩
  · intro t
    exact Subtype.ext ((he (0,t) ⟨0,Or.inl rfl⟩).trans (H.apply_zero t))
  · intro t
    exact Subtype.ext ((he (1,t) ⟨0,Or.inr rfl⟩).trans (H.apply_one t))
  · intro s t ht
    apply Subtype.ext
    exact (he (s,t) ⟨1,ht⟩).trans (H.eq_fst s ht)

section Descent
variable [MulAction G X] [MulAction G Y] {p : C(X,M)} {d : C(Y,K)}
    (hp : IsQuotientCoveringMap p G) (hd : IsQuotientCoveringMap d G)
    (Q : C(X,Y)) (hQ : ∀ g : G, ∀ z, Q (g • z) = g • Q z)
    (r : C(M,K)) (hr : ∀ t, r (p t) = d (Q t)) (x : X)

include hp hd hQ in
lemma kernel (γ : FundamentalGroup M (p x))
    (hγ : FundamentalGroup.mapOfEq r (hr x) γ = 1) :
    ∃ l : Path x x, down p l rfl = γ ∧ (l.map Q.continuous).Homotopic (.refl _) := by
  obtain ⟨g,l,h,rfl⟩ := rep hp γ
  have he : d (Q (g • x)) = d (Q x) := by rw [hQ,hd.map_smul]
  rw [natural l h r Q hr he] at hγ
  have hm := closed hd.isCoveringMap _ he hγ
  rw [hQ] at hm
  let _ := hd.isCancelSMul
  have hg : g = 1 := IsCancelSMul.right_cancel _ _ (Q x) (hm.trans (one_smul _ _).symm)
  have hx : g • x = x := by rw [hg,one_smul]
  generalize g • x = z at l h he hγ hx ⊢
  subst z
  exact ⟨l,rfl,(null_iff hd.isCoveringMap _).mp hγ⟩

include hp hd hQ in
lemma onto (hl : ∀ z, ∀ b : Path (Q x) (Q z),
    ∃ l : Path x z, (l.map Q.continuous).Homotopic b) :
    Function.Surjective (FundamentalGroup.mapOfEq r (hr x)) := by
  intro γ
  obtain ⟨g,b,h,rfl⟩ := rep hd γ
  obtain ⟨l,H⟩ := hl (g • x) (b.cast rfl (hQ g x))
  have he : d (Q (g • x)) = d (Q x) := (congrArg d (hQ g x)).trans h
  refine ⟨down p l (hp.map_smul g),?_⟩
  rw [natural l _ r Q hr he]
  apply Path.Homotopic.Quotient.eq.mpr
  exact H.map d

end Descent

lemma path_lift (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    {x z : X} (b : Path (q x) (q z)) :
    ∃ l : Path x z, (l.map q.continuous).Homotopic b := by
  let H : C(I × Unit,Y) := ⟨fun k => b k.1,by fun_prop⟩
  obtain ⟨a,ha,h₀,_⟩ := lifting loc H (.const _ x) (fun _ => b.source.symm)
  let c : Path x (a (1,())) := ⟨⟨fun t => a (t,()),by fun_prop⟩,h₀ (),rfl⟩
  have hz : q (a (1,())) = q z := (ha 1 ()).trans b.target
  obtain ⟨T,ht⟩ := loc (q z)
  let e : {w // q w = q z} ≃ₜ Circle := T.preimageSingletonHomeomorph ht
  let u := (PathConnectedSpace.somePath (e ⟨_,hz⟩) (e ⟨z,rfl⟩)).map e.symm.continuous
  let v : Path (⟨_,hz⟩ : {w // q w = q z}) ⟨z,rfl⟩ :=
    u.cast (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
  let w := v.map continuous_subtype_val
  refine ⟨c.trans w,?_⟩
  rw [Path.map_trans]
  have hc : c.map q.continuous = b.cast rfl hz := Path.ext (funext fun t => ha t ())
  have hw : w.map q.continuous = (Path.refl (q z)).cast hz rfl :=
    Path.ext (funext fun t => (v t).property)
  rw [hc,hw]
  have ht' : (b.cast rfl hz).trans ((Path.refl (q z)).cast hz rfl) =
      b.trans (.refl _) := by
    apply Path.ext
    funext t
    simp only [Path.trans_apply,Path.cast_coe]
  rw [ht']
  exact ⟨Path.Homotopy.transRefl b⟩

lemma deform (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    {x : X} (l : Path x x) (hn : (l.map q.continuous).Homotopic (.refl _)) :
    ∃ v : Path (⟨x,rfl⟩ : {z // q z = q x}) ⟨x,rfl⟩,
      (v.map continuous_subtype_val).Homotopic l := by
  obtain ⟨H⟩ := hn
  obtain ⟨b,hb,h₀,hf⟩ := lifting loc H.toContinuousMap l.toContinuousMap
    (fun t => (H.apply_zero t).symm)
  have fix (t : I) (ht : t ∈ ({0,1} : Set I)) (s : I) : b (s,t) = l t :=
    hf t (fun u => H.eq_fst u ht) s
  let v : Path (⟨x,rfl⟩ : {z // q z = q x}) ⟨x,rfl⟩ :=
    ⟨⟨fun t => ⟨b (1,t),(hb 1 t).trans (H.apply_one t)⟩,by fun_prop⟩,
      Subtype.ext ((fix 0 (Or.inl rfl) 1).trans l.source),
      Subtype.ext ((fix 1 (Or.inr rfl) 1).trans l.target)⟩
  exact ⟨v,Path.Homotopic.symm ⟨⟨⟨b,h₀,fun _ => rfl⟩,fun s t ht => fix t ht s⟩⟩⟩

variable {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
  [MulAction G X] [MulAction G E] [MulAction G Y]
  {a : C(E × X,A)} {p : C(X,M)} {d : C(E × Y,D)}

lemma bij [ContractibleSpace E]
    (ha : IsQuotientCoveringMap a G) (hp : IsQuotientCoveringMap p G)
    (r : C(A,M)) (hr : ∀ e x, r (a (e,x)) = p x) (e : E) (x : X) :
    Function.Bijective (FundamentalGroup.mapOfEq r (hr e x)) := by
  let S : C(E × X,X) := ⟨Prod.snd,continuous_snd⟩
  have hs : ∀ g : G, ∀ z, S (g • z) = g • S z := fun _ _ => rfl
  have hr' : ∀ z, r (a z) = p (S z) := fun z => hr z.1 z.2
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro γ h
    obtain ⟨l,rfl,⟨H⟩⟩ := kernel ha hp S hs r hr' (e,x) γ h
    apply (null_iff ha.isCoveringMap l).mpr
    obtain ⟨P⟩ := SimplyConnectedSpace.paths_homotopic (l.map continuous_fst) (.refl e)
    exact ⟨Path.Homotopic.prodHomotopy P H⟩
  · apply onto ha hp S hs r hr' (e,x)
    intro z b
    exact ⟨(PathConnectedSpace.somePath e z.1).prod b,Path.Homotopic.refl b⟩

def prodQ (q : C(X,Y)) : C(E × X,E × Y) := ⟨fun z => (z.1,q z.2),by fun_prop⟩

lemma prod_lift (loc : ∀ y, ∃ T : Bundle.Trivialization Circle q, y ∈ T.baseSet)
    (x z : E × X) (b : Path (prodQ q x) (prodQ q z)) :
    ∃ l : Path x z, (l.map (prodQ q).continuous).Homotopic b := by
  obtain ⟨l,⟨H⟩⟩ := path_lift (x := x.2) (z := z.2) loc (b.map continuous_snd)
  exact ⟨(b.map continuous_fst).prod l,
    ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl (b.map continuous_fst)) H⟩⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_423739.main := by
  intro G _ X Y M _ _ _ _ _ _ _ _ _ _ q p hp hq loc hπ E BG A D _ _ _ _ _ _
    u a d hu ha hd BQ r hBQ hr e x _ _ F i j f
  let a' : C(E × X,A) := ⟨a,ha.isCoveringMap.continuous⟩
  let d' : C(E × Y,D) := ⟨d,hd.isCoveringMap.continuous⟩
  have ha' : IsQuotientCoveringMap a' G := ha
  have hd' : IsQuotientCoveringMap d' G := hd
  let c := MulEquiv.ofBijective _ (bij ha' hp r hr e x)
  obtain ⟨T,ht⟩ := loc (q x)
  obtain ⟨s⟩ := circle_iso (T.preimageSingletonHomeomorph ht) ⟨x,rfl⟩
  have hQ : ∀ g : G, ∀ z : E × X, prodQ q (g • z) = g • prodQ q z :=
    fun g z => Prod.ext rfl (hq g z.2)
  have hB : ∀ z : E × X, BQ (a' z) = d' (prodQ q z) := fun z => hBQ z.1 z.2
  let S : C(E × X,X) := ⟨Prod.snd,continuous_snd⟩
  have hr' : ∀ z, r (a' z) = p (S z) := fun z => hr z.1 z.2
  have hc (l : Path (e,x) (e,x)) :
      c (down a' l rfl) = down p (l.map S.continuous) rfl :=
    natural l rfl r S hr' rfl
  refine ⟨c,fun _ => rfl,s,?_,?_,onto ha' hd' (prodQ q) hQ BQ hB (e,x) (prod_lift loc _)⟩
  · suffices Function.Injective j from this.comp s.injective
    apply (injective_iff_map_eq_one _).mpr
    intro γ h
    obtain ⟨l,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    apply Path.Homotopic.Quotient.eq.mpr
    exact fiber_null loc x (hπ _) l ((null_iff hp.isCoveringMap
      (l.map continuous_subtype_val)).mp h)
  · intro γ
    constructor
    · intro h
      obtain ⟨l,rfl,H⟩ := kernel ha' hd' (prodQ q) hQ BQ hB (e,x) γ h
      obtain ⟨v,hv⟩ := deform loc (l.map S.continuous)
        (H.map (⟨Prod.snd,continuous_snd⟩ : C(E × Y,Y)))
      refine ⟨s.symm (Path.Homotopic.Quotient.mk v),?_⟩
      change c.symm (j (s (s.symm _))) = _
      rw [s.apply_symm_apply, c.symm_apply_eq, hc]
      exact Path.Homotopic.Quotient.eq.mpr (hv.map p)
    · rintro ⟨n,rfl⟩
      change f (c.symm (j (s n))) = 1
      obtain ⟨v,hv⟩ := Path.Homotopic.Quotient.mk_surjective (s n)
      let l : Path (e,x) (e,x) := (Path.refl e).prod (v.map continuous_subtype_val)
      have he : c.symm (j (s n)) = down a' l rfl := by
        rw [c.symm_apply_eq,hc,← hv]
        rfl
      rw [he]
      change FundamentalGroup.mapOfEq BQ (hB (e,x)) _ = _
      rw [natural l rfl BQ (prodQ q) hB rfl]
      apply (null_iff hd'.isCoveringMap _).mpr
      have hh : l.map (prodQ q).continuous = Path.refl (prodQ q (e,x)) :=
        Path.ext (funext fun t => Prod.ext rfl (v t).property)
      rw [hh]

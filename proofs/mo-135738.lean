import OMAStatements.S_mo_135738

open OMA.S_mo_135738

namespace MooreProof

private def forward (X : MooreDSpace) (Y : MultipointedDSpace)
    (f : DSpaceHom (normalize X) Y) : MooreDSpaceHom X (denormalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths p hp := by
    let s := Reparam.scale zero_lt_one p.len_pos
    let r := Reparam.scale p.len_pos zero_lt_one
    have hm : p.toUnit s ∈ (normalize X).paths := ⟨p, hp, s, rfl⟩
    refine ⟨_, f.map_paths _ hm, r, ?_⟩
    funext t
    change f.toFun (p.toFun t) = f.toFun (p.toFun (s.toFun (r.toFun t)))
    apply congrArg f.toFun
    apply congrArg p.toFun
    apply Subtype.ext
    dsimp only [s, r, Reparam.scale]
    rw [← mul_assoc, div_mul_div_comm, mul_one, one_mul, div_self p.len_pos.ne', one_mul]

private lemma unit_ext {X : Type} [TopologicalSpace X] {p q : UnitPath X}
    (h : p.toFun = q.toFun) : p = q := by
  cases p
  cases q
  cases h
  rfl

private def backward (X : MooreDSpace) (Y : MultipointedDSpace)
    (g : MooreDSpaceHom X (denormalize Y)) : DSpaceHom (normalize X) Y where
  toFun := g.toFun
  continuous_toFun := g.continuous_toFun
  map_states := g.map_states
  map_paths := by
    rintro _ ⟨p, hp, r, rfl⟩
    obtain ⟨q, hq, s, hs⟩ := g.map_paths p hp
    refine Set.mem_of_eq_of_mem ?_ (Y.reparam_closed q hq (r.comp s))
    apply unit_ext
    funext t
    exact congrFun hs (r.toFun t)

private def A : MooreDSpace where
  Carrier := Unit
  top := ⊤
  states := ∅
  paths := ∅
  endpoints_mem _ h := False.elim h
  reparam_closed _ h := False.elim h
  concat_closed _ h := False.elim h

private def full (T : Type) : MooreDSpace where
  Carrier := T
  top := ⊤
  states := Set.univ
  paths := Set.univ
  endpoints_mem _ _ := ⟨trivial, trivial⟩
  reparam_closed _ _ _ := trivial
  concat_closed _ _ _ _ _ := trivial

private def point (b : Bool) : MooreDSpaceHom A (full Bool) where
  toFun _ := b
  continuous_toFun := continuous_const
  map_states _ _ := trivial
  map_paths _ _ := trivial

private def collapse : MooreDSpaceHom (full Bool) (full Unit) where
  toFun _ := ()
  continuous_toFun := continuous_const
  map_states _ _ := trivial
  map_paths _ _ := trivial

private def pick : MooreDSpaceHom (full Unit) (full Bool) where
  toFun _ := false
  continuous_toFun := continuous_const
  map_states _ _ := trivial
  map_paths _ _ := trivial

private lemma hom_ext {X Y : MooreDSpace} {f g : MooreDSpaceHom X Y}
    (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private lemma coeq : IsCoequalizerMoore (point false) (point true) collapse := by
  refine ⟨rfl, ?_⟩
  intro Z h he
  have hb : h.toFun false = h.toFun true :=
    congrFun (congrArg MooreDSpaceHom.toFun he) ()
  refine ⟨pick.comp h, ?_, ?_⟩
  · apply hom_ext
    funext b
    change h.toFun false = h.toFun b
    cases b
    · rfl
    · exact hb
  · intro u hu
    apply hom_ext
    funext x
    cases x
    exact congrFun (congrArg MooreDSpaceHom.toFun hu) false

private def label : Flow where
  States := Unit
  Path _ _ := Bool
  top _ _ := ⊤
  comp p _ := p
  continuous_comp := continuous_top
  comp_assoc _ _ _ := rfl

private def color (U : ForgetfulFlowLift) : FlowHom (U.obj (full Bool)) label where
  mapState _ := ()
  mapPath {a _} _ := a.val
  continuous_mapPath := continuous_top
  map_comp _ _ := rfl

private lemma agree (U : ForgetfulFlowLift) :
    (U.map (point false)).comp (color U) = (U.map (point true)).comp (color U) := by
  unfold FlowHom.comp
  congr 1
  funext a b p
  exact False.elim a.property

private noncomputable def loopAt (b : Bool) :
    MoorePathBetween (full Bool) ⟨b, trivial⟩ ⟨b, trivial⟩ :=
  ⟨⟨1, zero_lt_one, fun _ => b, continuous_const⟩, trivial, rfl, rfl⟩

private lemma fails (U : ForgetfulFlowLift) :
    ¬ IsCoequalizerFlow (U.map (point false)) (U.map (point true)) (U.map collapse) := by
  intro hc
  obtain ⟨u, hu, _⟩ := hc.2 (color U) (agree U)
  have both (b : Bool) : u.mapPath ((U.map collapse).mapPath (loopAt b)) = b :=
    congrArg (fun k : FlowHom (U.obj (full Bool)) label => k.mapPath (loopAt b)) hu
  exact Bool.false_ne_true ((both false).symm.trans (both true))

private lemma map_comp (U : ForgetfulFlowLift) {X Y Z : MooreDSpace}
    (f : MooreDSpaceHom X Y) (g : MooreDSpaceHom Y Z) :
    U.map (f.comp g) = (U.map f).comp (U.map g) := rfl

private lemma preserves (U : ForgetfulFlowLift) (hadj : HasRightAdjoint U)
    {A B Q : MooreDSpace} {f g : MooreDSpaceHom A B} {q : MooreDSpaceHom B Q}
    (hc : IsCoequalizerMoore f g q) :
    IsCoequalizerFlow (U.map f) (U.map g) (U.map q) := by
  obtain ⟨R, toAdj, fromAdj, hfr, hto, hnat⟩ := hadj
  refine ⟨?_, ?_⟩
  · rw [← map_comp, ← map_comp, hc.1]
  · intro Z h he
    have he' : f.comp (toAdj B Z h) = g.comp (toAdj B Z h) := by
      rw [← hnat Z f h, ← hnat Z g h, he]
    obtain ⟨v, hv, unique⟩ := hc.2 (toAdj B Z h) he'
    refine ⟨fromAdj Q Z v, ?_, ?_⟩
    · rw [← hfr B Z ((U.map q).comp (fromAdj Q Z v)), hnat, hto, hv, hfr]
    · intro u hu
      have hv' : q.comp (toAdj Q Z u) = toAdj B Z h := by
        rw [← hnat Z q u, hu]
      rw [← hfr Q Z u, unique _ hv']

private def lift : ForgetfulFlowLift where
  pathTop _ _ _ := ⊤
  continuous_concat _ _ _ _ := continuous_top
  continuous_map _ _ _ := continuous_top

end MooreProof

open MooreProof

theorem OMA.solution : type_of% @OMA.S_mo_135738.main := by
  refine ⟨⟨forward, backward, ?_, ?_, ?_⟩, ?_, ⟨lift⟩⟩
  · intro X Y f
    rfl
  · intro X Y g
    rfl
  · intro X₁ X₂ Y₁ Y₂ u v f
    rfl
  · intro U
    exact ⟨⟨A, full Bool, full Unit, point false, point true, collapse, coeq, fails U⟩,
      fun hadj => fails U (preserves U hadj coeq)⟩

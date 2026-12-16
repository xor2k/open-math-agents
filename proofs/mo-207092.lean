import OMAStatements.S_mo_207092

open OMA.S_mo_207092

namespace HypercoverProof

private theorem simpExt {F G : SimpPSh} {a b : SimpHom F G}
    (h : ∀ n x, a.app n x = b.app n x) : a = b := by
  cases a
  cases b
  congr
  funext n x
  exact h n x

private theorem pshExt {C : SmallCat} {G K : Presheaf C} {a b : PShHom C G K}
    (h : ∀ U x, a.app U x = b.app U x) : a = b := by
  cases a
  cases b
  congr
  funext U x
  exact h U x

variable {C : SmallCat} (H : SimpHypercover C) (G : Presheaf C) (F : SimpPSh)

private def liftTrue (Φ : SimpHom (epsStar H G) F) :
    PShHom C G (epsShriekTrue H F) where
  app U g :=
    { app := fun n u => Φ.app n (G.map u g)
      naturality := fun {m n} φ u => by
        exact (congrArg (Φ.app n) (G.map_comp u (H.smap φ) g)).trans
          (Φ.naturality φ (G.map u g)) }
  naturality f g := by
    apply simpExt
    intro n u
    exact congrArg (Φ.app n) (G.map_comp f u g).symm

private theorem evalNat (Ψ : PShHom C G (epsShriekTrue H F))
    {U : C.Obj} (g : G.obj U) (n : Nat) (u : C.Hom (H.X n) U) :
    (Ψ.app (H.X n) (G.map u g)).app n (C.id (H.X n)) = (Ψ.app U g).app n u := by
  rw [Ψ.naturality u g]
  exact congrArg ((Ψ.app U g).app n) (C.comp_id u)

private def lowerTrue (Ψ : PShHom C G (epsShriekTrue H F)) :
    SimpHom (epsStar H G) F where
  app n x := (Ψ.app (H.X n) x).app n (C.id (H.X n))
  naturality := fun {m n} φ x => by
    dsimp [epsStar]
    rw [evalNat H G F Ψ x n (H.smap φ)]
    have h := (Ψ.app (H.X m) x).naturality φ (C.id (H.X m))
    dsimp [epsStar, yoneda] at h
    rw [C.id_comp] at h
    exact h

private def adjTrue :
    Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekTrue H F)) where
  toFun := liftTrue H G F
  invFun := lowerTrue H G F
  left_inv Φ := by
    apply simpExt
    intro n x
    exact congrArg (Φ.app n) (G.map_id (H.X n) x)
  right_inv Ψ := by
    apply pshExt
    intro U g
    apply simpExt
    exact evalNat H G F Ψ g

private def constCart (C : SmallCat) (A : Type) : CartesianStr C (constPSh C A) where
  inv _ x := x
  left_inv _ _ := rfl
  right_inv _ _ := rfl

private theorem oneZero (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))

private theorem vertexExt {n : Nat} {φ ψ : SimpMap 0 n} (h : φ.fn 0 = ψ.fn 0) :
    φ = ψ := by
  cases φ
  cases ψ
  congr
  funext i
  rw [oneZero i]
  exact h

private def vertex (n : Nat) : SimpMap 0 n where
  fn _ := 0
  mono _ := Nat.le_refl 0

private theorem sameVertex {F : SimpPSh} (s : SimpEq F) {n : Nat} (φ : SimpMap 0 n) :
    F.map φ s.val = F.map (vertex n) s.val := by
  let e : SimpMap 1 n :=
    { fn := fun i => if i.val = 0 then 0 else φ.fn 0
      mono := fun {i j} hij => by
        by_cases hi : i.val = 0
        · rw [if_pos hi]
          exact Nat.zero_le _
        · have hj : j.val ≠ 0 := fun h => hi (Nat.eq_zero_of_le_zero (h ▸ hij))
          rw [if_neg hi, if_neg hj]
          exact Nat.le_refl _ }
  have h0 : simpComp e simpD0 = φ := vertexExt rfl
  have h1 : simpComp e simpD1 = vertex n := vertexExt rfl
  rw [← h0, ← h1, F.map_comp, F.map_comp, s.property]

private theorem pullBase {U V : C.Obj} (f : C.Hom U V) (b : G.obj H.base) :
    G.map f (G.map (H.toBase V) b) = G.map (H.toBase U) b := by
  rw [← G.map_comp, H.toBase_uniq (C.comp (H.toBase V) f) (H.toBase U)]

private theorem invBase (c : CartesianStr C G) {U V : C.Obj}
    (f : C.Hom U V) (g : G.obj V) :
    c.inv (H.toBase U) (G.map f g) = c.inv (H.toBase V) g := by
  calc
    _ = c.inv (H.toBase U) (G.map f (G.map (H.toBase V) (c.inv (H.toBase V) g))) := by
      rw [c.right_inv]
    _ = _ := by rw [pullBase, c.left_inv]

private theorem baseNat (Φ : SimpHom (epsStar H G) F) {m n : Nat}
    (φ : SimpMap m n) (b : G.obj H.base) :
    F.map φ (Φ.app m (G.map (H.toBase (H.X m)) b)) =
      Φ.app n (G.map (H.toBase (H.X n)) b) :=
  (Φ.naturality φ (G.map (H.toBase (H.X m)) b)).symm.trans
    (congrArg (Φ.app n) (pullBase H G (H.smap φ) b))

private def liftLMB (c : CartesianStr C G) (Φ : SimpHom (epsStar H G) F) :
    PShHom C G (epsShriekLMB C F) where
  app U g :=
    ⟨Φ.app 0 (G.map (H.toBase (H.X 0)) (c.inv (H.toBase U) g)),
      (baseNat H G F Φ simpD0 (c.inv (H.toBase U) g)).trans
        (baseNat H G F Φ simpD1 (c.inv (H.toBase U) g)).symm⟩
  naturality f g := by
    apply Subtype.ext
    dsimp [epsShriekLMB, constPSh]
    rw [invBase H G c f g]

private def lowerLMB (Ψ : PShHom C G (epsShriekLMB C F)) :
    SimpHom (epsStar H G) F where
  app n x := F.map (vertex n) (Ψ.app (H.X n) x).val
  naturality := fun {m n} φ x => by
    dsimp [epsStar]
    have h : Ψ.app (H.X n) (G.map (H.smap φ) x) = Ψ.app (H.X m) x :=
      Ψ.naturality (H.smap φ) x
    rw [h, ← F.map_comp]
    exact (sameVertex (Ψ.app (H.X m) x) (simpComp φ (vertex m))).symm

private def adjLMB (c : CartesianStr C G) (F : SimpPSh) :
    Bijection (SimpHom (epsStar H G) F) (PShHom C G (epsShriekLMB C F)) where
  toFun := liftLMB H G F c
  invFun := lowerLMB H G F
  left_inv Φ := by
    apply simpExt
    intro n x
    exact (baseNat H G F Φ (vertex n) (c.inv (H.toBase (H.X n)) x)).trans
      (congrArg (Φ.app n) (c.right_inv (H.toBase (H.X n)) x))
  right_inv Ψ := by
    apply pshExt
    intro U g
    apply Subtype.ext
    dsimp [liftLMB, lowerLMB]
    have hv : vertex 0 = simpId 0 := vertexExt rfl
    rw [hv, F.map_id]
    let b := c.inv (H.toBase U) g
    have h (V : C.Obj) : Ψ.app V (G.map (H.toBase V) b) = Ψ.app H.base b :=
      Ψ.naturality (H.toBase V) b
    rw [h (H.X 0), ← h U]
    dsimp [b]
    rw [c.right_inv]

private theorem notCart : ¬ Nonempty (CartesianStr AffinePowCat repA1) := by
  intro ⟨c⟩
  let f : AffinePowCat.Hom (1 : Nat) (1 : Nat) := fun _ _ => false
  let a : repA1.obj (1 : Nat) := fun v => v
  have h := c.left_inv f a
  have k := c.left_inv f f
  have e : a = f := h.symm.trans k
  have absurdEq : true = false := congrArg (fun u => u (fun _ => true) (0 : Fin 1)) e
  cases absurdEq

private abbrev R := epsStar cechHypercover repA1
private abbrev T := PShHom AffinePowCat repA1 (epsShriekLMB AffinePowCat R)

private def encode (a : T) : Bool :=
  (a.app (1 : Nat) (AffinePowCat.id (1 : Nat))).val (fun _ => false) (0 : Fin 1)

private def decode (b : Bool) : T where
  app _ _ := ⟨fun _ _ => b, rfl⟩
  naturality _ _ := rfl

private theorem constantValue (s : SimpEq R) (w : Fin 1 → Bool) :
    s.val w = s.val (fun _ => false) := by
  let v : Fin 2 → Bool := fun i => if i.val = 0 then false else w 0
  have hw : w = fun _ => w 0 := by
    funext i
    rw [oneZero i]
  rw [hw]
  exact congrFun s.property v

private theorem decodeEncode (a : T) : decode (encode a) = a := by
  apply pshExt
  intro U u
  have h : a.app U u = a.app (1 : Nat) (AffinePowCat.id (1 : Nat)) :=
    a.naturality u (AffinePowCat.id (1 : Nat))
  rw [h]
  apply Subtype.ext
  funext w i
  rw [oneZero i, constantValue (a.app (1 : Nat) (AffinePowCat.id (1 : Nat))) w]
  rfl

private def post (t : Bool → Bool) : SimpHom R R where
  app _ x v i := t (x v i)
  naturality _ _ := rfl

private def readEnd (a : SimpHom R R) (b : Bool) : Bool :=
  a.app 0 (AffinePowCat.id (1 : Nat)) (fun _ => b) (0 : Fin 1)

private theorem noBij (e : Bijection (SimpHom R R) T) : False := by
  let d : Bool → Bool := fun b => !(readEnd (e.invFun (decode b)) b)
  let b := encode (e.toFun (post d))
  have h : e.invFun (decode b) = post d := by
    unfold b
    rw [decodeEncode, e.left_inv]
  have k : d b = !(d b) :=
    congrArg Bool.not (congrArg (fun a => readEnd a b) h)
  cases hb : d b <;> rw [hb] at k <;> cases k

end HypercoverProof

open HypercoverProof

theorem OMA.solution : type_of% @OMA.S_mo_207092.main := by
  refine ⟨?_, ?_, notCart, ⟨constCart AffinePowCat Bool⟩, noBij⟩
  · intro C H
    refine ⟨adjTrue H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G' G F α Φ
      apply pshExt
      intro U g
      apply simpExt
      intro n u
      exact congrArg (Φ.app n) (α.naturality u g)
    · intro G F F' β Φ
      rfl
    · intro G U g n u
      rfl
    · intro F n Φ
      rfl
    · intro G
      apply simpExt
      intro n x
      exact G.map_id (H.X n) x
    · intro F
      apply pshExt
      intro U Φ
      apply simpExt
      intro n u
      exact congrArg (Φ.app n) (C.comp_id u)
  · intro C H
    refine ⟨fun F => ⟨constCart C (SimpEq F)⟩, adjLMB H, ?_, ?_⟩
    · intro G' G c' c F α Φ
      apply pshExt
      intro U g
      apply Subtype.ext
      have hinv : c.inv (H.toBase U) (α.app U g) =
          α.app H.base (c'.inv (H.toBase U) g) := by
        calc
          _ = c.inv (H.toBase U) (α.app U (G'.map (H.toBase U) (c'.inv (H.toBase U) g))) := by
            rw [c'.right_inv]
          _ = _ := by rw [α.naturality, c.left_inv]
      dsimp [adjLMB, liftLMB, simpCompHom, epsStarMap, pshCompHom]
      rw [α.naturality, hinv]
    · intro G c F F' β Φ
      rfl

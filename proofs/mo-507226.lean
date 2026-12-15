import OMAStatements.S_mo_507226

namespace OMA.S_mo_507226.Proof

private lemma add_zero (V : F2Space) (a : V.Carrier) : V.add a V.zero = a := by
  rw [V.add_comm, V.zero_add]

private lemma add_left_comm (V : F2Space) (a b c : V.Carrier) :
    V.add a (V.add b c) = V.add b (V.add a c) := by
  rw [← V.add_assoc, V.add_comm a b, V.add_assoc]

private lemma interchange (V : F2Space) (a b c d : V.Carrier) :
    V.add (V.add a b) (V.add c d) = V.add (V.add a c) (V.add b d) := by
  rw [V.add_assoc, V.add_assoc, add_left_comm V b c d]

private lemma cancel (V : F2Space) (a b : V.Carrier) :
    V.add a (V.add a b) = b := by
  rw [← V.add_assoc, V.add_self, V.zero_add]

private lemma eq_of_sum_zero (V : F2Space) {a b : V.Carrier} (h : V.add a b = V.zero) :
    a = b := by
  calc
    a = V.add a V.zero := (add_zero V a).symm
    _ = V.add a (V.add a b) := by rw [h]
    _ = b := cancel V a b

private lemma regroup (V : F2Space) (a₁ a₂ b₁ b₂ b₃ c₁ c₂ : V.Carrier) :
    V.add (V.add (V.add a₁ b₁) (V.add (V.add a₂ b₂) c₁)) (V.add b₃ c₂) =
    V.add (V.add (V.add a₁ a₂) (V.add (V.add b₁ b₂) b₃)) (V.add c₁ c₂) := by
  rw [← V.add_assoc (V.add a₁ b₁) (V.add a₂ b₂) c₁, interchange V a₁ b₁ a₂ b₂,
    interchange V _ c₁ b₃ c₂, V.add_assoc (V.add a₁ a₂) (V.add b₁ b₂) b₃]

private lemma totalDiff_sq (C : Multicomplex) (x : C.space.Carrier) :
    totalDiffFun C (totalDiffFun C x) = C.space.zero := by
  unfold totalDiffFun
  rw [C.d0.map_add, C.d0.map_add, C.d1.map_add, C.d1.map_add, C.d2.map_add, C.d2.map_add,
    C.d0_sq x, C.d2_sq x, C.space.zero_add, add_zero, regroup C.space,
    C.d0_d1 x, C.d0_d2_d1_sq x, C.d1_d2 x, C.space.zero_add, C.space.zero_add]

private lemma d1_preserves_ker (C : Multicomplex) (x : C.space.Carrier)
    (hx : InKer C.space C.d0 x) : InKer C.space C.d0 (C.d1.toFun x) := by
  unfold InKer at hx ⊢
  rw [eq_of_sum_zero C.space (C.d0_d1 x), hx, C.d1.map_zero]

private lemma d1_preserves_im (C : Multicomplex) (x : C.space.Carrier)
    (hx : InIm C.space C.d0 x) : InIm C.space C.d0 (C.d1.toFun x) := by
  rcases hx with ⟨y, rfl⟩
  exact ⟨C.d1.toFun y, eq_of_sum_zero C.space (C.d0_d1 y)⟩

private lemma d1_sq_ker_in_im (C : Multicomplex) (x : C.space.Carrier)
    (hx : InKer C.space C.d0 x) : InIm C.space C.d0 (C.d1.toFun (C.d1.toFun x)) := by
  refine ⟨C.d2.toFun x, ?_⟩
  have h := C.d0_d2_d1_sq x
  rw [hx, C.d2.map_zero, add_zero] at h
  exact eq_of_sum_zero C.space h

private lemma mapKer0 {A B : Multicomplex} (F : FilteredMap A B) {x : A.space.Carrier}
    (hx : InKer A.space A.d0 x) : InKer B.space B.d0 (F.f0.toFun x) := by
  unfold InKer at hx ⊢
  rw [F.comm0, hx, F.f0.map_zero]

private def mapE1 {A B : Multicomplex} (F : FilteredMap A B) : E1Page A → E1Page B :=
  Quot.lift (fun a => Quot.mk _ ⟨F.f0.toFun a.val, mapKer0 F a.property⟩) (by
    intro a b hab
    apply Quot.sound
    rcases hab with ⟨y, hy⟩
    refine ⟨F.f0.toFun y, ?_⟩
    rw [F.comm0, hy, F.f0.map_add])

private lemma mapE2Cycle {A B : Multicomplex} (F : FilteredMap A B) {x : A.space.Carrier}
    (hx : IsE2Cycle A x) : IsE2Cycle B (F.f0.toFun x) := by
  rcases hx with ⟨hker, ⟨y, hy⟩⟩
  refine ⟨mapKer0 F hker, ⟨B.space.add (F.f1.toFun x) (F.f0.toFun y), ?_⟩⟩
  have h := F.comm1 x
  rw [hker, F.f1.map_zero, add_zero] at h
  rw [B.d0.map_add, F.comm0, hy, ← h, cancel]

private lemma mapE2Boundary {A B : Multicomplex} (F : FilteredMap A B) {x : A.space.Carrier}
    (hx : IsE2Boundary A x) : IsE2Boundary B (F.f0.toFun x) := by
  rcases hx with ⟨u, v, hu, huv⟩
  refine ⟨F.f0.toFun u, B.space.add (F.f0.toFun v) (F.f1.toFun u), mapKer0 F hu, ?_⟩
  rw [B.d0.map_add, B.space.add_assoc, F.comm1 u, F.comm0 v,
    hu, F.f1.map_zero, add_zero, ← F.f0.map_add, huv]

private def mapE2 {A B : Multicomplex} (F : FilteredMap A B) : E2Page A → E2Page B :=
  Quot.lift (fun a => Quot.mk _ ⟨F.f0.toFun a.val, mapE2Cycle F a.property⟩) (by
    intro a b hab
    apply Quot.sound
    rw [← F.f0.map_add]
    exact mapE2Boundary F hab)

private lemma filteredTotal_add {A B : Multicomplex} (F : FilteredMap A B)
    (a b : A.space.Carrier) :
    filteredTotal F (A.space.add a b) = B.space.add (filteredTotal F a) (filteredTotal F b) := by
  unfold filteredTotal
  rw [F.f0.map_add, F.f1.map_add, F.f2.map_add,
    interchange B.space (F.f0.toFun a) (F.f0.toFun b) (F.f1.toFun a) (F.f1.toFun b),
    interchange B.space _ _ (F.f2.toFun a) (F.f2.toFun b)]

private lemma mapKerTot {A B : Multicomplex} (F : FilteredMap A B) {x : A.space.Carrier}
    (hx : totalDiffFun A x = A.space.zero) :
    totalDiffFun B (filteredTotal F x) = B.space.zero := by
  unfold filteredTotal
  rw [F.comm_tot, hx, F.f0.map_zero, F.f1.map_zero, F.f2.map_zero,
    B.space.zero_add, B.space.zero_add]

private def mapEInf {A B : Multicomplex} (F : FilteredMap A B) : EInfPage A → EInfPage B :=
  Quot.lift (fun a => Quot.mk _ ⟨filteredTotal F a.val, mapKerTot F a.property⟩) (by
    intro a b hab
    apply Quot.sound
    rcases hab with ⟨y, hy⟩
    refine ⟨filteredTotal F y, ?_⟩
    have hc : totalDiffFun B (filteredTotal F y) = filteredTotal F (totalDiffFun A y) := F.comm_tot y
    rw [hc, hy, filteredTotal_add])

private lemma mk_eq {α : Type} {P : α → Prop} {R : Subtype P → Subtype P → Prop}
    {a b : Subtype P} (h : a.val = b.val) : Quot.mk R a = Quot.mk R b :=
  congrArg (Quot.mk R) (Subtype.ext h)

private lemma filteredIso_bijections (A B : Multicomplex) (h : FilteredIso A B) :
    TypeBijection (E1Page A) (E1Page B) ∧
    TypeBijection (E2Page A) (E2Page B) ∧
    TypeBijection (EInfPage A) (EInfPage B) := by
  rcases h with ⟨F, G, hGF0, hFG0, hGFtot, hFGtot⟩
  refine ⟨⟨mapE1 F, mapE1 G, ?_, ?_⟩, ⟨mapE2 F, mapE2 G, ?_, ?_⟩,
    ⟨mapEInf F, mapEInf G, ?_, ?_⟩⟩
  all_goals
    intro q
    induction q using Quot.ind with
    | mk a =>
      apply mk_eq
      first
      | exact hGF0 a.val
      | exact hFG0 a.val
      | exact hGFtot a.val
      | exact hFGtot a.val

private structure Vec4 where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

private def vec4Zero : Vec4 := ⟨false, false, false, false⟩

private def vec4Add (x y : Vec4) : Vec4 :=
  ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d⟩

private def vec4Space : F2Space where
  Carrier := Vec4
  zero := vec4Zero
  add := vec4Add
  add_assoc := fun x y z => by simp only [vec4Add, Bool.xor_assoc]
  add_comm := fun x y => by simp only [vec4Add, Bool.xor_comm]
  zero_add := fun x => by simp only [vec4Add, vec4Zero, Bool.false_xor]
  add_self := fun x => by simp only [vec4Add, vec4Zero, Bool.xor_self]

private def linZero : F2LinearMap vec4Space vec4Space where
  toFun := fun _ => vec4Zero
  map_zero := rfl
  map_add := fun _ _ => rfl

private def lin01 : F2LinearMap vec4Space vec4Space where
  toFun := fun v => ⟨false, v.a, false, false⟩
  map_zero := rfl
  map_add := fun _ _ => rfl

private def lin23 : F2LinearMap vec4Space vec4Space where
  toFun := fun v => ⟨false, false, false, v.c⟩
  map_zero := rfl
  map_add := fun _ _ => rfl

private def cX : Multicomplex where
  space := vec4Space
  d0 := lin01
  d1 := lin23
  d2 := linZero
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

private def cY : Multicomplex where
  space := vec4Space
  d0 := lin01
  d1 := linZero
  d2 := lin23
  d0_sq := fun _ => rfl
  d0_d1 := fun _ => rfl
  d0_d2_d1_sq := fun _ => rfl
  d1_d2 := fun _ => rfl
  d2_sq := fun _ => rfl

private lemma totalDiff_cX_eq_cY (v : Vec4) : totalDiffFun cX v = totalDiffFun cY v := by
  change vec4Add (vec4Add ⟨false, v.a, false, false⟩ ⟨false, false, false, v.c⟩) vec4Zero =
    vec4Add (vec4Add ⟨false, v.a, false, false⟩ vec4Zero) ⟨false, false, false, v.c⟩
  simp only [vec4Add, vec4Zero, Bool.xor_false, Bool.false_xor]

private lemma e2_cX_subsingleton (p q : E2Page cX) : p = q := by
  induction p using Quot.ind with | mk a =>
  induction q using Quot.ind with | mk b =>
  apply Quot.sound
  rcases a with ⟨va, ha, ⟨ya, hya⟩⟩
  rcases b with ⟨vb, hb, ⟨yb, hyb⟩⟩
  have hva : va.a = false := congrArg Vec4.b ha
  have hvb : vb.a = false := congrArg Vec4.b hb
  have hvc : va.c = false := (congrArg Vec4.d hya).symm
  have hvd : vb.c = false := (congrArg Vec4.d hyb).symm
  refine ⟨⟨false, false, xor va.d vb.d, false⟩, ⟨xor va.b vb.b, false, false, false⟩, rfl, ?_⟩
  change vec4Add ⟨false, xor va.b vb.b, false, false⟩ ⟨false, false, false, xor va.d vb.d⟩ =
    vec4Add va vb
  simp only [vec4Add, hva, hvb, hvc, hvd, Bool.xor_false, Bool.false_xor]

private def e2_cY_proj : E2Page cY → Bool :=
  Quot.lift (fun a => a.val.c) (by
    intro a b hab
    rcases hab with ⟨u, v, _, huv⟩
    have hc : false = xor a.val.c b.val.c := congrArg Vec4.c huv
    cases ha : a.val.c <;> cases hb : b.val.c <;> simp [ha, hb] at hc ⊢)

private lemma not_bij_e2_cX_cY : ¬ TypeBijection (E2Page cX) (E2Page cY) := by
  rintro ⟨fwd, bwd, _, hfb⟩
  let y0 : E2Page cY := Quot.mk _ ⟨vec4Zero, rfl, ⟨vec4Zero, rfl⟩⟩
  let y1 : E2Page cY := Quot.mk _ ⟨⟨false, false, true, false⟩, rfl, ⟨vec4Zero, rfl⟩⟩
  have hEq : y0 = y1 := by
    calc
      y0 = fwd (bwd y0) := (hfb y0).symm
      _ = fwd (bwd y1) := congrArg fwd (e2_cX_subsingleton (bwd y0) (bwd y1))
      _ = y1 := hfb y1
  have hProj : false = true := congrArg e2_cY_proj hEq
  exact Bool.noConfusion hProj

private lemma bij_eInf_cX_cY : TypeBijection (EInfPage cX) (EInfPage cY) := by
  let page (d : Vec4 → Vec4) := Quot (fun (a b : {x // d x = vec4Zero}) =>
    ∃ y, d y = vec4Add a.val b.val)
  have he : EInfPage cX = EInfPage cY := congrArg page (funext totalDiff_cX_eq_cY)
  rw [he]
  exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩

private lemma separating_example :
    ∃ X Y : Multicomplex,
      (∃ x, X.d0.toFun x ≠ X.space.zero) ∧
      (∃ y, Y.d0.toFun y ≠ Y.space.zero) ∧
      TypeBijection (E1Page X) (E1Page Y) ∧
      TypeBijection (EInfPage X) (EInfPage Y) ∧
      ¬ TypeBijection (E2Page X) (E2Page Y) ∧
      ¬ FilteredIso X Y := by
  refine ⟨cX, cY, ?_, ?_, ?_, bij_eInf_cX_cY, not_bij_e2_cX_cY, ?_⟩
  · exact ⟨⟨true, false, false, false⟩, fun h => Bool.noConfusion (congrArg Vec4.b h)⟩
  · exact ⟨⟨true, false, false, false⟩, fun h => Bool.noConfusion (congrArg Vec4.b h)⟩
  · exact ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  · intro hIso
    exact not_bij_e2_cX_cY (filteredIso_bijections cX cY hIso).2.1

end OMA.S_mo_507226.Proof

open OMA.S_mo_507226.Proof

theorem OMA.solution : type_of% @OMA.S_mo_507226.main :=
  ⟨fun C => ⟨totalDiff_sq C, d1_preserves_ker C, d1_preserves_im C, d1_sq_ker_in_im C⟩,
    filteredIso_bijections, separating_example⟩

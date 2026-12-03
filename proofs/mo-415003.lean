import OMAStatements.S_mo_415003

open OMA.S_mo_415003
open scoped BigOperators

namespace OMA.Mo415003

lemma sigext {n} {a b : Signed n} (hp : a.perm = b.perm)
    (hs : a.sign = b.sign) : a = b := by
  cases a
  cases b
  simp_all

noncomputable instance {n} : Group (Signed n) where
  mul a b := ⟨a.perm * b.perm, fun i => a.sign i * b.sign (a.perm.symm i)⟩
  one := ⟨1, fun _ => 1⟩
  inv a := ⟨a.perm⁻¹, fun i => (a.sign (a.perm i))⁻¹⟩
  mul_assoc a b c := by
    apply sigext
    · exact mul_assoc _ _ _
    · funext i
      exact mul_assoc _ _ _
  one_mul a := by
    apply sigext
    · exact one_mul _
    · funext i
      exact one_mul _
  mul_one a := by
    apply sigext
    · exact mul_one _
    · funext i
      exact mul_one _
  inv_mul_cancel a := by
    apply sigext
    · exact inv_mul_cancel _
    · funext i
      change (a.sign (a.perm i))⁻¹ * a.sign (a.perm i) = 1
      exact inv_mul_cancel _

lemma col_mul {z n} (a b : Signed n) (v : Row z n) :
    col (a * b) v = col a (col b v) := by
  funext i
  exact mul_smul _ _ _

lemma col_one {z n} (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  exact one_smul _ _

lemma direction_col {z n} (c : Signed n) (v : Row z n) :
    colDirection c (direction v) = direction (col c v) := rfl

lemma colDirection_mul {z n} (a b : Signed n) (d : Direction z n) :
    colDirection (a * b) d = colDirection a (colDirection b d) := by
  induction d using Quotient.inductionOn with
  | _ v => exact congrArg direction (col_mul a b v)

lemma colDirection_one {z n} (d : Direction z n) :
    colDirection 1 d = d := by
  induction d using Quotient.inductionOn with
  | _ v => exact congrArg direction (col_one v)

lemma det_scale {n} (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤˣ) :
    (Matrix.of fun i j => (u i : ℤ) * A i j).det =
      (∏ i, (u i : ℤ)) * A.det := by
  exact Matrix.det_mul_column (fun i => (u i : ℤ)) A

lemma det_perm {n} (A : Matrix (Fin n) (Fin n) ℤ) (p : Equiv.Perm (Fin n)) :
    (A.submatrix p id).det = (p.sign : ℤ) * A.det := by
  exact Matrix.det_permute p A

lemma burn {G X : Type} [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    (∑ g : G, Nat.card (MulAction.fixedBy X g)) =
      Nat.card (MulAction.orbitRel.Quotient G X) * Fintype.card G := by
  classical
  let (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient G X) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using
    (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X)

lemma det_reorder_scale {n} (A : Matrix (Fin n) (Fin n) ℤ)
    (u : Fin n → ℤˣ) (p : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j => (u i : ℤ) * A (p i) j).det ≠ 0 ↔ A.det ≠ 0 := by
  change (Matrix.of fun i j => (u i : ℤ) * (A.submatrix p id) i j).det ≠ 0 ↔ _
  rw [det_scale, det_perm, mul_ne_zero_iff, mul_ne_zero_iff]
  simp [Finset.prod_ne_zero_iff, Units.ne_zero]

lemma col_det {z n} (c : Signed n) (A : Square z n) :
    (intMatrix (Matrix.of fun i => col c (A i))).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  rw [← Matrix.det_transpose (intMatrix (Matrix.of fun i => col c (A i))),
    ← Matrix.det_transpose (intMatrix A)]
  exact det_reorder_scale (intMatrix A).transpose c.sign c.perm.symm

lemma row_det {z n} (r : Signed n) (A : Square z n) :
    (intMatrix (Matrix.of fun i => r.sign i • A (r.perm.symm i))).det ≠ 0 ↔
      (intMatrix A).det ≠ 0 :=
  det_reorder_scale (intMatrix A) r.sign r.perm.symm

lemma transform_det {z n} (r c : Signed n) (A : Square z n) :
    (intMatrix (transform r c A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 :=
  (row_det r (Matrix.of fun i => col c (A i))).trans (col_det c A)

lemma direction_smul {z n} (u : ℤˣ) (v : Row z n) :
    direction (u • v) = direction v :=
  Quotient.sound ⟨u, rfl⟩

open Classical in
noncomputable def rows {z n} (A : Square z n) : Finset (Direction z n) :=
  Finset.univ.image (fun i => direction (A i))

open Classical in
lemma rows_transform {z n} (r c : Signed n) (A : Square z n) :
    rows (transform r c A) = (rows A).image (colDirection c) := by
  classical
  have hd (i : Fin n) : direction (transform r c A i) =
      colDirection c (direction (A (r.perm.symm i))) := by
    change direction (r.sign i • col c (A (r.perm.symm i))) = _
    rw [direction_smul, direction_col]
  apply Finset.ext
  intro d
  simp only [rows, Finset.mem_image, Finset.mem_univ, true_and, hd]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨direction (A (r.perm.symm i)), ⟨r.perm.symm i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨r.perm i, congrArg (fun j => colDirection c (direction (A j)))
      (r.perm.symm_apply_apply i)⟩

lemma rows_injective {z n} (A : Valid z n) :
    Function.Injective (fun i : Fin n => direction (A.val i)) := by
  classical
  intro i j h
  by_contra hij
  obtain ⟨u, hu⟩ := Quotient.exact h
  let v : Fin n → ℤˣ := fun k => if k = j then u else 1
  let B : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun k l => (v k : ℤ) * intMatrix A.val k l
  have he : B i = B j := by
    funext l
    have hl := congrArg (fun w : Row z n => (w l).val) hu
    change (u : ℤ) * intMatrix A.val j l = intMatrix A.val i l at hl
    simpa [B, v, hij] using hl.symm
  have hz : B.det = 0 := Matrix.det_zero_of_row_eq hij he
  exact ((det_reorder_scale (intMatrix A.val) v (Equiv.refl _)).2 A.property) hz

noncomputable def rowEquiv {z n} (A : Valid z n) : Fin n ≃ ↥(rows A.val) :=
  Equiv.ofBijective
    (fun i : Fin n => ⟨direction (A.val i), by
      classical
      unfold rows
      exact Finset.mem_image_of_mem (fun j : Fin n => direction (A.val j)) (Finset.mem_univ i)⟩)
    (by
      constructor
      · intro i j h
        exact rows_injective A (congrArg Subtype.val h)
      · rintro ⟨d, hd⟩
        classical
        unfold rows at hd
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩)

lemma align {z n} (A B : Square z n) (p : Equiv.Perm (Fin n))
    (h : ∀ i, direction (B i) = direction (A (p i))) :
    ∃ r : Signed n, (Matrix.of fun i => r.sign i • A (r.perm.symm i)) = B := by
  classical
  have hs : ∀ i, ∃ u : ℤˣ, u • A (p i) = B i := fun i => Quotient.exact (h i)
  choose u hu using hs
  refine ⟨⟨p.symm, u⟩, ?_⟩
  apply Matrix.ext
  intro i j
  exact congrFun (hu i) j

lemma rep_direction {z n} (s : Finset (Direction z n)) (h : s.card = n) (i : Fin n) :
    direction (representativeMatrix s h i) = ((s.equivFinOfCardEq h).symm i).val :=
  Quotient.out_eq _

lemma rows_rep {z n} (s : Finset (Direction z n)) (h : s.card = n) :
    rows (representativeMatrix s h) = s := by
  classical
  apply Finset.ext
  intro d
  simp only [rows, Finset.mem_image, Finset.mem_univ, true_and, rep_direction]
  constructor
  · rintro ⟨i, rfl⟩
    exact Subtype.property _
  · intro hd
    exact ⟨s.equivFinOfCardEq h ⟨d, hd⟩, by simp⟩

lemma rows_basis {z n} (A : Valid z n) : basisTest (rows A.val) := by
  classical
  have h : (rows A.val).card = n := by
    simpa using (Fintype.card_congr (rowEquiv A)).symm
  let p := ((rows A.val).equivFinOfCardEq h).symm.trans (rowEquiv A).symm
  obtain ⟨r, hr⟩ := align A.val (representativeMatrix (rows A.val) h) p (by
    intro i
    rw [rep_direction]
    exact (congrArg Subtype.val ((rowEquiv A).apply_symm_apply _)).symm)
  exact ⟨h, hr ▸ (row_det r A.val).2 A.property⟩

lemma rowset_align {z n} (A B : Valid z n) (h : rows A.val = rows B.val) :
    ∃ r : Signed n, (Matrix.of fun i => r.sign i • A.val (r.perm.symm i)) = B.val := by
  let e : ↥(rows B.val) ≃ ↥(rows A.val) :=
    { toFun := fun d => ⟨d.val, by rw [h]; exact d.property⟩
      invFun := fun d => ⟨d.val, by rw [← h]; exact d.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let p := (rowEquiv B).trans (e.trans (rowEquiv A).symm)
  apply align A.val B.val p
  intro i
  have he := congrArg Subtype.val ((rowEquiv A).apply_symm_apply (e (rowEquiv B i)))
  exact he.symm

abbrev Basis (z : Bool) (n : ℕ) := {s : Finset (Direction z n) // basisTest s}

noncomputable def encode {z n} (A : Valid z n) : Basis z n :=
  ⟨rows A.val, rows_basis A⟩

noncomputable def decode {z n} (s : Basis z n) : Valid z n :=
  ⟨representativeMatrix s.val s.property.choose, s.property.choose_spec⟩

lemma encode_decode {z n} (s : Basis z n) : encode (decode s) = s :=
  Subtype.ext (rows_rep s.val s.property.choose)

noncomputable def actMatrix {z n} (r c : Signed n) (A : Valid z n) : Valid z n :=
  ⟨transform r c A.val, (transform_det r c A.val).2 A.property⟩

open Classical in
noncomputable def basisAct {z n} (c : Signed n) (s : Basis z n) : Basis z n :=
  ⟨s.val.image (colDirection c), by
    classical
    have h : rows (decode s).val = s.val := congrArg Subtype.val (encode_decode s)
    rw [← h, ← rows_transform (1 : Signed n)]
    exact rows_basis (actMatrix 1 c (decode s))⟩

open Classical in
lemma basisAct_val {z n} (c : Signed n) (s : Basis z n) :
    (basisAct c s).val = s.val.image (colDirection c) := rfl

open Classical in
noncomputable instance {z n} : MulAction (Signed n) (Basis z n) where
  smul := basisAct
  one_smul s := by
    apply Subtype.ext
    change (basisAct (1 : Signed n) s).val = s.val
    rw [basisAct_val]
    simp only [show colDirection (1 : Signed n) = (id : Direction z n → _) from
      funext colDirection_one, Finset.image_id]
  mul_smul a b s := by
    apply Subtype.ext
    change (basisAct (a * b) s).val = (basisAct a (basisAct b s)).val
    rw [basisAct_val, basisAct_val, basisAct_val, Finset.image_image]
    exact congrArg (fun f => s.val.image f) (funext (colDirection_mul a b))

lemma encode_transform {z n} (r c : Signed n) (A : Valid z n) :
    encode (actMatrix r c A) = c • encode A :=
  Subtype.ext (rows_transform r c A.val)

noncomputable def classMap {z n} :
    Classes z n → MulAction.orbitRel.Quotient (Signed n) (Basis z n) :=
  Quot.lift (fun A => ⟦encode A⟧) (by
    rintro A B ⟨r, c, h⟩
    apply Quotient.sound
    have hh : actMatrix r c A = B := Subtype.ext h
    refine ⟨c⁻¹, ?_⟩
    change c⁻¹ • encode B = encode A
    rw [← hh, encode_transform, inv_smul_smul])

noncomputable def classEquiv (z : Bool) (n : ℕ) :
    Classes z n ≃ MulAction.orbitRel.Quotient (Signed n) (Basis z n) :=
  Equiv.ofBijective classMap (by
    constructor
    · intro a b
      refine Quot.inductionOn a ?_
      intro A
      refine Quot.inductionOn b ?_
      intro B h
      have hh : (⟦encode A⟧ : MulAction.orbitRel.Quotient (Signed n) (Basis z n)) =
          ⟦encode B⟧ := h
      obtain ⟨c, hc⟩ := Quotient.exact hh
      apply Eq.symm
      apply Quot.sound
      have hs : rows (actMatrix (1 : Signed n) c B).val = rows A.val :=
        congrArg Subtype.val ((encode_transform 1 c B).trans hc)
      obtain ⟨r, hr⟩ := rowset_align (actMatrix 1 c B) A hs
      refine ⟨r, c, ?_⟩
      have hrow (i : Fin n) : (actMatrix (1 : Signed n) c B).val i = col c (B.val i) := by
        change (1 : ℤˣ) • col c (B.val i) = _
        exact one_smul _ _
      calc
        transform r c B.val =
            Matrix.of (fun i => r.sign i • (actMatrix 1 c B).val (r.perm.symm i)) := by
          unfold transform
          exact congrArg Matrix.of (funext fun i =>
            congrArg (fun v : Row z n => r.sign i • v) (hrow (r.perm.symm i)).symm)
        _ = A.val := hr
    · intro q
      induction q using Quotient.inductionOn with
      | _ s => exact ⟨Quot.mk _ (decode s), congrArg Quotient.mk'' (encode_decode s)⟩)

open Classical in
noncomputable def fixedEquiv {z n} (g : Signed n) :
    MulAction.fixedBy (Basis z n) g ≃
      {s : Finset (Direction z n) // basisTest s ∧ s.image (colDirection g) = s} where
  toFun s := ⟨s.val.val, s.val.property, congrArg Subtype.val s.property⟩
  invFun s := ⟨⟨s.val, s.property.1⟩, Subtype.ext s.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma signedcard (n : ℕ) : Fintype.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (signedEquiv n)]
  simp [Fintype.card_perm, Fintype.card_units_int, Nat.mul_comm]

end OMA.Mo415003

open OMA.Mo415003

theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  let : Fintype (Basis z n) := Fintype.ofFinite _
  have hb := burn (G := Signed n) (X := Basis z n)
  have hf (g : Signed n) : Nat.card (MulAction.fixedBy (Basis z n) g) =
      fixedBasisCount z g := Nat.card_congr (fixedEquiv g)
  simp_rw [hf] at hb
  rw [Nat.card_congr (classEquiv z n), hb, ← signedcard]
  have hp : 0 < Fintype.card (Signed n) := Fintype.card_pos_iff.mpr ⟨1⟩
  exact (Nat.mul_div_cancel _ hp).symm

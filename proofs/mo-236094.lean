import OMAStatements.S_mo_236094

open FirstOrder OMA.S_mo_236094

section

private abbrev K := ZMod 2
private abbrev V := Fin 3 → K

private def e (i : Fin 3) : V := Pi.single i 1

/-- The ring of endomorphisms preserving the first two coordinate lines. -/
private def scalars : Subring (Module.End K V) where
  carrier := {f | ∀ i : Fin 3, i ≠ 2 → ∃ a : K, f (e i) = a • e i}
  zero_mem' := by
    intro i hi
    exact ⟨0, by simp⟩
  one_mem' := by
    intro i hi
    exact ⟨1, by simp⟩
  add_mem' := by
    intro f g hf hg i hi
    obtain ⟨a, ha⟩ := hf i hi
    obtain ⟨b, hb⟩ := hg i hi
    exact ⟨a + b, by rw [LinearMap.add_apply, ha, hb, add_smul]⟩
  neg_mem' := by
    intro f hf i hi
    obtain ⟨a, ha⟩ := hf i hi
    exact ⟨-a, by rw [LinearMap.neg_apply, ha, neg_smul]⟩
  mul_mem' := by
    intro f g hf hg i hi
    obtain ⟨a, ha⟩ := hf i hi
    obtain ⟨b, hb⟩ := hg i hi
    exact ⟨b * a, by rw [Module.End.mul_apply, hb, map_smul, ha, smul_smul]⟩

private abbrev R := ↥scalars

local instance scalarModule : Module R V := Module.compHom V scalars.subtype
local instance : SMul R V := scalarModule.toSMul
local instance : (moduleLanguage R).Structure V := moduleStructure R V

private def projection (i : Fin 3) : R := by
  refine ⟨(LinearMap.proj i).smulRight (e i), ?_⟩
  intro j hj
  change ∃ a : K, e j i • e i = a • e j
  by_cases h : j = i
  · subst j
    exact ⟨e i i, rfl⟩
  · exact ⟨0, by simp [e, Ne.symm h]⟩

private theorem projection_smul_eq_zero (i : Fin 3) (x : V) :
    projection i • x = (0 : V) ↔ x i = 0 := by
  change x i • e i = (0 : V) ↔ x i = 0
  constructor
  · intro h
    simpa [e] using congrFun h i
  · intro h
    simp [h]

private def diagonal : V := e 0 + e 1

private def diagonalMap : R := by
  refine ⟨(LinearMap.proj 2).smulRight diagonal, ?_⟩
  intro i hi
  change ∃ a : K, e i 2 • diagonal = a • e i
  exact ⟨0, by simp [e, Ne.symm hi]⟩

private theorem diagonalMap_smul (x : V) : diagonalMap • x = x 2 • diagonal := rfl

private theorem smul_e_zero_of_smul_diagonal_zero (r : R) (h : r • diagonal = (0 : V)) :
    r • e 0 = (0 : V) := by
  obtain ⟨a, ha⟩ := r.property 0 (by decide)
  obtain ⟨b, hb⟩ := r.property 1 (by decide)
  change r.val diagonal = 0 at h
  change r.val (e 0) = 0
  rw [diagonal, map_add, ha, hb] at h
  have ha0 : a = 0 := by
    simpa [e] using congrFun h 0
  simp [ha, ha0]

private def H : AddSubgroup (Fin 1 → V) :=
  (DistribSMul.toAddMonoidHom (Fin 1 → V) diagonalMap).range

private theorem ppDefinable : IsPPDefinable R V 1 H := by
  refine ⟨1, 1, fun _ _ => 1, fun _ _ => -diagonalMap, ?_⟩
  intro x
  change (∃ y : Fin 1 → V, (fun j => diagonalMap • y j) = x) ↔ _
  simp only [Fin.sum_univ_one, one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero,
    Fin.forall_fin_one]
  exact exists_congr fun _ => by rw [funext_iff, Fin.forall_fin_one, eq_comm]

private theorem not_conjunction : ¬ IsConjunctionOfEquations R V 1 H := by
  have hin : (fun _ : Fin 1 => diagonal) ∈ H := by
    change ∃ y : Fin 1 → V, (fun j => diagonalMap • y j) = _
    refine ⟨fun _ => e 2, ?_⟩
    funext j
    simp [diagonalMap_smul, e]
  have hout : (fun _ : Fin 1 => e 0) ∉ H := by
    change ¬ ∃ y : Fin 1 → V, (fun j => diagonalMap • y j) = _
    rintro ⟨y, hy⟩
    have heq : y 0 2 • diagonal = e 0 := congrFun hy 0
    have hy0 : y 0 2 = 0 := by
      simpa [diagonal, e] using congrFun heq 1
    have hy1 : y 0 2 = 1 := by
      simpa [diagonal, e] using congrFun heq 0
    exact zero_ne_one (hy0.symm.trans hy1)
  rintro ⟨k, A, hA⟩
  apply hout
  apply (hA _).2
  intro i
  have hi := (hA _).1 hin i
  simp only [Fin.sum_univ_one] at hi ⊢
  exact smul_e_zero_of_smul_diagonal_zero (A i 0) hi

private theorem isQF_iInf {L : Language} {α β : Type} [Finite β]
    (f : β → L.Formula α) (hf : ∀ b, (f b).IsQF) :
    (Language.Formula.iInf f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact .top
    | cons b l ih => exact (hf b).inf ih
  exact fold _

private theorem isQF_iSup {L : Language} {α β : Type} [Finite β]
    (f : β → L.Formula α) (hf : ∀ b, (f b).IsQF) :
    (Language.Formula.iSup f).IsQF := by
  have fold (l : List β) : ((l.map f).foldr (· ⊔ ·) ⊥).IsQF := by
    induction l with
    | nil => exact .falsum
    | cons b l ih => exact (hf b).sup ih
  exact fold _

private def coordinateZero {n : ℕ} (j : Fin n) (i : Fin 3) :
    (moduleLanguage R).Formula (Fin n) :=
  .equal (.func (ModuleFunc.smul (projection i)) (fun _ => .var (.inl j)))
    (.func ModuleFunc.zero Fin.elim0)

private theorem coordinateZero_isQF {n : ℕ} (j : Fin n) (i : Fin 3) :
    (coordinateZero j i).IsQF :=
  .of_isAtomic (.equal _ _)

private theorem realize_coordinateZero {n : ℕ} (j : Fin n) (i : Fin 3) (x : Fin n → V) :
    (coordinateZero j i).Realize x ↔ x j i = 0 :=
  projection_smul_eq_zero i (x j)

private def coordinateLiteral {n : ℕ} (a : Fin n → V) (j : Fin n) (i : Fin 3) :
    (moduleLanguage R).Formula (Fin n) :=
  if a j i = 0 then coordinateZero j i else (coordinateZero j i).not

private theorem coordinateLiteral_isQF {n : ℕ} (a : Fin n → V) (j : Fin n) (i : Fin 3) :
    (coordinateLiteral a j i).IsQF := by
  unfold coordinateLiteral
  split
  · exact coordinateZero_isQF j i
  · exact (coordinateZero_isQF j i).not

private theorem realize_coordinateLiteral {n : ℕ} (a x : Fin n → V) (j : Fin n) (i : Fin 3) :
    (coordinateLiteral a j i).Realize x ↔ x j i = a j i := by
  have zeroTests : ∀ b c : K, ((b = 0 ↔ c = 0) ↔ b = c) := by decide
  rw [← zeroTests]
  by_cases ha : a j i = 0 <;> simp [coordinateLiteral, ha, realize_coordinateZero]

private noncomputable def tupleFormula {n : ℕ} (a : Fin n → V) :
    (moduleLanguage R).Formula (Fin n) :=
  Language.Formula.iInf fun ji : Fin n × Fin 3 => coordinateLiteral a ji.1 ji.2

private theorem tupleFormula_isQF {n : ℕ} (a : Fin n → V) : (tupleFormula a).IsQF :=
  isQF_iInf _ fun ji => coordinateLiteral_isQF a ji.1 ji.2

private theorem realize_tupleFormula {n : ℕ} (a x : Fin n → V) :
    (tupleFormula a).Realize x ↔ x = a := by
  simp only [tupleFormula, Language.Formula.realize_iInf, realize_coordinateLiteral, Prod.forall,
    funext_iff]

private theorem qf_defines (n : ℕ) (P : (Fin n → V) → Prop) :
    ∃ ψ : (moduleLanguage R).Formula (Fin n), ψ.IsQF ∧
      ∀ v : Fin n → V, P v ↔ ψ.Realize v := by
  refine ⟨Language.Formula.iSup (fun a : {v // P v} => tupleFormula a.val), ?_, ?_⟩
  · exact isQF_iSup _ fun a => tupleFormula_isQF a.val
  · intro x
    simp only [Language.Formula.realize_iSup, realize_tupleFormula]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, h⟩ => h.symm ▸ a.property⟩

/-- Coordinate projections give quantifier elimination, while the diagonal image of a scalar
map cannot be defined by a system of homogeneous equations. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236094.main) := by
  intro h
  exact not_conjunction
    (h R V (fun n φ => qf_defines n (fun x => φ.Realize x)) 1 H ppDefinable
      (qf_defines 1 (fun x => x ∈ H)))

end

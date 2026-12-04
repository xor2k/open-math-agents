import OMAStatements.S_mo_58864

open OMA.S_mo_58864

abbrev KsM := ℚ × ℚ
abbrev KsB := TrivSqZeroExt ℚ KsM
abbrev KsV := KsB →ₗ[ℚ] ℚ

def ksAct (b : KsB) (f : KsV) : KsV :=
  f.comp ((LinearMap.mul ℚ KsB) b)

@[simp] lemma ksAct_apply (b c : KsB) (f : KsV) :
    ksAct b f c = f (b * c) := rfl

instance : Module KsB KsV where
  smul := ksAct
  one_smul f := by
    apply LinearMap.ext
    intro c
    change ksAct 1 f c = f c
    simp
  mul_smul a b f := by
    apply LinearMap.ext
    intro c
    change ksAct (a * b) f c = ksAct a (ksAct b f) c
    simp [mul_left_comm, mul_assoc]
  smul_zero a := by
    apply LinearMap.ext
    intro c
    change ksAct a 0 c = (0 : KsV) c
    simp
  smul_add a f g := by
    apply LinearMap.ext
    intro c
    change ksAct a (f + g) c = (ksAct a f + ksAct a g) c
    simp
  add_smul a b f := by
    apply LinearMap.ext
    intro c
    change ksAct (a + b) f c = (ksAct a f + ksAct b f) c
    simp [add_mul]
  zero_smul f := by
    apply LinearMap.ext
    intro c
    change ksAct 0 f c = (0 : KsV) c
    simp

@[simp] lemma ks_smul_apply (b c : KsB) (f : KsV) :
    (b • f) c = f (b * c) := rfl

instance : IsScalarTower ℚ KsB KsV where
  smul_assoc r b f := by
    apply LinearMap.ext
    intro c
    change ksAct (r • b) f c = r • ksAct b f c
    simp

def ksAlt (b c : KsB) : ℚ :=
  b.snd.1 * c.snd.2 - b.snd.2 * c.snd.1

def ksAltLinear (b : KsB) : KsV where
  toFun := ksAlt b
  map_add' c d := by
    change ksAlt b (c + d) = ksAlt b c + ksAlt b d
    simp [ksAlt, TrivSqZeroExt.snd_add]
    ring
  map_smul' r c := by
    change ksAlt b (r • c) = r • ksAlt b c
    simp [ksAlt, TrivSqZeroExt.snd_smul, smul_eq_mul]
    ring

def ksLinear : KsB →ₗ[ℚ] KsV where
  toFun := ksAltLinear
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change ksAlt (a + b) c = ksAlt a c + ksAlt b c
    simp [ksAlt, TrivSqZeroExt.snd_add]
    ring
  map_smul' r b := by
    apply LinearMap.ext
    intro c
    change ksAlt (r • b) c = r • ksAlt b c
    simp [ksAlt, TrivSqZeroExt.snd_smul, smul_eq_mul]
    ring

def ksDeriv : Derivation ℚ KsB KsV :=
  Derivation.mk' ksLinear (by
    intro a b
    apply LinearMap.ext
    intro c
    change ksAlt (a * b) c = ksAlt b (a * c) + ksAlt a (b * c)
    simp [ksAlt, TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul]
    ring)

@[simp] lemma ksDeriv_apply (b c : KsB) : ksDeriv b c = ksAlt b c := rfl

def ksX : KsB := TrivSqZeroExt.inr (1, 0)
def ksY : KsB := TrivSqZeroExt.inr (0, 1)

def ksAt (b : KsB) : KsV →ₗ[ℚ] ℚ where
  toFun f := f b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma ksAt_apply (b : KsB) (f : KsV) : ksAt b f = f b := rfl

def ksEval : KsV →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi ![ksAt ksY, -ksAt ksX, ksAt 1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58864.main) := by
  intro h
  obtain ⟨e⟩ := h KsM
  let : FiniteDimensional ℚ (KaehlerDifferential ℚ KsB) := e.symm.finiteDimensional
  let d := KaehlerDifferential.D ℚ KsB
  let v : Fin 3 → KaehlerDifferential ℚ KsB :=
    ![d ksX, d ksY, ksY • d ksX]
  let f : KaehlerDifferential ℚ KsB →ₗ[ℚ] (Fin 3 → ℚ) :=
    ksEval.comp (ksDeriv.liftKaehlerDifferential.restrictScalars ℚ)
  have heval : f ∘ v = Pi.basisFun ℚ (Fin 3) := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [f, v, d, ksEval, Pi.basisFun_apply, ksAlt, ksX, ksY,
        TrivSqZeroExt.snd_mul, op_smul_eq_smul, smul_eq_mul]
  have hi : LinearIndependent ℚ v :=
    LinearIndependent.of_comp f (heval ▸ (Pi.basisFun ℚ (Fin 3)).linearIndependent)
  have hn := hi.fintype_card_le_finrank
  rw [e.finrank_eq, Module.finrank_prod] at hn
  norm_num at hn

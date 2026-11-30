import OMAStatements.S_mo_194573
import Mathlib

namespace OMA.P_mo_194573

/-- the field with 8 elements, as bit vectors modulo X^3 + X + 1 -/
structure F8 where
  v : Fin 8
  deriving DecidableEq, Fintype

namespace F8

def ofNat' (n : ℕ) : F8 := ⟨⟨n % 8, Nat.mod_lt _ (by norm_num)⟩⟩

def addF (a b : F8) : F8 := ofNat' (Nat.xor a.v.val b.v.val)

def clmul (a b : ℕ) : ℕ :=
  Nat.xor (Nat.xor (if b % 2 = 1 then a else 0) (if (b / 2) % 2 = 1 then 2 * a else 0))
    (if (b / 4) % 2 = 1 then 4 * a else 0)

def red (p : ℕ) : ℕ :=
  let p1 := if (p / 16) % 2 = 1 then Nat.xor p 22 else p
  if (p1 / 8) % 2 = 1 then Nat.xor p1 11 else p1

def mulF (a b : F8) : F8 := ofNat' (red (clmul a.v.val b.v.val))

instance : Zero F8 := ⟨⟨0⟩⟩
instance : One F8 := ⟨⟨1⟩⟩
instance : Add F8 := ⟨addF⟩
instance : Mul F8 := ⟨mulF⟩
instance : Neg F8 := ⟨id⟩

lemma add_def (a b : F8) : a + b = addF a b := rfl
lemma mul_def (a b : F8) : a * b = mulF a b := rfl
lemma neg_def (a : F8) : -a = a := rfl

instance : CommRing F8 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  neg_add_cancel := by decide
  mul_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : IsDomain F8 := by
  refine @NoZeroDivisors.to_isDomain _ _ ⟨⟨0⟩, ⟨1⟩, by decide⟩ ⟨fun {a b} h => ?_⟩
  revert a b
  decide +kernel

instance : Field F8 := Fintype.fieldOfDomain F8

lemma card : Nat.card F8 = 8 := by
  rw [Nat.card_eq_fintype_card]; rfl

end F8

open Matrix

abbrev G := Matrix.SpecialLinearGroup (Fin 2) F8

abbrev M4 := F8 × F8 × F8 × F8

def mul4 (A B : M4) : M4 :=
  (A.1 * B.1 + A.2.1 * B.2.2.1, A.1 * B.2.1 + A.2.1 * B.2.2.2,
   A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1, A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)

def I4 : M4 := (1, 0, 0, 1)

def pow4 (A : M4) : ℕ → M4
  | 0 => I4
  | n + 1 => mul4 (pow4 A n) A

def ent (A : G) : M4 :=
  ((A : Matrix (Fin 2) (Fin 2) F8) 0 0, (A : Matrix (Fin 2) (Fin 2) F8) 0 1,
   (A : Matrix (Fin 2) (Fin 2) F8) 1 0, (A : Matrix (Fin 2) (Fin 2) F8) 1 1)

lemma ent_mul (A B : G) : ent (A * B) = mul4 (ent A) (ent B) := by
  simp [ent, mul4, Matrix.mul_apply, Fin.sum_univ_two]

lemma ent_one : ent 1 = I4 := by
  simp [ent, I4]

lemma ent_pow (A : G) (n : ℕ) : ent (A ^ n) = pow4 (ent A) n := by
  induction n with
  | zero => simp [ent_one, pow4]
  | succ n ih => rw [pow_succ, ent_mul, ih, pow4]

lemma ent_inj {A B : G} (h : ent A = ent B) : A = B := by
  simp only [ent, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma ent_det (A : G) : (ent A).1 * (ent A).2.2.2 - (ent A).2.1 * (ent A).2.2.1 = 1 := by
  have := A.2
  rw [Matrix.det_fin_two] at this
  simpa [ent] using this

def X4 : M4 := (0, ⟨1⟩, ⟨1⟩, ⟨1⟩)
def Xi4 : M4 := (⟨1⟩, ⟨1⟩, ⟨1⟩, 0)

lemma key : ∀ a b c d : F8, a * d - b * c = 1 → (a, b, c, d) ≠ I4 →
    mul4 (a, b, c, d) (a, b, c, d) = I4 →
      mul4 (a, b, c, d) (mul4 (mul4 X4 (a, b, c, d)) Xi4) ≠ I4 ∧
      pow4 (mul4 (a, b, c, d) (mul4 (mul4 X4 (a, b, c, d)) Xi4)) 63 = I4 := by
  decide +kernel

lemma key' : ∀ T : M4, T.1 * T.2.2.2 - T.2.1 * T.2.2.1 = 1 → T ≠ I4 → mul4 T T = I4 →
      mul4 T (mul4 (mul4 X4 T) Xi4) ≠ I4 ∧ pow4 (mul4 T (mul4 (mul4 X4 T) Xi4)) 63 = I4 := by
  rintro ⟨a, b, c, d⟩
  exact key a b c d

def x : G := ⟨!![0, 1; 1, 1], by rw [Matrix.det_fin_two_of]; decide⟩
def xi : G := ⟨!![1, 1; 1, 0], by rw [Matrix.det_fin_two_of]; decide⟩
def t0 : G := ⟨!![1, 1; 0, 1], by rw [Matrix.det_fin_two_of]; decide⟩

lemma ent_x : ent x = X4 := rfl
lemma ent_xi : ent xi = Xi4 := rfl
lemma ent_t0 : ent t0 = ((1 : F8), (1 : F8), (0 : F8), (1 : F8)) := rfl

lemma x_inv : x⁻¹ = xi := by
  apply inv_eq_of_mul_eq_one_right
  apply ent_inj
  rw [ent_mul, ent_x, ent_xi, ent_one]
  decide +kernel

lemma x_pow : x ^ 3 = 1 := by
  apply ent_inj
  rw [ent_pow, ent_x, ent_one]
  decide +kernel

lemma x_ne : x ≠ 1 := by
  intro h
  have := congrArg ent h
  rw [ent_x, ent_one] at this
  revert this
  decide +kernel

lemma center_bot : Subgroup.center G = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA'⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  have h2 : r ^ 2 = 1 := by simpa using hr
  have hr1 : r = 1 := (by decide +kernel : ∀ r : F8, r ^ 2 = 1 → r = 1) r h2
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hA', hr1]
  simp

lemma simple : IsSimpleGroup G := by
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8) :=
    Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [F8.card]; norm_num)
  exact (QuotientGroup.quotientBot.symm.trans
    (QuotientGroup.quotientMulEquivOfEq center_bot.symm)).isSimpleGroup

theorem solution_body : type_of% @OMA.S_mo_194573.main := by
  have := simple
  refine ⟨G, inferInstance, inferInstance, ⟨⊤, inferInstance, ?_, ?_, ?_, ?_⟩, x, ?_, ?_⟩
  · intro h
    have : x ∈ (⊤ : Subgroup G) := trivial
    rw [h, Subgroup.mem_bot] at this
    exact x_ne this
  · intro N hN hne
    rw [hN.eq_bot_or_eq_top.resolve_left hne]
  · exact Subgroup.topEquiv.isSimpleGroup
  · intro h
    have h1 := congrArg (fun z : (⊤ : Subgroup G) => ent (z : G)) (h ⟨x, trivial⟩ ⟨t0, trivial⟩)
    simp only [Subgroup.coe_mul, ent_mul, ent_x, ent_t0] at h1
    revert h1
    decide +kernel
  · exact orderOf_eq_prime x_pow x_ne
  · intro P hP hne hx
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne ((Subgroup.card_eq_one).1 (by simpa using hn))
    have hdvd : 2 ∣ Nat.card P := by
      rw [hn]; exact dvd_pow_self 2 hn0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
    set t : G := (g : G)
    have hgt : orderOf t = 2 := by
      rw [Subgroup.orderOf_coe]; exact hg
    have ht1 : t ≠ 1 := by
      intro h; rw [h, orderOf_one] at hgt; norm_num at hgt
    have htt : t * t = 1 := by
      have := pow_orderOf_eq_one t
      rw [hgt] at this
      rw [← sq]; exact this
    have hT1 : ent t ≠ I4 := fun h => ht1 (ent_inj (by rw [h, ent_one]))
    have hTT : mul4 (ent t) (ent t) = I4 := by rw [← ent_mul, htt, ent_one]
    obtain ⟨k1, k2⟩ := key' (ent t) (ent_det t) hT1 hTT
    set s : G := t * (x * t * x⁻¹)
    have hes : ent s = mul4 (ent t) (mul4 (mul4 X4 (ent t)) Xi4) := by
      simp only [s, ent_mul, x_inv, ent_x, ent_xi]
    have hy : x * t * x⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.1 hx t).1 g.2
    have hs : s ∈ P := P.mul_mem g.2 hy
    obtain ⟨k, hk⟩ := hP ⟨s, hs⟩
    have hk' : s ^ (2 ^ k) = 1 := by
      have := congrArg Subtype.val hk
      simpa using this
    have h63 : s ^ 63 = 1 := by
      apply ent_inj
      rw [ent_pow, hes, k2, ent_one]
    have hg1 := pow_gcd_eq_one.2 ⟨hk', h63⟩
    rw [Nat.Coprime.pow_left k (by norm_num : Nat.Coprime 2 63), pow_one] at hg1
    apply k1
    rw [← hes, hg1, ent_one]

end OMA.P_mo_194573

theorem OMA.solution : type_of% @OMA.S_mo_194573.main :=
  OMA.P_mo_194573.solution_body

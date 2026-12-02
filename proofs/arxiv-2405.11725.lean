import OMAStatements.S_arxiv_2405_11725
import Mathlib

namespace H2405
open DihedralGroup

def piH (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n where
  toFun x := match x with
    | r i => r (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod n) i)
    | sr i => sr (ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod n) i)
  map_one' := by rw [one_def]; simp only [map_zero]; rfl
  map_mul' := by rintro (a|a) (b|b) <;> simp [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr]

def chi (n : ℕ) : DihedralGroup (2 * n) →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i)
  map_one' := by rw [one_def]; simp only [map_zero]; rfl
  map_mul' := by
    rintro (a|a) (b|b) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub,
      ← ofAdd_add] <;>
    congr 1 <;>
    generalize (ZMod.castHom (Dvd.intro n rfl) (ZMod 2)) a = x <;>
    generalize (ZMod.castHom (Dvd.intro n rfl) (ZMod 2)) b = y <;> revert x y <;> decide

def eps (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := by rw [one_def]
  map_mul' := by
    rintro (a|a) (b|b) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, one_mul, mul_one,
      ← ofAdd_add] <;> decide


lemma zmod_aux (n : ℕ) (hn : Odd n) (i : ZMod (2 * n))
    (h1 : ZMod.castHom (Dvd.intro_left 2 rfl) (ZMod n) i = 0)
    (h2 : ZMod.castHom (Dvd.intro n rfl) (ZMod 2) i = 0) : i = 0 := by
  have hn0 : NeZero (2 * n) := ⟨by rcases hn with ⟨k, rfl⟩; omega⟩
  rw [← ZMod.natCast_zmod_val i] at h1 h2 ⊢
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at h1 h2
  rw [ZMod.natCast_eq_zero_iff]
  have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).2 hn
  exact hc.mul_dvd_of_dvd_of_dvd h2 h1

def J (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n × Multiplicative (ZMod 2) :=
  (piH n).prod (chi n)

lemma J_inj (n : ℕ) (hn : Odd n) (x : DihedralGroup (2 * n)) (h : J n x = 1) : x = 1 := by
  rcases x with i | i
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [J, MonoidHom.prod_apply, piH, chi, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.fst_one, Prod.snd_one] at h1 h2
    rw [one_def] at h1 ⊢
    rw [r.injEq] at h1
    rw [zmod_aux n hn i h1 (by simpa using h2)]
  · have h1 := congrArg Prod.fst h
    simp only [J, MonoidHom.prod_apply, piH, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.fst_one] at h1
    rw [one_def] at h1
    exact absurd h1 (by simp only [reduceCtorEq, not_false_eq_true])


abbrev T (n : ℕ) := DihedralGroup n × DihedralGroup n × DihedralGroup n

def p1 (n : ℕ) : T n →* DihedralGroup n := MonoidHom.fst _ _
def p2 (n : ℕ) : T n →* DihedralGroup n := (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
def p3 (n : ℕ) : T n →* DihedralGroup n := (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)

def Phi (n : ℕ) : T n →*
    (DihedralGroup n × Multiplicative (ZMod 2)) × (DihedralGroup n × Multiplicative (ZMod 2)) ×
      (DihedralGroup n × Multiplicative (ZMod 2)) :=
  ((p1 n).prod ((eps n).comp (p1 n) * (eps n).comp (p2 n))).prod
    (((p2 n).prod ((eps n).comp (p2 n) * (eps n).comp (p3 n))).prod
      ((p3 n).prod ((eps n).comp (p1 n))))

lemma key1 (n : ℕ) : ((J n).prodMap ((J n).prodMap (J n))).comp (OMA.S_arxiv_2405_11725.ψF (2 * n)) =
    (Phi n).comp (OMA.S_arxiv_2405_11725.ψF n) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [OMA.S_arxiv_2405_11725.ψF, Phi, p1, p2, p3, J, piH, chi, eps, r_mul_sr] <;> decide

lemma key2 (n : ℕ) : ((piH n).prodMap ((piH n).prodMap (piH n))).comp
    (OMA.S_arxiv_2405_11725.ψF (2 * n)) = OMA.S_arxiv_2405_11725.ψF n := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [OMA.S_arxiv_2405_11725.ψF, piH, r_mul_sr]


end H2405

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := by
  intro n _ hn
  ext g
  simp only [MonoidHom.mem_ker, OMA.S_arxiv_2405_11725.ψ, MonoidHom.comp_apply, MonoidHom.coe_fst]
  constructor
  · intro h
    have e : ((H2405.J n).prodMap ((H2405.J n).prodMap (H2405.J n)))
        (OMA.S_arxiv_2405_11725.ψF (2 * n) g.1) = 1 := by
      rw [← MonoidHom.comp_apply, H2405.key1, MonoidHom.comp_apply, h, map_one]
    revert e
    generalize OMA.S_arxiv_2405_11725.ψF (2 * n) g.1 = x
    obtain ⟨a, b, c⟩ := x
    intro e
    simp only [MonoidHom.prodMap, MonoidHom.prod_apply, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.mk_eq_one] at e
    rw [H2405.J_inj n hn a e.1, H2405.J_inj n hn b e.2.1, H2405.J_inj n hn c e.2.2]
    rfl
  · intro h
    have e := congrArg (fun f => f g.1) (H2405.key2 n)
    simp only [MonoidHom.comp_apply, h, map_one] at e
    exact e.symm

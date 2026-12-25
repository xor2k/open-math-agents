import OMAStatements.S_mo_357404
import Mathlib

open OMA.S_mo_357404
open CategoryTheory Limits

universe v v' u u' w w'

namespace Aux357404
theorem heq {R : Type} {a b : FreeMod R} {f g : FreeMod.Hom a b} (h : f.mat = g.mat) : f = g := congrArg FreeMod.Hom.mk h
theorem part1 (A : Type u) [Category.{v} A] [Preadditive A] (P : Type u') [Category.{v'} P] [Preadditive P] (Q : Type w) [Category.{w'} Q] [Preadditive Q]
      (EA EP EQ : Type) [AddCommGroup EA] [AddCommGroup EP] [AddCommGroup EQ] (tA : Trace A EA) (tP : Trace P EP) (tQ : Trace Q EQ)
      (res : A ⥤ P) (push : A ⥤ Q) (resE : EA →+ EP) (pushE : EA →+ EQ)
      (h1 : ∀ (a : A) (f : a ⟶ a), resE (tA.t a f) = tP.t _ (res.map f)) (h2 : ∀ (a : A) (f : a ⟶ a), pushE (tA.t a f) = tQ.t _ (push.map f))
      (a : A) (g : a ⟶ a) (u : P) (G : Type) [Fintype G] [DecidableEq G] (i : G → (u ⟶ res.obj a)) (p : G → (res.obj a ⟶ u)) (s : G → G)
      (hip : ∀ x y, i x ≫ p y = if x = y then 𝟙 u else 0) (hs : ∑ x, p x ≫ i x = 𝟙 _) (hg : ∀ x, i x ≫ res.map g = i (s x)) (hf : ∀ x, s x ≠ x)
      (hp : push.map g = 𝟙 _) (hi : Function.Injective pushE) : Fintype.card G • tP.t u (𝟙 u) = 0 := by
  have e1 : tA.t a g = tA.t a (𝟙 a) := hi (by rw [h2, h2, hp, push.map_id])
  have key : ∀ f : res.obj a ⟶ res.obj a, tP.t _ f = ∑ x, tP.t u (i x ≫ f ≫ p x) := by
    intro f
    calc tP.t _ f = tP.t _ ((∑ x, p x ≫ i x) ≫ f) := by rw [hs, Category.id_comp]
      _ = ∑ x, tP.t _ (p x ≫ (i x ≫ f)) := by rw [Preadditive.sum_comp, map_sum]; simp only [Category.assoc]
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [tP.comm, Category.assoc]
  have e2 : tP.t _ (res.map g) = 0 := by
    rw [key]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Category.assoc, hg, hip, if_neg (hf x), map_zero]
  have e3 : tP.t _ (𝟙 (res.obj a)) = Fintype.card G • tP.t u (𝟙 u) := by
    rw [key]
    simp [hip]
  rw [← e3, ← res.map_id, ← h1, ← e1, h1, e2]

section block
variable {R S : Type} [Ring R] [Ring S] {n : Type} [Fintype n] [DecidableEq n]

/-- block matrices -/
def blk (ρ : R →+* Matrix n n S) : FreeMod R ⥤ FreeMod S where
  obj a := ⟨a.I × n, inferInstance, inferInstance⟩
  map f := ⟨fun x y => ρ (f.mat x.1 y.1) x.2 y.2⟩
  map_id a := by
    refine heq ?_
    funext x y
    change ρ ((1 : Matrix a.I a.I R) x.1 y.1) x.2 y.2 = (1 : Matrix (a.I × n) (a.I × n) S) x y
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h : x.1 = y.1
    · rw [if_pos h, map_one, Matrix.one_apply]
      by_cases h' : x.2 = y.2
      · rw [if_pos h', if_pos (Prod.ext h h')]
      · rw [if_neg h', if_neg fun e => h' (congrArg Prod.snd e)]
    · rw [if_neg h, map_zero, if_neg fun e => h (congrArg Prod.fst e)]; rfl
  map_comp {a b c} f g := by
    refine heq ?_
    funext x y
    change ρ ((f.mat * g.mat) x.1 y.1) x.2 y.2 = ((show Matrix (a.I × n) (b.I × n) S from fun x y => ρ (f.mat x.1 y.1) x.2 y.2) *
      (show Matrix (b.I × n) (c.I × n) S from fun x y => ρ (g.mat x.1 y.1) x.2 y.2)) x y
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_mul, Matrix.mul_apply]

instance (ρ : R →+* Matrix n n S) : (blk ρ).Additive where
  map_add {a b f g} := by
    refine heq ?_
    funext x y
    change ρ (f.mat x.1 y.1 + g.mat x.1 y.1) x.2 y.2 = ρ (f.mat x.1 y.1) x.2 y.2 + ρ (g.mat x.1 y.1) x.2 y.2
    rw [map_add]; rfl
end block

section reg
variable (G : Type) [Group G] [Fintype G] [DecidableEq G]
def regM : G →* Matrix G G ℤ where
  toFun g := Matrix.of fun x y => if x * g = y then 1 else 0
  map_one' := by ext x y; simp [Matrix.one_apply]
  map_mul' g h := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single (x * g)]
    · simp [mul_assoc]
    · intro z _ hz; simp [Ne.symm hz]
    · simp
noncomputable def reg : MonoidAlgebra ℤ G →+* Matrix G G ℤ := (MonoidAlgebra.lift ℤ (Matrix G G ℤ) G (regM G)).toRingHom
theorem reg_of (g : G) : reg G (MonoidAlgebra.of ℤ G g) = regM G g := MonoidAlgebra.lift_of _ _
theorem aug_of (g : G) : augmentation G (MonoidAlgebra.of ℤ G g) = 1 := MonoidAlgebra.lift_of (1 : G →* ℤ) _

theorem part2 (T : TraceInvariant) (g : G) (hg : g ≠ 1) (hT : Function.Injective (T.map (extend (augmentation G)))) :
      Fintype.card G • (T.tr (FreeMod ℤ)).t (rankOne ℤ) (𝟙 _) = 0 := by
  let γ : rankOne (MonoidAlgebra ℤ G) ⟶ rankOne (MonoidAlgebra ℤ G) := ⟨fun _ _ => MonoidAlgebra.of ℤ G g⟩
  let ii : G → (rankOne ℤ ⟶ (blk (reg G)).obj (rankOne (MonoidAlgebra ℤ G))) := fun x => ⟨fun (_ : Unit) (y : Unit × G) => if x = y.2 then 1 else 0⟩
  let pp : G → ((blk (reg G)).obj (rankOne (MonoidAlgebra ℤ G)) ⟶ rankOne ℤ) := fun x => ⟨fun (y : Unit × G) (_ : Unit) => if x = y.2 then 1 else 0⟩
  refine part1 (FreeMod (MonoidAlgebra ℤ G)) (FreeMod ℤ) (FreeMod ℤ) _ _ _ (T.tr _) (T.tr _) (T.tr _) (blk (reg G)) (extend (augmentation G))
    (T.map _) (T.map _) (fun a f => T.natural _ a f) (fun a f => T.natural _ a f) (rankOne _) γ (rankOne ℤ) G ii pp
    (fun x => x * g) ?_ ?_ ?_ (fun x h => hg (by simpa using h)) ?_ hT
  · intro x y
    refine heq ?_
    funext (i : Unit) (j : Unit)
    change ((show Matrix Unit (Unit × G) ℤ from fun _ z => if x = z.2 then 1 else 0) * (show Matrix (Unit × G) Unit ℤ from fun z _ => if y = z.2 then 1 else 0)) i j = _
    have h0 : ((show Matrix Unit (Unit × G) ℤ from fun _ z => if x = z.2 then 1 else 0) * (show Matrix (Unit × G) Unit ℤ from fun z _ => if y = z.2 then 1 else 0)) i j
      = if x = y then 1 else 0 := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [h0]
    split_ifs with h
    · exact (Matrix.one_apply_eq (α := ℤ) i).symm
    · rfl
  · refine heq ?_
    funext (i : Unit × G) (j : Unit × G)
    have hsum : ∀ (s : Finset G) (f : G → (((blk (reg G)).obj (rankOne (MonoidAlgebra ℤ G))) ⟶ ((blk (reg G)).obj (rankOne (MonoidAlgebra ℤ G))))),
        (∑ x ∈ s, f x).mat i j = ∑ x ∈ s, (f x).mat i j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    refine (hsum _ _).trans ?_
    have : ∀ x : G, ((show Matrix (Unit × G) Unit ℤ from fun y _ => if x = y.2 then 1 else 0) * (show Matrix Unit (Unit × G) ℤ from fun _ y => if x = y.2 then 1 else 0)) i j
        = if x = i.2 then (if x = j.2 then 1 else 0) else 0 := by
      intro x; rw [Matrix.mul_apply]; by_cases h : x = i.2 <;> simp [h]
    refine (Finset.sum_congr rfl fun x _ => this x).trans ?_
    rw [Finset.sum_ite_eq' Finset.univ i.2, if_pos (Finset.mem_univ _)]
    change _ = (1 : Matrix (Unit × G) (Unit × G) ℤ) i j
    rw [Matrix.one_apply]
    by_cases h : i.2 = j.2
    · rw [if_pos h, if_pos (show i = j from Prod.ext rfl h)]
    · rw [if_neg h, if_neg fun e : i = j => h (congrArg Prod.snd e)]
  · intro x
    refine heq ?_
    funext (i : Unit) (j : Unit × G)
    change ((show Matrix Unit (Unit × G) ℤ from fun _ z => if x = z.2 then 1 else 0) *
      (show Matrix (Unit × G) (Unit × G) ℤ from fun z y => reg G (MonoidAlgebra.of ℤ G g) z.2 y.2)) i j = if x * g = j.2 then 1 else 0
    rw [reg_of, Matrix.mul_apply, Finset.sum_eq_single ((), x)]
    · simp [regM]
    · rintro ⟨a, z⟩ _ hz
      have : x ≠ z := fun e => hz (by rw [e])
      simp [this]
    · simp
  · refine heq ?_
    funext (i : Unit) (j : Unit)
    exact (aug_of G g).trans (Matrix.one_apply_eq (α := ℤ) i).symm
end reg
end Aux357404

theorem OMA.solution : type_of% @OMA.S_mo_357404.main := by
  have h2 : ∀ (T : TraceInvariant) (G : Type) [Group G] [Fintype G] [Nontrivial G], Function.Injective (T.map (extend (augmentation G))) →
      Fintype.card G • (T.tr (FreeMod ℤ)).t (rankOne ℤ) (𝟙 _) = 0 := by
    intro T G _ _ _ hT
    classical
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact Aux357404.part2 G T g hg hT
  refine ⟨?_, h2, ?_⟩
  · intro A _ _ P _ _ Q _ _ EA EP EQ _ _ _ tA tP tQ res push resE pushE h1 h2 a g u G _ _ i p s h3 h4 h5 h6 h7 h8
    exact Aux357404.part1 A P Q EA EP EQ tA tP tQ res push resE pushE h1 h2 a g u G i p s h3 h4 h5 h6 h7 h8
  · rintro ⟨T, hT, e, he⟩
    have h := congrArg e (h2 T (Multiplicative (ZMod 2)) (hT _).1)
    rw [map_nsmul, he, map_zero] at h
    simp at h

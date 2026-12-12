import OMAStatements.S_mo_206362
import Mathlib

open OMA.S_mo_206362
namespace Helper
variable {K : Type} [Field K]

abbrev LS := OMA.S_mo_206362.LaurentSeries

def H (f : LS K) : HahnSeries ℤ K :=
  ⟨f.coeff, Set.IsWF.isPWO (show BddBelow (Function.support f.coeff) from
    ⟨f.bound, fun i hi => le_of_not_gt fun h => hi (f.zero_lt i h)⟩).wellFoundedOn_lt⟩

lemma eqH {f g : LS K} (h : H f = H g) : laurentEq f g :=
  fun i => congrArg (fun x : HahnSeries ℤ K => x.coeff i) h

lemma fs (n : ℕ) (f : ℕ → K) : finSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [finSum, Finset.sum_range_succ, *]

lemma prodCoeff (f g : LS K) (k : ℤ) :
    (laurentMul f g).coeff k =
    ∑ i ∈ Finset.range (k - (f.bound + g.bound) + 1).toNat,
      f.coeff (f.bound + i) * g.coeff (k - (f.bound + i)) := by
  simp only [laurentMul, fs]
  split
  · rw [show (k - (f.bound + g.bound) + 1).toNat = 0 by omega]
    simp
  · rw [show (k - (f.bound + g.bound) + 1).toNat =
        (k - (f.bound + g.bound)).toNat + 1 by omega]

lemma hm (f g : LS K) : H (laurentMul f g) = H f * H g := by
  classical
  ext k
  rw [HahnSeries.coeff_mul]
  change (laurentMul f g).coeff k = _
  rw [prodCoeff]
  refine Finset.sum_bij_ne_zero (fun i _ _ => (f.bound + i, k - (f.bound + i))) ?_ ?_ ?_ ?_
  · intro i _ h
    rw [Finset.mem_antidiagonal]
    exact ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by dsimp; omega⟩
  · intro i _ _ j _ _ e
    simpa using congrArg Prod.fst e
  · rintro ⟨a,b⟩ ha h
    have hab : a + b = k := (Finset.mem_antidiagonal.mp ha).2.2
    change f.coeff a * g.coeff b ≠ 0 at h
    have hf : f.bound ≤ a := le_of_not_gt fun l => left_ne_zero_of_mul h (f.zero_lt a l)
    have hg : g.bound ≤ b := le_of_not_gt fun l => right_ne_zero_of_mul h (g.zero_lt b l)
    refine ⟨(a - f.bound).toNat, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · simpa only [show f.bound + ↑(a - f.bound).toNat = a by omega,
        show k - a = b by omega] using h
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intros; rfl

noncomputable def E (n : ℕ) (hn : 0 < n) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun a : ℤ => (n : ℤ) * a)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by omega))

lemma sc (n : ℕ) (hn : 0 < n) (f : LS K) (i : ℤ) :
    (laurentScale n hn f).coeff (n * i) = f.coeff i := by
  simp [laurentScale, Int.mul_ediv_cancel_left i (show (n : ℤ) ≠ 0 by omega)]

lemma hs (n : ℕ) (hn : 0 < n) (f : LS K) :
    H (laurentScale n hn f) = HahnSeries.embDomain (E n hn) (H f) := by
  ext k
  by_cases hk : k ∈ Set.range (E n hn)
  · obtain ⟨i,rfl⟩ := hk
    rw [HahnSeries.embDomain_coeff]
    exact sc n hn f i
  · rw [HahnSeries.embDomain_of_notMem_range hk]
    have h : k % (n : ℤ) ≠ 0 := fun h => hk (Int.dvd_of_emod_eq_zero h |>.imp fun _ e => e.symm)
    exact if_neg h

lemma ho : H (laurentOne K) = 1 := by
  ext i
  rw [HahnSeries.coeff_one]
  simp [H, laurentOne]

lemma invLS (f : LS K) (h : ∃ k, f.coeff k ≠ 0) :
    ∃ g : LS K, laurentEq (laurentMul f g) (laurentOne K) ∧
      laurentEq (laurentMul g f) (laurentOne K) := by
  obtain ⟨k,hk⟩ := h
  have hf : H f ≠ 0 := fun e => hk (congrArg (fun x : HahnSeries ℤ K => x.coeff k) e)
  let x := (H f)⁻¹
  let g : LS K := ⟨x.coeff, x.order, fun _ l => HahnSeries.coeff_eq_zero_of_lt_order l⟩
  have hg : H g = (H f)⁻¹ := rfl
  exact ⟨g, eqH (by rw [hm,hg,ho,mul_inv_cancel₀ hf]),
    eqH (by rw [hm,hg,ho,inv_mul_cancel₀ hf])⟩

lemma ha (f g : LS K) : H (laurentAdd f g) = H f + H g := rfl

lemma ht : H (laurentT 1 : LS K) = HahnSeries.single 1 1 := by
  ext i
  simp [H, laurentT, HahnSeries.coeff_single]

lemma hz : H (laurentZero K) = 0 := rfl

lemma poly0 : H (polyToLaurent ([] : List K)) = 0 := by
  ext i
  simp [H, polyToLaurent]

lemma poly1 : H (polyToLaurent [(1 : K)]) = 1 := by
  ext i
  rw [HahnSeries.coeff_one]
  rcases lt_trichotomy i 0 with l|l|l
  · simp [H, polyToLaurent, l, l.ne]
  · subst i; simp [H, polyToLaurent]
  · simp [H, polyToLaurent, l.ne', not_lt.mpr l.le,
      List.getElem?_eq_none (show [(1 : K)].length ≤ i.toNat by simp; omega)]

lemma polyX : H (polyToLaurent [0,(-1 : K)]) = HahnSeries.single 1 (-1) := by
  ext i
  rw [HahnSeries.coeff_single]
  by_cases l : i < 0
  · simp [H, polyToLaurent, l, show i ≠ 1 by omega]
  by_cases a : i = 0
  · subst i; simp [H, polyToLaurent]
  by_cases b : i = 1
  · subst i; simp [H, polyToLaurent]
  simp [H, polyToLaurent, l, b,
    List.getElem?_eq_none (show [0,(-1 : K)].length ≤ i.toNat by simp; omega)]

lemma s1 (x : HahnSeries ℤ K) : HahnSeries.embDomain (E 1 Nat.one_pos) x = x := by
  ext i
  have e : ∀ a, E 1 Nat.one_pos a = a := fun a => by change ((1 : ℕ) : ℤ) * a = a; simp
  simpa only [e] using (HahnSeries.embDomain_coeff (x := x) (f := E 1 Nat.one_pos) (a := i))

lemma ea (n : ℕ) (h : 0 < n) (i : ℤ) : E n h i = (n : ℤ) * i := rfl

def MonoAt (n j : ℕ) (p : PuiseuxRep K) : Prop :=
  ∃ d : ℤ, H p.series = HahnSeries.single d 1 ∧ (n : ℤ) * d = p.deg * (j : ℤ)

lemma step (n j : ℕ) (hn : 0 < n) (p : PuiseuxRep K) (h : MonoAt n j p) :
    MonoAt n (j+1) (puiseuxMul (puiseuxRoot K n hn) p) ∧
    MonoAt n (j+1) (puiseuxMul p (puiseuxRoot K n hn)) := by
  obtain ⟨d,hd,he⟩ := h
  constructor
  · refine ⟨p.deg + (n : ℤ) * d, ?_, ?_⟩
    · simp only [puiseuxMul, puiseuxRoot, hm, hs, ht, hd, HahnSeries.embDomain_single,
        HahnSeries.single_mul_single, mul_one]
      change HahnSeries.single ((p.deg : ℤ) * 1 + (n : ℤ) * d) (1 : K) = _
      rw [mul_one]
    · simp only [puiseuxMul, puiseuxRoot, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [he]; ring
  · refine ⟨(n : ℤ) * d + p.deg, ?_, ?_⟩
    · simp only [puiseuxMul, puiseuxRoot, hm, hs, ht, hd, HahnSeries.embDomain_single,
        HahnSeries.single_mul_single, mul_one]
      change HahnSeries.single ((n : ℤ) * d + (p.deg : ℤ) * 1) (1 : K) = _
      rw [mul_one]
    · simp only [puiseuxMul, puiseuxRoot, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [he]; ring

lemma doneMono (n : ℕ) (hn : 0 < n) (p : PuiseuxRep K) (h : MonoAt n n p) :
    H p.series = HahnSeries.single (p.deg : ℤ) 1 := by
  obtain ⟨d,hd,he⟩ := h
  rw [mul_comm (p.deg : ℤ)] at he
  rw [hd, mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) he]

def P (K : Type) [Field K] (j : ℕ) : List (List K) := List.replicate j [] ++ [[1]]

lemma ev (n : ℕ) (hn : 0 < n) (j : ℕ) :
    MonoAt n j (evalPolyOverKX (P K j) (puiseuxRoot K n hn)) := by
  induction j with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    simp [P, evalPolyOverKX, puiseuxAdd, puiseuxMul, puiseuxZero, ha, hm, hs,
      poly1, hz, HahnSeries.single_zero_one, HahnSeries.embDomain_zero]
    rw [← HahnSeries.single_zero_one, HahnSeries.embDomain_single, ea, mul_zero]
  | succ j ih =>
    obtain ⟨d,hd,he⟩ := (step n j hn _ ih).1
    rw [show P K (j+1) = [] :: P K j by simp [P, List.replicate_succ], evalPolyOverKX]
    refine ⟨d, ?_, ?_⟩
    · simp only [puiseuxAdd, ha, hs, s1, poly0, HahnSeries.embDomain_zero, zero_add]
      exact hd
    · simpa only [puiseuxAdd, one_mul] using he

lemma roots (n : ℕ) (hn : 0 < n) :
    PuiseuxRel K (puiseuxPow (puiseuxRoot K n hn) n) (puiseuxX K) ∧
    IsAlgOverRat K (puiseuxRoot K n hn) := by
  have hp (j : ℕ) : MonoAt n j (puiseuxPow (puiseuxRoot K n hn) j) := by
    induction j with
    | zero => exact ⟨0, by simp [puiseuxPow, puiseuxOne, ho, HahnSeries.single_zero_one], by simp⟩
    | succ j ih => exact (step n j hn _ ih).2
  constructor
  · apply eqH
    simp only [puiseuxX, hs, doneMono n hn _ (hp n), ht, HahnSeries.embDomain_single]
    simp [ea]
  · refine ⟨[0,-1] :: P K (n-1), ⟨[1], by simp [P], 1, by simp, one_ne_zero⟩, ?_⟩
    have h := (step n (n-1) hn _ (ev (K := K) n hn (n-1))).1
    rw [Nat.sub_add_cancel hn] at h
    have e := doneMono n hn _ h
    rw [evalPolyOverKX]
    apply eqH
    simp only [puiseuxZero, puiseuxAdd, hs, ha, e, s1, hz, polyX,
      HahnSeries.embDomain_zero, HahnSeries.embDomain_single]
    simp [ea]

lemma fixed (n : ℕ) (hn : 0 < n) (z : K) (h : _root_.IsPrimitiveRoot z n) (f : LS K) :
    laurentEq (kummerAut z f) f ↔ ∃ g : LS K, laurentEq f (laurentScale n hn g) := by
  have hz (k : ℤ) : z ^ k = 1 ↔ (n : ℤ) ∣ k := by
    obtain ⟨i,rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simp [h.pow_eq_one_iff_dvd, Int.natCast_dvd_natCast]
    · simp [zpow_neg, h.pow_eq_one_iff_dvd, Int.natCast_dvd_natCast]
  constructor
  · intro a
    refine ⟨⟨fun i => f.coeff (n * i), min 0 f.bound, fun i hi => f.zero_lt _ ?_⟩, ?_⟩
    · have l : (n : ℤ) * i ≤ 1 * i := mul_le_mul_of_nonpos_right (by omega) (by omega)
      omega
    intro k
    simp only [laurentScale]
    split
    · rename_i e
      rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero e)]
    · rename_i e
      by_contra b
      exact e (Int.emod_eq_zero_of_dvd ((hz k).mp
        (mul_right_cancel₀ b ((a k).trans (one_mul _).symm))))
  · rintro ⟨g,b⟩ k
    change z ^ k * f.coeff k = f.coeff k
    rw [b k]
    simp only [laurentScale]
    split
    · rename_i e
      rw [(hz k).mpr (Int.dvd_of_emod_eq_zero e), one_mul]
    · exact mul_zero _

lemma km (z : K) (h : z ≠ 0) (f g : LS K) :
    laurentEq (kummerAut z (laurentMul f g)) (laurentMul (kummerAut z f) (kummerAut z g)) := by
  intro k
  change z ^ k * (laurentMul f g).coeff k = _
  rw [prodCoeff, prodCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kummerAut]
  rw [mul_mul_mul_comm (z ^ _) (f.coeff _) (z ^ _), ← zpow_add₀ h, add_sub_cancel]

variable {I G : Type} [Group G]

lemma gen (f : I → G) (x : I) : freeLift f (freeGen x) = f x := mul_one _

lemma uniq (φ ψ : FreeGrp I →* G) (h : ∀ i, φ (freeGen i) = ψ (freeGen i)) : φ = ψ := by
  apply MonoidHom.ext
  intro a
  refine Quot.inductionOn a fun l => ?_
  induction l with
  | nil => exact φ.map_one.trans ψ.map_one.symm
  | cons c t ih =>
    let u : FreeGrp I := Quot.mk (FreeStep I) t
    change φ u = ψ u at ih
    cases c with
    | inl x =>
      change φ (freeGen x * u) = ψ (freeGen x * u)
      rw [map_mul, map_mul, h, ih]
    | inr x =>
      change φ ((freeGen x)⁻¹ * u) = ψ ((freeGen x)⁻¹ * u)
      rw [map_mul, map_mul, map_inv, map_inv, h, ih]

lemma central (φ : FreeGrp Unit →* G) (a : G)
    (h : a * φ (freeGen ()) = φ (freeGen ()) * a) (b : FreeGrp Unit) :
    a * φ b = φ b * a := by
  have e : (MulAut.conj a).toMonoidHom.comp φ = φ := by
    apply uniq
    rintro ⟨⟩
    change a * φ (freeGen ()) * a⁻¹ = _
    rw [h, mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun e b)

lemma ab (a b : FreeGrp Unit) : a * b = b * a := by
  let φ := MonoidHom.id (FreeGrp Unit)
  exact central φ a (central φ (freeGen ()) rfl a).symm b

lemma commProj (x : OMA.S_mo_206362.ProfiniteCompletion (FreeGrp Unit))
    {m : ℕ} [Group (FinCarrier m)] (φ : FreeGrp Unit →* FinCarrier m)
    (a : FinCarrier m) (h : a * φ (freeGen ()) = φ (freeGen ()) * a) :
    a * x.proj m φ = x.proj m φ * a := by
  have e : (MulAut.conj a).toMonoidHom.comp φ = φ := by
    apply uniq
    rintro ⟨⟩
    change a * φ (freeGen ()) * a⁻¹ = _
    rw [h, mul_inv_cancel_right]
  have t := x.compat φ (MulAut.conj a).toMonoidHom
  rw [e] at t
  exact mul_inv_eq_iff_eq_mul.mp t.symm

lemma pab (x y : OMA.S_mo_206362.ProfiniteCompletion (FreeGrp Unit)) : x * y = y * x := by
  change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
  congr
  funext m inst φ
  exact commProj y φ _ (commProj x φ _ rfl).symm

lemma noncomm [DecidableEq I] (x y : I) (h : x ≠ y) :
    ∃ m : ℕ, ∃ _ : Group (FinCarrier m), ∃ φ : FreeGrp I →* FinCarrier m,
      φ (freeGen x) * φ (freeGen y) ≠ φ (freeGen y) * φ (freeGen x) := by
  let S := Equiv.Perm (Fin 3)
  let m := Fintype.card S
  let e : FinCarrier m ≃ S :=
    (Equiv.mk FinCarrier.val FinCarrier.mk (fun _ => rfl) (fun _ => rfl)).trans
      (Fintype.equivFin S).symm
  let _ : Group (FinCarrier m) := e.group
  let f : FinCarrier m ≃* S := e.mulEquiv
  let a : S := Equiv.swap 0 1
  let b : S := Equiv.swap 1 2
  refine ⟨m, inferInstance, freeLift (fun i => f.symm (if i = x then a else b)), ?_⟩
  rw [gen, gen, if_pos rfl, if_neg h.symm]
  intro bad
  have t := congrArg f bad
  rw [map_mul, map_mul, f.apply_symm_apply, f.apply_symm_apply] at t
  have l := DFunLike.congr_fun t (0 : Fin 3)
  revert l
  change Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) =
    Equiv.swap 1 2 (Equiv.swap 0 1 0) → False
  decide

def homEquiv (I G : Type) [Group G] : (FreeGrp I →* G) ≃ (I → G) where
  toFun φ i := φ (freeGen i)
  invFun := freeLift
  left_inv _φ := uniq _ _ (gen _)
  right_inv f := funext (gen f)

lemma rank (m n : ℕ) (h : m ≠ n) : ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨φ,inj,sur⟩
  let e := MulEquiv.ofBijective φ ⟨fun {_ _} => inj _ _, sur⟩
  let B := Multiplicative (ZMod 2)
  let d : (FreeGrp (Fin m) →* B) ≃ (FreeGrp (Fin n) →* B) :=
    ⟨fun f => f.comp e.symm.toMonoidHom, fun f => f.comp e.toMonoidHom,
      fun f => by ext; simp, fun f => by ext; simp⟩
  have t := Fintype.card_congr (((homEquiv _ B).symm.trans d).trans (homEquiv _ B))
  have b : Fintype.card B = 2 := (Fintype.card_congr (Multiplicative.toAdd : B ≃ ZMod 2)).trans (ZMod.card _)
  simp only [Fintype.card_fun, Fintype.card_fin, b] at t
  exact h (Nat.pow_right_injective (by decide : 2 ≤ 2) t)

end Helper
open Helper

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨ab, pab⟩, rank⟩
  · intro K _ _
    refine ⟨invLS, ?_, roots, ?_⟩
    · intro n hn
      refine ⟨?_, ?_, ?_⟩
      · intro f g h i
        exact (sc n hn f i).symm.trans ((h (n * i)).trans (sc n hn g i))
      · intro f g
        apply eqH
        rw [hs, ha, ha, hs, hs, HahnSeries.embDomain_add]
      · intro f g
        apply eqH
        rw [hs, hm, hm, hs, hs]
        exact HahnSeries.embDomain_mul _ (fun a b => mul_add (n : ℤ) a b) _ _
    · rintro n hn ⟨f,h⟩
      have hh := h 1
      have l : (1 : ℤ) % n = 1 := Int.emod_eq_of_lt (by decide) (by omega)
      have nd : ¬ (n : ℤ) ∣ 1 := fun d => by
        have := Int.emod_eq_zero_of_dvd d
        omega
      simp [puiseuxRoot, laurentScale, laurentT, nd] at hh
  · intro K _ n hn z h
    have r := _root_.IsPrimitiveRoot.mk_of_lt z hn h.2.1 h.2.2
    have nz := (r.isUnit hn.ne').ne_zero
    refine ⟨fun f g => ⟨fun k => mul_add _ _ _, km z nz f g⟩, ?_, ?_, fixed n hn z r⟩
    · intro f
      constructor <;> intro k <;> simp [kummerAut, zpow_ne_zero _ nz]
    · intro a b
      constructor
      · intro e
        apply Fin.ext
        apply r.pow_inj a.isLt b.isLt
        simpa [kummerAut, laurentT] using e 1
      · rintro rfl k
        rfl
  · intro I G _ f
    exact ⟨gen f, fun φ h => uniq φ _ fun x => (h x).trans (gen f x).symm⟩
  · intro I m _ f x
    exact gen f x
  · intro I J p i h y
    let s := freeLift (fun j => freeGen (i j))
    have e : (freeForget p).comp s = MonoidHom.id (FreeGrp J) := by
      apply uniq
      intro j
      simp [s, freeForget, gen, h]
    exact ⟨s y, DFunLike.congr_fun e y⟩
  · intro I J L p q
    apply uniq
    intro x
    cases e : p x <;> simp [freeForget, gen, e]
  · intro I m _ p i h
    let φ := freeLift (fun x => (p x).getD 1)
    have e (y : FinCarrier m) : φ (freeGen (i y)) = y := by simp [φ, gen, h]
    exact ⟨⟨φ, fun y => ⟨freeGen (i y), e y⟩⟩,
      ⟨profiniteEval m φ, fun y => ⟨toProfinite _ (freeGen (i y)), e y⟩⟩⟩
  · intro I _ x y h
    obtain ⟨m,inst,φ,bad⟩ := noncomm x y h
    let a := toProfinite (FreeGrp I) (freeGen x)
    let b := toProfinite (FreeGrp I) (freeGen y)
    have ne : a * b ≠ b * a := fun e => bad (congrArg (profiniteEval m φ) e)
    refine ⟨⟨freeGen x, freeGen y, ?_⟩, ⟨a,b,ne⟩, ?_⟩
    · intro e
      exact bad (by rw [← map_mul, ← map_mul, e])
    · rintro ⟨ψ,inj,_⟩
      exact ne (inj _ _ (by rw [map_mul, map_mul, pab]))

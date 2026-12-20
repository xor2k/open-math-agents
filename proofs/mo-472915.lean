import OMAStatements.S_mo_472915
open OMA.S_mo_472915
namespace OMA_Helpers
noncomputable section
abbrev I := Fin 8
def e (i : I) : V 8 := Pi.single i 1
def act (g : CSO) := g.val.val.1
def mu (g : CSO) := g.val.val.2

lemma form (g : CSO) (x y : V 8) :
    dot (act g x) (act g y) = (mu g : F) * dot x y := g.val.property x y

lemma extG {g h : CSO} (m : mu g = mu h) (p : ∀ x, act g x = act h x) : g = h :=
  Subtype.ext (Subtype.ext (Prod.ext (LinearEquiv.ext p) m))

lemma diagdet (f : LinAut 8) (d : I → F) (h : ∀ i, f (e i) = d i • e i) :
    (↑(LinearEquiv.det f) : F) = ∏ i, d i := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun F I)]
  suffices LinearMap.toMatrix (Pi.basisFun F I) (Pi.basisFun F I) f.toLinearMap =
      Matrix.diagonal d by rw [this, Matrix.det_diagonal]
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
  change f (e j) i = _
  rw [h]
  by_cases hij : i = j <;> simp [e, hij]

def s (i : I) : Fˣ := if i.val < 4 then 1 else -1

def t : CSO := by
  let f : LinAut 8 := LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfUnit (s i)
  have hf (x : V 8) (i : I) : f x i = (s i : F) * x i := rfl
  have hc : (f, 1) ∈ conformal 8 := by
    intro x y
    change dot (f x) (f y) = (1 : F) * dot x y
    rw [one_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hf, s]
    split <;> simp
  refine ⟨⟨(f, 1), hc⟩, ?_⟩
  apply Units.ext
  change (↑(LinearEquiv.det f) : F) = 1
  rw [diagdet f (fun i => (s i : F))]
  · norm_num [Fin.prod_univ_succ, s, I]
  · intro i
    ext j
    by_cases h : j = i <;> simp [hf, e, h]

lemma ta (x : V 8) (i : I) : act t x i = (s i : F) * x i := rfl
lemma nsq : negativeScalar ^ 2 = 1 := by
  rw [sq]
  apply extG (by change (1 : Fˣ) * 1 = 1; simp)
  intro x
  change (-1 : F) • ((-1 : F) • x) = x
  simp

lemma scard : Nat.card scalarCenter = 2 := by
  rw [scalarCenter, Nat.card_zpowers]
  apply orderOf_eq_prime nsq
  intro h
  have hh := congrArg (fun g => act g (e 0) 0) h
  change (-1 : F) * 1 = 1 at hh
  revert hh
  decide

def q : CSO →* PCSO := QuotientGroup.mk' scalarCenter

lemma ot : orderOf (q t) = 2 := by
  apply orderOf_eq_prime
  · rw [← map_pow]
    suffices t ^ 2 = 1 by rw [this, map_one]
    rw [sq]
    apply extG (by change (1 : Fˣ) * 1 = 1; simp)
    intro x
    ext i
    change act t (act t x) i = x i
    rw [ta, ta]
    unfold s
    split <;> simp
  intro h
  have ht : t ∈ scalarCenter := (QuotientGroup.eq_one_iff t).mp h
  have hc : ∀ g ∈ scalarCenter, ∀ x : V 8, x 0 = x 4 → act g x 0 = act g x 4 := by
    intro g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← zpow_mod_orderOf, show orderOf negativeScalar = 2 from
      (Nat.card_zpowers negativeScalar).symm.trans scard]
    have hk : k % (↑(2 : ℕ) : ℤ) = 0 ∨ k % (↑(2 : ℕ) : ℤ) = 1 := by omega
    rcases hk with hk | hk
    · rw [hk, zpow_zero]
      exact fun _ h => h
    · rw [hk, zpow_one]
      intro x hx
      change (-1 : F) * x 0 = (-1 : F) * x 4
      rw [hx]
  have hh := hc t ht (fun _ => 1) rfl
  rw [ta, ta] at hh
  revert hh
  decide

def P (k : ℕ) (g : CSO) : Prop :=
  mu g = 1 ∧ g * t = t * g ∧ ∀ i : I, i.val < k → act g (e i) = e i

instance : Finite CSO :=
  Finite.of_injective (fun g : CSO => (mu g, fun x => act g x))
    (fun _ _ h => extG (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h)))

lemma diff {α β : Type} [Finite β] (p : α → CSO) (hp : Function.Injective p)
    (f : α → β) (R : CSO → Prop)
    (h : ∀ x y, f x = f y → R ((p x)⁻¹ * p y)) :
    Nat.card α ≤ Nat.card β * Nat.card {g // R g} := by
  classical
  cases isEmpty_or_nonempty α with
  | inl he => simp
  | inr hn =>
    let a := Function.invFun f
    let j (x : α) : β × {g // R g} :=
      (f x, ⟨(p (a (f x)))⁻¹ * p x, h _ _ (Function.invFun_eq ⟨x, rfl⟩)⟩)
    rw [← Nat.card_prod]
    apply Nat.card_le_card_of_injective j
    intro x y he
    have h1 : f x = f y := congrArg Prod.fst he
    have h2 : (p (a (f x)))⁻¹ * p x = (p (a (f y)))⁻¹ * p y :=
      congrArg (fun z => z.2.val) he
    rw [h1] at h2
    exact hp (mul_left_cancel h2)

abbrev A (n : ℕ) := {v : Fin 4 → F //
  (∑ j, v j * v j) = 1 ∧ ∀ j, j.val < n → v j = 0}

lemma sizes : ∀ i : Fin 4, Nat.card (A i.val) = ![24,6,4,2] i := by
  intro i
  unfold A
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

def idx (i : I) (j : Fin 4) : I :=
  ⟨if i.val < 4 then j.val else j.val + 4, by split <;> omega⟩
def rem4 (i : I) : Fin 4 := ⟨i.val % 4, by omega⟩
def proj (i : I) (v : V 8) : Fin 4 → F := fun j => v (idx i j)
def supp (i : I) (v : V 8) : Prop :=
  ∀ j : I, ¬ (j.val < 4 ↔ i.val < 4) → v j = 0

lemma support (i : I) (g : CSO) (hg : P i.val g) : supp i (act g (e i)) := by
  have he : act t (e i) = (s i : F) • e i := by
    ext j
    rw [ta]
    by_cases h : j = i <;> simp [e, h]
  have h : act g (act t (e i)) = act t (act g (e i)) :=
    congrArg (fun a => act a (e i)) hg.2.1
  rw [he, map_smul] at h
  intro j hj
  have hh := congrFun h j
  rw [ta, Pi.smul_apply, smul_eq_mul] at hh
  apply (mul_eq_zero.mp (show ((s i : F) - (s j : F)) * act g (e i) j = 0 by
    rw [sub_mul, hh, sub_self])).resolve_left
  unfold s
  split <;> split <;> first | omega | decide

lemma de (v : V 8) (i : I) : dot v (e i) = v i := by
  simp [dot, e, Pi.single_apply]

lemma column (i : I) (g : CSO) (hg : P i.val g) :
    (∑ j, proj i (act g (e i)) j * proj i (act g (e i)) j) = 1 ∧
    ∀ j, j.val < (rem4 i).val → proj i (act g (e i)) j = 0 := by
  constructor
  · have h := form g (e i) (e i)
    rw [hg.1, Units.val_one, one_mul, de, show e i i = 1 by simp [e]] at h
    generalize hv : act g (e i) = v at *
    have hs := support i g hg
    rw [hv] at hs
    by_cases hi : i.val < 4
    · have hz (j : I) (hj : 4 ≤ j.val) : v j = 0 := hs j (by omega)
      simpa [dot, I, Fin.sum_univ_succ, hz 4 (by decide), hz 5 (by decide),
        hz 6 (by decide), hz 7 (by decide), proj, idx, hi] using h
    · have hz (j : I) (hj : j.val < 4) : v j = 0 := hs j (by omega)
      simpa [dot, I, Fin.sum_univ_succ, hz 0 (by decide), hz 1 (by decide),
        hz 2 (by decide), hz 3 (by decide), proj, idx, hi] using h
  · intro j hj
    have hl : (idx i j).val < i.val := by
      unfold rem4 at hj
      unfold idx
      simp only at *
      split <;> omega
    have h := form g (e i) (e (idx i j))
    rw [hg.2.2 _ hl, de, de] at h
    simpa [proj, e, Pi.single_apply, show idx i j ≠ i from fun he => (ne_of_lt hl) (congrArg Fin.val he)] using h

lemma step (i : I) : Nat.card {g // P i.val g} ≤
    Nat.card (A (rem4 i).val) * Nat.card {g // P (i.val + 1) g} := by
  let f (g : {g // P i.val g}) : A (rem4 i).val :=
    ⟨proj i (act g.val (e i)), column i g.val g.property⟩
  apply diff Subtype.val Subtype.val_injective f
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  have he : proj i (act x (e i)) = proj i (act y (e i)) := congrArg Subtype.val h
  refine ⟨?_, ?_, ?_⟩
  · change (mu x)⁻¹ * mu y = 1
    rw [hx.1, hy.1, inv_one, one_mul]
  · exact (Commute.inv_left (show Commute x t from hx.2.1)).mul_left
      (show Commute y t from hy.2.1)
  · intro j hj
    change (act x).symm (act y (e j)) = e j
    apply (act x).symm_apply_eq.mpr
    by_cases hji : j = i
    · subst j
      ext k
      by_cases hk : k.val < 4 ↔ i.val < 4
      · have hk' : idx i (rem4 k) = k := by
          apply Fin.ext
          simp only [idx, rem4]
          split <;> omega
        simpa only [proj, hk'] using congrFun he.symm (rem4 k)
      · rw [support i x hx k hk, support i y hy k hk]
    · have hlt : j.val < i.val := by
        have hn : j.val ≠ i.val := fun h => hji (Fin.ext h)
        omega
      rw [hx.2.2 _ hlt, hy.2.2 _ hlt]

lemma last (g : CSO) (hg : P 7 g) : g = 1 := by
  let d : I → F := fun i => act g (e i) i
  have hd (i : I) (hi : i.val < 7) : d i = 1 := by unfold d; rw [hg.2.2 i hi]; simp [e]
  have hev (i : I) : act g (e i) = d i • e i := by
    by_cases hi : i.val < 7
    · rw [hd i hi, one_smul, hg.2.2 i hi]
    ext j
    by_cases hj : j = i
    · subst j
      simp [d, e]
    have hj' : j.val < 7 := by omega
    have h := form g (e i) (e j)
    rw [hg.2.2 j hj', de, de] at h
    simpa [e, hj] using h
  have hdet : (∏ i, d i) = 1 := by
    rw [← diagdet (act g) d hev]
    exact congrArg Units.val (show LinearEquiv.det (act g) = 1 from g.property)
  have hall (i : I) : d i = 1 := by
    by_cases hi : i.val < 7
    · exact hd i hi
    have h7 : i = 7 := by apply Fin.ext; change i.val = 7; have := i.isLt; omega
    subst i
    simpa [I, Fin.prod_univ_succ, hd 0 (by decide), hd 1 (by decide), hd 2 (by decide),
      hd 3 (by decide), hd 4 (by decide), hd 5 (by decide), hd 6 (by decide)] using hdet
  apply extG hg.1
  have he : (act g).toLinearMap = LinearMap.id := by
    apply (Pi.basisFun F I).ext
    intro i
    change act g ((Pi.basisFun F I) i) = _
    rw [Pi.basisFun_apply]
    change act g (e i) = e i
    rw [hev, hall, one_smul]
  exact fun x => DFunLike.congr_fun he x

lemma bound : Nat.card {g // P 0 g} ≤ 663552 := by
  have he : Subsingleton {g // P 7 g} :=
    ⟨fun x y => Subtype.ext ((last x.val x.property).trans (last y.val y.property).symm)⟩
  have hb : Nat.card {g // P 7 g} ≤ 1 := by
    simpa using Nat.card_le_card_of_injective (fun _ : {g // P 7 g} => ())
      (fun _ _ _ => Subsingleton.elim _ _)
  have go (i : I) {n : ℕ} (h : Nat.card {g // P (i.val + 1) g} ≤ n) :
      Nat.card {g // P i.val g} ≤ ![24,6,4,2] (rem4 i) * n := by
    refine (step i).trans ?_
    rw [sizes]
    exact Nat.mul_le_mul_left _ h
  exact go 0 (go 1 (go 2 (go 3 (go 4 (go 5 (go 6 hb))))))

abbrev C (z : PCSO) := Subgroup.centralizer ({z} : Set PCSO)

lemma cbound : Nat.card (C (q t)) ≤ 1327104 := by
  have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
  let a (x : C (q t)) : CSO := Function.surjInv hs x.val
  let p (x : C (q t) × scalarCenter) : CSO := a x.1 * x.2.val
  have hp (x : C (q t) × scalarCenter) : q (p x) = x.1.val := by
    unfold p
    rw [map_mul, show q x.2.val = 1 from (QuotientGroup.eq_one_iff _).mpr x.2.property,
      mul_one]
    exact Function.surjInv_eq hs _
  have hinj : Function.Injective p := by
    intro x y he
    have h1 : x.1 = y.1 := Subtype.ext ((hp x).symm.trans ((congrArg q he).trans (hp y)))
    unfold p at he
    rw [h1] at he
    exact Prod.ext h1 (Subtype.ext (mul_left_cancel he))
  have hm (x : C (q t) × scalarCenter) : t⁻¹ * (p x * t * (p x)⁻¹) ∈ scalarCenter := by
    apply QuotientGroup.eq.mp
    change q t = q _
    rw [map_mul, map_mul, map_inv, hp, Subgroup.mem_centralizer_singleton_iff.mp x.1.property,
      mul_inv_cancel_right]
  let f (x : C (q t) × scalarCenter) : Fˣ × scalarCenter :=
    (mu (p x), ⟨_, hm x⟩)
  have hh : Nat.card (C (q t) × scalarCenter) ≤
      Nat.card (Fˣ × scalarCenter) * Nat.card {g // P 0 g} := by
    apply diff p hinj f
    intro x y he
    have h1 : mu (p x) = mu (p y) := congrArg Prod.fst he
    have h2 : p x * t * (p x)⁻¹ = p y * t * (p y)⁻¹ :=
      mul_left_cancel (show t⁻¹ * _ = t⁻¹ * _ from congrArg (fun z => z.2.val) he)
    refine ⟨?_, ?_, fun i hi => by omega⟩
    · change (mu (p x))⁻¹ * mu (p y) = 1
      rw [h1, inv_mul_cancel]
    · calc
        _ = (p x)⁻¹ * (p y * t * (p y)⁻¹) * p y := by group
        _ = _ := by rw [← h2]; group
  rw [Nat.card_prod, Nat.card_prod, scard, show Nat.card Fˣ = 2 by
    rw [Nat.card_eq_fintype_card]; decide] at hh
  have := bound
  omega

lemma conjBound (z : PCSO) (hz : IsConj (q t) z) : Nat.card (C z) ≤ 1327104 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hz.symm
  let f := MulAut.conj c
  have he : f z = q t := hc
  have hm (x : C z) : f x.val ∈ C (q t) := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    rw [← he, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.mp x.property]
  apply le_trans _ cbound
  exact Nat.card_le_card_of_injective (fun x : C z => (⟨f x.val, hm x⟩ : C (q t)))
    (fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h)))

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472915.main) := by
  rintro ⟨r, _, _, cover, orders⟩
  obtain ⟨i, hi⟩ := cover (q t) ot
  have h := conjBound (r i) hi
  unfold C at h
  rw [orders i] at h
  have hlt : 1327104 < predicted i := by fin_cases i <;> decide
  exact (not_lt_of_ge h) hlt

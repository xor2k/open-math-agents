import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1
import Mathlib

/-! A counting argument bounds the number of incoming rejects in a full extension. -/

open Finset SimpleGraph

namespace OMA.BoundedRejectExtension

private theorem cap_exists : ∃ B : ℕ, ∀ d ≥ 4096,
    d * d.choose B ≤ (d / 2048) ^ (B + 1) := by
  let M : ℕ := 4096
  let m := M ^ 3
  let B := m + m
  have hm : 1 ≤ m := by decide
  have hfac : M ^ (B + 1) ≤ B.factorial := by
    calc
      M ^ (B + 1) ≤ M ^ (3 * m) :=
        Nat.pow_le_pow_right (by decide) (by dsimp only [B]; omega)
      _ = m ^ m := by rw [pow_mul]
      _ ≤ (m + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ m.factorial * (m + 1) ^ m := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ B.factorial := Nat.factorial_mul_pow_le_factorial
  refine ⟨B, fun d hd => ?_⟩
  let k := d / 2048
  have hdk : d ≤ M * k := by dsimp [M, k]; omega
  have hbinom : B.factorial * d.choose B ≤ d ^ B := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  apply Nat.le_of_mul_le_mul_left (c := B.factorial) ?_ (Nat.factorial_pos _)
  calc
    B.factorial * (d * d.choose B) = d * (B.factorial * d.choose B) := Nat.mul_left_comm _ _ _
    _ ≤ d * d ^ B := Nat.mul_le_mul_left _ hbinom
    _ = d ^ (B + 1) := (pow_succ' _ _).symm
    _ ≤ (M * k) ^ (B + 1) := Nat.pow_le_pow_left hdk _
    _ = M ^ (B + 1) * k ^ (B + 1) := mul_pow _ _ _
    _ ≤ B.factorial * k ^ (B + 1) := Nat.mul_le_mul_right _ hfac

private theorem growth_sdiff {V : Type*} [DecidableEq V] (f : Finset V → ℕ)
    (k : ℕ) {s T : Finset V} (hT : T ⊆ s)
    (step : ∀ r ⊆ s, ∀ x ∈ r, k * f (r.erase x) ≤ f r) :
    k ^ T.card * f (s \ T) ≤ f s := by
  induction T using Finset.induction_on generalizing s with
  | empty => simp
  | @insert a T ha ih =>
    have has : a ∈ s := hT (mem_insert_self _ _)
    have hTs : T ⊆ s.erase a := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => ha (h ▸ hx), hT (mem_insert_of_mem hx)⟩
    have h := ih hTs (fun r hr => step r (hr.trans (erase_subset _ _)))
    have heq : s \ insert a T = s.erase a \ T := by
      ext x
      simp only [mem_sdiff, mem_insert, not_or, mem_erase]
      tauto
    rw [card_insert_of_notMem ha, heq, pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left k h).trans (step s Subset.rfl a has)

section

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def Proper (p : V → Option C) : Prop :=
  ∀ v w a, G.Adj v w → p v = some a → p w ≠ some a

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableRel G.Adj] in
private theorem Proper.mono {p q : V → Option C} (hp : Proper G p)
    (hle : ∀ v a, q v = some a → p v = some a) : Proper G q :=
  fun v w a hvw hv hw => hp v w a hvw (hle v a hv) (hle w a hw)

private noncomputable def hits (c : V → Option C) (label : V → V → C)
    (p : V → Option C) (u : V) : Finset V := by
  classical
  exact (G.neighborFinset u).filter fun v => c v = none ∧ p v = some (label u v)

omit [DecidableEq V] [Fintype C] in
private theorem mem_hits {c : V → Option C} {label : V → V → C}
    {p : V → Option C} {u v : V} :
    v ∈ hits G c label p u ↔ G.Adj u v ∧ c v = none ∧ p v = some (label u v) := by
  classical
  simp [hits, G.mem_neighborFinset]

private noncomputable def good (c : V → Option C) (label : V → V → C)
    (B : ℕ) (s : Finset V) : Finset (V → Option C) := by
  classical
  exact univ.filter fun p => (∀ v ∈ s, p v ≠ none) ∧ (∀ v ∉ s, p v = c v) ∧
    Proper G p ∧ ∀ u, (hits G c label p u).card ≤ B

private theorem mem_good {c : V → Option C} {label : V → V → C} {B : ℕ}
    {s : Finset V} {p : V → Option C} :
    p ∈ good G c label B s ↔ (∀ v ∈ s, p v ≠ none) ∧ (∀ v ∉ s, p v = c v) ∧
      Proper G p ∧ ∀ u, (hits G c label p u).card ≤ B := by
  classical
  simp [good]

private noncomputable def available (p : V → Option C) (v : V) : Finset C := by
  classical
  exact univ.filter fun a => ∀ w, G.Adj v w → p w ≠ some a

omit [DecidableEq V] in
private theorem mem_available {p : V → Option C} {v : V} {a : C} :
    a ∈ available G p v ↔ ∀ w, G.Adj v w → p w ≠ some a := by
  classical
  simp [available]

omit [DecidableEq V] in
private theorem available_card (p : V → Option C) (v : V) :
    (available G p v).card = {a | ∀ w, G.Adj v w → p w ≠ some a}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext a
  exact mem_available G

private theorem restrict_good {c : V → Option C} {label : V → V → C} {B : ℕ}
    {s T : Finset V} {p : V → Option C} (hp : p ∈ good G c label B s)
    (hT : ∀ x ∈ T, c x = none) :
    (fun x => if x ∈ T then c x else p x) ∈ good G c label B (s \ T) := by
  obtain ⟨hOn, hOff, hProper, hBound⟩ := (mem_good G).mp hp
  have hle (v : V) (a : C) : (if v ∈ T then c v else p v) = some a → p v = some a := by
    by_cases hv : v ∈ T <;> simp [hv, hT]
  apply (mem_good G).mpr
  refine ⟨?_, ?_, Proper.mono G hProper hle, ?_⟩
  · intro v hv
    obtain ⟨hvs, hvT⟩ := mem_sdiff.mp hv
    simpa [hvT] using hOn v hvs
  · intro v hv
    by_cases hvT : v ∈ T
    · simp [hvT]
    · simpa [hvT] using hOff v (fun h => hv (mem_sdiff.mpr ⟨h, hvT⟩))
  · intro u
    apply le_trans (card_le_card ?_) (hBound u)
    intro v hv
    obtain ⟨huv, hc, hq⟩ := (mem_hits G).mp hv
    exact (mem_hits G).mpr ⟨huv, hc, hle _ _ hq⟩

set_option maxHeartbeats 700000 in
/-- Every extension that exceeds the cap specifies a neighbor and a set of
previously colored vertices whose colors can be recovered from that neighbor. -/
private theorem count_step (c : V → Option C) (label : V → V → C)
    (B d k : ℕ) (hdegree : ∀ u, (G.neighborFinset u).card ≤ d)
    (hcount : d * d.choose B ≤ k ^ (B + 1)) {s : Finset V} {v : V}
    (hv : v ∉ s) (hs : ∀ x ∈ s, c x = none)
    (hReserve : ∀ p ∈ good G c label B s, 2 * k ≤ (available G p v).card)
    (hSmaller : ∀ T ⊆ s, T.card = B →
      k ^ B * (good G c label B (s \ T)).card ≤ (good G c label B s).card) :
    k * (good G c label B s).card ≤ (good G c label B (insert v s)).card := by
  classical
  let choices := (good G c label B s).sigma fun p => available G p v
  let paint (x : Σ _ : V → Option C, C) := Function.update x.1 v (some x.2)
  let fill (u : V) (T : Finset V) (q : V → Option C) :=
    fun x => if x ∈ insert v T then some (label u x) else q x
  let erased (u : V) := ((G.neighborFinset u) ∩ s).powersetCard B
  let recovered (u : V) (T : Finset V) :=
    (good G c label B (s \ T)).image (fill u T)
  let bad := (G.neighborFinset v).biUnion fun u => (erased u).biUnion (recovered u)
  have hChoices : 2 * k * (good G c label B s).card ≤ choices.card := by
    simp only [choices, card_sigma]
    calc
      _ = ∑ _p ∈ good G c label B s, 2 * k := by rw [sum_const_nat (fun _ _ => rfl), mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => hReserve p hp
  have hInject : Set.InjOn paint (choices : Set (Σ _ : V → Option C, C)) := by
    rintro ⟨p, a⟩ hp ⟨q, b⟩ hq heq
    have hp' := (mem_good G).mp (mem_sigma.mp (mem_coe.mp hp)).1
    have hq' := (mem_good G).mp (mem_sigma.mp (mem_coe.mp hq)).1
    have hab : a = b := by
      have h := congrFun heq v
      simpa [paint] using h
    have hpq : p = q := by
      funext x
      by_cases hx : x = v
      · subst x
        exact (hp'.2.1 v hv).trans (hq'.2.1 v hv).symm
      · simpa [paint, Function.update_of_ne hx] using congrFun heq x
    subst q
    subst b
    rfl
  have hCover : choices.image paint ⊆ good G c label B (insert v s) ∪ bad := by
    intro r hr
    obtain ⟨⟨p, a⟩, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨hpGood, ha⟩ : p ∈ good G c label B s ∧ a ∈ available G p v := mem_sigma.mp hp
    obtain ⟨hpOn, hpOff, hpProper, hpBound⟩ := (mem_good G).mp hpGood
    let q := paint ⟨p, a⟩
    change q ∈ good G c label B (insert v s) ∪ bad
    have hqv : q v = some a := by simp [q, paint]
    have hqx {x : V} (hx : x ≠ v) : q x = p x := by
      simp [q, paint, Function.update_of_ne hx]
    have hqOn (x : V) (hx : x ∈ insert v s) : q x ≠ none := by
      by_cases hxv : x = v
      · subst x
        simp [hqv]
      · rw [hqx hxv]
        exact hpOn x ((mem_insert.mp hx).resolve_left hxv)
    have hqOff (x : V) (hx : x ∉ insert v s) : q x = c x :=
      (hqx (fun h => hx (mem_insert.mpr (Or.inl h)))).trans
        (hpOff x (fun h => hx (mem_insert_of_mem h)))
    have hqProper : Proper G q := by
      intro x y b hxy hxb hyb
      by_cases hx : x = v
      · subst x
        have hab : a = b := Option.some.inj (hqv.symm.trans hxb)
        exact (mem_available G).mp ha y hxy ((hqx hxy.ne.symm).symm.trans (hyb.trans (congrArg some hab.symm)))
      · by_cases hy : y = v
        · subst y
          have hab : a = b := Option.some.inj (hqv.symm.trans hyb)
          exact (mem_available G).mp ha x hxy.symm ((hqx hx).symm.trans (hxb.trans (congrArg some hab.symm)))
        · exact hpProper x y b hxy ((hqx hx).symm.trans hxb) ((hqx hy).symm.trans hyb)
    by_cases hqBound : ∀ u, (hits G c label q u).card ≤ B
    · exact mem_union.mpr (Or.inl ((mem_good G).mpr ⟨hqOn, hqOff, hqProper, hqBound⟩))
    · obtain ⟨u, hu⟩ := not_forall.mp hqBound
      have hOld {x : V} (hx : x ≠ v) (hHit : x ∈ hits G c label q u) :
          x ∈ hits G c label p u := by
        obtain ⟨hux, hxNone, hxHit⟩ := (mem_hits G).mp hHit
        exact (mem_hits G).mpr ⟨hux, hxNone, (hqx hx).symm.trans hxHit⟩
      have hvHit : v ∈ hits G c label q u := by
        by_contra h
        apply hu
        exact (card_le_card (fun x hx => hOld (fun he => h (he ▸ hx)) hx)).trans (hpBound u)
      obtain ⟨huv, _, hvColor⟩ := (mem_hits G).mp hvHit
      have hSub : hits G c label q u ⊆ insert v (hits G c label p u) := by
        intro x hx
        by_cases hxv : x = v
        · exact mem_insert.mpr (Or.inl hxv)
        · exact mem_insert_of_mem (hOld hxv hx)
      have hEnough : B ≤ (hits G c label p u).card := by
        have hle := (card_le_card hSub).trans (card_insert_le v _)
        omega
      obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq hEnough
      have hT' : T ⊆ G.neighborFinset u ∩ s := by
        intro x hx
        obtain ⟨hux, hxNone, hxColor⟩ := (mem_hits G).mp (hT hx)
        refine mem_inter.mpr ⟨(G.mem_neighborFinset u x).mpr hux, ?_⟩
        by_contra hxs
        rw [hpOff x hxs, hxNone] at hxColor
        contradiction
      have hTs : T ⊆ s := hT'.trans inter_subset_right
      let p' (x : V) := if x ∈ T then c x else p x
      apply mem_union.mpr
      right
      refine mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm, ?_⟩
      refine mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT', hCard⟩, ?_⟩
      refine mem_image.mpr ⟨p', restrict_good G hpGood (fun x hx => hs x (hTs hx)), ?_⟩
      funext x
      by_cases hxv : x = v
      · subst x
        simpa [fill] using hvColor.symm
      · by_cases hxT : x ∈ T
        · have hxColor := ((mem_hits G).mp (hT hxT)).2.2
          simp [fill, hxT, hqx hxv, hxColor]
        · simp [fill, p', hxv, hxT, hqx hxv]
  have hRecovered (u : V) (T : Finset V) (hT : T ∈ erased u) :
      k ^ B * (recovered u T).card ≤ (good G c label B s).card := by
    obtain ⟨hSub, hCard⟩ := mem_powersetCard.mp hT
    exact (Nat.mul_le_mul_left _ card_image_le).trans (hSmaller T (hSub.trans inter_subset_right) hCard)
  have hErased (u : V) : (erased u).card ≤ d.choose B := by
    simp only [erased, card_powersetCard]
    exact Nat.choose_le_choose _ ((card_le_card inter_subset_left).trans (hdegree u))
  have hInner (u : V) :
      k ^ B * ((erased u).biUnion (recovered u)).card ≤
        d.choose B * (good G c label B s).card := by
    calc
      _ ≤ k ^ B * ∑ T ∈ erased u, (recovered u T).card :=
        Nat.mul_le_mul_left _ (card_biUnion_le)
      _ = ∑ T ∈ erased u, k ^ B * (recovered u T).card := by rw [mul_sum]
      _ ≤ ∑ _T ∈ erased u, (good G c label B s).card :=
        sum_le_sum fun T hT => hRecovered u T hT
      _ ≤ _ := by
        rw [sum_const_nat (fun _ _ => rfl)]
        exact Nat.mul_le_mul_right _ (hErased u)
  have hBadMul : k ^ B * bad.card ≤ (d * d.choose B) * (good G c label B s).card := by
    calc
      _ ≤ k ^ B * ∑ u ∈ G.neighborFinset v, ((erased u).biUnion (recovered u)).card :=
        Nat.mul_le_mul_left _ (card_biUnion_le)
      _ = ∑ u ∈ G.neighborFinset v, k ^ B * ((erased u).biUnion (recovered u)).card := by
        rw [mul_sum]
      _ ≤ ∑ _u ∈ G.neighborFinset v, d.choose B * (good G c label B s).card :=
        sum_le_sum fun u _ => hInner u
      _ ≤ _ := by
        rw [sum_const_nat (fun _ _ => rfl), ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hdegree v))
  by_cases hk : k = 0
  · simp [hk]
  have hBad : bad.card ≤ k * (good G c label B s).card := by
    refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (Nat.pos_of_ne_zero hk) B)
    calc
      _ ≤ (d * d.choose B) * (good G c label B s).card := hBadMul
      _ ≤ k ^ (B + 1) * (good G c label B s).card := Nat.mul_le_mul_right _ hcount
      _ = _ := by rw [pow_succ, mul_assoc]
  have hUpper : choices.card ≤ (good G c label B (insert v s)).card + bad.card := by
    rw [← card_image_of_injOn hInject]
    exact (card_le_card hCover).trans (card_union_le _ _)
  rw [mul_assoc] at hChoices
  omega

private theorem exists_full (c : V → Option C) (label : V → V → C)
    (B d k : ℕ) (hk : 0 < k) (hdegree : ∀ u, (G.neighborFinset u).card ≤ d)
    (hcount : d * d.choose B ≤ k ^ (B + 1)) (hc : Proper G c)
    (hReserve : ∀ p : V → Option C, (∀ v a, c v = some a → p v = some a) →
      ∀ v, p v = none → 2 * k ≤ (available G p v).card) :
    ∃ p : V → Option C, (∀ v a, c v = some a → p v = some a) ∧ Proper G p ∧
      (∀ u, (hits G c label p u).card ≤ B) ∧ ∀ v, p v ≠ none := by
  classical
  let active : Finset V := univ.filter fun v => c v = none
  have hActive (v : V) : v ∈ active ↔ c v = none := by simp [active]
  let count (s : Finset V) := (good G c label B s).card
  have hExt {s : Finset V} (hs : s ⊆ active) {p : V → Option C}
      (hp : p ∈ good G c label B s) : ∀ v a, c v = some a → p v = some a := by
    intro v a hva
    have hv : v ∉ s := by
      intro h
      have hn := (hActive v).mp (hs h)
      rw [hva] at hn
      contradiction
    exact (((mem_good G).mp hp).2.1 v hv).trans hva
  have hGrow (t : Finset V) : t ⊆ active → ∀ v ∈ t, k * count (t.erase v) ≤ count t := by
    induction t using Finset.strongInduction with
    | H t ih =>
      intro ht v hv
      let s := t.erase v
      have hst : s ⊂ t := erase_ssubset hv
      have hs : s ⊆ active := hst.subset.trans ht
      have hInsert : insert v s = t := insert_erase hv
      change k * count s ≤ count t
      rw [← hInsert]
      apply count_step G c label B d k hdegree hcount (notMem_erase _ _)
        (fun x hx => (hActive x).mp (hs hx))
      · intro p hp
        exact hReserve p (hExt hs hp) v
          ((((mem_good G).mp hp).2.1 v (notMem_erase _ _)).trans ((hActive v).mp (ht hv)))
      · intro T hT hCard
        have h := growth_sdiff count k hT fun r hr =>
          ih r (lt_of_le_of_lt hr hst) (hr.trans hs)
        rw [hCard] at h
        exact h
  have hcGood : c ∈ good G c label B ∅ := by
    apply (mem_good G).mpr
    refine ⟨by simp, by simp, hc, fun u => ?_⟩
    have he : hits G c label c u = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_, hn, he⟩ := (mem_hits G).mp hv
      rw [hn] at he
      contradiction
    simp [he]
  have hBase : 0 < count ∅ := card_pos.mpr ⟨c, hcGood⟩
  have hAll : k ^ active.card * count ∅ ≤ count active := by
    simpa using growth_sdiff count k (s := active) (T := active) Subset.rfl hGrow
  have hPos : 0 < count active := (Nat.mul_pos (pow_pos hk _) hBase).trans_le hAll
  obtain ⟨p, hp⟩ := card_pos.mp hPos
  obtain ⟨hOn, hOff, hpProper, hpBound⟩ := (mem_good G).mp hp
  refine ⟨p, hExt Subset.rfl hp, hpProper, hpBound, fun v => ?_⟩
  by_cases hv : v ∈ active
  · exact hOn v hv
  · rw [hOff v hv]
    exact fun hn => hv ((hActive v).mpr hn)

end

end OMA.BoundedRejectExtension

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2_H2_R1.H2 := by
  classical
  obtain ⟨B, hB⟩ := OMA.BoundedRejectExtension.cap_exists
  refine ⟨4096, B, ?_⟩
  intro V _ _ G _ d hd hReg e _ c hc hReserve
  let label (u v : V) : Fin (d + 1) :=
    if h : G.Adj u v then e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩ else 0
  let k := d / 2048
  have hk : 0 < k := by dsimp [k]; omega
  have hdegree (v : V) : (G.neighborFinset v).card ≤ d := by
    rw [G.card_neighborFinset_eq_degree, hReg.degree_eq]
  obtain ⟨p, hExt, hp, hBound, hFull⟩ :=
    OMA.BoundedRejectExtension.exists_full G c label B d k hk hdegree (hB d hd) hc (by
      intro p hp v hv
      rw [OMA.BoundedRejectExtension.available_card]
      exact (show 2 * k ≤ d / 1024 by dsimp [k]; omega).trans (hReserve p hp v hv))
  refine ⟨p, hExt, hp, fun u => ?_, fun v hv => (hFull v hv).elim⟩
  let incoming (q : V → Option (Fin (d + 1))) : Set V :=
    {v | ∃ h : G.Adj u v, q v = some (e ⟨s(u, v), (G.mem_edgeSet).mpr h⟩)}
  let new := OMA.BoundedRejectExtension.hits G c label p u
  change (incoming p).ncard ≤ (incoming c).ncard + B
  have hSub : incoming p ⊆ incoming c ∪ (new : Set V) := by
    rintro v ⟨huv, hColor⟩
    cases hv : c v with
    | none =>
      apply Or.inr
      exact Finset.mem_coe.mpr ((OMA.BoundedRejectExtension.mem_hits G).mpr
        ⟨huv, hv, by simpa [label, huv] using hColor⟩)
    | some a => exact Or.inl ⟨huv, hv.trans ((hExt v a hv).symm.trans hColor)⟩
  calc
    (incoming p).ncard ≤ (incoming c ∪ (new : Set V)).ncard := Set.ncard_le_ncard hSub
    _ ≤ (incoming c).ncard + (new : Set V).ncard := Set.ncard_union_le _ _
    _ ≤ _ := by rw [Set.ncard_coe_finset]; exact Nat.add_le_add_left (hBound u) _

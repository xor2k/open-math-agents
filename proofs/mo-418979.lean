import OMAStatements.S_mo_418979
open ZFSet Cardinal Ordinal Order

namespace Scott

lemma omegaSub {X : ZFSet.{0}} (hz : ∅ ∈ X)
    (hs : ∀ x ∈ X, insert x x ∈ X) : ZFSet.omega ⊆ X := by
  intro x hx
  rw [← ZFSet.mk_out x] at hx ⊢
  obtain ⟨n, hn⟩ := ZFSet.mk_mem_iff.mp hx
  have he : ZFSet.mk x.out = ZFSet.mk (PSet.ofNat n.down) := Quotient.sound hn
  rw [he]
  generalize n.down = k
  induction k with
  | zero => exact hz
  | succ k ih => exact hs _ ih

def Repl (M : Set ZFSet.{0}) :=
  ∀ A ∈ M, ∀ F : ZFSet.{0} → ZFSet.{0}, (∀ x ∈ A, F x ∈ M) →
    ∃ Y ∈ M, ∀ y, y ∈ Y ↔ ∃ x ∈ A, F x = y

lemma choiceGraph {M : Set ZFSet.{0}}
    (tr : ∀ x ∈ M, ∀ y, y ∈ x → y ∈ M)
    (pa : ∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet) ∈ M)
    (rep : Repl M) (A : ZFSet) (ha : A ∈ M) (hne : ∀ x ∈ A, x.Nonempty) :
    ∃ G ∈ M, ∀ x ∈ A, ∃ y ∈ x, ZFSet.pair x y ∈ G ∧
      ∀ z, ZFSet.pair x z ∈ G → z = y := by
  classical
  let f (x : ZFSet.{0}) := if h : x ∈ A then Classical.choose (hne x h) else ∅
  have hf (x) (hx : x ∈ A) : f x ∈ x := by
    simp only [f, dif_pos hx]
    exact Classical.choose_spec (hne x hx)
  obtain ⟨G, hg, ht⟩ := rep A ha (fun x => pair x (f x)) (by
    intro x hx
    have hm := tr A ha x hx
    have hh := pa x hm x hm
    rw [show ({x,x} : ZFSet) = {x} by ext; simp] at hh
    exact pa _ hh _ (pa x hm _ (tr x hm _ (hf x hx))))
  refine ⟨G, hg, fun x hx => ⟨f x, hf x hx, (ht _).2 ⟨x,hx,rfl⟩, ?_⟩⟩
  intro z hz
  obtain ⟨u, _, hu⟩ := (ht _).1 hz
  obtain ⟨rfl, e⟩ := pair_injective hu
  exact e.symm

lemma reflectLevels (β : Ordinal.{0}) (S : Finset ZFSet.{0})
    (f : ℕ → ZFSet.{0} → ZFSet.{0}) (g : ℕ → ZFSet.{0} → ZFSet.{0} → ZFSet.{0}) :
    ∃ α : Ordinal.{0}, β ≤ α ∧
      (∀ x ∈ S, x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, f n x ∈ V_ α) ∧
      (∀ n, ∀ x ∈ V_ α, ∀ y ∈ V_ α, g n x y ∈ V_ α) := by
  let step (o : Ordinal.{0}) := max o (max
    (⨆ i : ℕ × ↥(V_ o), succ (rank (f i.1 i.2)))
    (⨆ i : ℕ × ↥(V_ o) × ↥(V_ o), succ (rank (g i.1 i.2.1 i.2.2))))
  let a : ℕ → Ordinal.{0} := Nat.rec (max β (⨆ x : ↥S, succ (rank x.val)))
    (fun _ o => step o)
  have hm : Monotone a := monotone_nat_of_le_succ (fun i => le_max_left (a i) _)
  have hs (i) : step (a i) ≤ ⨆ j, a j := Ordinal.le_iSup a (i+1)
  simp only [mem_vonNeumann]
  refine ⟨⨆ j, a j, le_trans (le_max_left _ _) (Ordinal.le_iSup a 0), ?_, ?_, ?_⟩
  · intro x hx
    apply succ_le_iff.mp
    exact (Ordinal.le_iSup (fun x : ↥S => succ (rank x.val)) ⟨x,hx⟩).trans
      ((le_max_right _ _).trans (Ordinal.le_iSup a 0))
  · intro n x hx
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
    apply succ_le_iff.mp
    exact (Ordinal.le_iSup (fun p : ℕ × ↥(V_ (a i)) => succ (rank (f p.1 p.2)))
      (n, ⟨x, mem_vonNeumann.mpr hi⟩)).trans
        ((le_max_left _ _).trans ((le_max_right _ _).trans (hs i)))
  · intro n x hx y hy
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hy
    let k := max i j
    apply succ_le_iff.mp
    exact (Ordinal.le_iSup (fun p : ℕ × ↥(V_ (a k)) × ↥(V_ (a k)) =>
      succ (rank (g p.1 p.2.1 p.2.2)))
      (n, ⟨x, mem_vonNeumann.mpr (hi.trans_le (hm (le_max_left i j)))⟩,
        ⟨y, mem_vonNeumann.mpr (hj.trans_le (hm (le_max_right i j)))⟩)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (hs k)))

lemma smallCard {α : Ordinal.{0}} (rep : Repl {x | x ∈ V_ α})
    {a : ZFSet} (ha : a ∈ V_ α) : a.card < α.cof := by
  classical
  by_contra! h
  obtain ⟨s, hs, he⟩ := Order.exists_cof_eq α.ToType
  rw [Ordinal.cof_toType] at he
  obtain ⟨e⟩ : Nonempty (↥s ↪ ↥a) := Cardinal.lift_mk_le'.mp (by
    rw [he, cardinalMk_coe_sort]
    simpa using (Cardinal.lift_le.{1,0}.mpr h))
  let u : ↥s ↪ ZFSet.{0} := e.trans (Function.Embedding.subtype _)
  let b (i : ↥s) := Ordinal.ToType.mk.symm i.val
  let F := Function.extend u (fun i => V_ (b i).val) (fun _ => a)
  have hf (x) : F x ∈ V_ α := by
    by_cases hx : ∃ i, u i = x
    · obtain ⟨i,rfl⟩ := hx
      unfold F
      rw [u.injective.extend_apply]
      exact vonNeumann_mem_of_lt (b i).property
    · simpa [F, Function.extend, hx] using ha
  obtain ⟨Y, hy, ht⟩ := rep a ha F (fun x _ => hf x)
  obtain ⟨j,hj,hge⟩ := hs (Ordinal.ToType.mk ⟨Y.rank, mem_vonNeumann.mp hy⟩)
  let i : ↥s := ⟨j,hj⟩
  have hle : Y.rank ≤ (b i).val := by
    have := Ordinal.ToType.mk.symm.monotone hge
    rw [OrderIso.symm_apply_apply] at this
    exact this
  have hm : V_ (b i).val ∈ Y := (ht _).mpr ⟨u i, (e i).property,
    u.injective.extend_apply _ _ i⟩
  exact hle.not_gt (by simpa only [rank_vonNeumann] using rank_lt_of_mem hm)

lemma inaccessible (α : Ordinal.{0}) (hw : ω < α) :
    (((∀ x ∈ V_ α, powerset x ∈ V_ α) ∧ Repl {x | x ∈ V_ α}) ↔
      ∃ κ : Cardinal.{0}, ℵ₀ < κ ∧ κ.IsRegular ∧ κ.IsStrongLimit ∧ α = κ.ord) := by
  constructor
  · rintro ⟨hp,hr⟩
    have he : α = α.cof.ord := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (ord_le.mpr (cof_le_card α))
      have ht := smallCard hr (vonNeumann_mem_of_lt h)
      rw [card_vonNeumann] at ht
      exact ht.not_ge (le_preBeth_ord _)
    have hω : ℵ₀ < α.cof := ord_lt_ord.mp (by rw [ord_aleph0, ← he]; exact hw)
    refine ⟨α.cof, hω, ⟨hω.le, by rw [← he]⟩, ⟨(aleph0_pos.trans hω).ne', ?_⟩, he⟩
    intro c hc
    have h : c.ord < α := (ord_lt_ord.mpr hc).trans_eq he.symm
    have ht := smallCard hr (hp _ (vonNeumann_mem_of_lt h))
    rw [card_powerset, card_vonNeumann] at ht
    exact (Cardinal.power_le_power_left (two_ne_zero : (2 : Cardinal.{0}) ≠ 0)
      (le_preBeth_ord c)).trans_lt ht
  · rintro ⟨κ, hω, hr, hl, rfl⟩
    have hi : κ.IsInaccessible := ⟨hω, hr.le_cof_ord, hl.isStrongPrelimit⟩
    have hs := isSuccLimit_ord hω.le
    constructor
    · intro x hx
      rw [mem_vonNeumann, rank_powerset]
      exact hs.succ_lt (mem_vonNeumann.mp hx)
    intro a ha F hf
    obtain ⟨b,hb,hab⟩ := mem_vonNeumann'.mp ha
    have hc : a.card < κ := by
      apply lt_of_le_of_lt (card_mono hab)
      rw [card_vonNeumann]
      exact (preBeth_strictMono hb).trans_eq hi.preBeth_ord
    let r (x : ↥a) := succ (rank (F x))
    have ht : (⨆ x, r x) < κ.ord := by
      apply Ordinal.lift_iSup_lt_of_lt_cof
      · rw [← Ordinal.lift_cof, hr.cof_ord, cardinalMk_coe_sort,
          Cardinal.lift_lift, Cardinal.lift_lt]
        exact hc
      · exact fun x => hs.succ_lt (mem_vonNeumann.mp (hf _ x.property))
    refine ⟨ZFSet.range (fun x : ↥a => F x), ?_, ?_⟩
    · change ZFSet.range _ ∈ V_ κ.ord
      apply mem_vonNeumann'.mpr
      refine ⟨_, ht, ?_⟩
      intro y hy
      obtain ⟨x,rfl⟩ := mem_range.mp hy
      exact mem_vonNeumann.mpr (succ_le_iff.mp (Ordinal.le_iSup r x))
    · intro y
      rw [mem_range]
      exact ⟨fun ⟨x,h⟩ => ⟨x,x.property,h⟩, fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩

end Scott

open Scott

theorem OMA.solution : type_of% @OMA.S_mo_418979.main := by
  classical
  refine ⟨?_, reflectLevels, inaccessible⟩
  intro M tr sp fin ind img
  have down {X Y : ZFSet.{0}} (hx : X ∈ M) (hy : Y ⊆ X) : Y ∈ M := by
    have he : X.sep (fun z => z ∈ Y) = Y := by
      apply ZFSet.ext
      intro z
      rw [mem_sep]
      exact ⟨And.right, fun h => ⟨hy h,h⟩⟩
    exact he ▸ sp X hx (fun z => z ∈ Y)
  have pa : ∀ a ∈ M, ∀ b ∈ M, ({a,b} : ZFSet) ∈ M := by
    intro a ha b hb
    obtain ⟨o,ho,ht⟩ := fin {a,b} (by simp [ha,hb])
    apply down ho
    intro z hz
    apply ht
    simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton] using hz
  have rep : Repl M := by
    intro A ha F hf
    obtain ⟨o,ho,ht⟩ := img A ha F hf
    refine ⟨_, sp _ ho (fun y => ∃ x ∈ A, F x = y), fun y => ?_⟩
    rw [mem_sep]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,rfl⟩ := h
    exact ht x hx
  obtain ⟨o,ho,hz,hs⟩ := ind
  refine ⟨tr _ ho _ hz, pa, ?_, ?_, down ho (omegaSub hz hs), rep, choiceGraph tr pa rep⟩
  · intro A ha
    obtain ⟨b,hb,ht⟩ := fin {A} (by simp [ha])
    apply down hb
    intro x hx
    obtain ⟨z,hz',hx'⟩ := mem_sUnion.mp hx
    exact mem_vonNeumann.mpr ((rank_lt_of_mem hx').trans ((rank_lt_of_mem hz').trans
      (mem_vonNeumann.mp (ht A (by simp)))))
  · intro A ha
    obtain ⟨b,hb,ht⟩ := fin {A} (by simp [ha])
    apply down hb
    intro x hx
    exact mem_vonNeumann.mpr ((rank_mono (mem_powerset.mp hx)).trans_lt
      (mem_vonNeumann.mp (ht A (by simp))))

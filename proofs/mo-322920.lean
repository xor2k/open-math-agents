import OMAStatements.S_mo_322920

open OMA.S_mo_322920 ZFSet Ordinal

universe u

namespace Aux322920

def imp (p q : Fm) : Fm := .neg (.and p (.neg q))
def ex (i : ℕ) (p : Fm) : Fm := .neg (.all i (.neg p))

theorem sat_imp (A : Set ZFSet.{u}) (p q : Fm) (v : ℕ → ZFSet.{u}) :
    Sat A (imp p q) v ↔ (Sat A p v → Sat A q v) := by
  show ¬ (Sat A p v ∧ ¬ Sat A q v) ↔ _
  tauto

theorem sat_ex (A : Set ZFSet.{u}) (i : ℕ) (p : Fm) (v : ℕ → ZFSet.{u}) :
    Sat A (ex i p) v ↔ ∃ z ∈ A, Sat A p (Function.update v i z) := by
  show ¬ (∀ z ∈ A, ¬ Sat A p (Function.update v i z)) ↔ _
  push Not
  rfl

/-- w is nonempty without elements that are maximal for membership. -/
def Lim (A : Set ZFSet.{u}) (w : ZFSet.{u}) : Prop :=
  (∃ a ∈ A, a ∈ w) ∧ ∀ a ∈ A, a ∈ w → ∃ b ∈ A, b ∈ w ∧ a ∈ b

def limF (i : ℕ) : Fm :=
  .and (ex 5 (.mem 5 i)) (.all 5 (imp (.mem 5 i) (ex 6 (.and (.mem 6 i) (.mem 5 6)))))

theorem sat_lim (A : Set ZFSet.{u}) (i : ℕ) (hi : i < 5) (v : ℕ → ZFSet.{u}) :
    Sat A (limF i) v ↔ Lim A (v i) := by
  have h5 : i ≠ 5 := by omega
  have h6 : i ≠ 6 := by omega
  simp only [limF, Sat, sat_ex, sat_imp, Lim, Function.update_apply, h5, h6, if_false, if_true,
    show (5 : ℕ) ≠ 6 by decide]

def chi : Fm :=
  ex 1 (.and (.all 2 (.all 3 (imp (.mem 3 2) (.mem 3 1))))
    (.and (limF 1) (.all 4 (imp (.mem 4 1) (.neg (limF 4))))))

theorem sat_chi (A : Set ZFSet.{u}) (v : ℕ → ZFSet.{u}) : Sat A chi v ↔
    ∃ w ∈ A, (∀ x ∈ A, ∀ a ∈ A, a ∈ x → a ∈ w) ∧ Lim A w ∧ ∀ z ∈ A, z ∈ w → ¬ Lim A z := by
  unfold chi
  rw [sat_ex]
  refine exists_congr fun w => and_congr_right fun _ => and_congr ?_ (and_congr ?_ ?_)
  · simp only [Sat, sat_imp, Function.update_apply, if_true, show (3 : ℕ) ≠ 2 by decide,
      show (2 : ℕ) ≠ 3 by decide, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, if_false]
  · rw [sat_lim A 1 (by decide)]
    simp
  · refine forall_congr' fun z => forall_congr' fun _ => ?_
    rw [sat_imp]
    refine imp_congr ?_ ?_
    · simp [Sat, Function.update_apply]
    · show ¬ Sat A (limF 4) _ ↔ _
      rw [sat_lim A 4 (by decide)]
      simp

theorem lim_rank {A : Set ZFSet.{u}} {w : ZFSet.{u}} (h : Lim A w) : ω ≤ rank w := by
  have h1 : ∀ n : ℕ, ∃ a ∈ A, a ∈ w ∧ (n : Ordinal.{u}) ≤ rank a := by
    intro n
    induction n with
    | zero =>
      obtain ⟨a, ha, haw⟩ := h.1
      exact ⟨a, ha, haw, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, haw, hn⟩ := ih
      obtain ⟨b, hb, hbw, hab⟩ := h.2 a ha haw
      refine ⟨b, hb, hbw, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt (hn.trans_lt (rank_lt_of_mem hab))
  rw [omega0_le]
  intro n
  obtain ⟨a, -, haw, hn⟩ := h1 n
  exact hn.trans (rank_lt_of_mem haw).le

theorem nat_mem (n : ℕ) : (n : Ordinal.{u}).toZFSet ∈ vonNeumann (ω : Ordinal.{u}) := by
  rw [mem_vonNeumann, rank_toZFSet]
  exact natCast_lt_omega0 n

/-- The sentence chi describes the level omega + 1. -/
theorem chi_iff (C : ZFSet.{u} → Prop) (hC : ∀ x, C x → ∀ y ∈ x, C y)
    (h1 : ∀ a ∈ vonNeumann (ω : Ordinal.{u}), C a) (h2 : C (vonNeumann ω)) (h3 : ∀ o : Ordinal.{u}, C o.toZFSet)
    (l : Ordinal.{u}) (v : ℕ → ZFSet.{u}) :
    Sat {x | x ∈ vonNeumann l ∧ C x} chi v ↔ l = ω + 1 := by
  rw [sat_chi]
  constructor
  · rintro ⟨w, ⟨hw, -⟩, h4, h5, h6⟩
    rw [mem_vonNeumann] at hw
    have h7 : ω < l := (lim_rank h5).trans_lt hw
    rcases (Order.add_one_le_of_lt h7).eq_or_lt with h8 | h8
    · exact h8.symm
    · exfalso
      have hωl : (ω : Ordinal.{u}).toZFSet ∈ vonNeumann l := by rw [mem_vonNeumann, rank_toZFSet]; exact h7
      have hω : (ω : Ordinal.{u}).toZFSet ∈ w :=
        h4 (ω + 1 : Ordinal.{u}).toZFSet ⟨by rw [mem_vonNeumann, rank_toZFSet]; exact h8, h3 _⟩
          _ ⟨hωl, h3 _⟩ (toZFSet_mem_toZFSet_iff.2 (Order.lt_add_one_iff.2 le_rfl))
      have hn : ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ vonNeumann l := fun n => by
        rw [mem_vonNeumann, rank_toZFSet]; exact (natCast_lt_omega0 n).trans h7
      refine h6 _ ⟨hωl, h3 _⟩ hω ⟨⟨_, ⟨hn 0, h3 _⟩, toZFSet_mem_toZFSet_iff.2 (natCast_lt_omega0 0)⟩, ?_⟩
      rintro a - ha
      obtain ⟨o, ho, rfl⟩ := mem_toZFSet_iff.1 ha
      obtain ⟨n, rfl⟩ := lt_omega0.1 ho
      exact ⟨_, ⟨hn (n + 1), h3 _⟩, toZFSet_mem_toZFSet_iff.2 (natCast_lt_omega0 _),
        toZFSet_mem_toZFSet_iff.2 (Nat.cast_lt.2 (Nat.lt_succ_self n))⟩
  · rintro rfl
    have h4 : vonNeumann (ω : Ordinal.{u}) ∈ vonNeumann (ω + 1 : Ordinal.{u}) :=
      vonNeumann_mem_of_lt (Order.lt_add_one_iff.2 le_rfl)
    have h5 : ∀ a ∈ vonNeumann (ω : Ordinal.{u}), a ∈ vonNeumann (ω + 1 : Ordinal.{u}) := fun a ha =>
      isTransitive_vonNeumann _ _ h4 ha
    refine ⟨vonNeumann ω, ⟨h4, h2⟩, ?_, ⟨⟨_, ⟨h5 _ (nat_mem 0), h3 _⟩, nat_mem 0⟩, ?_⟩, ?_⟩
    · rintro x ⟨hx, -⟩ a - ha
      rw [vonNeumann_add_one, mem_powerset] at hx
      exact hx ha
    · rintro a - ha
      have h6 : ({a} : ZFSet.{u}) ∈ vonNeumann (ω : Ordinal.{u}) := by
        rw [mem_vonNeumann] at ha ⊢
        rw [rank_singleton]
        exact isSuccLimit_omega0.succ_lt ha
      exact ⟨{a}, ⟨h5 _ h6, h1 _ h6⟩, h6, mem_singleton.2 rfl⟩
    · intro z _ hz hl
      rw [mem_vonNeumann] at hz
      exact absurd (lim_rank hl) (not_le.2 hz)

theorem fin_level (n : ℕ) : {a : ZFSet.{u} | a ∈ vonNeumann (n : Ordinal.{u})}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : {a : ZFSet.{u} | a ∈ vonNeumann ((n + 1 : ℕ) : Ordinal.{u})} ⊆
        (fun a : ZFSet.{u} => {b | b ∈ a}) ⁻¹' (𝒫 {a : ZFSet.{u} | a ∈ vonNeumann (n : Ordinal.{u})}) := by
      intro a ha
      have ha : a ∈ vonNeumann ((n + 1 : ℕ) : Ordinal.{u}) := ha
      rw [Nat.cast_add, Nat.cast_one, vonNeumann_add_one, mem_powerset] at ha
      exact fun b hb => ha hb
    refine Set.Finite.subset (Set.Finite.preimage ?_ ih.finite_subsets) h1
    intro a _ b _ hab
    ext z
    exact Set.ext_iff.1 hab z

theorem fin_def (i : ℕ) (S : Set ZFSet.{u}) (hS : S.Finite) :
    (∀ b ∈ S, ∃ p : Fm, ∀ v, v i ∈ VV.{u} ω → (Sat (VV ω) p v ↔ v i = b)) →
    ∃ p : Fm, ∀ v, v i ∈ VV.{u} ω → (Sat (VV ω) p v ↔ v i ∈ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨.neg (.eq 0 0), fun v _ => ⟨fun h => (h rfl).elim, fun h => h.elim⟩⟩
  | @insert b S _ _ ih =>
    intro h
    obtain ⟨p, hp⟩ := ih fun c hc => h c (Set.mem_insert_of_mem _ hc)
    obtain ⟨q, hq⟩ := h b (Set.mem_insert _ _)
    refine ⟨.neg (.and (.neg q) (.neg p)), fun v hv => ?_⟩
    show ¬ (¬ Sat _ q v ∧ ¬ Sat _ p v) ↔ _
    rw [hp v hv, hq v hv, Set.mem_insert_iff]
    tauto

theorem hf_def (a : ZFSet.{u}) : a ∈ vonNeumann (ω : Ordinal.{u}) → ∀ i : ℕ,
    ∃ p : Fm, ∀ v, v i ∈ VV.{u} ω → (Sat (VV ω) p v ↔ v i = a) := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro ha i
    have ht : ∀ x ∈ vonNeumann (ω : Ordinal.{u}), ∀ y ∈ x, y ∈ vonNeumann (ω : Ordinal.{u}) :=
      fun x hx y hy => isTransitive_vonNeumann _ _ hx hy
    have h1 := ha
    rw [mem_vonNeumann, lt_omega0] at h1
    obtain ⟨n, hn⟩ := h1
    have h2 : a ⊆ vonNeumann (n : Ordinal.{u}) := subset_vonNeumann.2 hn.le
    obtain ⟨p, hp⟩ := fin_def (i + 1) {z | z ∈ a} ((fin_level n).subset fun z hz => h2 hz)
      fun b hb => ih b hb (ht a ha b hb) (i + 1)
    refine ⟨.all (i + 1) (.and (imp (.mem (i + 1) i) p) (imp p (.mem (i + 1) i))), fun v hv => ?_⟩
    have key : ∀ z ∈ VV.{u} ω, (Sat (VV ω) (.and (imp (.mem (i + 1) i) p) (imp p (.mem (i + 1) i)))
        (Function.update v (i + 1) z) ↔ (z ∈ v i ↔ z ∈ a)) := by
      intro z hz
      show Sat _ (imp _ _) _ ∧ Sat _ (imp _ _) _ ↔ _
      rw [sat_imp, sat_imp, hp _ (by rw [Function.update_self]; exact hz), Function.update_self]
      show (Function.update v (i + 1) z (i + 1) ∈ Function.update v (i + 1) z i → _) ∧
        (_ → Function.update v (i + 1) z (i + 1) ∈ Function.update v (i + 1) z i) ↔ _
      rw [Function.update_self, Function.update_of_ne (by omega)]
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    show (∀ z ∈ VV.{u} ω, Sat _ _ _) ↔ _
    constructor
    · intro h
      ext z
      constructor
      · exact fun hz => ((key z (ht _ hv z hz)).1 (h z (ht _ hv z hz))).1 hz
      · exact fun hz => ((key z (ht a ha z hz)).1 (h z (ht a ha z hz))).2 hz
    · intro h z hz
      rw [key z hz, h]

theorem OD_hf (a : ZFSet.{u}) (ha : a ∈ vonNeumann (ω : Ordinal.{u})) : OD a := by
  obtain ⟨p, hp⟩ := hf_def a ha 0
  exact ⟨ω, p, fun _ => 0, fun _ => omega0_pos, ha, fun z hz => hp _ hz⟩

theorem OD_ord (o : Ordinal.{u}) : OD o.toZFSet := by
  refine ⟨o + 1, .eq 0 1, fun _ => o, fun _ => Order.lt_add_one_iff.2 le_rfl, ?_, fun z _ => Iff.rfl⟩
  show _ ∈ vonNeumann _
  rw [mem_vonNeumann, rank_toZFSet]
  exact Order.lt_add_one_iff.2 le_rfl

theorem OD_Vω : OD (vonNeumann (ω : Ordinal.{u})) := by
  have h4 : vonNeumann (ω : Ordinal.{u}) ∈ vonNeumann (ω + 1 : Ordinal.{u}) :=
    vonNeumann_mem_of_lt (Order.lt_add_one_iff.2 le_rfl)
  refine ⟨ω + 1, .all 1 (.all 2 (imp (.mem 2 1) (.mem 2 0))), fun _ => 0,
    fun _ => omega0_pos.trans (Order.lt_add_one_iff.2 le_rfl), h4, fun z hz => ?_⟩
  have hz' : z ⊆ vonNeumann (ω : Ordinal.{u}) := by
    have : z ∈ vonNeumann (ω + 1 : Ordinal.{u}) := hz
    rwa [vonNeumann_add_one, mem_powerset] at this
  have h1 : ∀ v : ℕ → ZFSet.{u}, Sat (VV (ω + 1)) (.all 1 (.all 2 (imp (.mem 2 1) (.mem 2 0)))) v ↔
      ∀ x ∈ VV.{u} (ω + 1), ∀ a ∈ VV.{u} (ω + 1), a ∈ x → a ∈ v 0 := by
    intro v
    simp only [Sat, sat_imp, Function.update_apply, if_true, show (1 : ℕ) ≠ 2 by decide,
      show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide, if_false]
  rw [h1]
  constructor
  · intro h
    ext a
    exact ⟨fun ha => hz' ha, fun ha => h _ h4 a (isTransitive_vonNeumann _ _ h4 ha) ha⟩
  · rintro rfl x hx a - ha
    have hx : x ∈ vonNeumann (ω + 1 : Ordinal.{u}) := hx
    rw [vonNeumann_add_one, mem_powerset] at hx
    exact hx ha

theorem H_hf (a : ZFSet.{u}) : a ∈ vonNeumann (ω : Ordinal.{u}) → a.Hereditarily OD := by
  induction a using ZFSet.inductionOn with
  | h a ih =>
    intro ha
    exact hereditarily_iff.2 ⟨OD_hf a ha, fun y hy => ih y hy (isTransitive_vonNeumann _ _ ha hy)⟩

theorem H_ord (o : Ordinal.{u}) : o.toZFSet.Hereditarily OD := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    refine hereditarily_iff.2 ⟨OD_ord o, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_toZFSet_iff.1 hy
    exact ih a ha

theorem H_real {y : ZFSet.{u}} (hy : y ∈ ODReal.{u}) : y.Hereditarily OD :=
  hereditarily_iff.2 ⟨hy.2, fun z hz => H_hf z (hy.1 hz)⟩

theorem real_mem {y : ZFSet.{u}} (hy : y ⊆ vonNeumann (ω : Ordinal.{u})) : y ∈ VV.{u} (ω + 1) := by
  show y ∈ vonNeumann _
  rw [vonNeumann_add_one, mem_powerset]
  exact hy

theorem part1 (H : Correct.{u}) (y : ZFSet.{u}) (hy : y ∈ ODReal.{u}) (l : Ordinal.{u}) (c : Fm)
    (hyl : y ∈ VV l) (hc : Sat (VV l) c (fun _ => y)) (hu : ∀ k, Sat (HH k) c (fun _ => y) → k = l) (p : Fm) :
    Sat (VV l) p (fun _ => y) ↔ Sat (HH l) p fun _ => y := by
  have h1 : ∀ p : Fm, Sat (VV l) p (fun _ => y) → Sat (HH l) p fun _ => y := by
    intro p hp
    obtain ⟨k, -, hk1, hk2⟩ := H y hy (.and c p) ⟨l, hyl, hc, hp⟩
    rwa [hu k hk1] at hk2
  refine ⟨h1 p, fun h => ?_⟩
  by_contra hcon
  exact h1 (.neg p) hcon h

theorem part2 (H : Correct.{u}) (y : ZFSet.{u}) (hy : y ∈ ODReal.{u}) (p : Fm) :
    Sat (VV (ω + 1)) p (fun _ => y) ↔ Sat (HH (ω + 1)) p fun _ => y := by
  refine part1 H y hy _ chi (real_mem hy.1) ?_ (fun k hk => ?_) p
  · have h1 := (chi_iff (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial
      (fun _ => trivial) (ω + 1) fun _ => y).2 rfl
    have h2 : {x : ZFSet.{u} | x ∈ vonNeumann (ω + 1) ∧ True} = VV (ω + 1) := by
      ext x; exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    rwa [h2] at h1
  · exact (chi_iff (fun x => x.Hereditarily OD) (fun x hx y hy => hx.mem hy) H_hf
      (hereditarily_iff.2 ⟨OD_Vω, H_hf⟩) H_ord k fun _ => y).1 hk

theorem non_OD (h : ODReal.{u}.Countable) : ∃ z ∈ VV.{u} (ω + 1), ¬ OD z := by
  by_contra hcon
  push Not at hcon
  let f : Set ℕ → ZFSet.{u} := fun A =>
    (vonNeumann (ω : Ordinal.{u})).sep fun z => ∃ n ∈ A, z = (n : Ordinal.{u}).toZFSet
  have hf : Function.Injective f := by
    intro A B hAB
    have h1 : ∀ (A : Set ℕ) (n : ℕ), (n : Ordinal.{u}).toZFSet ∈ f A ↔ n ∈ A := by
      intro A n
      rw [mem_sep]
      constructor
      · rintro ⟨-, m, hm, h2⟩
        rwa [Nat.cast_injective (toZFSet_injective h2)]
      · exact fun hn => ⟨nat_mem n, n, hn, rfl⟩
    ext n
    rw [← h1 A, hAB, h1]
  have h2 : (Set.univ : Set (Set ℕ)).Countable := by
    refine Set.MapsTo.countable_of_injOn (f := f) (t := ODReal.{u}) (fun A _ => ?_) hf.injOn h
    have h3 : f A ⊆ vonNeumann (ω : Ordinal.{u}) := sep_subset
    exact ⟨h3, hcon _ (real_mem h3)⟩
  have h3 : Countable (Set ℕ) := Set.countable_univ_iff.1 h2
  obtain ⟨g, hg⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective g hg

end Aux322920

open Aux322920

theorem OMA.solution : type_of% @OMA.S_mo_322920.main := by
  intro H
  refine ⟨part1 H, part2 H, fun hc y hy q hq => ?_⟩
  obtain ⟨z, hz, hzO⟩ := non_OD hc
  have h1 : Sat (VV (ω + 1)) (.neg (.all 1 q)) fun _ => y := fun h => hzO (hq z hz (h z hz))
  have h2 : ¬ ∀ u ∈ HH (ω + 1), Sat (HH (ω + 1)) q (Function.update (fun _ => y) 1 u) :=
    (part2 H y hy _).1 h1
  push Not at h2
  exact h2

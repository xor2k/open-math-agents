import OMAStatements.S_mo_425894

open OMA.S_mo_425894 Ordinal Cardinal
namespace OMA_Helpers
universe u
noncomputable section
open Classical
variable {κ : Cardinal.{u}} {I C : Set (Points κ)} {a b : Points κ}

def Before (s t : Finset (Points κ)) := ∀ x ∈ s, ∀ y ∈ t, x < y

def front (s : Finset (Points κ)) (k : ℕ) :=
  if h : ∃ t : Finset (Points κ), t ⊆ s ∧ t.card = k ∧ Before t (s \ t)
  then h.choose else ∅

lemma split {s t : Finset (Points κ)} (h : Before s t) :
    front (s ∪ t) s.card = s ∧ (s ∪ t) \ s = t ∧
    (s ∪ t).card = s.card + t.card := by
  have hd : Disjoint s t := Finset.disjoint_left.mpr fun x hx ht => lt_irrefl x (h x hx x ht)
  have e : (s ∪ t) \ s = t := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    grind [Finset.disjoint_left]
  refine ⟨?_, e, Finset.card_union_of_disjoint hd⟩
  have H : ∃ r : Finset (Points κ), r ⊆ s ∪ t ∧ r.card = s.card ∧ Before r ((s ∪ t) \ r) :=
    ⟨s, Finset.subset_union_left, rfl, e.symm ▸ h⟩
  rw [front, dif_pos H]
  obtain ⟨hr, hc, hb⟩ := H.choose_spec
  apply Finset.eq_of_subset_of_card_le _ hc.ge
  intro x hx
  by_contra hn
  have xt := (Finset.mem_union.mp (hr hx)).resolve_left hn
  have sub : s ⊆ H.choose := by
    intro y hy
    by_contra ny
    exact (h y hy x xt).not_ge (hb x hx y (Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ hy, ny⟩)).le
  exact hn ((Finset.eq_of_subset_of_card_le sub hc.le) ▸ hx : x ∈ s)

lemma extra (hi : CofinalBelow I a) (n : ℕ) (s : Finset (Points κ)) (hs : ↑s ⊆ Set.Iio a) :
    ∃ t : Finset (Points κ), ↑t ⊆ I ∧ t.card = n ∧ Before s t := by
  induction n generalizing s with
  | zero => exact ⟨∅, by simp, rfl, by simp [Before]⟩
  | succ n ih =>
    obtain ⟨x,hx,hb⟩ : ∃ x ∈ I, ∀ y ∈ s, y < x := by
      by_cases h : s.Nonempty
      · obtain ⟨x,hx,hb⟩ := hi.2.2 _ (hs (s.max'_mem h))
        exact ⟨x,hx,fun y hy => (s.le_max' y hy).trans_lt hb⟩
      · simpa [Finset.not_nonempty_iff_eq_empty.mp h] using (show ∃ x, x ∈ I from hi.1)
    obtain ⟨t,ht,he,hd⟩ := ih (insert x s) (by simpa using Set.insert_subset (hi.2.1 hx) hs)
    have hh := hd x (Finset.mem_insert_self _ _)
    refine ⟨insert x t, by simpa using Set.insert_subset hx ht, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (hh x h)), he]
    · intro y hy z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb _ hy
      · exact (hb _ hy).trans (hh _ hz)

abbrev Test (κ : Cardinal.{u}) := Finset (Points κ) → ℕ → Ordinal.{u}

def pack (F : Test κ) (s : Finset (Points κ)) : Ordinal.{u} :=
  let d := Nat.unpair s.card
  let v := F (front s d.1) d.2
  if v < κ.ord ∧ ∀ x ∈ s, v < rank x then v else 0

lemma reg (hk : 0 < κ.ord) (F : Test κ) : Regressive κ (pack F) := by
  constructor
  · intro s
    unfold pack
    dsimp
    split
    · exact ‹_ ∧ _›.1
    · exact hk
  · intro s hs x hx
    unfold pack
    dsimp
    split
    · rename_i h
      exact h.2 x hx
    · exact hs x hx

lemma rlt {x y : Points κ} (h : x < y) : rank x < rank y :=
  (typein_lt_typein _).2 h

def Small (s : Finset (Points κ)) (v : Ordinal.{u}) := ∀ x ∈ s, v < rank x

lemma readTest {F : Test κ} (hi : CofinalBelow I a) (hh : Homogeneous (pack F) I)
    {s t : Finset (Points κ)} (hs : ↑s ⊆ I) (ht : ↑t ⊆ I) (ne : s.Nonempty)
    (e : s.card = t.card) (i : ℕ) (bs : Small s (F s i)) (bt : Small t (F t i)) :
    F s i = F t i := by
  have aux (r : Finset (Points κ)) (hr : ↑r ⊆ I) (nr : r.Nonempty) (br : Small r (F r i)) :
      ∃ u : Finset (Points κ), ↑u ⊆ I ∧ u.card = Nat.pair r.card i ∧ pack F u = F r i := by
    obtain ⟨v,hv,cv,hb⟩ := extra hi (Nat.pair r.card i - r.card) r (hr.trans hi.2.1)
    obtain ⟨hf,_,hc⟩ := split hb
    rw [cv, Nat.add_sub_of_le (Nat.left_le_pair _ _)] at hc
    refine ⟨r ∪ v, by simpa using Set.union_subset hr hv, hc, ?_⟩
    obtain ⟨x,hx⟩ := nr
    simp only [pack, hc, Nat.unpair_pair, hf]
    apply if_pos
    refine ⟨(br x hx).trans (typein_lt_self x), fun y hy => ?_⟩
    rcases Finset.mem_union.mp hy with h | h
    · exact br _ h
    · exact (br x hx).trans (rlt (hb _ hx _ h))
  obtain ⟨u,hu,cu,eu⟩ := aux s hs ne bs
  obtain ⟨v,hv,cv,ev⟩ := aux t ht (Finset.card_pos.mp (e ▸ Finset.card_pos.mpr ne)) bt
  exact eu.symm.trans ((hh u v hu hv (by rw [cu,cv,e])).trans ev)

abbrev Family (κ : Cardinal.{u}) := Finset (Points κ) → Test κ

def code (p : Finset (Points κ)) (n : ℕ) (v : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => ↑(n+1)
  | 1 => v
  | 2 => ↑p.toList.length
  | i+3 => if h : i < p.toList.length then rank p.toList[i] else 0

lemma decode {p q : Finset (Points κ)} {n m : ℕ} {v w : Ordinal.{u}}
    (h : code p n v = code q m w) : p = q ∧ n = m ∧ v = w := by
  have hn := congrFun h 0
  have hl := congrFun h 2
  simp only [code, Nat.cast_inj] at hn hl
  refine ⟨?_, by omega, congrFun h 1⟩
  have e : p.toList = q.toList := by
    apply List.ext_getElem hl
    intro i hi hj
    have H := congrFun h (i+3)
    simp only [code, dif_pos hi, dif_pos hj] at H
    exact (typein (α := Points κ) (· < ·)).injective H
  simpa using congrArg List.toFinset e

def Diff (F : Family κ) (s t : Finset (Points κ)) (z : ℕ → Ordinal.{u}) :=
  ∃ p n, Before p s ∧ F s p n ≠ F t p n ∧ z = code p n (F s p n)

def report (F : Family κ) (s t : Finset (Points κ)) : ℕ → Ordinal.{u} :=
  if h : ∃ z, Diff F s t z then h.choose else fun _ => 0

def compareTest (F : Family κ) (u : Finset (Points κ)) :=
  let s := front u (u.card / 2)
  report F s (u \ s)

def High (I : Set (Points κ)) := ∀ x ∈ I, ω < rank x

def Valid (F : Family κ) (I : Set (Points κ)) :=
  ∀ s : Finset (Points κ), ↑s ⊆ I → ∀ p, Before p s → ∀ n, Small s (F s p n)

lemma report_small {F : Family κ} (hv : Valid F I) (hi : High I)
    {s t : Finset (Points κ)} (hs : ↑s ⊆ I) (ne : s.Nonempty) (hb : Before s t) (i : ℕ) :
    Small (s ∪ t) (report F s t i) := by
  have aux : Small s (report F s t i) := by
    intro x hx
    have big := hi x (hs hx)
    have pos := (natCast_lt_omega0 0).trans big
    simp only [Nat.cast_zero] at pos
    unfold report
    split
    · rename_i h
      obtain ⟨p,n,hp,_,he⟩ := h.choose_spec
      rw [he]
      match i with
      | 0 => exact (natCast_lt_omega0 _).trans big
      | 1 => exact hv s hs p hp n x hx
      | 2 => exact (natCast_lt_omega0 _).trans big
      | j+3 =>
        rw [code]
        split
        · exact rlt (hp _ (Finset.mem_toList.mp (List.getElem_mem _)) _ hx)
        · exact pos
    · exact pos
  intro y hy
  rcases Finset.mem_union.mp hy with h | h
  · exact aux y h
  · obtain ⟨x,hx⟩ := ne
    exact (aux x hx).trans (rlt (hb _ hx _ h))

lemma agree {F : Family κ} (hv : Valid F I) (big : High I)
    (hi : CofinalBelow I a) (hh : Homogeneous (pack (compareTest F)) I)
    {s t : Finset (Points κ)} (hs : ↑s ⊆ I) (ht : ↑t ⊆ I)
    (ne : s.Nonempty) (hb : Before s t) (e : s.card = t.card)
    (p : Finset (Points κ)) (hp : Before p s) (n : ℕ) : F s p n = F t p n := by
  obtain ⟨w,hw,cw,bw⟩ := extra hi t.card t (ht.trans hi.2.1)
  have nt := Finset.card_pos.mp (e ▸ Finset.card_pos.mpr ne : 0 < t.card)
  have aux {u v : Finset (Points κ)} (b : Before u v) (c : u.card = v.card) :
      compareTest F (u ∪ v) = report F u v := by
    obtain ⟨hf,hd,hc⟩ := split b
    have d : (u ∪ v).card / 2 = u.card := by omega
    simp only [compareTest,d,hf,hd]
  have eq : report F s t = report F t w := by
    funext i
    rw [← aux hb e, ← aux bw cw.symm]
    apply readTest hi hh (by simpa using Set.union_subset hs ht)
      (by simpa using Set.union_subset ht hw) (ne.mono Finset.subset_union_left)
    · rw [(split hb).2.2,(split bw).2.2,e,cw]
    · rw [aux hb e]
      exact report_small hv big hs ne hb i
    · rw [aux bw cw.symm]
      exact report_small hv big ht nt bw i
  by_contra hn
  have h : ∃ z, Diff F s t z := ⟨_,p,n,hp,hn,rfl⟩
  rw [report, dif_pos h] at eq
  obtain ⟨q,m,_,hd,he⟩ := h.choose_spec
  rw [he, report] at eq
  split at eq
  · rename_i h'
    obtain ⟨r,k,_,_,hr⟩ := h'.choose_spec
    obtain ⟨rfl,rfl,hv'⟩ := decode (eq.trans hr)
    exact hd hv'
  · have hh' := congrFun eq 0
    simp [code] at hh'

variable {f : Finset (Points κ) → Ordinal.{u}}

def inner (f : Finset (Points κ) → Ordinal.{u}) : Family κ :=
  fun s p _ => if High (κ := κ) ↑p then f (p ∪ s) else 0

lemma positive (h : High I) (x) (hx : x ∈ I) : 0 < rank x :=
  by simpa using (natCast_lt_omega0 0).trans (h x hx)

lemma validInner (hf : Regressive κ f) (hi : High I) : Valid (inner f) I := by
  intro s hs p _ n x hx
  unfold inner
  split
  · rename_i h
    exact hf.2 _ (positive (by simpa using
      (show High ((p : Set (Points κ)) ∪ ↑s) from by
        intro y hy
        exact hy.elim (h y) (fun e => hi y (hs e))))) x (Finset.mem_union_right _ hx)
  · exact positive hi x (hs hx)

def Good (C : Set (Points κ)) (P : Test κ) (a : Points κ) :=
  {x | x ∈ C ∧ x < a ∧ ∀ p : Finset (Points κ), ↑p ⊆ Set.Iio x →
    High (κ := κ) ↑p → ∀ n, P (insert x p) n = P p (n+1)}

def Table (C : Set (Points κ)) (f : Finset (Points κ) → Ordinal.{u})
    (a : Points κ) (P : Test κ) :=
  (∀ p n, P p n < rank a) ∧
  (∀ p : Finset (Points κ), ↑p ⊆ C → ↑p ⊆ Set.Iio a → p.Nonempty → P p 0 = f p) ∧
  (∀ y < a, ∃ x ∈ Good C P a, y < x)

lemma table_exists (hf : Regressive κ f) (hc : High C)
    (ha : a ∈ trace (pack (compareTest (inner f))) C) :
    ∃ P, Table C f a P := by
  obtain ⟨I,hI,hi,hh⟩ := ha
  have big : High I := fun x hx => hc x (hI hx)
  obtain ⟨z,hz⟩ := hi.1
  have pos := (positive big z hz).trans (rlt (hi.2.1 hz))
  let R (p : Finset (Points κ)) (n : ℕ) (v : Ordinal.{u}) :=
    v < rank a ∧ ∃ s : Finset (Points κ), ↑s ⊆ I ∧ s.card = n ∧ Before p s ∧ f (p ∪ s) = v
  let P : Test κ := fun p n => if h : ∃ v, R p n v then h.choose else 0
  have valP (p s : Finset (Points κ)) (hp : ↑p ⊆ Set.Iio a) (bg : High (κ := κ) ↑p)
      (hs : ↑s ⊆ I) (hb : Before p s) (ne : (p ∪ s).Nonempty) :
      P p s.card = f (p ∪ s) := by
    obtain ⟨x,hx⟩ := ne
    have hu : High (κ := κ) ↑(p ∪ s) := by
      intro y hy
      exact (Finset.mem_union.mp hy).elim (bg y) (fun e => big y (hs e))
    have xa : x < a := (Finset.mem_union.mp hx).elim (fun h => hp h)
      (fun h => hi.2.1 (hs h))
    have h : ∃ v, R p s.card v :=
      ⟨_,(hf.2 _ (positive hu) x hx).trans (rlt xa),s,hs,rfl,hb,rfl⟩
    simp only [P, dif_pos h]
    obtain ⟨_,t,ht,ct,bt,et⟩ := h.choose_spec
    rw [← et]
    by_cases ns : s.Nonempty
    · obtain ⟨w,hw,cw,bw⟩ := extra hi s.card (s ∪ t)
        (by simpa using (Set.union_subset hs ht).trans hi.2.1)
      have aux (r : Finset (Points κ)) (hr : ↑r ⊆ I) (cr : r.card = s.card)
          (br : Before p r) (sub : r ⊆ s ∪ t) : f (p ∪ r) = f (p ∪ w) := by
        have E := agree (validInner hf big) big hi hh hr hw
          (Finset.card_pos.mp (cr.symm ▸ Finset.card_pos.mpr ns))
          (fun y hy => bw y (sub hy)) (cr.trans cw.symm) p br 0
        simpa only [inner, if_pos bg] using E
      exact (aux t ht ct bt Finset.subset_union_right).trans
        (aux s hs rfl hb Finset.subset_union_left).symm
    · have es := Finset.not_nonempty_iff_eq_empty.mp ns
      simp [es] at ct
      rw [ct,es]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p n
    unfold P
    split
    · rename_i h
      exact h.choose_spec.1
    · exact pos
  · intro p hp hpa ne
    simpa using valP p ∅ hpa (fun x hx => hc x (hp hx)) (by simp)
      (by simp [Before]) (by simpa)
  · intro y hy
    obtain ⟨x,hx,yx⟩ := hi.2.2 y hy
    have xa : x < a := hi.2.1 hx
    refine ⟨x,⟨hI hx,xa,?_⟩,yx⟩
    intro p hp bg n
    have pa : ↑p ⊆ Set.Iio a := fun z hz => lt_trans (hp hz) xa
    have qa : ↑(insert x p) ⊆ Set.Iio a := by
      simpa using Set.insert_subset (Set.mem_Iio.mpr xa) pa
    obtain ⟨s,hs,cs,bs⟩ := extra hi n (insert x p) qa
    have xs := bs x (Finset.mem_insert_self _ _)
    have ci : (insert x s).card = n+1 := by
      rw [Finset.card_insert_of_notMem (fun h => lt_irrefl _ (xs x h)), cs]
    have l := valP (insert x p) s qa (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact big _ hx
      · exact bg _ hz) hs bs (by simp)
    have r := valP p (insert x s) pa bg (by simpa using Set.insert_subset hx hs)
      (by
        intro z hz u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact hp hz
        · exact bs z (Finset.mem_insert_of_mem hz) u hu) (by simp)
    rw [cs] at l
    rw [ci] at r
    rw [l,r,Finset.insert_union,Finset.union_insert]

lemma cut (x : I) : typeLT (I ∩ Set.Iio x.val : Set (Points κ)) = rank x := by
  let e : (I ∩ Set.Iio x.val : Set (Points κ)) ≃o Set.Iio x :=
    { toFun := fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩
      invFun := fun y => ⟨y.val.val,y.val.property,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact (e.toRelIsoLT.ordinalType_congr).trans (type_Iio_lt x)

lemma goodHom {P : Test κ} (ht : Table C f a P) (hc : High C) :
    Homogeneous f (Good C P a) := by
  have aux (s : Finset (Points κ)) (hs : ↑s ⊆ Good C P a) (n : ℕ) :
      P s n = P ∅ (n + s.card) := by
    induction s using Finset.strongInductionOn generalizing n with
    | _ s ih =>
      by_cases h : s.Nonempty
      · let x := s.max' h
        have hx : x ∈ s := s.max'_mem h
        have he : ↑(s.erase x) ⊆ Good C P a := fun y hy => hs (Finset.mem_of_mem_erase hy)
        have ex : ↑(s.erase x) ⊆ Set.Iio x := by
          intro y hy
          obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
          exact lt_of_le_of_ne (s.le_max' y hy) hne
        have e := (hs hx).2.2 _ ex (fun y hy => hc y (he hy).1) n
        rw [Finset.insert_erase hx] at e
        rw [e, ih _ (Finset.erase_ssubset hx) he, Finset.card_erase_of_mem hx]
        have := Finset.card_pos.mpr h
        congr 1
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have val (s : Finset (Points κ)) (hs : ↑s ⊆ Good C P a) (ne : s.Nonempty) :
      f s = P ∅ s.card := by
    rw [← ht.2.1 s (fun _ h => (hs h).1) (fun _ h => (hs h).2.1) ne,aux s hs,zero_add]
  intro s t hs ht' e
  by_cases ne : s.Nonempty
  · rw [val s hs ne, val t ht' (Finset.card_pos.mp (e ▸ Finset.card_pos.mpr ne)),e]
  · have es := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [es] at e
    rw [es, Finset.card_eq_zero.mp e.symm]

lemma shrink {β : Ordinal.{u}} (h : β ≤ typeLT I) :
    ∃ J ⊆ I, typeLT J = β := by
  rcases h.eq_or_lt with h | h
  · exact ⟨I,Set.Subset.rfl,h.symm⟩
  · let x : I := enum (α := I) (· < ·) ⟨β,h⟩
    exact ⟨_,Set.inter_subset_left,(cut x).trans (typein_enum _ _)⟩

def outer (P : Points κ → Test κ) (C : Set (Points κ)) : Family κ :=
  fun s p n => if h : s.Nonempty then
    let x := s.min' h
    if n = 0 then typeLT (Good C (P x) x) else P x p (n-1)
  else 0

lemma outerOne (P : Points κ → Test κ) (C : Set (Points κ)) (x : Points κ)
    (p : Finset (Points κ)) (n : ℕ) :
    outer P C {x} p n = if n = 0 then typeLT (Good C (P x) x) else P x p (n-1) := by
  unfold outer
  rw [dif_pos (Finset.singleton_nonempty x)]
  exact congrArg (fun y => if n = 0 then typeLT (Good C (P y) y) else P y p (n-1))
    (Finset.min'_singleton x)

lemma grow {P Q : Test κ} (hab : a < b) (ht : Table C f b Q)
    (e : ∀ p : Finset (Points κ), ↑p ⊆ Set.Iio a → ∀ n, P p n = Q p n) :
    typeLT (Good C P a) < typeLT (Good C Q b) := by
  obtain ⟨x,hx,ax⟩ := ht.2.2 a hab
  have sub : Good C P a ⊆ Good C Q b ∩ Set.Iio x := by
    rintro y ⟨hy,ya,h⟩
    refine ⟨⟨hy,ya.trans hab,?_⟩,ya.trans ax⟩
    intro p hp bg n
    have pa : ↑p ⊆ Set.Iio a := fun z hz => lt_trans (hp hz) ya
    have ia : ↑(insert y p) ⊆ Set.Iio a := by
      simpa using Set.insert_subset (Set.mem_Iio.mpr ya) pa
    rw [← e _ ia, ← e _ pa,h p hp bg]
  have le := Ordinal.type_mono sub
  rw [cut (⟨x,hx⟩ : Good C Q b)] at le
  exact le.trans_lt (typein_lt_type _ (⟨x,hx⟩ : Good C Q b))

end
end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_425894.main := by
  intro κ hk h β hβ f C hf hc
  have hw : ω < κ.ord := by
    have hκ : ℵ₀ < κ := by simpa using hk.trans_le (Ordinal.cof_le_card _)
    simpa using ord_lt_ord.mpr hκ
  let d := max ω β
  have hd : d < typeLT (Points κ) := (max_lt hw hβ).trans_eq (type_toType _).symm
  let z : Points κ := enum (α := Points κ) (· < ·) ⟨d,hd⟩
  have ez : rank z = d := typein_enum _ _
  let D := C ∩ Set.Ioi z
  have cd : Club D := by
    constructor
    · intro x
      obtain ⟨y,hy,ey⟩ := hc.1 (max x z)
      exact ⟨y,⟨hy,(max_lt_iff.mp ey).2⟩,(max_lt_iff.mp ey).1⟩
    · intro a I hi co
      obtain ⟨x,hx⟩ := co.1
      exact ⟨hc.2 a I (hi.trans Set.inter_subset_left) co,(show z < x from (hi hx).2).trans (co.2.1 hx)⟩
  have big : High D := fun x hx =>
    (le_max_left ω β).trans_lt (ez ▸ rlt (show z < x from hx.2) : d < rank x)
  let T := trace (pack (compareTest (inner f))) D
  have ex (a : Points κ) : ∃ P : Test κ, a ∈ T → Table D f a P := by
    by_cases ha : a ∈ T
    · obtain ⟨P,hP⟩ := table_exists hf big ha
      exact ⟨P,fun _ => hP⟩
    · exact ⟨fun _ _ => 0,fun h => False.elim (ha h)⟩
  choose P hP using ex
  have pos : 0 < κ.ord := (bot_le : (0 : Ordinal) ≤ ω).trans_lt hw
  obtain ⟨u,J,hj,co,hom⟩ := h _ _ D (reg pos (compareTest (inner f)))
    (reg pos (compareTest (outer P D))) cd
  have sub : J ⊆ D := by
    intro x hx
    obtain ⟨I,hi,ci,_⟩ := hj hx
    exact cd.2 x I hi ci
  by_contra hn
  have small (x) (hx : x ∈ J) : typeLT (Good D (P x) x) < β := by
    by_contra! hle
    obtain ⟨K,hK,ek⟩ := shrink hle
    exact hn ⟨K,fun y hy => (hK hy).1.1,
      fun s t hs ht => goodHom (hP x (hj hx)) big s t (hs.trans hK) (ht.trans hK),ek⟩
  have valid : Valid (outer P D) J := by
    intro s hs p _ n x hx
    have ne : s.Nonempty := ⟨x,hx⟩
    unfold outer
    rw [dif_pos ne]
    let y := s.min' ne
    have hy : y ∈ J := hs (s.min'_mem ne)
    have yx : rank y ≤ rank x := (typein (· < ·)).monotone (s.min'_le x hx)
    apply lt_of_lt_of_le _ yx
    dsimp only
    split
    · have dy : d < rank y := ez ▸ rlt (show z < y from (sub hy).2)
      exact (small y hy).trans ((le_max_right ω β).trans_lt dy)
    · exact (hP y (hj hy)).1 _ _
  obtain ⟨a,ha⟩ := co.1
  obtain ⟨b,hb,ab⟩ := co.2.2 _ (co.2.1 ha)
  have eq (p : Finset (Points κ)) (hp : ↑p ⊆ Set.Iio a) (n : ℕ) :
      outer P D {a} p n = outer P D {b} p n :=
    agree valid (fun x hx => big x (sub hx)) co hom
      (by simpa using ha) (by simpa using hb) (Finset.singleton_nonempty a)
      (by simpa [Before]) (by simp) p (by simpa [Before] using (show ∀ x ∈ p, x < a from fun _ h => hp h)) n
  have lt := grow (P := P a) ab (hP b (hj hb)) (by
    intro p hp n
    simpa only [outerOne, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] using eq p hp (n+1))
  apply lt.ne
  simpa only [outerOne, if_true] using eq ∅ (by simp) 0

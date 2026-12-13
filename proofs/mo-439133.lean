import OMAStatements.S_mo_439133
import Mathlib

open OMA.S_mo_439133 Finset
namespace LR

variable {d n m k : ℕ}

def cv (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :=
  ∑ A ∈ S.powerset, f A * g (S \ A)

lemma flipSum (f g : Finset (Fin n) → ℤ) (S : Finset (Fin n)) :
    cv f g S = ∑ A ∈ S.powerset, f (S \ A) * g A := by
  refine sum_nbij' (S \ ·) (S \ ·) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  · intro A h
    rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)]

lemma cv_comm (f g : Finset (Fin n) → ℤ) : cv f g = cv g f := by
  ext S
  rw [flipSum, cv]
  simp [mul_comm]

lemma cv_assoc (f g h : Finset (Fin n) → ℤ) : cv (cv f g) h = cv f (cv g h) := by
  ext S
  have aux (A : Finset (Fin n)) :
      (S \ A).powerset = S.powerset.filter (fun B => B ⊆ S \ A) := by
    ext B
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans sdiff_subset, h⟩, And.right⟩
  rw [flipSum]
  rw [show cv f (cv g h) S = ∑ A ∈ S.powerset, f A * cv g h (S \ A) from rfl]
  simp only [flipSum g h]
  simp only [cv, aux, sum_filter, sum_mul, mul_sum, ite_mul, mul_ite,
    zero_mul, mul_zero, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun A ha => sum_congr rfl fun B hb => ?_
  have eq : (S \ B) \ A = (S \ A) \ B := by ext; simp; tauto
  have iff : A ⊆ S \ B ↔ B ⊆ S \ A := by
    simp only [mem_powerset, subset_iff, mem_sdiff] at ha hb ⊢
    grind
  simp only [eq, iff]

abbrev Char (n : ℕ) := Equiv.Perm (Fin n) → ℤ

def wt (f : Char k) (p : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : ℤ :=
  if h : A.card = k ∧ ∀ x, x ∈ A ↔ p x ∈ A then f (restrictPerm p A h.1 h.2) else 0

lemma whole (f : Char k) (p : Equiv.Perm (Fin n)) (h : k = n) :
    wt f p univ = f ((finCongr h).symm.permCongr p) := by
  subst n
  have hc : #(univ : Finset (Fin k)) = k := by simp
  have hi : ∀ x, x ∈ (univ : Finset (Fin k)) ↔ p x ∈ univ := by simp
  rw [wt, dif_pos ⟨hc, hi⟩]
  congr 1
  let e := (univ : Finset (Fin k)).orderIsoOfFin hc
  have he (i : Fin k) : (e i).val = i := by
    change univ.orderEmbOfFin hc i = i
    simp [orderEmbOfFin_apply, Fin.sort_univ]
  apply Equiv.ext
  intro i
  change e.symm ⟨p (e i).val, mem_univ _⟩ = p i
  apply e.injective
  apply Subtype.ext
  rw [e.apply_symm_apply]
  simp [he]

lemma wt_map {f : Char k} (hf : IsClassFun f)
    {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (i : Fin m ↪ Fin n) (hi : ∀ x, q (i x) = i (p x)) (A : Finset (Fin m)) :
    wt f q (A.map i) = wt f p A := by
  have inv : (∀ x, x ∈ A.map i ↔ q x ∈ A.map i) ↔ (∀ x, x ∈ A ↔ p x ∈ A) := by
    constructor
    · intro h x
      simpa [hi] using h (i x)
    · intro h x
      simp only [mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨p y, (h y).mp hy, (hi y).symm⟩
      · rintro ⟨y, hy, eq⟩
        refine ⟨p.symm y, (h _).mpr (by simpa), q.injective ?_⟩
        rw [hi, p.apply_symm_apply, eq]
  unfold wt
  split_ifs with h h' h'
  · let j : ↥A → ↥(A.map i) := fun x => ⟨i x, mem_map_of_mem i x.property⟩
    have bij : Function.Bijective j := by
      constructor
      · exact fun a b hab => Subtype.ext (i.injective (congrArg Subtype.val hab))
      · intro b
        obtain ⟨a, ha, he⟩ := mem_map.mp b.property
        exact ⟨⟨a, ha⟩, Subtype.ext he⟩
    let a := (A.orderIsoOfFin h'.1).toEquiv
    let b := ((A.map i).orderIsoOfFin h.1).toEquiv
    let e := a.trans ((Equiv.ofBijective j bij).trans b.symm)
    let r := restrictPerm p A h'.1 h'.2
    let s := restrictPerm q (A.map i) h.1 h.2
    have comm (x : Fin k) : e (r x) = s (e x) := by
      apply b.injective
      change b (b.symm (j (a (a.symm _)))) = b (b.symm ((q.subtypePerm _) (b (b.symm (j (a x))))))
      simp only [Equiv.apply_symm_apply]
      exact Subtype.ext (hi (a x)).symm
    have eq : s = e * r * e⁻¹ := by
      apply Equiv.ext
      intro x
      change s x = e (r (e.symm x))
      rw [comm, e.apply_symm_apply]
    exact (congrArg f eq).trans (hf e r)
  · exact False.elim (h' ⟨by simpa using h.1, inv.mp h.2⟩)
  · exact False.elim (h ⟨by simpa using h'.1, inv.mpr h'.2⟩)
  · rfl

lemma cv_map {f : Char k} {g : Char d} (hf : IsClassFun f) (hg : IsClassFun g)
    {p : Equiv.Perm (Fin m)} {q : Equiv.Perm (Fin n)}
    (i : Fin m ↪ Fin n) (hi : ∀ x, q (i x) = i (p x)) (S : Finset (Fin m)) :
    cv (wt f q) (wt g q) (S.map i) = cv (wt f p) (wt g p) S := by
  symm
  apply sum_bij (fun A _ => A.map i)
  · exact fun A ha => mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ha))
  · exact fun _ _ _ _ h => map_injective i h
  · intro B hb
    obtain ⟨A, ha, rfl⟩ := subset_map_iff.mp (mem_powerset.mp hb)
    exact ⟨A, mem_powerset.mpr ha, rfl⟩
  · intro A _
    rw [← Finset.map_sdiff, wt_map hf i hi, wt_map hg i hi]

lemma prod_univ (f : Char k) (g : Char d) (p : Equiv.Perm (Fin (k+d))) :
    indProd f g p = cv (wt f p) (wt g p) univ := by
  rw [cv, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  unfold wt
  split
  next h =>
    have hc : #(Aᶜ) = d := by rw [card_compl, Fintype.card_fin, h.1]; omega
    have hi : ∀ x, x ∈ Aᶜ ↔ p x ∈ Aᶜ := fun x => by simp [h.2 x]
    rw [show univ \ A = Aᶜ from rfl, dif_pos ⟨hc,hi⟩]
  next h => rw [zero_mul]

lemma prod_class {f : Char k} {g : Char d} (hf : IsClassFun f) (hg : IsClassFun g) :
    IsClassFun (indProd f g) := by
  intro e p
  rw [prod_univ, prod_univ]
  have hi (x) : (e * p * e⁻¹) (e x) = e (p x) := by simp
  simpa only [map_univ_equiv] using cv_map hf hg e.toEmbedding hi univ

lemma wt_prod {f : Char k} {g : Char d} (hf : IsClassFun f) (hg : IsClassFun g)
    (p : Equiv.Perm (Fin n)) :
    wt (indProd f g) p = cv (wt f p) (wt g p) := by
  ext S
  rw [wt]
  split
  next h =>
    rw [prod_univ]
    let e := (S.orderIsoOfFin h.1).toEquiv
    let i := (S.orderEmbOfFin h.1).toEmbedding
    have hi (x) : p (i x) = i (restrictPerm p S h.1 h.2 x) := by
      change p (e x).val = (e (e.symm ((p.subtypePerm _) (e x)))).val
      rw [e.apply_symm_apply]
      rfl
    have H := cv_map hf hg i hi univ
    rw [show univ.map i = S from S.map_orderEmbOfFin_univ h.1] at H
    exact H.symm
  next h =>
    symm
    refine sum_eq_zero fun A ha => ?_
    have sub := mem_powerset.mp ha
    unfold wt
    split_ifs with a b <;> try simp
    exfalso
    apply h
    constructor
    · have := card_sdiff_of_subset sub
      have := a.1
      have := b.1
      have := card_le_card sub
      omega
    · intro x
      have u : ∀ y, y ∈ S ↔ y ∈ A ∨ y ∈ S \ A := by
        intro y
        simp only [mem_sdiff]
        have := @sub y
        tauto
      rw [u x, u (p x), a.2, b.2]

lemma tc (k) : IsClassFun (trivChar k) := fun _ _ => rfl

lemma yc (l) : IsClassFun (youngChar l) := by
  induction l with
  | nil => exact tc 0
  | cons a l ih => exact prod_class (tc a) ih

variable (p : Equiv.Perm (Fin n))

def Y (l : List ℕ) := wt (youngChar l) p

lemma ycons (a l) : Y p (a :: l) = cv (wt (trivChar a) p) (Y p l) :=
  wt_prod (tc a) (yc l) p

lemma unit (f : Finset (Fin n) → ℤ) : cv (wt (trivChar 0) p) f = f := by
  ext S
  rw [cv, sum_eq_single_of_mem ∅ (by simp)]
  · simp [wt, trivChar]
  · intro A _ h
    simp [wt, h]

lemma yappend (l r : List ℕ) : Y p (l ++ r) = cv (Y p l) (Y p r) := by
  induction l with
  | nil => exact (unit p _).symm
  | cons a l ih => rw [List.cons_append, ycons, ih, ycons, cv_assoc]

lemma yinsert (a l) : Y p (insertSorted a l) = Y p (a :: l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [insertSorted]
    split
    · rfl
    · rw [ycons, ih, ycons, ycons, ycons, ← cv_assoc, ← cv_assoc, cv_comm (wt (trivChar b) p)]

lemma ynorm (l) : Y p (normPart l) = Y p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [normPart]
    split
    · subst a
      rw [ih, ycons, unit]
    · rw [yinsert, ycons, ih, ycons]

lemma total (f : Char k) (p : Equiv.Perm (Fin n)) :
    wt f p univ = if h : k = n then f ((finCongr h).symm.permCongr p) else 0 := by
  split
  · exact whole _ _ ‹_›
  · simp [wt, Ne.symm ‹k ≠ n›]

lemma prod_comm {f : Char k} {g : Char d} (hf : IsClassFun f) (hg : IsClassFun g)
    (q : Equiv.Perm (Fin (d+k))) :
    indProd f g ((finCongr (Nat.add_comm k d)).symm.permCongr q) = indProd g f q := by
  rw [← whole (indProd f g) q (Nat.add_comm k d), wt_prod hf hg, cv_comm, prod_univ]

lemma prod_assoc {f : Char k} {g : Char d} {h : Char m} (hf : IsClassFun f)
    (hg : IsClassFun g) (hh : IsClassFun h) (q : Equiv.Perm (Fin (k+(d+m)))) :
    indProd (indProd f g) h ((finCongr (Nat.add_assoc k d m)).symm.permCongr q) =
      indProd f (indProd g h) q := by
  rw [← whole (indProd (indProd f g) h) q (Nat.add_assoc k d m), wt_prod (prod_class hf hg) hh, wt_prod hf hg, cv_assoc,
      prod_univ, wt_prod hg hh]

lemma factor (a b : List ℕ) (q : Equiv.Perm (Fin (a++b).sum)) :
    indProd (youngChar a) (youngChar b) ((finCongr List.sum_append).permCongr q) =
      youngChar (a++b) q := by
  have H := congrFun (yappend q a b) univ
  unfold Y at H
  rw [← wt_prod (yc a) (yc b), whole _ _ List.sum_append.symm, whole _ _ rfl] at H
  exact H.symm

lemma ins_sum (a l) : (insertSorted a l).sum = a + l.sum := by
  induction l with
  | nil => simp [insertSorted]
  | cons b l ih =>
    rw [insertSorted]
    split <;> simp [ih, add_left_comm]

lemma norm_sum (l) : (normPart l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [normPart]
    split <;> simp_all [ins_sum]

lemma ins_comm (a b l) :
    insertSorted a (insertSorted b l) = insertSorted b (insertSorted a l) := by
  induction l with
  | nil => simp [insertSorted]; split_ifs <;> grind
  | cons c l ih =>
    by_cases ha : a ≤ c <;> by_cases hb : b ≤ c <;>
      simp [insertSorted, ha, hb, ih] <;> (try split_ifs) <;> grind

lemma norm_perm {l r : List ℕ} (h : l.Perm r) : normPart l = normPart r := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [normPart, ih]
  | swap a b l => simp only [normPart]; split_ifs <;> first | rfl | apply ins_comm
  | trans _ _ ih jh => exact ih.trans jh

lemma parts_sum (b d : ℕ) (l : List ℕ) (h : l ∈ partsLe b d) : l.sum = d := by
  match b, d with
  | _, 0 => simp [partsLe] at h; simp [h]
  | 0, d+1 => simp [partsLe] at h
  | b+1, d+1 =>
    rw [partsLe, List.mem_append] at h
    rcases h with h | h
    · exact parts_sum b (d+1) l h
    · split at h
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
        rw [ins_sum, parts_sum (b+1) (d+1-(b+1)) r hr]
        omega
      · simp at h
termination_by b + d

lemma bound {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  rw [(List.perm_cons_erase ha).sum_eq, List.sum_cons]
  omega

lemma complete (b d : ℕ) (l : List ℕ) (hs : l.sum = d) (hb : ∀ a ∈ l, a ≤ b) :
    normPart l ∈ partsLe b d := by
  match b, d with
  | _, 0 =>
    simp only [partsLe, List.mem_singleton]
    clear hb
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons] at hs
      simp [normPart, show a = 0 by omega, ih (by omega)]
  | 0, d+1 =>
    exfalso
    suffices l.sum = 0 by omega
    exact List.sum_eq_zero (fun a ha => Nat.eq_zero_of_le_zero (hb a ha))
  | b+1, d+1 =>
    rw [partsLe, List.mem_append]
    by_cases h : b+1 ∈ l
    · right
      rw [if_pos (show b+1 ≤ d+1 by rw [← hs]; exact bound h)]
      have hp := List.perm_cons_erase h
      have he := hp.sum_eq
      rw [List.sum_cons] at he
      rw [norm_perm hp, normPart, if_neg (by omega)]
      exact List.mem_map.mpr ⟨_, complete (b+1) (d+1-(b+1)) (l.erase (b+1))
        (by omega) (fun a ha => hb a (List.mem_of_mem_erase ha)), rfl⟩
    · left
      apply complete b (d+1) l hs
      intro a ha
      have := hb a ha
      have : a ≠ b+1 := by rintro rfl; contradiction
      omega
termination_by b + d

lemma degree {l : List ℕ} (h : l ∈ partsOf d) : l.sum = d :=
  parts_sum d d l (List.mem_toFinset.mp h)

lemma norm_mem (l : List ℕ) : normPart l ∈ partsOf l.sum :=
  List.mem_toFinset.mpr (complete _ _ _ rfl (fun _ h => bound h))

lemma eval_eq (f) (p : Equiv.Perm (Fin n)) :
    evalChar n f p = ∑ l ∈ partsOf n, f l * Y p l univ := by
  refine sum_congr rfl fun l h => ?_
  rw [dif_pos (degree h), Y, whole _ _ (degree h)]

lemma wt_eval (f) (S : Finset (Fin n)) :
    wt (evalChar d f) p S = ∑ l ∈ partsOf d, f l * Y p l S := by
  rw [wt]
  split
  next h =>
    refine sum_congr rfl fun l hl => ?_
    have aux (k : ℕ) (g : Char k) (e : k = d) :
        g ((finCongr e).symm.permCongr (restrictPerm p S h.1 h.2)) = wt g p S := by
      subst k
      rw [wt, dif_pos h]
      rfl
    rw [dif_pos (degree hl), aux _ (youngChar l) (degree hl)]
    rfl
  next h =>
    symm
    refine sum_eq_zero fun l hl => ?_
    have hh : ¬(S.card = l.sum ∧ ∀ x, x ∈ S ↔ p x ∈ S) := by rwa [degree hl]
    rw [Y, wt, dif_neg hh, mul_zero]

lemma delta (l : List ℕ) (c : ℤ) :
    (∑ r ∈ partsOf n, (if normPart l = r then c else 0) * Y p r univ) =
      c * Y p l univ := by
  by_cases h : l.sum = n
  · have hm := norm_mem l
    rw [h] at hm
    simp [ite_mul, hm, ynorm]
  · have hn (r) (hr : r ∈ partsOf n) : normPart l ≠ r := by
      intro he
      exact h (by rw [← norm_sum l, he, degree hr])
    rw [sum_eq_zero (fun r hr => by rw [if_neg (hn r hr), zero_mul]), Y, total, dif_neg h,
      mul_zero]

lemma multiply (k d : ℕ) (f g) (q : Equiv.Perm (Fin (k+d))) :
    evalChar (k+d) (symMul k d f g) q = indProd (evalChar k f) (evalChar d g) q := by
  rw [eval_eq, prod_univ, cv]
  simp only [symMul, wt_eval, sum_mul]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (k+d))).powerset)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin (k+d))).powerset)]
  refine sum_congr rfl fun b _ => ?_
  rw [delta, yappend, cv, mul_sum]
  exact sum_congr rfl fun A _ => by ring

lemma jt_sum (l : List ℕ) (s : Equiv.Perm (Fin l.length))
    (h : ∀ i, (i.val : ℤ) ≤ (l.get i : ℤ) + (s i).val) :
    (List.ofFn fun i => ((l.get i : ℤ) + (s i).val - i.val).toNat).sum = l.sum := by
  have he : l.sum = ∑ i, l.get i := by rw [← List.sum_ofFn, List.ofFn_get]
  rw [List.sum_ofFn, he]
  apply Int.ofNat_inj.mp
  have cast (i : Fin l.length) := Int.toNat_of_nonneg (sub_nonneg.mpr (h i))
  simp only [Nat.cast_sum, cast, sum_sub_distrib,
    sum_add_distrib]
  rw [Equiv.sum_comp s (fun i => (i.val : ℤ)), add_sub_cancel_right]

lemma schur_eval (l : List ℕ) :
    evalChar n (schur l) p = wt (jtChar l) p univ := by
  rw [eval_eq, total]
  simp only [schur, sum_mul]
  rw [sum_comm]
  by_cases e : l.sum = n
  · rw [dif_pos e, jtChar]
    refine sum_congr rfl fun s _ => ?_
    split
    next h =>
      rw [delta]
      dsimp only
      rw [dif_pos (jt_sum l s h), Y, whole _ _ ((jt_sum l s h).trans e)]
      rfl
    next => simp
  · rw [dif_neg e]
    refine sum_eq_zero fun s _ => ?_
    split
    next h =>
      rw [delta, Y, total, dif_neg (show _ ≠ n from (jt_sum l s h).symm ▸ e), mul_zero]
    next => simp

lemma schur_jt (l : List ℕ) (q : Equiv.Perm (Fin l.sum)) :
    evalChar l.sum (schur l) q = jtChar l q := by
  rw [schur_eval, whole _ _ rfl]
  rfl

lemma jt_mul (l r : List ℕ) (q : Equiv.Perm (Fin (l.sum + r.sum))) :
    indProd (jtChar l) (jtChar r) q =
      evalChar (l.sum+r.sum) (symMul l.sum r.sum (schur l) (schur r)) q := by
  rw [multiply, funext (schur_jt l), funext (schur_jt r)]

lemma linear (L : List (List ℕ × ℤ)) :
    evalChar n (fun a => (L.map fun c => c.2 * schur c.1 a).sum) p =
      (L.map fun c => if h : c.1.sum = n then c.2 * jtChar c.1
        ((finCongr h).symm.permCongr p) else 0).sum := by
  induction L with
  | nil => simp [eval_eq]
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    rw [eval_eq]
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    rw [← eval_eq, ← eval_eq, schur_eval, total]
    split <;> simp

lemma lr (l r : List ℕ) (L : List (List ℕ × ℤ))
    (h : ∀ a ∈ partsOf (l.sum+r.sum), symMul l.sum r.sum (schur l) (schur r) a =
        (L.map fun c => c.2 * schur c.1 a).sum)
    (q : Equiv.Perm (Fin (l.sum + r.sum))) :
    indProd (jtChar l) (jtChar r) q =
      (L.map fun c => if e : c.1.sum = l.sum + r.sum then c.2 * jtChar c.1
        ((finCongr e).symm.permCongr q) else 0).sum := by
  rw [jt_mul, ← linear, eval_eq, eval_eq]
  exact sum_congr rfl fun a ha => by rw [h a ha]

lemma support (l a : List ℕ) (ha : a ∉ partsOf l.sum) : schur l a = 0 := by
  refine sum_eq_zero fun s _ => ?_
  split
  next h =>
    apply if_neg
    intro he
    apply ha
    rw [← he, ← jt_sum l s h]
    exact norm_mem _
  next => rfl

set_option maxHeartbeats 2000000 in
lemma small (a : List ℕ) :
    symMul 2 2 (schur [2]) (schur [1,1]) a = schur [3,1] a + schur [2,1,1] a := by
  by_cases ha : a ∈ partsOf 4
  · have eq : partsOf 4 = {[1,1,1,1], [1,1,2], [2,2], [1,3], [4]} := by
      simp [partsOf, partsLe, insertSorted]
    simp only [eq, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · rw [support [3,1] a ha, support [2,1,1] a ha, add_zero]
    refine sum_eq_zero fun b hb => sum_eq_zero fun c hc => if_neg ?_
    intro he
    have H := norm_mem (b ++ c)
    rw [he, List.sum_append, degree hb, degree hc] at H
    exact ha H

lemma smallChar (q : Equiv.Perm (Fin 4)) :
    indProd (jtChar [2]) (jtChar [1,1]) q = jtChar [3,1] q + jtChar [2,1,1] q := by
  have H := lr [2] [1,1] [([3,1],1), ([2,1,1],1)]
    (fun a _ => by simpa using small a) q
  simp [List.sum_cons] at H
  exact H

lemma res_one (S : Finset (Fin n)) (hc : S.card = k) (hi) :
    restrictPerm 1 S hc hi = 1 := by
  apply Equiv.ext
  intro i
  exact (S.orderIsoOfFin hc).symm_apply_apply i

lemma at_one (f : Char k) (g : Char d) :
    indProd f g 1 = ((k+d).choose k : ℤ) * (f 1 * g 1) := by
  have eq : indProd f g 1 =
      ∑ A : Finset (Fin (k+d)), if A.card = k then f 1 * g 1 else 0 := by
    refine sum_congr rfl fun A _ => ?_
    split
    next h => rw [res_one, res_one, if_pos h.1]
    next h => rw [if_neg (fun hc => h ⟨hc, fun _ => Iff.rfl⟩)]
  rw [eq, ← sum_filter, ← powerset_univ, ← powersetCard_eq_filter, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma transport_one (e : Fin n ≃ Fin m) : e.permCongr 1 = 1 := by
  ext
  simp [Equiv.permCongr_apply]

lemma two (l : List ℕ) (h : l.sum = 2) :
    jtChar l 1 = schur l [1,1] * 2 + schur l [2] := by
  have H : jtChar l 1 = evalChar 2 (schur l) 1 := by
    rw [schur_eval, total, dif_pos h, transport_one]
  have e : partsOf 2 = {[1,1], [2]} := by simp [partsOf, partsLe, insertSorted]
  rw [H, evalChar, e, sum_insert (by simp), sum_singleton]
  rw [dif_pos (show [1,1].sum = 2 from rfl), dif_pos (show [2].sum = 2 from rfl),
    transport_one, transport_one]
  have a : youngChar [1,1] 1 = 2 := by
    change indProd (trivChar 1) (indProd (trivChar 1) (trivChar 0)) 1 = 2
    rw [at_one, at_one]
    decide
  have b : youngChar [2] 1 = 1 := by
    change indProd (trivChar 2) (trivChar 0) 1 = 1
    rw [at_one]
    decide
  rw [a, b, mul_one]

lemma six : indProd (jtChar [2]) (jtChar [1,1]) 1 = 6 := by
  rw [at_one, two [2] rfl, two [1,1] rfl]
  decide +kernel

end LR

open LR

theorem OMA.solution : type_of% @OMA.S_mo_439133.main := by
  exact ⟨⟨fun _ _ hf hg => prod_class hf hg,
          fun _ _ hf hg => prod_comm hf hg,
          fun _ _ _ hf hg hh => prod_assoc hf hg hh, factor⟩,
         multiply, ⟨schur_jt, jt_mul, lr⟩, small, smallChar, six⟩

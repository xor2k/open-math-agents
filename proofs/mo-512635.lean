import OMAStatements.S_mo_512635

open OMA.S_mo_512635
open Set Function

namespace Mo512635

def tr {α : Type*} (i : ℤ) (x : ℤ → α) : ℤ → α := fun j => x (j + i)

lemma tr_add {α : Type*} (i j : ℤ) (x : ℤ → α) :
    tr i (tr j x) = tr (i+j) x := by
  funext k
  simp [tr, add_assoc]

@[simp] lemma tr_zero {α : Type*} (x : ℤ → α) : tr 0 x = x := by
  funext i
  simp [tr]

lemma tr_iter {α : Type*} (k : ℕ) (x : ℤ → α) :
    shift^[k] x = tr k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    change tr 1 (tr (k : ℤ) x) = _
    rw [tr_add]
    push_cast
    congr 1
    omega

lemma cont {α : Type*} [TopologicalSpace α] (i : ℤ) :
    Continuous (tr i : (ℤ → α) → (ℤ → α)) :=
  continuous_pi fun j => continuous_apply (j+i)

lemma mem_tr {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (ℤ → α)} (h : IsSubshift X) (x : ℤ → α) (i : ℤ) :
    tr i x ∈ X ↔ x ∈ X := by
  have hn (k : ℕ) (y : ℤ → α) : tr k y ∈ X ↔ y ∈ X := by
    rw [← tr_iter]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← h.2, ih]
  cases i with
  | ofNat k => exact hn k x
  | negSucc k =>
    have hh := hn (k+1) (tr (Int.negSucc k) x)
    rw [tr_add, show (((k+1 : ℕ) : ℤ) + Int.negSucc k) = 0 by omega, tr_zero] at hh
    exact hh.symm

def cyl {α : Type*} (F : Finset ℤ) (x : ℤ → α) : Set (ℤ → α) :=
  {y | ∀ i ∈ F, y i = x i}

lemma cyl_open {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (F : Finset ℤ) (x : ℤ → α) : IsOpen (cyl F x) := by
  classical
  have h : cyl F x = ⋂ i ∈ F, (fun y : ℤ → α => y i) ⁻¹' {x i} := by
    ext y
    simp [cyl]
  rw [h]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)

lemma cyl_sub {α : Type*} [TopologicalSpace α] {U : Set (ℤ → α)}
    (hU : IsOpen U) {x : ℤ → α} (hx : x ∈ U) :
    ∃ F : Finset ℤ, cyl F x ⊆ U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨F, s, hs, hsub⟩ := Filter.mem_pi'.mp h
  refine ⟨F, fun y hy => hsub ?_⟩
  intro i hi
  rw [hy i hi]
  exact mem_of_mem_nhds (hs i)

lemma orbit_closed {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    (x : ℤ → α) : IsSubshift (closure (range fun i : ℤ => tr i x)) := by
  let R := range fun i : ℤ => tr i x
  have f (i : ℤ) : MapsTo (tr i) R R := by
    rintro y ⟨j, rfl⟩
    exact ⟨i+j, (tr_add i j x).symm⟩
  have g (i : ℤ) : MapsTo (tr i) (closure R) (closure R) := (f i).closure (cont i)
  refine ⟨isClosed_closure, fun y => ⟨fun hy => g 1 hy, fun hy => ?_⟩⟩
  have hh := g (-1) hy
  change tr (-1) (tr 1 y) ∈ closure R at hh
  simpa [tr_add] using hh

lemma divisor {α : Type*} [TopologicalSpace α] {X : Set (ℤ → α)} {a b : ℕ}
    (ha : 0 < a) (hab : a ∣ b) (h : IsTransitivePower X b) :
    IsTransitivePower X a := by
  obtain ⟨c, rfl⟩ := hab
  refine ⟨ha, fun U V hU hV hEU hEV => ?_⟩
  obtain ⟨k, hk, x, hx, hy⟩ := h.2 U V hU hV hEU hEV
  have hc : 0 < c := by
    have := h.1
    by_contra! hh
    simp [show c = 0 by omega] at this
  exact ⟨k*c, Nat.mul_pos hk hc, x, hx, by simpa [mul_assoc, mul_comm, mul_left_comm] using hy⟩

section Arithmetic

variable {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
variable {X : Set (ℤ → α)}

def ret (X W : Set (ℤ → α)) (n : ℕ) [NeZero n] : Set (ZMod n) :=
  {r | ∃ t : ℕ, (t : ZMod n) = r ∧ ∃ x ∈ X ∩ W, tr t x ∈ W}

lemma ret_mono {n : ℕ} [NeZero n] {U V : Set (ℤ → α)} (h : U ⊆ V) :
    ret X U n ⊆ ret X V n := by
  rintro r ⟨t, ht, x, hx, hy⟩
  exact ⟨t, ht, x, ⟨hx.1, h hx.2⟩, h hy⟩

lemma mul_trans (hX : IsSubshift X) {a b : ℕ} (ha : IsTransitivePower X a)
    (hb : IsTransitivePower X b) : IsTransitivePower X (a*b) := by
  classical
  let n := a*b
  have hn : 0 < n := Nat.mul_pos ha.1 hb.1
  letI : NeZero n := ⟨hn.ne'⟩
  refine ⟨hn, fun U V hU hV hEU hEV => ?_⟩
  let P (m : ℕ) := ∃ W : Set (ℤ → α), IsOpen W ∧ (X ∩ W).Nonempty ∧
    (ret X W n).ncard = m
  have hP : ∃ m, P m := ⟨_, U, hU, hEU, rfl⟩
  obtain ⟨W, hW, hEW, hmin⟩ := Nat.find_spec hP
  have eqret (Y : Set (ℤ → α)) (hY : IsOpen Y) (hEY : (X ∩ Y).Nonempty)
      (hs : Y ⊆ W) : ret X Y n = ret X W n := by
    apply Set.eq_of_subset_of_ncard_le (ret_mono hs)
    rw [hmin]
    exact Nat.find_min' hP ⟨Y, hY, hEY, rfl⟩
  let R := ret X W n
  have hz : (0 : ZMod n) ∈ R := by
    obtain ⟨x, hx⟩ := hEW
    exact ⟨0, by simp, x, hx, by simpa using hx.2⟩
  have hadd {r s : ZMod n} (hr : r ∈ R) (hs : s ∈ R) : r+s ∈ R := by
    obtain ⟨t, rfl, x, hx, htx⟩ := hr
    let Y := W ∩ tr (t : ℤ) ⁻¹' W
    have hYR := eqret Y (hW.inter (hW.preimage (cont _)))
      ⟨x, hx.1, hx.2, htx⟩ inter_subset_left
    obtain ⟨u, rfl, y, hy, huy⟩ : s ∈ ret X Y n := hYR.symm ▸ hs
    refine ⟨t+u, by push_cast; rfl, y, ⟨hy.1, hy.2.1⟩, ?_⟩
    have hh := huy.2
    simpa [tr_add] using hh
  have hmul {r : ZMod n} (hr : r ∈ R) (k : ℕ) : (k : ZMod n)*r ∈ R := by
    induction k with
    | zero => simpa using hz
    | succ k ih => simpa [Nat.cast_succ, add_mul] using hadd ih hr
  have hneg {r : ZMod n} (hr : r ∈ R) : -r ∈ R := by
    have hh : ((n-1 : ℕ) : ZMod n) = -1 := by
      have hh := Nat.sub_add_cancel hn
      have hh' := congrArg (fun m : ℕ => (m : ZMod n)) hh
      push_cast at hh'
      exact eq_neg_of_add_eq_zero_left (by simpa using hh')
    simpa [hh] using hmul hr (n-1)
  have pick {j : ℕ} (hj : IsTransitivePower X j) :
      ∃ k : ℕ, (1 + (j : ZMod n)*(k : ZMod n)) ∈ R := by
    have hE : (X ∩ tr 1 ⁻¹' W).Nonempty := by
      obtain ⟨x, hx⟩ := hEW
      refine ⟨tr (-1) x, (mem_tr hX _ _).mpr hx.1, ?_⟩
      change tr 1 (tr (-1) x) ∈ W
      simpa [tr_add] using hx.2
    obtain ⟨k, _, x, hx, he⟩ := hj.2 W _ hW (hW.preimage (cont _)) hEW hE
    rw [tr_iter] at he
    change tr 1 (tr ((k*j : ℕ) : ℤ) x) ∈ W at he
    refine ⟨k, 1+j*k, by push_cast; ring, x, hx, ?_⟩
    simpa [tr_add, add_comm, mul_comm] using he
  obtain ⟨k, hk⟩ := pick ha
  obtain ⟨l, hl⟩ := pick hb
  have hab : (a : ZMod n) * b = 0 := by
    rw [← Nat.cast_mul]
    exact ZMod.natCast_self n
  have hh : (1 + (a : ZMod n)*k) + -(((a*k : ℕ) : ZMod n)*(1+(b : ZMod n)*l)) = 1 := by
    push_cast
    calc
      _ = 1 - ((a : ZMod n)*b)*(k*l) := by ring
      _ = 1 := by simp [hab]
  have h1 : (1 : ZMod n) ∈ R := hh ▸ hadd hk (hneg (hmul hl (a*k)))
  have hfull (Y : Set (ℤ → α)) (hY : IsOpen Y) (hEY : (X ∩ Y).Nonempty) :
      ret X Y n = Set.univ := by
    have hRW : R = Set.univ := by
      apply Set.eq_univ_of_forall
      intro r
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ZMod n) = r := ⟨r.val, ZMod.natCast_zmod_val r⟩
      simpa using hmul h1 j
    have hle : (Set.univ : Set (ZMod n)).ncard ≤ (ret X Y n).ncard := by
      rw [← hRW, show R = ret X W n from rfl, hmin]
      exact Nat.find_min' hP ⟨Y, hY, hEY, rfl⟩
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hle
  obtain ⟨t, ht, x, hx, htx⟩ := (divisor Nat.one_pos (one_dvd a) ha).2 U V hU hV hEU hEV
  simp only [mul_one, tr_iter] at htx
  let Y := U ∩ tr (t : ℤ) ⁻¹' V
  have hhY := hfull Y (hU.inter (hV.preimage (cont _))) ⟨x, hx.1, hx.2, htx⟩
  obtain ⟨s, hs, y, hy, hsy⟩ : -(t : ZMod n) ∈ ret X Y n := by rw [hhY]; trivial
  have hd : n ∣ t+s := by
    have hz' : ((t+s : ℕ) : ZMod n) = 0 := by push_cast; rw [hs, add_neg_cancel]
    exact (ZMod.natCast_eq_zero_iff (t+s) n).mp hz'
  obtain ⟨j, hj⟩ := hd
  refine ⟨j, ?_, y, ⟨hy.1, hy.2.1⟩, ?_⟩
  · by_contra! h
    simp [show j = 0 by omega] at hj
    omega
  · rw [tr_iter, mul_comm, ← hj]
    have hh := hsy.2
    simpa [tr_add] using hh

end Arithmetic

lemma positiveMultiple {d n : ℕ} (hd : 0 < d) (h : Nat.Coprime n d) (u : ℤ) :
    ∃ k : ℕ, 0 < k ∧ (d : ℤ) ∣ u + (k : ℤ)*n := by
  letI : NeZero d := ⟨hd.ne'⟩
  let a := ZMod.unitOfCoprime n h
  let r : ZMod d := -(u : ZMod d) * ↑a⁻¹
  refine ⟨r.val + d, by omega, ?_⟩
  have hr : ((r.val + d : ℕ) : ZMod d) = r := by
    simp [Nat.cast_add, ZMod.natCast_zmod_val]
  have haz : (a : ZMod d) = n := rfl
  have hh : ((u + (↑(r.val+d) : ℤ)*n : ℤ) : ZMod d) = 0 := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hr, ← haz]
    simp [r, mul_assoc]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh

lemma prime_test {S : Set ℕ} (h1 : 1 ∈ S)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → (a*b ∈ S ↔ a ∈ S ∧ b ∈ S))
    (n : ℕ) (hn : 0 < n) :
    n ∈ S ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S := by
  constructor
  · intro h p hp hpn
    obtain ⟨m, hm'⟩ := hpn
    rw [hm'] at h hn
    exact ((hm p m hp.pos (Nat.pos_of_mul_pos_left hn)).mp h).1
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      by_cases he : n = 1
      · simpa [he] using h1
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd he
      obtain ⟨m, hnm⟩ := hpn
      have hpos : 0 < m := Nat.pos_of_mul_pos_left (hnm ▸ hn)
      have hlt : m < n := by
        have := hp.two_le
        rw [hnm]
        nlinarith
      exact hnm ▸ (hm p m hp.pos hpos).mpr ⟨h p hp ⟨m, hnm⟩,
        ih m hlt hpos (fun q hq hqm => h q hq (by rw [hnm]; exact dvd_mul_of_dvd_right hqm p))⟩

def periods (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => periods f k * f k

lemma periods_ge {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) (k : ℕ) :
    k+1 ≤ periods f k := by
  induction k with
  | zero => simp [periods]
  | succ k ih =>
    simp only [periods]
    have := hf k
    nlinarith

lemma periods_dvd (f : ℕ → ℕ) {j k : ℕ} (h : j ≤ k) :
    periods f j ∣ periods f k := by
  induction h with
  | refl => exact dvd_rfl
  | step h ih => exact ih.trans (dvd_mul_right _ _)

lemma depth_exists {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) {i : ℤ} (hi : i ≠ 0) :
    ∃ r : ℕ, ¬ ((periods f (r+1) : ℕ) : ℤ) ∣ i := by
  refine ⟨i.natAbs, fun h => ?_⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp h)
  have := periods_ge hf (i.natAbs+1)
  omega

noncomputable def ruler (f : ℕ → ℕ) (i : ℤ) : Bool := by
  classical
  exact if h : ∃ r : ℕ, ¬ ((periods f (r+1) : ℕ) : ℤ) ∣ i
    then decide (Nat.find h % 2 = 1) else false

lemma ruler_at (f : ℕ → ℕ) (r : ℕ) (i : ℤ)
    (h : (periods f r : ℤ) ∣ i) (hn : ¬ (periods f (r+1) : ℤ) ∣ i) :
    ruler f i = decide (r % 2 = 1) := by
  classical
  have he : ∃ j : ℕ, ¬ (periods f (j+1) : ℤ) ∣ i := ⟨r, hn⟩
  unfold ruler
  rw [dif_pos he]
  have heq : Nat.find he = r := by
    apply le_antisymm (Nat.find_min' he hn)
    by_contra! hh
    exact (Nat.find_spec he) ((Int.natCast_dvd_natCast.mpr (periods_dvd f (by omega))).trans h)
  rw [heq]

lemma ruler_depth {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) {i : ℤ} (hi : i ≠ 0) :
    ∃ r : ℕ, (periods f r : ℤ) ∣ i ∧ ¬ (periods f (r+1) : ℤ) ∣ i := by
  classical
  let e := depth_exists hf hi
  refine ⟨Nat.find e, ?_, Nat.find_spec e⟩
  generalize he : Nat.find e = r
  cases r with
  | zero => simp [periods]
  | succ r =>
    by_contra hn
    have := Nat.find_min' e hn
    omega

lemma ruler_local (f : ℕ → ℕ) (r : ℕ) (i t : ℤ)
    (h : (periods f r : ℤ) ∣ i) (hn : ¬ (periods f (r+1) : ℤ) ∣ i)
    (ht : (periods f (r+1) : ℤ) ∣ t) :
    ruler f (i+t) = ruler f i := by
  rw [ruler_at f r i h hn]
  apply ruler_at f r
  · exact dvd_add h ((Int.natCast_dvd_natCast.mpr (periods_dvd f (Nat.le_succ r))).trans ht)
  · intro hh
    exact hn (by simpa using dvd_sub hh ht)

lemma ruler_period_point {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) (r : ℕ) :
    ruler f (periods f r) = decide (r % 2 = 1) := by
  apply ruler_at f r _ dvd_rfl
  rw [Int.natCast_dvd_natCast]
  intro hh
  have hp := periods_ge hf r
  have hle := Nat.le_of_dvd (show 0 < periods f r by omega) hh
  have := hf r
  simp only [periods] at hle
  nlinarith

lemma ruler_zero (f : ℕ → ℕ) : ruler f 0 = false := by
  classical
  simp [ruler]

section Ruler

local instance : TopologicalSpace Bool := ⊥
local instance : DiscreteTopology Bool := ⟨rfl⟩

def rulerShift (f : ℕ → ℕ) : Set (ℤ → Bool) :=
  closure (range fun i : ℤ => tr i (ruler f))

lemma ruler_good {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) {n : ℕ} (hn : 0 < n)
    (hc : ∀ k, Nat.Coprime n (f k)) : IsTransitivePower (rulerShift f) n := by
  classical
  have hC (r : ℕ) : Nat.Coprime n (periods f r) := by
    induction r with
    | zero => simp [periods]
    | succ r ih => exact ih.mul_right (hc r)
  have occ (W : Set (ℤ → Bool)) (hW : IsOpen W) (hE : (rulerShift f ∩ W).Nonempty) :
      ∃ s : ℤ, tr s (ruler f) ∈ W := by
    obtain ⟨x, hx, hw⟩ := hE
    have hh := (mem_closure_iff.mp hx) W hW hw
    obtain ⟨y, hy, q, rfl⟩ := hh
    exact ⟨q, hy⟩
  refine ⟨hn, fun U V hU hV hEU hEV => ?_⟩
  obtain ⟨u, hu⟩ := occ U hU hEU
  obtain ⟨v, hv⟩ := occ V hV hEV
  obtain ⟨F, hF⟩ := cyl_sub hV hv
  have firstDepth (i : ℤ) : ∃ r : ℕ, i+v ≠ 0 →
      (periods f r : ℤ) ∣ i+v ∧ ¬ (periods f (r+1) : ℤ) ∣ i+v := by
    by_cases h : i+v = 0
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨r, hr⟩ := ruler_depth hf h
      exact ⟨r, fun _ => hr⟩
  choose D hD using firstDepth
  let M := F.sup (fun i => D i+1)
  let t : ℤ := periods f (2*M)
  have hshift (i : ℤ) (hi : i ∈ F) : ruler f (i+v+t) = ruler f (i+v) := by
    by_cases hh : i+v = 0
    · rw [hh, zero_add, ruler_zero]
      simpa [t, Nat.mul_mod_right] using ruler_period_point hf (2*M)
    have hle : D i+1 ≤ M := Finset.le_sup (f := fun i => D i+1) hi
    have ht : (periods f (D i+1) : ℤ) ∣ t :=
      Int.natCast_dvd_natCast.mpr (periods_dvd f (by omega))
    exact ruler_local f (D i) (i+v) t (hD i hh).1 (hD i hh).2 ht
  have hd (i : ℤ) (hi : i ∈ F) : i+(v+t) ≠ 0 := by
    by_cases hh : i+v = 0
    · have hp := periods_ge hf (2*M)
      dsimp [t]
      omega
    have hle : D i+1 ≤ M := Finset.le_sup (f := fun i => D i+1) hi
    have ht : (periods f (D i+1) : ℤ) ∣ t :=
      Int.natCast_dvd_natCast.mpr (periods_dvd f (by omega))
    intro he
    exact (hD i hh).2 (by
      have h := dvd_sub (show (periods f (D i+1) : ℤ) ∣ i+(v+t) by simp [he]) ht
      simpa [← add_assoc] using h)
  choose E hE using (fun i (hi : i ∈ F) => ruler_depth hf (hd i hi))
  let J := F.attach.sup (fun i => E i i.property + 1)
  have hJ : 0 < periods f J := by have := periods_ge hf J; omega
  obtain ⟨k, hk, hdiv⟩ := positiveMultiple hJ (hC J) (u-(v+t))
  refine ⟨k, hk, tr u (ruler f), ⟨subset_closure ⟨u, rfl⟩, hu⟩, ?_⟩
  rw [tr_iter, tr_add]
  apply hF
  intro i hi
  change ruler f (i+(((k*n : ℕ) : ℤ)+u)) = ruler f (i+v)
  rw [← hshift i hi]
  have hle : E i hi + 1 ≤ J := Finset.le_sup (f := fun i : F => E i i.property + 1)
    (Finset.mem_attach F ⟨i, hi⟩)
  have hh := ruler_local f (E i hi) (i+(v+t)) (u-(v+t)+(k : ℤ)*n)
    (hE i hi).1 (hE i hi).2
    ((Int.natCast_dvd_natCast.mpr (periods_dvd f hle)).trans hdiv)
  convert hh using 2 <;> push_cast <;> ring

lemma ruler_bad {f : ℕ → ℕ} (hf : ∀ k, 2 ≤ f k) {n : ℕ} (j : ℕ)
    (hn : n ∣ periods f j) (hn' : 1 < n) : ¬ IsTransitivePower (rulerShift f) n := by
  classical
  let F := (Finset.range j).image (fun r => (periods f (r+1) : ℤ))
  let W := cyl F (ruler f)
  have hm (t : ℤ) (ht : tr t (ruler f) ∈ W) : (periods f j : ℤ) ∣ t := by
    by_contra h
    have he : ∃ r : ℕ, ¬ (periods f (r+1) : ℤ) ∣ t := by
      cases j with
      | zero => simp [periods] at h
      | succ j => exact ⟨j, h⟩
    let r := Nat.find he
    have hlt : r < j := by
      cases j with
      | zero => simp [periods] at h
      | succ j => exact Nat.lt_succ_of_le (Nat.find_min' he h)
    have ht0 : (periods f r : ℤ) ∣ t := by
      dsimp [r]
      generalize hq : Nat.find he = q
      cases q with
      | zero => simp [periods]
      | succ q =>
        by_contra hh
        have := Nat.find_min' he hh
        omega
    have ht1 := Nat.find_spec he
    change ¬ (periods f (r+1) : ℤ) ∣ t at ht1
    have hp : (periods f (r+1) : ℤ) ∣ (periods f (r+1) : ℤ) := dvd_rfl
    have hh := ht (periods f (r+1)) (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hlt, rfl⟩)
    change ruler f ((periods f (r+1) : ℤ)+t) = ruler f (periods f (r+1)) at hh
    rw [ruler_period_point hf (r+1), ruler_at f r] at hh
    · have hpar : ¬ (r % 2 = 1 ↔ (r+1) % 2 = 1) := by omega
      exact hpar (by simpa only [decide_eq_decide] using hh)
    · exact dvd_add ((Int.natCast_dvd_natCast.mpr (periods_dvd f (Nat.le_succ r))).trans hp) ht0
    · intro hd
      exact ht1 (by simpa using dvd_sub hd hp)
  intro h
  have hW : IsOpen W := cyl_open _ _
  let V := tr (-1) ⁻¹' W
  have hV : IsOpen V := hW.preimage (cont _)
  have hEW : (rulerShift f ∩ W).Nonempty :=
    ⟨ruler f, subset_closure ⟨0, tr_zero _⟩, fun _ _ => rfl⟩
  have hEV : (rulerShift f ∩ V).Nonempty := by
    refine ⟨tr 1 (ruler f), subset_closure ⟨1, rfl⟩, ?_⟩
    change tr (-1) (tr 1 (ruler f)) ∈ W
    simp only [tr_add, neg_add_cancel, tr_zero]
    exact fun _ _ => rfl
  obtain ⟨k, hk, x, hx, hxV⟩ := h.2 W V hW hV hEW hEV
  have hO : IsOpen (W ∩ tr ((k*n : ℕ) : ℤ) ⁻¹' V) := hW.inter (hV.preimage (cont _))
  rw [tr_iter] at hxV
  obtain ⟨y, hy, t, rfl⟩ := (mem_closure_iff.mp hx.1) _ hO ⟨hx.2, hxV⟩
  have hnt : (n : ℤ) ∣ t := (Int.natCast_dvd_natCast.mpr hn).trans (hm t hy.1)
  have hnt' : (n : ℤ) ∣ -1+((k*n : ℕ) : ℤ)+t := by
    apply (Int.natCast_dvd_natCast.mpr hn).trans
    apply hm
    have hh := hy.2
    change tr (-1) (tr ((k*n : ℕ) : ℤ) (tr t (ruler f))) ∈ W at hh
    simpa only [tr_add, add_assoc] using hh
  have hdiv : (n : ℤ) ∣ -1 := by
    have h := dvd_sub (dvd_sub hnt' hnt) (show (n : ℤ) ∣ ((k*n : ℕ) : ℤ) by exact_mod_cast dvd_mul_left n k)
    rwa [show (-1 : ℤ)+((k*n : ℕ) : ℤ)+t-t-((k*n : ℕ) : ℤ) = -1 by ring] at h
  have hh := Int.natCast_dvd.mp hdiv
  norm_num at hh
  omega

end Ruler

section Affine

variable (d : ℕ) [NeZero d]
local instance : TopologicalSpace (ZMod d) := ⊥
local instance : DiscreteTopology (ZMod d) := ⟨rfl⟩

def affine (a : ZMod d) : Set (ℤ → ZMod d) := {x | ∀ i, x (i+1) = x i + a}

lemma affine_in (a c : ZMod d) : (fun i : ℤ => c + (i : ZMod d)*a) ∈ affine d a := by
  intro i
  push_cast
  ring

lemma affine_shift (a : ZMod d) : IsSubshift (affine d a) := by
  have he : affine d a = ⋂ i : ℤ, {x : ℤ → ZMod d | x (i+1) = x i + a} := by
    ext x; simp [affine]
  constructor
  · rw [he]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (continuous_apply _) ((continuous_of_discreteTopology : Continuous (fun z : ZMod d => z+a)).comp (continuous_apply i))
  · intro x
    constructor
    · intro h i
      exact h (i+1)
    · intro h i
      simpa [shift] using h (i-1)

lemma affine_sofic (a : ZMod d) : IsSoficSubshift (affine d a) := by
  refine ⟨ZMod d, inferInstance, fun v b w => v = b ∧ w = v+a, fun x => ?_⟩
  constructor
  · intro h
    exact ⟨x, fun i => ⟨rfl, h i⟩⟩
  · rintro ⟨v, hv⟩ i
    simpa only [(hv i).1, (hv (i+1)).1] using (hv i).2

lemma affine_iter {a : ZMod d} {x : ℤ → ZMod d} (hx : x ∈ affine d a)
    (k : ℕ) (i : ℤ) : tr k x i = x i + (k : ZMod d)*a := by
  induction k with
  | zero => simp
  | succ k ih =>
    change x (i + ((k+1 : ℕ) : ℤ)) = _
    rw [Nat.cast_succ, ← add_assoc, hx (i+k)]
    change tr k x i + a = _
    rw [ih]
    push_cast
    ring

lemma affine_trans (n : ℕ) : IsTransitivePower (affine d 1) n ↔ 0 < n ∧ Nat.Coprime n d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let W (b : ZMod d) := cyl {0} (fun _ => b)
  have openW (b : ZMod d) : IsOpen (W b) := cyl_open _ _
  have nonW (b : ZMod d) : (affine d 1 ∩ W b).Nonempty :=
    ⟨_, affine_in d 1 b, by simp [W, cyl]⟩
  constructor
  · intro h
    obtain ⟨k, _, x, hx, hy⟩ := h.2 (W 0) (W 1) (openW _) (openW _) (nonW _) (nonW _)
    have hx0 : x 0 = 0 := hx.2 0 (Finset.mem_singleton_self _)
    have h1 : (↑(k*n) : ZMod d) = 1 := by
      have hh := hy 0 (Finset.mem_singleton_self _)
      rw [tr_iter, affine_iter d hx.1, hx0, zero_add, mul_one] at hh
      exact hh
    have hg : Nat.gcd n d = 1 := by
      let g := Nat.gcd n d
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hd
      letI : NeZero g := ⟨hg0.ne'⟩
      have hh := congrArg (ZMod.castHom (Nat.gcd_dvd_right n d) (ZMod g)) h1
      have hz : ((k*n : ℕ) : ZMod g) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.gcd_dvd_left n d).trans (dvd_mul_left n k))
      have hzero : (1 : ZMod g) = 0 := by simpa only [map_natCast, map_one, hz] using hh.symm
      exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 g).mp (by simpa using hzero))
    exact ⟨h.1, hg⟩
  · rintro ⟨hn, hc⟩
    refine ⟨hn, fun U V _ _ hEU hEV => ?_⟩
    obtain ⟨x, hx, hu⟩ := hEU
    obtain ⟨y, hy, hv⟩ := hEV
    have same (z w : ℤ → ZMod d) (hz : z ∈ affine d 1) (hw : w ∈ affine d 1)
        (he : z 0 = w 0) : z = w := by
      funext i
      induction i using Int.induction_on with
      | zero => exact he
      | succ i ih => exact (hz i).trans (by rw [ih, hw i])
      | pred i ih =>
        have hz' := hz (-(i : ℤ)-1)
        have hw' := hw (-(i : ℤ)-1)
        rw [sub_add_cancel] at hz' hw'
        exact add_right_cancel (hz'.symm.trans (ih.trans hw'))
    let e : ZMod d := y 0 - x 0
    obtain ⟨k, hk, hkd⟩ := positiveMultiple hd hc (-(e.val : ℤ))
    have hc' : (↑(k*n) : ZMod d) = e := by
      have hh : ((-(e.val : ℤ) + (k : ℤ)*n : ℤ) : ZMod d) = 0 := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hkd
      simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_mul, ZMod.natCast_zmod_val] at hh
      rw [Nat.cast_mul]
      exact (neg_add_eq_zero.mp hh).symm
    refine ⟨k, hk, x, ⟨hx, hu⟩, ?_⟩
    rw [tr_iter, same _ _ ((mem_tr (affine_shift d 1) _ _).mpr hx) hy]
    · exact hv
    · rw [affine_iter d hx, hc', mul_one]
      simp [e]

lemma affine_empty : transitivePowers (affine 2 0) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro n h
  let W (b : ZMod 2) := cyl {0} (fun _ => b)
  have nonW (b : ZMod 2) : (affine 2 0 ∩ W b).Nonempty :=
    ⟨_, affine_in 2 0 b, by simp [W, cyl]⟩
  obtain ⟨k, _, x, hx, hy⟩ := h.2 (W 0) (W 1) (cyl_open _ _) (cyl_open _ _) (nonW _) (nonW _)
  have hx0 : x 0 = 0 := hx.2 0 (Finset.mem_singleton_self _)
  have h1 := hy 0 (Finset.mem_singleton_self _)
  rw [tr_iter, affine_iter 2 hx.1, hx0, mul_zero, add_zero] at h1
  exact (by decide : (0 : ZMod 2) ≠ 1) h1

end Affine

section Sofic

variable {α V : Type*} (E : V → α → V → Prop)

lemma pad (p q : ℤ) (hpq : p < q) (k : ℕ) (x : ℤ → α) (v : ℤ → V)
    (hx : ∀ i : ℤ, E (v i) (x i) (v (i+1))) (hv : v p = v q) :
    ∃ (y : ℤ → α) (w : ℤ → V),
      (∀ i : ℤ, E (w i) (y i) (w (i+1))) ∧
      (∀ i : ℤ, i < q → y i = x i) ∧
      (∀ i : ℤ, q ≤ i → y (i+(k : ℤ)*(q-p)) = x i) := by
  induction k generalizing x v with
  | zero => exact ⟨x, v, hx, fun _ _ => rfl, by simp⟩
  | succ k ih =>
    let j (i : ℤ) := if i < q then i else i-(q-p)
    have hj (i : ℤ) (hi : i < q) : j i = i := if_pos hi
    have hj' (i : ℤ) (hi : q ≤ i) : j i = i-(q-p) := if_neg (not_lt.mpr hi)
    let z := fun i => x (j i)
    let u := fun i => v (j i)
    have hu : ∀ i : ℤ, E (u i) (z i) (u (i+1)) := by
      intro i
      change E (v (j i)) (x (j i)) (v (j (i+1)))
      by_cases h : i+1 < q
      · rw [hj _ (by omega), hj _ h]
        exact hx i
      by_cases h' : q ≤ i
      · rw [hj' _ h', hj' _ (by omega), show i+1-(q-p) = i-(q-p)+1 by ring]
        exact hx _
      have hq : i+1=q := by omega
      rw [hj _ (by omega), hq, hj' _ (le_refl _), show q-(q-p)=p by ring, hv, ← hq]
      exact hx _
    have hu' : u p = u q := by
      change v (j p) = v (j q)
      rw [hj _ hpq, hj' _ (le_refl _), show q-(q-p)=p by ring]
    obtain ⟨y, w, hy, ha, hb⟩ := ih z u hu hu'
    refine ⟨y, w, hy, fun i hi => (ha i hi).trans (congrArg x (hj i hi)), ?_⟩
    intro i hi
    have hq : q ≤ i+(q-p) := by omega
    convert (hb (i+(q-p)) hq).trans (congrArg x (show j (i+(q-p)) = i by rw [hj' _ hq]; ring)) using 2 <;> push_cast <;> ring


lemma sofic_bound [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (ℤ → α)} (h : IsSoficSubshift X) (h1 : IsTransitivePower X 1) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → Nat.Coprime n D → IsTransitivePower X n := by
  classical
  obtain ⟨Q, hQ, L, hL⟩ := h
  let C := Fintype.card Q
  refine ⟨C.factorial, Nat.factorial_pos _, fun n hn hc => ⟨hn, fun U V hU hV hEU hEV => ?_⟩⟩
  obtain ⟨x, hx, hu⟩ := hEU
  obtain ⟨y, hy, hv⟩ := hEV
  obtain ⟨F, hF⟩ := cyl_sub hU hu
  obtain ⟨G, hG⟩ := cyl_sub hV hv
  let A := (F ∪ G).sup Int.natAbs + 1
  have hA (i : ℤ) (hi : i ∈ F ∪ G) : -(A : ℤ) < i ∧ i < A := by
    have hh : i.natAbs ≤ (F ∪ G).sup Int.natAbs := Finset.le_sup hi
    dsimp [A]
    omega
  let N := 2*A+C
  let W := tr (N : ℤ) ⁻¹' cyl G y
  have hW : IsOpen W := (cyl_open _ _).preimage (cont _)
  have hWX : (X ∩ W).Nonempty := by
    have hh : tr (-(N : ℤ)) y ∈ X := by
      obtain ⟨v, h⟩ := (hL y).mp hy
      exact (hL _).mpr ⟨tr (-(N : ℤ)) v, fun i => by simpa [tr, add_comm, add_left_comm, add_assoc] using h (i + -(N : ℤ))⟩
    refine ⟨_, hh, ?_⟩
    change tr (N : ℤ) (tr (-(N : ℤ)) y) ∈ cyl G y
    simp only [tr_add, add_neg_cancel, tr_zero]
    exact fun _ _ => rfl
  obtain ⟨t, ht, z, hz, hzW⟩ := h1.2 (cyl F x) W (cyl_open _ _) hW
    ⟨x, hx, fun _ _ => rfl⟩ hWX
  let T := t+N
  have hzG : tr (T : ℤ) z ∈ cyl G y := by
    rw [mul_one, tr_iter] at hzW
    change tr (N : ℤ) (tr (t : ℤ) z) ∈ cyl G y at hzW
    simpa [tr_add, T, add_comm] using hzW
  obtain ⟨v, hpath⟩ := (hL z).mp hz.1
  let m (i : Fin (C+1)) := v ((A : ℤ)+(i.val : ℤ))
  have hm : ¬ Injective m := by
    intro hi
    have hh := Fintype.card_le_of_injective m hi
    simp [C] at hh
  have hdup : ∃ i j : Fin (C+1), i < j ∧ m i = m j := by
    unfold Injective at hm
    push_neg at hm
    obtain ⟨i, j, hij, hne⟩ := hm
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ⟨i, j, hh, hij⟩
    · exact ⟨j, i, hh, hij.symm⟩
  obtain ⟨i, j, hij, hvij⟩ := hdup
  let p : ℤ := A+(i.val : ℤ)
  let q : ℤ := A+(j.val : ℤ)
  let b := j.val-i.val
  have hij' : i.val < j.val := hij
  have hj : j.val < C+1 := j.isLt
  have hpq : p < q := by dsimp [p,q]; omega
  have hb : (b : ℤ) = q-p := by dsimp [b,q,p]; omega
  have hb0 : 0 < b := by dsimp [b]; omega
  have hbc : b ≤ C := by dsimp [b]; omega
  have hcop : Nat.Coprime b n := (hc.coprime_dvd_right (Nat.dvd_factorial hb0 hbc)).symm
  obtain ⟨r, hr, hdiv⟩ := positiveMultiple hn hcop (T : ℤ)
  have hdiv' : n ∣ T+r*b := by exact_mod_cast hdiv
  obtain ⟨k, hk⟩ := hdiv'
  have hk0 : 0 < k := by
    by_contra! hh
    have hT : 0 < T := by dsimp [T]; omega
    simp [show k = 0 by omega] at hk
    omega
  obtain ⟨w, s, hws, hpre, hpost⟩ := pad L p q hpq r z v hpath hvij
  refine ⟨k, hk0, w, ⟨(hL w).mpr ⟨s,hws⟩, hF ?_⟩, ?_⟩
  · intro l hl
    have h := (hA l (Finset.mem_union_left _ hl)).2
    exact (hpre l (by dsimp [q]; omega)).trans (hz.2 l hl)
  · rw [tr_iter]
    apply hG
    intro l hl
    have h := (hA l (Finset.mem_union_right _ hl)).1
    have hle : q ≤ l+(T : ℤ) := by dsimp [q,T,N]; omega
    have hEq : l+((k*n : ℕ) : ℤ) = l+(T : ℤ)+(r : ℤ)*(q-p) := by
      rw [← hb, mul_comm k n, ← hk]
      push_cast
      ring
    change w (l+((k*n : ℕ) : ℤ)) = y l
    rw [hEq, hpost _ hle]
    exact hzG l hl

end Sofic

lemma arithmetic {α : Type*} [Fintype α] [TopologicalSpace α] [DiscreteTopology α]
    {X : Set (ℤ → α)} (hX : IsSubshift X) :
    transitivePowers X = ∅ ∨
      ((∀ n ∈ transitivePowers X, 0 < n) ∧ 1 ∈ transitivePowers X ∧
        ∀ a b : ℕ, 0 < a → 0 < b →
          (a*b ∈ transitivePowers X ↔ a ∈ transitivePowers X ∧ b ∈ transitivePowers X)) := by
  classical
  by_cases h : transitivePowers X = ∅
  · exact Or.inl h
  · obtain ⟨n, hn⟩ := Set.nonempty_iff_ne_empty.mpr h
    refine Or.inr ⟨fun n hn => hn.1, divisor Nat.one_pos (one_dvd n) hn, ?_⟩
    intro a b ha hb
    exact ⟨fun h => ⟨divisor ha (dvd_mul_right a b) h, divisor hb (dvd_mul_left b a) h⟩,
      fun h => mul_trans hX h.1 h.2⟩

lemma coprime_test (n d : ℕ) :
    Nat.Coprime n d ↔ ∀ p : ℕ, p.Prime → p ∣ n → ¬ p ∣ d := by
  constructor
  · intro h p hp hn hd
    exact hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd hn hd)
  · intro h
    change n.gcd d = 1
    by_contra ht
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd ht
    exact h p hp (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))

lemma finite_bad {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n) (h1 : 1 ∈ S)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → (a*b ∈ S ↔ a ∈ S ∧ b ∈ S))
    (D : ℕ) (hD : 0 < D) (hc : ∀ n : ℕ, 0 < n → Nat.Coprime n D → n ∈ S) :
    ∃ d : ℕ, 0 < d ∧ S = {n : ℕ | 0 < n ∧ Nat.Coprime n d} := by
  classical
  have bad (p : ℕ) (hp : p.Prime) (hs : p ∉ S) : p ∣ D := by
    by_contra h
    exact hs (hc p hp.pos ((coprime_test p D).mpr (fun q hq hqp => by
      rcases (Nat.dvd_prime hp).mp hqp with hh | rfl
      · exact (hq.ne_one hh).elim
      · exact h)))
  let F := (Finset.range (D+1)).filter (fun p => p.Prime ∧ p ∉ S)
  let d := F.prod id
  have hdp (p : ℕ) (hp : p.Prime) : p ∣ d ↔ p ∉ S := by
    constructor
    · intro hd hs
      have fact (G : Finset ℕ) (hG : p ∣ G.prod id) : ∃ q ∈ G, p ∣ q := by
        induction G using Finset.induction_on with
        | empty => exact (hp.not_dvd_one (by simpa using hG)).elim
        | @insert q G hq ih =>
          rw [Finset.prod_insert hq] at hG
          rcases hp.dvd_mul.mp hG with h | h
          · exact ⟨q, Finset.mem_insert_self _ _, h⟩
          · obtain ⟨r, hr, hpr⟩ := ih h
            exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
      obtain ⟨q, hq, hpq⟩ := fact F hd
      have hh := (Finset.mem_filter.mp hq).2
      rcases (Nat.dvd_prime hh.1).mp hpq with h | rfl
      · exact hp.ne_one h
      · exact hh.2 hs
    · intro hs
      have hpD := Nat.le_of_dvd hD (bad p hp hs)
      apply Finset.dvd_prod_of_mem id
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hs⟩
  refine ⟨d, Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos), ?_⟩
  ext n
  constructor
  · intro hn
    exact ⟨hpos n hn, (coprime_test n d).2 (fun p hp hpn h => (hdp p hp).mp h
      ((prime_test h1 hm n (hpos n hn)).mp hn p hp hpn))⟩
  · rintro ⟨hn, hc'⟩
    exact (prime_test h1 hm n hn).mpr (fun p hp hpn => by
      by_contra hh
      exact (coprime_test n d).mp hc' p hp hpn ((hdp p hp).mpr hh))

lemma periodic_realize (d : ℕ) (hd : 0 < d) :
    ∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
      (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ IsSoficSubshift X ∧
      transitivePowers X = {n : ℕ | 0 < n ∧ Nat.Coprime n d} := by
  letI : NeZero d := ⟨hd.ne'⟩
  letI : TopologicalSpace (ZMod d) := ⊥
  letI : DiscreteTopology (ZMod d) := ⟨rfl⟩
  exact ⟨ZMod d, inferInstance, inferInstance, inferInstance, affine d 1,
    ⟨_, affine_in d 1 0⟩, affine_shift d 1, affine_sofic d 1, Set.ext (affine_trans d)⟩

lemma empty_realize :
    ∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
      (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ IsSoficSubshift X ∧ transitivePowers X = ∅ := by
  letI : TopologicalSpace (ZMod 2) := ⊥
  letI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  exact ⟨ZMod 2, inferInstance, inferInstance, inferInstance, affine 2 0,
    ⟨_, affine_in 2 0 0⟩, affine_shift 2 0, affine_sofic 2 0, affine_empty⟩

lemma ruler_realize {S : Set ℕ} (hpos : ∀ n ∈ S, 0 < n) (h1 : 1 ∈ S)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → (a*b ∈ S ↔ a ∈ S ∧ b ∈ S))
    {q : ℕ} (hq : q.Prime) (hqs : q ∉ S) :
    ∃ (α : Type) (_ : Fintype α) (_ : TopologicalSpace α) (_ : DiscreteTopology α)
      (X : Set (ℤ → α)), X.Nonempty ∧ IsSubshift X ∧ transitivePowers X = S := by
  classical
  letI : TopologicalSpace Bool := ⊥
  letI : DiscreteTopology Bool := ⟨rfl⟩
  let f (k : ℕ) := if k.Prime ∧ k ∉ S then k else q
  have hf (k : ℕ) : (f k).Prime ∧ f k ∉ S := by
    dsimp [f]
    split
    · assumption
    · exact ⟨hq, hqs⟩
  have hge (k : ℕ) : 2 ≤ f k := (hf k).1.two_le
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, rulerShift f,
    ⟨ruler f, subset_closure ⟨0, tr_zero _⟩⟩, orbit_closed _, ?_⟩
  ext n
  constructor
  · intro h
    have hn := h.1
    apply (prime_test h1 hm n hn).mpr
    intro p hp hpn
    by_contra hh
    have hfp : f p = p := if_pos ⟨hp, hh⟩
    have hpP : p ∣ periods f (p+1) := by
      rw [periods, hfp]
      exact dvd_mul_left _ _
    exact ruler_bad hge (p+1) hpP hp.one_lt (divisor hp.pos hpn h)
  · intro hn
    apply ruler_good hge (hpos n hn)
    intro k
    apply (coprime_test n (f k)).mpr
    intro p hp hpn hpf
    rcases (Nat.dvd_prime (hf k).1).mp hpf with h | he
    · exact hp.ne_one h
    · exact (hf k).2 (he ▸ (prime_test h1 hm n (hpos n hn)).mp hn p hp hpn)

end Mo512635

open Mo512635

theorem OMA.solution : type_of% @OMA.S_mo_512635.main := by
  classical
  constructor
  · intro S
    constructor
    · rintro ⟨α, _, _, _, X, _, hX, rfl⟩
      exact arithmetic hX
    · rintro (rfl | ⟨hpos, h1, hm⟩)
      · obtain ⟨α, a, b, c, X, hN, hX, _, hT⟩ := empty_realize
        exact ⟨α, a, b, c, X, hN, hX, hT⟩
      · by_cases h : ∃ q : ℕ, q.Prime ∧ q ∉ S
        · obtain ⟨q, hq, hqs⟩ := h
          exact ruler_realize hpos h1 hm hq hqs
        · obtain ⟨α, a, b, c, X, hN, hX, _, hT⟩ := periodic_realize 1 Nat.one_pos
          refine ⟨α, a, b, c, X, hN, hX, hT.trans ?_⟩
          ext n
          change (0 < n ∧ Nat.Coprime n 1) ↔ n ∈ S
          exact ⟨fun hn => (prime_test h1 hm n hn.1).mpr (fun p hp _ => by
            by_contra hh
            exact h ⟨p, hp, hh⟩), fun hn => ⟨hpos n hn, by simp⟩⟩
  · intro S
    constructor
    · rintro ⟨α, _, _, _, X, _, hX, hS, rfl⟩
      rcases arithmetic hX with h | ⟨hpos, h1, hm⟩
      · exact Or.inl h
      · obtain ⟨D, hD, h⟩ := sofic_bound hS h1
        exact Or.inr (finite_bad hpos h1 hm D hD h)
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact empty_realize
      · exact periodic_realize d hd

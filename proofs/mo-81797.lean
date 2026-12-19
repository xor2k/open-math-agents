import OMAStatements.S_mo_81797
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_81797 Filter Finset

theorem unique {M : Machine} {p x y} (hx : Denotes M p x) (hy : Denotes M p y) : x = y := by
  by_contra h
  have hd := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2 / |x-y|) (by norm_num : (1:ℝ) < 2)
  obtain ⟨a,ha,ea⟩ := hx.2 k
  obtain ⟨b,hb,eb⟩ := hy.2 k
  have := Part.mem_unique ha hb
  subst b
  rw [div_lt_iff₀ hd, ← abs_of_pos (by positivity : (0:ℝ) < 2^k), ← abs_mul, mul_sub] at hk
  rcases abs_cases (2^k*x-2^k*y) with h'|h' <;> linarith [abs_le.mp ea, abs_le.mp eb]

theorem inside {M : Machine} {p n x} (hp : p < n) (hx : Denotes M p x) :
    x ∈ sample M n := by
  classical
  refine mem_biUnion.mpr ⟨p,mem_range.mpr hp,?_⟩
  have h : ∃ y, Denotes M p y := ⟨_,hx⟩
  rw [dif_pos h, mem_singleton]
  exact unique hx h.choose_spec

theorem size (M : Machine) (n) : (sample M n).card ≤ n := by
  classical
  unfold sample
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _p ∈ range n, 1 := by
      apply sum_le_sum
      intro p _
      split <;> simp
    _ = n := by simp

def ratM (a b : ℕ → ℕ) : Machine := fun x => Part.some (2^x.2 * a x.1 / b x.1)

theorem ratP {a b} (ha : Primrec a) (hb : Primrec b) : Partrec (ratM a b) := by
  have ht : Primrec (fun x : ℕ × ℕ => 2^x.2) := by
    have h := Primrec.nat_iterate (f := fun x : ℕ × ℕ => x.2)
      (g := fun _ => (1:ℕ)) (h := fun _ s => s * 2)
      Primrec.snd (Primrec.const _) (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂
    apply h.of_eq
    intro x
    generalize x.2 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ]
  exact (Primrec.nat_div.comp (Primrec.nat_mul.comp ht (ha.comp Primrec.fst))
    (hb.comp Primrec.fst)).to_comp.partrec

theorem ratD {M : Machine} {p a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (e : ∀ k : ℕ, M (p,k) = Part.some (2^k*a/b)) :
    Denotes M p ((a:ℝ)/b) := by
  refine ⟨by positivity, fun k => ⟨2^k*a/b, by rw [e]; exact Part.mem_some _, ?_⟩⟩
  have h1 := Nat.div_mul_le_self (2^k*a) b
  have h2 := Nat.lt_mul_div_succ (2^k*a) hb
  have h3 : ((2^k*a/b : ℕ):ℝ)*b ≤ 2^k*a := by exact_mod_cast h1
  have h4 : (2:ℝ)^k*a < b*(((2^k*a/b : ℕ):ℝ)+1) := by exact_mod_cast h2
  rw [← mul_div_assoc, abs_le]
  constructor <;> field_simp <;> nlinarith

theorem total (s : Finset ℝ) (q : ℕ) (I : Finset ℕ) :
    ∑ j ∈ I, (bin s q j).card ≤ s.card := by
  classical
  have hd : (I : Set ℕ).PairwiseDisjoint (bin s q) := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hi hj
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    rcases lt_or_gt_of_ne h with h|h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith
  rw [← card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)

def topN (p : ℕ) := (p - (p.sqrt*p.sqrt+1))*(2*p.sqrt)+1
def botN (p : ℕ) := (2*p.sqrt)*(2*p.sqrt)

def UM : Machine := fun x =>
  if Nat.sqrt x.1 * Nat.sqrt x.1 = x.1 then
    Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.sqrt x.1)).1)
      (Nat.pair (Nat.unpair (Nat.sqrt x.1)).2 x.2)
  else ratM topN botN x

theorem UM_partrec : Partrec UM := by
  have hsq : Computable (fun x : ℕ × ℕ => Nat.sqrt x.1) :=
    (Primrec.nat_sqrt.comp Primrec.fst).to_comp
  have hc : Computable (fun x : ℕ × ℕ => decide (Nat.sqrt x.1 * Nat.sqrt x.1 = x.1)) :=
    (Primrec.eq.comp (Primrec.nat_mul.comp (Primrec.nat_sqrt.comp Primrec.fst)
      (Primrec.nat_sqrt.comp Primrec.fst)) Primrec.fst).decide.to_comp
  have he : Partrec (fun x : ℕ × ℕ => Nat.Partrec.Code.eval
      (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair (Nat.sqrt x.1)).1)
      (Nat.pair (Nat.unpair (Nat.sqrt x.1)).2 x.2)) :=
    Nat.Partrec.Code.eval_part.comp
      (Computable.ofNat Nat.Partrec.Code |>.comp (Computable.fst.comp (Computable.unpair.comp hsq)))
      (Primrec₂.natPair.to_comp.comp
        (Computable.snd.comp (Computable.unpair.comp hsq)) Computable.snd)
  have h := Primrec.nat_mul.comp (Primrec.const 2) Primrec.nat_sqrt
  have hg : Partrec (ratM topN botN) :=
    ratP (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_sub.comp Primrec.id
      (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.nat_sqrt Primrec.nat_sqrt)
        (Primrec.const 1))) h) (Primrec.const 1)) (Primrec.nat_mul.comp h h)
  refine (Partrec.cond hc he hg).of_eq ?_
  intro x
  unfold UM
  by_cases h : Nat.sqrt x.1 * Nat.sqrt x.1 = x.1 <;> simp [h]

theorem UM_universal : Universal UM := by
  refine ⟨UM_partrec, fun V hV => ?_⟩
  have h1 : Nat.Partrec (fun m => V (Nat.unpair m)) :=
    Partrec.nat_iff.1 (hV.comp Computable.unpair)
  obtain ⟨cv, hcv⟩ := Nat.Partrec.Code.exists_code.1 h1
  refine ⟨fun p => Nat.pair (Encodable.encode cv) p * Nat.pair (Encodable.encode cv) p, ?_, ?_⟩
  · exact (Primrec.nat_mul.comp (Primrec₂.natPair.comp (Primrec.const _) Primrec.id)
      (Primrec₂.natPair.comp (Primrec.const _) Primrec.id)).to_comp
  · intro p k
    simp [UM, Nat.sqrt_eq, hcv]

noncomputable def pt (d i : ℕ) : ℝ := ((i*d+1:ℕ):ℝ)/(d*d:ℕ)

theorem divides {d i e j : ℕ} (hd : 0 < d) (he : 0 < e) (h : pt d i = pt e j) :
    d*d ∣ e*e := by
  unfold pt at h
  have eq : (i*d+1)*(e*e) = (j*e+1)*(d*d) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp h
  have hc : d.Coprime (i*d+1) := by rw [Nat.coprime_mul_right_add_right]; simp
  apply (hc.mul_left hc).dvd_of_dvd_mul_left
  rw [eq]
  exact dvd_mul_left _ _

theorem point {t i n : ℕ} (ht : t < n.sqrt) (hi : i < 2*t) :
    pt (2*t) i ∈ sample UM n := by
  let p := t*t+1+i
  have hp : p < (t+1)*(t+1) := by unfold p; nlinarith
  have hs : p.sqrt = t := by
    have := Nat.sqrt_le p
    have hlt := Nat.lt_succ_sqrt p
    simp only [Nat.succ_eq_add_one] at hlt
    rcases lt_trichotomy p.sqrt t with h|h|h
    · have h' := Nat.mul_self_le_mul_self (show p.sqrt+1 ≤ t by omega)
      unfold p at *
      omega
    · exact h
    · have h' := Nat.mul_self_le_mul_self (show t+1 ≤ p.sqrt by omega)
      omega
  apply inside (hp.trans_le ((Nat.mul_self_le_mul_self ht).trans (Nat.sqrt_le n)))
  apply ratD (by omega) (Nat.mul_pos (by omega) (by omega))
  intro k
  have hn : t*t ≠ p := by unfold p; omega
  simp [UM, hs, hn, ratM, topN, botN, show p-(t*t+1) = i by unfold p; omega]

theorem lower (n q j : ℕ) (hq : 0 < q) (hj : j < q) :
    n.sqrt*n.sqrt ≤ q * (bin (sample UM n) q j).card + (2*q+1)*n.sqrt := by
  let S := fun t : ℕ => Ico (j*(2*t)/q+1) ((j+1)*(2*t)/q)
  let F := (range n.sqrt).sigma S
  let f := fun z : Σ _ : ℕ, ℕ => pt (2*z.1) z.2
  have spec : ∀ z ∈ F, z.1 < n.sqrt ∧ j*(2*z.1) < q*z.2 ∧
      q*(z.2+1) ≤ (j+1)*(2*z.1) ∧ z.2 < 2*z.1 := by
    rintro ⟨t,i⟩ h
    simp only [F,S,mem_sigma,mem_range,mem_Ico] at h
    have a := (Nat.div_lt_iff_lt_mul hq).mp h.2.1
    have b := (Nat.le_div_iff_mul_le hq).mp h.2.2
    have c := b.trans (Nat.mul_le_mul_right (2*t) hj)
    rw [mul_comm q] at c
    exact ⟨h.1, by simpa [mul_comm q] using a, by simpa [mul_comm q] using b,
      Nat.le_of_mul_le_mul_right c hq⟩
  have sub : Set.MapsTo f F (bin (sample UM n) q j) := by
    rintro ⟨t,i⟩ h
    obtain ⟨ht,a,b,c⟩ := spec ⟨t,i⟩ h
    dsimp at a b c
    refine mem_filter.mpr ⟨point ht c, ?_⟩
    change (j:ℝ) ≤ q * pt (2*t) i ∧ q * pt (2*t) i < j+1
    generalize 2*t = d at *
    have hd : 1 < d := by
      have : i ≠ 0 := by intro e; simp [e] at a
      omega
    unfold pt
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor
    · exact_mod_cast (show j*(d*d) ≤ q*(i*d+1) by nlinarith [Nat.mul_le_mul_right d a.le])
    · exact_mod_cast (show q*(i*d+1) < (j+1)*(d*d) by nlinarith [Nat.mul_le_mul_right d b])
  have inj : Set.InjOn f F := by
    rintro ⟨t,i⟩ h ⟨u,l⟩ g e
    have ht : 0 < 2*t := Nat.zero_lt_of_lt (spec _ h).2.2.2
    have hu : 0 < 2*u := Nat.zero_lt_of_lt (spec _ g).2.2.2
    have E := Nat.dvd_antisymm (divides ht hu e) (divides hu ht (Eq.symm e))
    have : t = u := by nlinarith
    subst u
    change pt (2*t) i = pt (2*t) l at e
    unfold pt at e
    have eq := (div_left_inj' (by positivity : ((2*t*(2*t):ℕ):ℝ) ≠ 0)).mp e
    norm_cast at eq
    have : i = l := by nlinarith
    subst l
    rfl
  have H := card_le_card_of_injOn f sub inj
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left q H) _)
  unfold F
  rw [card_sigma, mul_sum]
  have sum : ∀ m : ℕ, ∑ t ∈ range m, (2*t+1) = m*m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have eq : (2*q+1)*n.sqrt = ∑ _t ∈ range n.sqrt, (2*q+1) := by simp [mul_comm]
  rw [← sum, eq, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  unfold S
  rw [Nat.card_Ico]
  have h1 := Nat.div_mul_le_self (j*(2*t)) q
  have h2 := Nat.lt_mul_div_succ ((j+1)*(2*t)) hq
  have h3 := Nat.mul_le_mul_left q (show (j+1)*(2*t)/q ≤
      ((j+1)*(2*t)/q-(j*(2*t)/q+1)) + (j*(2*t)/q+1) by omega)
  nlinarith

theorem flat : Flat UM := by
  let Q := fun n : ℕ => n.sqrt.sqrt.sqrt
  have tend : Tendsto Nat.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m*m, fun n hn => ?_⟩
    by_contra! h
    exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_self_le_mul_self h).trans hn)
  have tq : Tendsto Q atTop atTop := tend.comp (tend.comp tend)
  refine ⟨Q,tq, fun ε he => ?_⟩
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  filter_upwards [tq.eventually (eventually_ge_atTop (10*(K+1)))] with n hn
  let q := Q n
  let T := n.sqrt
  let D := (2*q+1)*T
  let B := fun j => (bin (sample UM n) q j).card
  change 10*(K+1) ≤ q at hn
  have hq : 0 < q := by omega
  have ht : q*q*q ≤ T := by
    have a : q*q ≤ T.sqrt := Nat.sqrt_le _
    have b : q ≤ T.sqrt := le_trans (by nlinarith) a
    exact (Nat.mul_le_mul a b).trans (Nat.sqrt_le _)
  have t : 0 < T := lt_of_lt_of_le (by positivity) ht
  have lo : ∀ j, j < q → T*T ≤ q*B j + D := fun j hj => lower n q j hq hj
  have up : ∀ j, q*B j + (q-1)* (T*T) ≤ q*n + q*D := by
    intro j
    let I := (range q).erase j
    have hc : q-1 ≤ I.card := by
      by_cases hj : j ∈ range q
      · simp [I,card_erase_of_mem hj]
      · simp [I,erase_eq_of_notMem hj]
    have hc' : I.card ≤ q := (card_le_card (erase_subset _ _)).trans (card_range _).le
    have h := sum_le_sum (s := I) (fun i hi => lo i (mem_range.mp (mem_of_mem_erase hi)))
    rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
    have s : B j + ∑ i ∈ I, B i ≤ n := by
      rw [← sum_insert (notMem_erase j (range q))]
      exact (total _ _ _).trans (size _ _)
    nlinarith [Nat.mul_le_mul_left q s, Nat.mul_le_mul_right (T*T) hc,
      Nat.mul_le_mul_right D hc']
  have gap : K*(q*(3*T)+q*D+D)+D < T*T := by
    have a : 3*q + q*(2*q+1)+(2*q+1) ≤ 9*(q*q) := by nlinarith
    have b : K*(3*q + q*(2*q+1)+(2*q+1))+(2*q+1) < T := by
      nlinarith [Nat.mul_le_mul_left K a, Nat.mul_le_mul_right (q*q) hn]
    unfold D
    nlinarith [Nat.mul_lt_mul_of_pos_right b t]
  have un : ∀ j, q*B j ≤ T*T + q*(3*T)+q*D := by
    intro j
    have a : n ≤ T*T+3*T := by
      have h : n < (T+1)*(T+1) := Nat.lt_succ_sqrt _
      nlinarith
    have b := Nat.mul_le_mul_left q a
    have c := congrArg (· * (T*T)) (Nat.sub_add_cancel hq)
    nlinarith [up j]
  have mid := lo (q/2) (by omega)
  have pos : 0 < B (q/2) := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at mid
    omega
  refine ⟨pos, fun j => ?_⟩
  change |(B j:ℝ)/B (q/2) - (if j < q then 1 else 0)| < ε
  have key : (K:ℝ) * |(B j:ℝ) - (if j < q then 1 else 0) * B (q/2)| < B (q/2) := by
    have bd : K*(q*(3*T)+q*D+D) < q*B (q/2) := by omega
    by_cases hj : j < q
    · rw [if_pos hj, one_mul]
      rcases le_total (B j) (B (q/2)) with h|h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), mul_sub, sub_lt_iff_lt_add]
        norm_cast
        apply Nat.lt_of_mul_lt_mul_left (a := q)
        nlinarith [Nat.mul_le_mul_left K (lo j hj), Nat.mul_le_mul_left K (un (q/2))]
      · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), mul_sub, sub_lt_iff_lt_add]
        norm_cast
        apply Nat.lt_of_mul_lt_mul_left (a := q)
        nlinarith [Nat.mul_le_mul_left K mid, Nat.mul_le_mul_left K (un j)]
    · rw [if_neg hj, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
      norm_cast
      have u := up j
      have s : B j + ∑ i ∈ range q, B i ≤ n := by
        rw [← sum_insert (by simpa using hj : j ∉ range q)]
        exact (total _ _ _).trans (size _ _)
      have h := sum_le_sum (s := range q) (fun i hi => lo i (mem_range.mp hi))
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul,card_range] at h
      have a : n ≤ T*T+3*T := by
        have h : n < (T+1)*(T+1) := Nat.lt_succ_sqrt _
        nlinarith
      have b : q*B j ≤ q*(3*T)+q*D+D := by nlinarith [Nat.mul_le_mul_left q (s.trans a)]
      apply Nat.lt_of_mul_lt_mul_left (a := q)
      nlinarith [Nat.mul_le_mul_left K b]
  rw [div_sub' (by positivity : (B (q/2):ℝ) ≠ 0), mul_comm (B (q/2):ℝ), abs_div,
    abs_of_pos (by positivity : (0:ℝ) < B (q/2)), div_lt_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right ((div_lt_iff₀ he).mp hK).le
    (abs_nonneg ((B j:ℝ) - (if j < q then 1 else 0) * B (q/2)))
  nlinarith [mul_lt_mul_of_pos_left key he]

noncomputable def spike (p : ℕ) : ℝ := ((p+2:ℕ):ℝ)/(p+1:ℕ)

theorem peaks {M} (hM : Optimal M) : Peaks M := by
  classical
  intro A
  obtain ⟨c,hc,h⟩ := hM.2 (ratM (· + 2) (· + 1))
    (ratP (Primrec.nat_add.comp Primrec.id (Primrec.const _))
      (Primrec.nat_add.comp Primrec.id (Primrec.const _)))
  let D := 8*c*(A+1)
  have hd : 2 ≤ D := by unfold D; nlinarith
  refine ⟨2*c*(D+1), fun n q hn hq => ?_⟩
  have dq : D ≤ q := by nlinarith
  let m := n / (2*c)
  have dm : D+1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).2 (by rwa [mul_comm])
  let s := sample M n
  let B := fun i => (bin s q i).card
  let L := Ico q (q+q/D+1)
  let I := Ico q (2*q)
  have incl : L ⊆ I := by
    intro i hi
    have := mem_Ico.mp hi
    have hh := Nat.div_lt_self (show 0 < q by omega) (show 1 < D by omega)
    exact mem_Ico.mpr (by omega)
  have mass : m ≤ ∑ j ∈ L, B j := by
    have inj : Function.Injective (fun i => spike (D+i)) := by
      intro i j e
      unfold spike at e
      have hh := (div_eq_div_iff (by positivity) (by positivity)).mp e
      norm_cast at hh
      nlinarith
    rw [← card_range m, ← card_image_of_injective _ inj]
    apply le_trans _ (card_biUnion_le (s := L) (t := bin s q))
    apply card_le_card
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    replace hi := mem_range.mp hi
    let p := D+i
    have mem : spike p ∈ s := by
      obtain ⟨r,hr,hr'⟩ := h p (spike p) (ratD (by omega) (by omega) (fun _ => rfl))
      have hh : c*(p+1) ≤ n := by
        have hp : p+1 ≤ 2*m := by unfold p; omega
        nlinarith [Nat.mul_le_mul_left c hp, show m*(2*c) ≤ n from Nat.div_mul_le_self n (2*c)]
      exact inside (hr.trans_le hh) hr'
    have left : (q:ℝ) ≤ q * spike p := by
      unfold spike
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      norm_cast
      nlinarith
    have right : (q:ℝ)*spike p < ((q+q/D+1:ℕ):ℝ) := by
      unfold spike
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      norm_cast
      have a := Nat.lt_mul_div_succ q (show 0 < D by omega)
      have b : D ≤ p+1 := by unfold p; omega
      nlinarith [Nat.mul_le_mul_right (q/D+1) b]
    exact mem_biUnion.mpr ⟨⌊(q:ℝ)*spike p⌋₊,
      mem_Ico.mpr ⟨Nat.le_floor left, (Nat.floor_lt ((Nat.cast_nonneg q).trans left)).mpr right⟩,
      mem_filter.mpr ⟨mem, Nat.floor_le ((Nat.cast_nonneg q).trans left), Nat.lt_floor_add_one _⟩⟩
  by_contra! fail
  have bound : ∀ i ∈ I, m ≤ (q/D+1)*(A*B i) := by
    intro i hi
    have h' := sum_le_sum (s := L) (fun j hj => fail i hi j (incl hj))
    rw [sum_const, smul_eq_mul] at h'
    have hl : L.card = q/D+1 := by simp [L,Nat.card_Ico, add_assoc]
    rw [hl] at h'
    exact mass.trans h'
  have all := sum_le_sum bound
  rw [sum_const, smul_eq_mul, ← mul_sum, ← mul_sum, show I.card = q by simp [I,Nat.card_Ico]; omega] at all
  have small : q*m ≤ (q/D+1)*(A*n) :=
    all.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ((total s q I).trans (size _ _))))
  have nm : n < 4*c*m := by
    have h' : n < 2*c*(m+1) := Nat.lt_mul_div_succ n (by omega)
    nlinarith
  have len : (q/D+1)*D ≤ 2*q := by nlinarith [Nat.div_mul_le_self q D]
  have lt : 2*(A*n) < D*m := by
    unfold D
    nlinarith [Nat.mul_le_mul_left A nm.le, Nat.mul_pos hc (show 0 < m by omega)]
  have strict := Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos (q/D))
  nlinarith [Nat.mul_le_mul_right m len]

theorem rough {M} (h : Peaks M) : ¬ Smooth M := by
  rintro ⟨q,s,f,tq,hs,hf,hp,conv⟩
  have hc : ContinuousOn f (Set.Icc 1 2) :=
    hf.mono fun x hx => show 0 < x from lt_of_lt_of_le zero_lt_one hx.1
  have ne : (Set.Icc (1:ℝ) 2).Nonempty := ⟨1, by norm_num⟩
  obtain ⟨a,ha,la⟩ := isCompact_Icc.exists_isMinOn ne hc
  obtain ⟨b,hb,ub⟩ := isCompact_Icc.exists_isMaxOn ne hc
  have pa := hp a (lt_of_lt_of_le zero_lt_one ha.1)
  obtain ⟨A,hA⟩ := exists_nat_gt ((f b+f a/2)/(f a/2))
  rw [div_lt_iff₀ (by positivity)] at hA
  obtain ⟨N,hN⟩ := h A
  obtain ⟨n,hn,hq,hn'⟩ := ((eventually_ge_atTop N).and
    ((tq.eventually (eventually_ge_atTop (N+1))).and
      (conv 1 2 zero_lt_one (by norm_num) (f a/2) (by positivity)))).exists
  obtain ⟨i,hi,j,hj,hij⟩ := hN n (q n) hn (by omega)
  have bd : ∀ l ∈ Ico (q n) (2*q n), f a/2 ≤ s n * (bin (sample M n) (q n) l).card ∧
      s n * (bin (sample M n) (q n) l).card ≤ f b+f a/2 := by
    intro l hl
    replace hl := mem_Ico.mp hl
    have pq : 0 < q n := by omega
    have hx : (l:ℝ)/q n ∈ Set.Icc (1:ℝ) 2 := by
      rw [Set.mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), one_mul]
      exact ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2.le⟩
    have low : f a ≤ f ((l:ℝ)/q n) := la hx
    have high : f ((l:ℝ)/q n) ≤ f b := ub hx
    constructor <;> linarith [abs_lt.mp (hn' l hx)]
  have hh : (A:ℝ) * (bin (sample M n) (q n) i).card < (bin (sample M n) (q n) j).card :=
    by exact_mod_cast hij
  nlinarith only [hA, mul_lt_mul_of_pos_left hh (hs n), (bd j hj).2,
    mul_le_mul_of_nonneg_left (bd i hi).1 (Nat.cast_nonneg A)]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_81797.main := by
  exact ⟨fun _ h => ⟨peaks h, rough (peaks h)⟩, UM, UM_universal, flat⟩

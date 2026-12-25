import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

/- The 17²,19,47 branch of @AndrewRegnier's reduction.

Write n = B*p*q*r*s*m with four distinct tail primes. Deficiency of
proper divisors bounds m by AM–GM. To close gaps in a subset-sum
interval we sieve by the prefix divisor sum, then use the congruences
from one repeated prime power or from the two smallest primes of a simple tail.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def Reaches (D : Finset ℕ) (t : ℕ) : Prop :=
  ∃ S ⊆ D, ∑ d ∈ S, d = t

private lemma Reaches.mono {D E : Finset ℕ} {t : ℕ} (h : Reaches D t) (sub : D ⊆ E) :
    Reaches E t := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨S,hS.trans sub,e⟩

private lemma Reaches.add {D : Finset ℕ} {t : ℕ} (h : Reaches D t) {d : ℕ} (fresh : d ∉ D) :
    Reaches (insert d D) (d+t) := by
  obtain ⟨S,hS,e⟩ := h
  exact ⟨insert d S,insert_subset_insert d hS,by rw [sum_insert (fun hd => fresh (hS hd)),e]⟩

-- Bit t records whether a subset has sum t.
private def mask : List ℕ → ℕ
  | [] => 1
  | d::ds => let n := mask ds; n ||| (n <<< d)

private lemma mask_sound (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (bit : (mask ds).testBit t = true) : Reaches ds.toFinset t := by
  induction ds generalizing t with
  | nil =>
    change ((2:ℕ)^0).testBit t = true at bit
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at bit
    exact ⟨∅,empty_subset _,by simpa using bit⟩
  | cons d ds ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    simp only [mask,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at bit
    rcases bit with h | ⟨le,h⟩
    · exact (ih nd t h).mono (subset_insert _ _)
    · simpa only [Nat.add_sub_of_le le] using (ih nd (t-d) h).add
        (d := d) (by simpa using fresh)

private def chain (lo : ℕ) : ℕ → List ℕ → ℕ
  | hi, [] => hi
  | hi, d::ds => if d+lo ≤ hi+1 then chain lo (hi+d) ds else 0

private def Covers (D : Finset ℕ) (lo hi : ℕ) :=
  ∀ t : ℕ, lo ≤ t → t ≤ hi → Reaches D t

private lemma grow (lo hi : ℕ) (xs ds : List ℕ) (nd : (ds ++ xs).Nodup)
    (h : Covers xs.toFinset lo hi) (pos : 0 < lo) :
    Covers (ds ++ xs).toFinset lo (chain lo hi ds) := by
  induction ds generalizing xs hi with
  | nil => simpa [chain] using h
  | cons d ds ih =>
    change (d :: (ds ++ xs)).Nodup at nd
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    simp only [List.mem_append,not_or] at fresh
    rw [chain]
    split
    · rename_i hb
      have nd' : (ds ++ d :: xs).Nodup := by
        obtain ⟨nd₁,nd₂,disj⟩ := List.nodup_append.mp nd
        refine List.nodup_append.mpr ⟨nd₁,List.nodup_cons.mpr ⟨fresh.2,nd₂⟩,?_⟩
        intro a ha b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact fun e => fresh.1 (e ▸ ha)
        · exact disj a ha b hb
      have sub : (ds ++ d :: xs).toFinset ⊆ (d :: ds ++ xs).toFinset := by
        intro a hmem
        simp at hmem ⊢
        tauto
      have step : Covers (d :: xs).toFinset lo (hi+d) := by
        rw [List.toFinset_cons]
        intro t hl hu
        by_cases ht : t ≤ hi
        · exact (h t hl ht).mono (subset_insert _ _)
        · have eq : d + (t-d) = t := by omega
          simpa only [eq] using (h (t-d) (by omega) (by omega)).add
            (d := d) (by simpa using fresh.2)
      exact fun t l u => (ih _ _ nd' step _ l u).mono sub
    · intro t ht hu
      omega

private lemma dilate {b p H : ℕ} (bp : 0 < b) (pp : p.Prime) (np : ¬ p ∣ b)
    (room : 16*p + 16 ≤ H) (cov : Covers b.divisors 16 H) :
    Covers (b*p).divisors 16 (H*p) := by
  intro t low high
  have pos := pp.pos
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-16)/p
  have jlo : 16 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 16).trans high)
  let i := 16 + (t-16)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-16) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  obtain ⟨V,hV,eV⟩ := cov j jlo jhi
  have disj : Disjoint U (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,_,rfl⟩ := mem_image.mp h₂
    exact np (dvd_trans (dvd_mul_right p r) (Nat.mem_divisors.mp (hU h₁)).1)
  refine ⟨U ∪ V.image (p * ·),union_subset (hU.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      eU,← mul_sum,eV,eq]

-- Separate multiples of p from the divisors prime to p. The latter divide
-- n / p^e, which sharpens the excess estimate whenever an exponent repeats.
private lemma excess_bound {n p e : ℕ} (hn : 0 < n) (hp : p.Prime)
    (pe : 0 < e) (dvd : p^e ∣ n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) :
    σ 1 n < 2*n + 2*(n / p^e) := by
  have def_lt {d : ℕ} (hd : d ∣ n) (big : 1 < d) : σ 1 (n/d) < 2*(n/d) := by
    have bad := prim (n/d) (Nat.mem_properDivisors.mpr
      ⟨Nat.div_dvd_of_dvd hd, Nat.div_lt_self hn big⟩)
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at bad
    omega
  have pd : p ∣ n := dvd_trans (dvd_pow_self p pe.ne') dvd
  have hl := Nat.mul_lt_mul_of_pos_left (def_lt pd hp.one_lt) hp.pos
  rw [show p*(2*(n/p)) = 2*n by rw [mul_left_comm,Nat.mul_div_cancel' pd]] at hl
  have hr := def_lt dvd (one_lt_pow₀ hp.one_lt pe.ne')
  refine lt_of_le_of_lt ?_ (Nat.add_lt_add hl hr)
  simp only [sigma_one_apply]
  let S := (n/p).divisors.image (p * ·)
  have sub : n.divisors ⊆ S ∪ (n / p^e).divisors := by
    intro d hd
    have div := (Nat.mem_divisors.mp hd).1
    rw [mem_union]
    by_cases hit : p ∣ d
    · obtain ⟨q,rfl⟩ := hit
      exact .inl (mem_image.mpr ⟨q,Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd pd).mpr div,(Nat.div_pos (Nat.le_of_dvd hn pd) hp.pos).ne'⟩,rfl⟩)
    · have co := (hp.coprime_iff_not_dvd.mpr hit).symm.pow_right e
      have div' : d ∣ (n / p^e) * p^e := by rwa [Nat.div_mul_cancel dvd]
      exact .inr (Nat.mem_divisors.mpr ⟨co.dvd_of_dvd_mul_right div',
        (Nat.div_pos (Nat.le_of_dvd hn dvd) (pow_pos hp.pos _)).ne'⟩)
  have total : ∑ i ∈ S, i = p * ∑ i ∈ (n/p).divisors, i := by
    unfold S
    rw [sum_image (by exact fun _ _ _ _ eq => Nat.mul_left_cancel hp.pos eq),mul_sum]
  rw [← total]
  refine (sum_le_sum_of_subset sub).trans ?_
  rw [← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i := 1) hp

private lemma extend {p q b : ℕ} (pp : p.Prime) (qq : q.Prime) (q_lt : q < p)
    (n : ¬ p ∣ b) : ¬ p ∣ b*q := by
  rw [pp.dvd_mul]
  exact not_or.mpr ⟨n,fun d => q_lt.not_ge (Nat.le_of_dvd qq.pos d)⟩

private lemma proper {m n : ℕ} (prim : ∀ d ∈ n.properDivisors, d.Deficient)
    (d : m ∣ n) (h : m < n) : σ 1 m < 2*m := by
  have v := prim _ (Nat.mem_properDivisors.mpr ⟨d,h⟩)
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self,two_mul]
  exact Nat.add_lt_add_right v _
private lemma quad (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*x*y ≤ (x+y)^2 := by
    have v : (4:ℤ)*x*y ≤ ((x:ℤ)+y)^2 := by nlinarith [sq_nonneg ((x : ℤ)-y)]
    exact_mod_cast v
  calc
    256*(a*b*c*d) = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair (a+b) (c+d)) _
    _ = (a+b+c+d)^4 := by ring

private def trial : ℕ := 614889782588491410

private lemma hits {p : ℕ} (hp : p.Prime) {xs : List ℕ} (d : p ∣ xs.prod) :
    ∃ x ∈ xs, p ∣ x := by
  induction xs with
  | nil => exact False.elim (hp.not_dvd_one d)
  | cons a xs ih =>
    rw [List.prod_cons,hp.dvd_mul] at d
    rcases d with h|h
    · exact ⟨a,.head _,h⟩
    obtain ⟨x,hx,dx⟩ := ih h
    exact ⟨x,.tail _ hx,dx⟩

private lemma no_small {p : ℕ} (pp : p.Prime) (hp : 49 ≤ p) : p.gcd trial = 1 := by
  have h : ∀ x ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47],
      ¬ p ∣ x := by
    intro x hx h
    have s : ∀ y ∈ [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47],
        0 < (y : ℕ) ∧ y < 49 := by decide
    have := Nat.le_of_dvd (s x hx).1 h
    have := (s x hx).2
    omega
  apply pp.coprime_iff_not_dvd.mpr
  rw [show trial = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].prod by decide]
  intro d
  obtain ⟨x,hx,dx⟩ := hits pp d
  exact h x hx dx

private lemma parameter {P W C M v A w e K : ℕ}
    (eq : A*P+e = M*W) (lt : C*P < 10^21)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) : ∃ i < K, P = M*i+v ∧ W = A*i+w := by
  have d : A*P+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,eq⟩
  have g : A*v+e ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨w,cong⟩
  have j : P%M = v%M := Nat.ModEq.cancel_left_of_coprime cm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl e) (d.trans g.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_add_div P M
  rw [j,add_comm] at h
  refine ⟨P/M,?_,h.symm,?_⟩
  · by_contra! l
    have low := (Nat.add_le_add_right (Nat.mul_le_mul_left M l) v).trans h.le
    exact limit.not_gt ((Nat.mul_le_mul_left C low).trans_lt lt)
  · apply Nat.eq_of_mul_eq_mul_left mp
    rw [← eq]
    calc
      A*P+e = A*(M*(P/M)+v)+e := by rw [h]
      _ = M*(A*(P/M))+(A*v+e) := by ring
      _ = M*(A*(P/M)+w) := by rw [cong]; ring

private lemma plus_two {p : ℕ} (pp : p.Prime) (hp : 47 ≤ p) : ∃ a, p+1 = 2*a := by
  obtain ⟨k,h⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨k+1,by omega⟩


-- The multiplier p need not be coprime to b. The remainder i is below
-- 2p, so only p itself can collide with a scaled divisor. If it was
-- used, move it into the quotient before choosing the scaled subset.
private lemma rescale {b p H : ℕ} (bp : 0 < b) (lp : 16 ≤ p)
    (room : 16*p + 16 ≤ H) (cov : Covers b.divisors 16 H) :
    Covers (b*p).divisors 16 (H*p) := by
  intro t low high
  have pos : 0 < p := by omega
  have sb : b.divisors ⊆ (b*p).divisors :=
    Nat.divisors_subset_of_dvd (Nat.mul_pos bp pos).ne' (dvd_mul_right _ _)
  by_cases h : t ≤ H
  · exact (cov t low h).mono sb
  let j := (t-16)/p
  have jlo : 16 ≤ j := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have jhi : j ≤ H := by
    apply le_of_mul_le_mul_right _ pos
    exact (Nat.div_mul_le_self _ _).trans ((Nat.sub_le t 16).trans high)
  let i := 16 + (t-16)%p
  have ihi : i ≤ H := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  have eq : i + p*j = t := by
    have := Nat.div_add_mod (t-16) p
    unfold i j
    omega
  obtain ⟨U,hU,eU⟩ := cov i (by unfold i; omega) ihi
  have lt : i < 2*p := by
    have := Nat.mod_lt (t-16) pos
    unfold i
    omega
  obtain ⟨T,hT,small,miss,k,kl,ku,eqk⟩ : ∃ T ⊆ b.divisors, (∑ d ∈ T, d) < 2*p ∧ p ∉ T ∧
      ∃ k, 16 ≤ k ∧ k ≤ H ∧ (∑ d ∈ T, d) + p*k = t := by
    by_cases used : p ∈ U
    · have e := sum_erase_add _ (fun d : ℕ => d) used
      have bound : j+1 ≤ H := by
        apply Nat.le_of_mul_le_mul_left _ pos
        rw [Nat.mul_succ,mul_comm p H]
        omega
      exact ⟨U.erase p,(erase_subset p U).trans hU,by omega,notMem_erase _ _,
        j+1,by omega,bound,by rw [Nat.mul_succ]; omega⟩
    · exact ⟨U,hU,by omega,used,j,jlo,jhi,by rw [eU]; exact eq⟩
  obtain ⟨V,hV,eV⟩ := cov k kl ku
  have disj : Disjoint T (V.image (p * ·)) := by
    apply disjoint_left.mpr
    intro d h₁ h₂
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h₂
    have h := (single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h₁).trans_lt small
    rw [mul_comm 2] at h
    have rpos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hr)).1 bp
    have := Nat.lt_of_mul_lt_mul_left h
    rw [show r = 1 by omega,mul_one] at h₁
    exact miss h₁
  refine ⟨T ∪ V.image (p * ·),union_subset (hT.trans sb) ?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hd
    rw [mul_comm p r]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp (hV hr)).1
      (dvd_refl p),(Nat.mul_pos bp pos).ne'⟩
  · rw [sum_union disj,sum_image (by exact fun _ _ _ _ e => Nat.mul_left_cancel pos e),
      ← mul_sum,eV,eqk]

private def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => geom p n + p^(n+1)

private lemma geom_eq (p n : ℕ) : geom p n = ∑ i ∈ range (n+1), p^i := by
  induction n with
  | zero => simp [geom]
  | succ n ih => rw [geom,ih,← sum_range_succ]

private def B : ℕ := 81*7*289*19*47

private def seed : List ℕ := [1,3,7,9,17,19,21,27,47,51,57,63]
private def more : List ℕ :=
  [81,119,133,141,153,171,189,289,323,329,
   357,399,423,459,513,567,799,867,893,969,
   987,1071,1197,1269,1377,1539,2023,2261,2397,2601,
   2679,2907,2961,3213,3591,3807,5491,5593,6069,6251,
   6783,7191,7803,8037,8721,8883,9639,10773,13583,15181,
   16473,16779,18207,18753,20349,21573,23409,24111,26163,26649,
   38437,40749,45543,49419,50337,54621,56259,61047,64719,72333,
   95081,106267,115311,122247,136629,148257,151011,163863,168777,183141,
   258077,285243,318801,345933,366741,409887,444771,453033,506331,774231,
   855729,956403,1037799,1100223,1229661,1806539,2322693,2567187,2869209,3113397,
   5419617,6968079,7701561,8607627,16258851,20904237,48776553]

private lemma base_interval (t : ℕ) (ht : t ≤ 100000000) (low : 16 ≤ t ∨ (t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15)) :
    Reaches B.divisors t := by
  have hd : (more ++ seed).Nodup := by decide +kernel
  have dvd : ∀ d ∈ more ++ seed, d ∣ B := by decide +kernel
  have long : 100000000 ≤ chain 16 306 more := by decide +kernel
  have cert : ((mask seed ||| 2^2 ||| 2^5 ||| 2^6 ||| 2^14 ||| 2^15) &&& (2^307-1)) = 2^307-1 := by
    decide +kernel
  have sub : (more ++ seed).toFinset ⊆ B.divisors := by
    exact fun d h => Nat.mem_divisors.mpr ⟨dvd d (List.mem_toFinset.mp h),by decide⟩
  have hseed (u : ℕ) (hu : u ≤ 306) (hl : 16 ≤ u ∨ (u ≠ 2 ∧ u ≠ 5 ∧ u ≠ 6 ∧ u ≠ 14 ∧ u ≠ 15)) :
      Reaches seed.toFinset u := by
    apply mask_sound _ (List.nodup_append.mp hd).2.1
    have bit := congrArg (fun n : ℕ => n.testBit u) cert
    have h : u < 307 := by omega
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,
      decide_eq_true h,Bool.and_true,Bool.or_eq_true,decide_eq_true_eq] at bit
    rcases bit with ((((yes|e)|e)|e)|e)|e <;> first | exact yes | omega
  by_cases small : t ≤ 306
  · exact (hseed t small low).mono (fun _ h => sub (List.mem_toFinset.mpr
      (List.mem_append_right _ (List.mem_toFinset.mp h))))
  have h : Covers seed.toFinset 16 306 := fun u l r => hseed u r (.inl l)
  exact (grow 16 306 seed more hd h (by decide) t (by omega) (ht.trans long)).mono sub

private def factor (b c d : ℕ) := 7^b*19^c*47^d

private def total (b c d : ℕ) :=
  121*geom 7 (1+b)*geom 17 (2)*geom 19 (1+c)*geom 47 (1+d)

private lemma prefix_sigma (b c d : ℕ) : σ 1 (B*factor b c d) = total b c d := by
  have h₁ := (show Nat.Coprime 81 7 by decide).pow_right (1+b)
  have h₂ := ((show Nat.Coprime 81 17 by decide).mul_left
    ((show Nat.Coprime 7 17 by decide).pow_left (1+b))).pow_right (2)
  have h₃ := (((show Nat.Coprime 81 19 by decide).mul_left
    ((show Nat.Coprime 7 19 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 17 19 by decide).pow_left (2))).pow_right (1+c)
  have h₄ := ((((show Nat.Coprime 81 47 by decide).mul_left
    ((show Nat.Coprime 7 47 by decide).pow_left (1+b))).mul_left
    ((show Nat.Coprime 17 47 by decide).pow_left (2))).mul_left
    ((show Nat.Coprime 19 47 by decide).pow_left (1+c))).pow_right (1+d)
  rw [show B*factor b c d = 81*7^(1+b)*17^(2)*19^(1+c)*47^(1+d) by unfold B factor; ring,
    isMultiplicative_sigma.map_mul_of_coprime h₄,isMultiplicative_sigma.map_mul_of_coprime h₃,
    isMultiplicative_sigma.map_mul_of_coprime h₂,isMultiplicative_sigma.map_mul_of_coprime h₁,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 17),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 47),show 81 = 3^4 by rfl,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  unfold total
  simp only [geom_eq]
  rw [show (∑ i ∈ range (4+1), 3^i : ℕ) = 121 by decide]

private lemma coprime_B {p : ℕ} (hp : p.Prime) (lp : 49 ≤ p) : ¬p ∣ B := by
  rw [show B = 3^4*7*17^2*19*47 by rfl]
  simp only [hp.dvd_mul]
  rintro ((((h|h)|h)|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 17) (hp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide) h; omega
  · have := Nat.le_of_dvd (by decide) h; omega

private lemma amgm {p q r s a : ℕ}
    (h : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s) :
    (4*a)^4 < p*q*r*s := by
  let t := p*q*r*s
  let u := p*q*r+p*q*s+p*r*s+q*r*s
  have ag : 256*t^3 ≤ u^4 := by
    unfold u t
    convert quad (p*q*r) (p*q*s) (p*r*s) (q*r*s) using 1
    ring
  have lt : (4*a)^4*t^3 < t*t^3 := by
    calc
      (4*a)^4*t^3 = a^4*(256*t^3) := by ring
      _ ≤ a^4*u^4 := Nat.mul_le_mul_left _ ag
      _ = (a*u)^4 := by rw [mul_pow]
      _ < t^4 := Nat.pow_lt_pow_left h (by decide)
      _ = t*t^3 := by ring
  exact Nat.lt_of_mul_lt_mul_right lt

-- For a deficient product C*p*q*r*s the reciprocal sum is less than
-- the relative shortfall of the prefix divisor sum from 2*C.
private lemma low {C a p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 49 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1))
    (hm : 1 < m) (eq : n = C*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : a*(p*q*r+p*q*s+p*r*s+q*r*s) < p*q*r*s := by
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have d := proper prim (show C*p*q*r*s ∣ n from ⟨m,eq⟩)
    (by rw [eq]; exact lt_mul_of_one_lt_right (by positivity) (by omega))
  have c₁ := (pp.coprime_iff_not_dvd.mpr (cp pp hp)).symm
  have c₂ := (pq.coprime_iff_not_dvd.mpr (extend pq pp hpq (cp pq (by omega)))).symm
  have c₃ := (pr.coprime_iff_not_dvd.mpr (extend pr pq hqr
    (extend pr pp (by omega) (cp pr (by omega))))).symm
  have c₄ := (ps.coprime_iff_not_dvd.mpr (extend ps pr hrs (extend ps pq (by omega)
    (extend ps pp (by omega) (cp ps (by omega)))))).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime c₄,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pq,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp] at d
  suffices 2*C*(a*(p*q*r+p*q*s+p*r*s+q*r*s)) < 2*C*(p*q*r*s) from
    Nat.lt_of_mul_lt_mul_left this
  have ex : p*q*r*s+(p*q*r+p*q*s+p*r*s+q*r*s) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
    clear * - p q r s
    ring_nf
    omega
  have h := Nat.mul_le_mul weight ex
  have v := Nat.mul_lt_mul_of_pos_right d (Nat.succ_pos a)
  linarith only [h,v]

private lemma mass {C a L p q r s n m : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 49 ≤ x → ¬x ∣ C)
    (weight : 2*C*a ≤ σ 1 C*(a+1)) (limit : 10^21 ≤ C*(4*a)^4*(L+1))
    (lp : 0 < L) (eq : n = C*p*q*r*s*m) (lt : n < 10^21)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : m ≤ L := by
  by_contra! bad
  have lower := low pp pq pr ps hp hpq hqr hrs bp cp weight (by omega) eq prim
  have aux := Nat.mul_le_mul (Nat.mul_le_mul_left C (amgm lower).le) bad
  rw [eq,show C*p*q*r*s = C*(p*q*r*s) by ring] at lt
  exact lt.not_ge (limit.trans aux)

private lemma reach {C H p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (bp : 0 < C) (cp : ∀ {x : ℕ}, x.Prime → 49 ≤ x → ¬x ∣ C)
    (a : Covers C.divisors 16 H) (hl : 100000000 ≤ H)
    (lp : p ≤ 150000) (lqq : q ≤ 10000000) (size : r ≤ 500000000) (small : s ≤ 900000000) : Covers (C*p*q*r*s).divisors 16 (H*p*q*r*s) := by
  have poq := pq.pos
  have por := pr.pos
  have np := cp pp (by omega)
  have nq := extend pq pp hpq (cp pq (by omega))
  have nr := extend pr pq hqr (extend pr pp (by omega) (cp pr (by omega)))
  have ns := extend ps pr hrs (extend ps pq (by omega) (extend ps pp
    (by omega) (cp ps (by omega))))
  have b := dilate bp pp np (by omega) a
  have h₀ := Nat.mul_le_mul hl hp
  have c := dilate (by positivity) pq nq (by omega) b
  have lq := Nat.mul_le_mul h₀ (hp.trans hpq.le)
  have d := dilate (by positivity) pr nr (by omega) c
  have lr := Nat.mul_le_mul lq ((hp.trans hpq.le).trans hqr.le)
  exact dilate (by positivity) ps ns (by omega) d

private lemma bound_by_power {n t m p q r s k e H : ℕ} (pos : 0 < n)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (eq : σ 1 n = 2*n+t)
    (eqm : n = B*p*q*r*s*m) (pk : k.Prime) (ep : 0 < e) (dvd : k^e ∣ n)
    (cost : 2*B*m ≤ H*k^e) : t ≤ H*p*q*r*s := by
  have lt := excess_bound pos pk ep dvd prim
  rw [eq] at lt
  have h : t ≤ 2*(n/k^e) := by clear * - lt; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pk.pos e)
  calc
    t*k^e ≤ (2*(n/k^e))*k^e := Nat.mul_le_mul_right _ h
    _ = 2*B*m*(p*q*r*s) := by rw [mul_assoc,Nat.div_mul_cancel dvd,eqm]; ring
    _ ≤ H*k^e*(p*q*r*s) := Nat.mul_le_mul_right _ cost
    _ = H*p*q*r*s*k^e := by ring

private lemma product_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    σ 1 (p*q*r*s) = (p+1)*(q+1)*(r+1)*(s+1) := by
  have c₁ := (Nat.coprime_primes pp pq).mpr hpq.ne
  have c₂ := ((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).mul_left
    ((Nat.coprime_primes pq pr).mpr hqr.ne)
  have c₃ := (((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).mul_left
    ((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne)).mul_left
    ((Nat.coprime_primes pr ps).mpr hrs.ne)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,sigma_prime ps,
    isMultiplicative_sigma.map_mul_of_coprime c₂,sigma_prime pr,
    isMultiplicative_sigma.map_mul_of_coprime c₁,sigma_prime pp,sigma_prime pq]

private lemma product_pow_sigma {p q r s : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime)
    (ps : s.Prime) (hpq : p < q) (hqr : q < r) (hrs : r < s) (i j k l : ℕ) :
    σ 1 (p^i*q^j*r^k*s^l) = σ 1 (p^i) * σ 1 (q^j) * σ 1 (r^k) * σ 1 (s^l) := by
  have c₁ := ((Nat.coprime_primes pp pq).mpr hpq.ne).pow_left i |>.pow_right j
  have c₂ := (((Nat.coprime_primes pp pr).mpr (hpq.trans hqr).ne).pow_left i |>.pow_right k).mul_left
    (((Nat.coprime_primes pq pr).mpr hqr.ne).pow_left j |>.pow_right k)
  have c₃ := ((((Nat.coprime_primes pp ps).mpr ((hpq.trans hqr).trans hrs).ne).pow_left i |>.pow_right l).mul_left
    (((Nat.coprime_primes pq ps).mpr (hqr.trans hrs).ne).pow_left j |>.pow_right l)).mul_left
    (((Nat.coprime_primes pr ps).mpr hrs.ne).pow_left k |>.pow_right l)
  rw [isMultiplicative_sigma.map_mul_of_coprime c₃,
    isMultiplicative_sigma.map_mul_of_coprime c₂,isMultiplicative_sigma.map_mul_of_coprime c₁]

private lemma parts (a b c d : ℕ) :
    a ∣ a*b*c*d ∧ b ∣ a*b*c*d ∧ c ∣ a*b*c*d ∧ d ∣ a*b*c*d :=
  ⟨⟨b*c*d,by ring⟩,⟨a*c*d,by ring⟩,⟨a*b*d,by ring⟩,dvd_mul_left _ _⟩

private def Exceptional (C S t : ℕ) : Prop :=
    (t = 6 ∧ C = 146329659 ∧ S = 285288960) ∨
    (t = 2 ∧ C = 6877493973 ∧ S = 13414524640) ∨
    (t = 6 ∧ C = 6877493973 ∧ S = 13414524640) ∨
    (t = 14 ∧ C = 6877493973 ∧ S = 13414524640) ∨
    (t = 6 ∧ C = 130672385487 ∧ S = 255546694392) ∨
    (t = 6 ∧ C = 52825006899 ∧ S = 103274603520) ∨
    (t = 6 ∧ C = 1003675131081 ∧ S = 1962231731328) ∨
    (t = 6 ∧ C = 7170153291 ∧ S = 14264448000) ∨
    (t = 2 ∧ C = 336997204677 ∧ S = 670726232000) ∨
    (t = 6 ∧ C = 336997204677 ∧ S = 670726232000) ∨
    (t = 14 ∧ C = 336997204677 ∧ S = 670726232000) ∨
    (t = 6 ∧ C = 50191073037 ∧ S = 99886797120)

private instance (C S t : ℕ) : Decidable (Exceptional C S t) := by
  unfold Exceptional; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma exceptions {b c d t : ℕ} (m : factor b c d ≤ 12802)
    (g : Nat.gcd (2*(B*factor b c d)) (total b c d) ∣ t) (gap : t ∈ [2,5,6,14,15]) :
    Exceptional (B*factor b c d) (total b c d) t := by
  have cert : ∀ y ∈ List.range 5, ∀ z ∈ List.range 4, ∀ w ∈ List.range 4,
      factor y z w ≤ 12802 → ∀ v ∈ [2,5,6,14,15], Nat.gcd (2*(B*factor y z w)) (total y z w) ∣ v →
      Exceptional (B*factor y z w) (total y z w) v := by decide +kernel
  obtain ⟨_,b₁,c₁,d₁⟩ := parts 1 (7^b) (19^c) (47^d)
  have pos : 0 < factor b c d := by unfold factor; positivity
  simp only [one_mul] at b₁ c₁ d₁
  have mb : b < 5 := by
    by_contra! e
    exact (show ¬7^5 ≤ (12802 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos b₁).trans m))
  have mc : c < 4 := by
    by_contra! e
    exact (show ¬19^4 ≤ (12802 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos c₁).trans m))
  have md : d < 4 := by
    by_contra! e
    exact (show ¬47^4 ≤ (12802 : ℕ) by decide) ((Nat.pow_le_pow_right (by decide) e).trans
      ((Nat.le_of_dvd pos d₁).trans m))
  exact cert b (List.mem_range.mpr mb)
    c (List.mem_range.mpr mc) d (List.mem_range.mpr md) m t gap g

private def qs : List ℕ :=
  [53,59,61,67,71,73,79,83,89,97,101,
   103,107,109,113,127,131,137,139,149,151,157,
   163,167,173,179,181,191,193,197,199,211,223,
   227,229,233,239,241,251,257,263,269,271,277,
   281,283,293,307,311,313,317,331,337,347,349,
   353,359,367,373,379,383,389,397,401,409,419,
   421,431,433,439,443,449,457,461,463,467,479,
   487,491,499,503,509,521,523,541,547,557,563,
   569,571,577,587,593,599,601,607,613,617,619,
   631,641,643,647,653,659,661,673,677,683,691,
   701,709,719,727,733,739,743,751,757,761,769,
   773,787,797,809,811,821,823,827,829,839,853,
   857,859,863,877,881,883,887,907,911,919,929,
   937,941,947,953,967,971,977,983,991,997,1009,
   1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,
   1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,
   1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,
   1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,
   1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,
   1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,
   1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,
   1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,
   1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,
   1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,
   1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,
   1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,
   1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,
   2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,
   2143,2153,2161,2179]

private def allQ : ℕ := 22420469811207554654465488808573941722054410346635971068136749976206046923075430189854728055958414439904289423824566953490122349131884150350836386877845804634029448011914056740020427547992594562314072051853961792394121853171402289777487008426983935760140393588862428840608416409492882080476561295005608161142376871542389712921751189053423879215937539754375579660717213104820904187541797737833552599869977131826998374987337491953818017072754139381713366263762523394511255345225779520761867585100811308055936685641486637233214515647554562785503233931562402719611132718910281033220861073563687934264195114952615981666824952587611823064250607903324483981190987954096066885011861857842061253314288280796685153511470467481511480560216498177132298342001863237987250918874712134370491709544572022912080004887498150130328999329896469313256242858355214993902933482827905967259368538323974353770522286705490105733571

private lemma second_list {q : ℕ} (hq : q.Prime) (m : 49 ≤ q) (v : q ≤ 2200) :
    q ∈ qs ∧ q ∣ allQ := by
  have cert : ∀ i ∈ List.range 2201, 49 ≤ i → Nat.gcd i trial = 1 → i ∣ allQ := by
    decide +kernel
  have d := cert q (List.mem_range.mpr (by omega)) m (no_small hq m)
  refine ⟨?_,d⟩
  rw [show allQ = qs.prod by decide +kernel] at d
  obtain ⟨x,hx,dx⟩ := hits hq d
  have h : ∀ y ∈ qs, y ≤ 2200 ∧ Nat.gcd y trial = 1 := by decide +kernel
  obtain ⟨a,da⟩ := dx
  have ma : a < 49 := by
    have := Nat.mul_le_mul_right a m
    have := (h x hx).1
    omega
  have sa : a = 1 := by
    have cd : Nat.gcd a trial = 1 := Nat.Coprime.of_dvd_left ⟨q,da.trans (Nat.mul_comm _ _)⟩ (h x hx).2
    have c : ∀ u ∈ List.range 49, Nat.gcd u trial = 1 → u = 1 := by decide +kernel
    exact c a (List.mem_range.mpr ma) cd
  simpa only [da,sa,mul_one] using hx

-- For a fixed excess and prefix, P = M*i+v is the product of the tail
-- primes, and W = A*i+w is the product of their successors divided by the appropriate power of two.
-- Combine p ∣ P and p+1 ∣ 2W modulo p(p+1) before testing q.
private def safe (M v A w K p i : ℕ) : Prop :=
  let P := M*i+v
  let W := A*i+w
  i < K → ¬3 ∣ P → p*p ≤ Nat.gcd P allQ →
    ∀ q ∈ qs, p < q → q ∣ P → ¬ (p+1)*(q+1) ∣ 4*W

private instance (M v A w K p i : ℕ) : Decidable (safe M v A w K p i) := by
  unfold safe; infer_instance

private def valid (M v A w K J p r : ℕ) : Prop :=
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := (p+1)*v + 2*p*w
  let D := L / L.gcd a
  L.gcd a ∣ b → K ≤ J*D ∧ r < D ∧ L ∣ a*r+b ∧
    ∀ j ∈ List.range J, safe M v A w K p (r+D*j)

private instance (M v A w K J p r : ℕ) : Decidable (valid M v A w K J p r) := by
  unfold valid; infer_instance

private def checked (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) :=
  (∀ i ∈ List.range 901, 49 ≤ i → Nat.gcd i trial = 1 → i ∈ rows.map Prod.fst) ∧
  ∀ r ∈ rows, valid M v A w K J r.1 r.2

private instance (M v A w K J : ℕ) (rows : List (ℕ × ℕ)) : Decidable (checked M v A w K J rows) := by
  unfold checked; infer_instance

private lemma linear {a b L r i K J : ℕ} (hl : 0 < L) (h : L ∣ a*i+b)
    (hi : i < K) (d : K ≤ J*(L / L.gcd a)) (hr : r < L / L.gcd a)
    (s : L ∣ a*r+b) : ∃ j ∈ List.range J, i = r + L / L.gcd a * j := by
  let D := L / L.gcd a
  have c : a*i+b ≡ a*r+b [MOD L] := (Nat.modEq_zero_iff_dvd.mpr h).trans
    (Nat.modEq_zero_iff_dvd.mpr s).symm
  have v : i % D = r % D := Nat.ModEq.cancel_left_div_gcd hl
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) c)
  rw [Nat.mod_eq_of_lt hr] at v
  refine ⟨i/D,List.mem_range.mpr ((Nat.div_lt_iff_lt_mul (by unfold D; omega)).mpr ?_),?_⟩
  · unfold D; omega
  · simpa only [v] using (Nat.mod_add_div i D).symm

private lemma no_pair {p q i M v A w K J : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : 49 ≤ p)
    (mp : p ≤ 900) (hpq : p < q) (mq : q ≤ 2200)
    {rows : List (ℕ × ℕ)} (hc : checked M v A w K J rows) (hi : i < K)
    (avoid : ¬3 ∣ M*i+v) (dp : p ∣ M*i+v) (dq : q ∣ M*i+v)
    (sp : p+1 ∣ 2*(A*i+w))
    (sq : (p+1)*(q+1) ∣ 4*(A*i+w)) : False := by
  let L := p*(p+1)
  let a := (p+1)*M + 2*p*A
  let b := ((p+1)*v + 2*p*w)
  have hl : 0 < L := Nat.mul_pos pp.pos (Nat.succ_pos _)
  have s : L ∣ a*i+b := by
    rw [show a*i+b = (M*i+v)*(p+1) + p*(2*(A*i+w)) by
      unfold a b; ring]
    exact dvd_add (Nat.mul_dvd_mul dp (dvd_refl _)) (Nat.mul_dvd_mul (dvd_refl _) sp)
  have t : L.gcd a ∣ b := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (Nat.gcd_dvd_right L a) i)).mpr ((Nat.gcd_dvd_left _ _).trans s)
  obtain ⟨r,hr,e⟩ := List.mem_map.mp (hc.1 p (List.mem_range.mpr (by omega)) hp (no_small pp hp))
  have hx := hc.2 r hr
  rw [e] at hx
  obtain ⟨d,u,h,hv⟩ := hx t
  obtain ⟨j,hj,hw⟩ := linear hl s hi d u h
  have ok : safe M v A w K p i := by rw [hw]; exact hv j hj
  obtain ⟨iq,aq⟩ := second_list pq (hp.trans hpq.le) mq
  have ap := (second_list pp hp (hpq.le.trans mq)).2
  have cp := (pq.coprime_iff_not_dvd.mpr (fun d => hpq.not_ge (Nat.le_of_dvd pp.pos d))).symm
  have g := Nat.dvd_gcd (cp.mul_dvd_of_dvd_of_dvd dp dq) (cp.mul_dvd_of_dvd_of_dvd ap aq)
  have pos : 0 < allQ := by decide
  exact ok hi avoid ((Nat.mul_le_mul_left p hpq.le).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ pos) g))
    q iq hpq dq sq

private def rows1_6 : List (ℕ × ℕ) :=
  [(53,0),(59,0),(61,1461),(67,0),(71,0),(73,112),(79,31),(83,0),
   (89,0),(97,0),(101,0),(103,2267),(107,0),(109,2226),(113,0),(127,5895),
   (131,0),(137,0),(139,0),(149,0),(151,0),(157,11940),(163,10355),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,15279),(197,0),(199,10451),(211,22231),
   (223,0),(227,0),(229,18776),(233,0),(239,0),(241,7671),(251,0),(257,0),
   (263,0),(269,0),(271,0),(277,25464),(281,0),(283,13225),(293,0),(307,0),
   (311,0),(313,33612),(317,0),(331,13745),(337,42424),(347,0),(349,0),(353,0),
   (359,0),(367,13279),(373,0),(379,0),(383,0),(389,0),(397,43414),(401,0),
   (409,45451),(419,0),(421,80287),(431,0),(433,0),(439,45291),(443,0),(449,0),
   (457,11734),(461,0),(463,66087),(467,0),(479,0),(487,52259),(491,0),(499,87101),
   (503,0),(509,0),(521,0),(523,85675),(541,4923),(547,60161),(557,0),(563,0),
   (569,0),(571,160659),(577,0),(587,0),(593,0),(599,0),(601,0),(607,0),
   (613,32961),(617,0),(619,72451),(631,28767),(641,0),(643,0),(647,0),(653,0),
   (659,0),(661,166965),(673,214460),(677,0),(683,0),(691,2253),(701,0),(709,248306),
   (719,0),(727,0),(733,186542),(739,95091),(743,0),(751,0),(757,235249),(761,0),
   (769,0),(773,0),(787,220381),(797,0),(809,0),(811,0),(821,0),(823,288715),
   (827,0),(829,189041),(839,0),(853,0),(857,0),(859,212551),(863,0),(877,190311),
   (881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve1_6 : checked 760770560 97277223 48776553 6236897 8983 5 rows1_6 := by decide +kernel

private def rows47_2 : List (ℕ × ℕ) :=
  [(53,0),(59,0),(61,0),(67,0),(71,0),(73,2379),(79,81),(83,0),
   (89,0),(97,0),(101,0),(103,3553),(107,0),(109,5641),(113,0),(127,1897),
   (131,0),(137,0),(139,0),(149,0),(151,0),(157,3955),(163,4997),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,2224),(197,0),(199,6521),(211,17345),
   (223,0),(227,0),(229,17806),(233,0),(239,0),(241,8556),(251,0),(257,0),
   (263,0),(269,0),(271,0),(277,23817),(281,0),(283,2665),(293,0),(307,0),
   (311,0),(313,48809),(317,0),(331,54305),(337,40148),(347,0),(349,0),(353,0),
   (359,0),(367,51041),(373,0),(379,0),(383,0),(389,0),(397,8391),(401,0),
   (409,56821),(419,0),(421,74028),(431,0),(433,0),(439,76701),(443,0),(449,0),
   (457,3790),(461,0),(463,54417),(467,0),(479,0),(487,43181),(491,0),(499,57671),
   (503,0),(509,0),(521,0),(523,91369),(541,34903),(547,20381),(557,0),(563,0),
   (569,0),(571,122659),(577,0),(587,0),(593,0),(599,0),(601,0),(607,0),
   (613,121324),(617,0),(619,134551),(631,125773),(641,0),(643,0),(647,0),(653,0),
   (659,0),(661,42467),(673,211356),(677,0),(683,0),(691,232351),(701,0),(709,59181),
   (719,0),(727,0),(733,48852),(739,49221),(743,0),(751,0),(757,156256),(761,0),
   (769,0),(773,0),(787,299883),(797,0),(809,0),(811,0),(821,0),(823,313025),
   (827,0),(829,152411),(839,0),(853,0),(857,0),(859,198481),(863,0),(877,20261),
   (881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve47_2 : checked 107316197120 65873101443 6877493973 4221560867 1 1 rows47_2 := by decide +kernel

private def rows47_6 : List (ℕ × ℕ) :=
  [(53,0),(59,204),(61,0),(67,0),(71,0),(73,1736),(79,244),(83,0),
   (89,0),(97,0),(101,0),(103,5304),(107,0),(109,4934),(113,0),(127,5692),
   (131,2734),(137,887),(139,0),(149,2064),(151,0),(157,11866),(163,1626),(167,0),
   (173,4970),(179,0),(181,0),(191,4124),(193,6673),(197,0),(199,19564),(211,7304),
   (223,0),(227,0),(229,749),(233,0),(239,5524),(241,25669),(251,0),(257,3764),
   (263,3284),(269,0),(271,0),(277,32949),(281,0),(283,7996),(293,0),(307,0),
   (311,9568),(313,48146),(317,8258),(331,53024),(337,6539),(347,10596),(349,0),(353,8929),
   (359,0),(367,18068),(373,0),(379,0),(383,14588),(389,12649),(397,25174),(401,11594),
   (409,2774),(419,0),(421,44423),(431,0),(433,0),(439,36944),(443,19348),(449,0),
   (457,11371),(461,0),(463,55836),(467,0),(479,20844),(487,10716),(491,3840),(499,48264),
   (503,0),(509,0),(521,0),(523,56),(541,104710),(547,61144),(557,0),(563,0),
   (569,0),(571,41366),(577,0),(587,0),(593,0),(599,16664),(601,0),(607,0),
   (613,175782),(617,13209),(619,19874),(631,177924),(641,36938),(643,0),(647,0),(653,22762),
   (659,11974),(661,127402),(673,180467),(677,5643),(683,0),(691,218882),(701,0),(709,177544),
   (719,0),(727,0),(733,146557),(739,147664),(743,3320),(751,0),(757,181866),(761,54372),
   (769,0),(773,0),(787,279494),(797,0),(809,0),(811,0),(821,91969),(823,260924),
   (827,0),(829,113199),(839,0),(853,0),(857,19201),(859,226074),(863,0),(877,60784),
   (881,0),(883,0),(887,16092)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve47_6 : checked 107316197120 90303107209 6877493973 5787188628 1 1 rows47_6 := by decide +kernel

private def rows47_14 : List (ℕ × ℕ) :=
  [(53,0),(59,0),(61,0),(67,0),(71,0),(73,451),(79,571),(83,0),
   (89,0),(97,395),(101,0),(103,3451),(107,0),(109,3521),(113,0),(127,5155),
   (131,0),(137,0),(139,961),(149,0),(151,0),(157,2883),(163,8251),(167,0),
   (173,0),(179,0),(181,474),(191,0),(193,15572),(197,0),(199,5851),(211,9589),
   (223,2595),(227,0),(229,19306),(233,0),(239,0),(241,1574),(251,0),(257,0),
   (263,0),(269,0),(271,0),(277,12711),(281,0),(283,18659),(293,0),(307,0),
   (311,0),(313,46821),(317,0),(331,50463),(337,53228),(347,0),(349,1426),(353,0),
   (359,0),(367,19651),(373,0),(379,0),(383,0),(389,0),(397,58741),(401,0),
   (409,62371),(419,0),(421,74045),(431,0),(433,10931),(439,54011),(443,0),(449,0),
   (457,26534),(461,0),(463,58675),(467,0),(479,0),(487,64615),(491,0),(499,29451),
   (503,0),(509,0),(521,0),(523,91483),(541,97714),(547,142671),(557,0),(563,0),
   (569,0),(571,42087),(577,0),(587,0),(593,0),(599,0),(601,8598),(607,0),
   (613,96508),(617,0),(619,174301),(631,82831),(641,0),(643,12199),(647,0),(653,0),
   (659,0),(661,78482),(673,118690),(677,0),(683,0),(691,191945),(701,0),(709,162576),
   (719,0),(727,23523),(733,72957),(739,71121),(743,0),(751,0),(757,233087),(761,0),
   (769,31626),(773,0),(787,238717),(797,0),(809,0),(811,39013),(821,0),(823,156723),
   (827,0),(829,34776),(839,0),(853,21427),(857,0),(859,281261),(863,0),(877,141831),
   (881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve47_14 : checked 107316197120 31846921621 6877493973 2040950177 2 1 rows47_14 := by decide +kernel

private def rows49_6 : List (ℕ × ℕ) :=
  [(53,0),(59,0),(61,1189),(67,0),(71,0),(73,1476),(79,744),(83,0),
   (89,0),(97,0),(101,0),(103,2600),(107,0),(109,4344),(113,0),(127,7888),
   (131,0),(137,0),(139,0),(149,0),(151,0),(157,8545),(163,8220),(167,0),
   (173,0),(179,0),(181,0),(191,0),(193,9420),(197,0),(199,10084),(211,12972),
   (223,0),(227,0),(229,23064),(233,0),(239,0),(241,24760),(251,0),(257,0),
   (263,0),(269,0),(271,0),(277,10681),(281,0),(283,16260),(293,0),(307,0),
   (311,0),(313,34693),(317,0),(331,48470),(337,56017),(347,0),(349,0),(353,0),
   (359,0),(367,4112),(373,0),(379,0),(383,0),(389,0),(397,18688),(401,0),
   (409,17814),(419,0),(421,88646),(431,0),(433,0),(439,77164),(443,0),(449,0),
   (457,25164),(461,0),(463,79120),(467,0),(479,0),(487,55264),(491,0),(499,77584),
   (503,0),(509,0),(521,0),(523,132922),(541,92636),(547,141032),(557,0),(563,0),
   (569,0),(571,155506),(577,0),(587,0),(593,0),(599,0),(601,0),(607,0),
   (613,10767),(617,0),(619,110464),(631,159040),(641,0),(643,0),(647,0),(653,0),
   (659,0),(661,155990),(673,91826),(677,0),(683,0),(691,165214),(701,0),(709,28969),
   (719,0),(727,0),(733,238233),(739,115214),(743,0),(751,0),(757,244139),(761,0),
   (769,0),(773,0),(787,96910),(797,0),(809,0),(811,0),(821,0),(823,1640),
   (827,0),(829,191894),(839,0),(853,0),(857,0),(859,141804),(863,0),(877,51935),
   (881,0),(883,0),(887,0)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 15000 in
private lemma sieve49_6 : checked 38038528000 8556772567 2390051097 537642352 4 1 rows49_6 := by decide +kernel

private lemma obstruct {p q r s C S t M v A w e K J : ℕ} {rows : List (ℕ × ℕ)}
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (ht : 0 < t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21)
    (a : S*901^4 ≤ 2*C*900^4) (b : S*(50*2201^3) ≤ 2*C*(49*2200^3) ∨ 2000000000 ≤ C)
    (cm : Nat.gcd M A = 1) (mp : 0 < M) (cong : A*v+e=M*w) (vr : v < M)
    (limit : 10^21 ≤ C*(M*K+v)) (cert : K = 0 ∨ checked M v A w K J rows)
    {g : ℕ} (hg : 0 < g) (te : t = g*e) (ca : 2*C = g*A) (sm : 16*S = g*M) : False := by
  have aux (x m : ℕ) (hx : m ≤ x) : m*(x+1) ≤ (m+1)*x := by nlinarith
  have up : p ≤ 900 := by
    by_contra! bad
    have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 900 bad.le) (aux q 900 (by omega)))
      (Nat.mul_le_mul (aux r 900 (by omega)) (aux s 900 (by omega)))
    linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) a,eq,ht]
  have uq : q ≤ 2200 := by
    by_contra! bad
    rcases b with b|b
    · have v := Nat.mul_le_mul (Nat.mul_le_mul (aux p 49 hp) (aux q 2200 bad.le))
        (Nat.mul_le_mul (aux r 2200 (by omega)) (aux s 2200 (by omega)))
      linarith only [Nat.mul_le_mul_left S v,Nat.mul_le_mul_right (p*q*r*s) b,eq,ht]
    · have h : 2201 ≤ q := bad
      have lr := h.trans hqr.le
      have ls := lr.trans hrs.le
      have low := Nat.mul_le_mul b (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp h) lr) ls)
      exact (show ¬(2000000000 : ℕ)*(49*2201*2201*2201) < 10^21 by decide) (low.trans_lt lt)
  obtain ⟨x,hx⟩ := plus_two pp (by omega)
  obtain ⟨y,hy⟩ := plus_two pq (by omega)
  obtain ⟨z,hz⟩ := plus_two pr (by omega)
  obtain ⟨u,hu⟩ := plus_two ps (by omega)
  rw [hx,hy,hz,hu,ca,te] at eq
  have norm : A*(p*q*r*s)+e = M*(x*y*z*u) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    linarith only [eq,congrArg (· * (x*y*z*u)) sm]
  obtain ⟨i,hi,hP,hW⟩ := parameter norm lt cm mp cong vr limit
  have avoid : ¬3 ∣ p*q*r*s := by
    have c (x : ℕ) (px : x.Prime) (hx : 49 ≤ x) : ¬3 ∣ x := by
      intro d
      rcases (Nat.dvd_prime px).mp d with h|h <;> omega
    simp only [(by decide : Nat.Prime 3).dvd_mul]
    exact fun bad => by
      rcases bad with ((b|b)|b)|b
      · exact c p pp hp b
      · exact c q pq (by omega) b
      · exact c r pr (by omega) b
      · exact c s ps (by omega) b
  rw [hP] at avoid
  apply no_pair pp pq hp up hpq uq (cert.resolve_left (by omega)) hi avoid
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_right _ _
  · rw [← hP,mul_assoc,mul_assoc]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  · rw [hx,← hW]; exact ⟨y*z*u,by ring⟩
  · rw [hx,hy,← hW]; exact ⟨z*u,by ring⟩

set_option maxHeartbeats 1000000 in
private lemma plain {p q r s C S t : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h : Exceptional C S t)
    (eq : S*((p+1)*(q+1)*(r+1)*(s+1)) = 2*C*(p*q*r*s)+t) (lt : C*(p*q*r*s) < 10^21) : False := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 760770560) (A := 48776553) (v := 97277223) (w := 6236897) (K := 8983) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve1_6)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 107316197120) (A := 6877493973) (v := 65873101443) (w := 4221560867) (K := 1) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve47_2)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 107316197120) (A := 6877493973) (v := 90303107209) (w := 5787188628) (K := 1) (e := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve47_6)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 107316197120) (A := 6877493973) (v := 31846921621) (w := 2040950177) (K := 2) (e := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve47_14)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 681457851712) (A := 43557461829) (v := 561384964915) (w := 35882636203) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 275398942720) (A := 17608335633) (v := 173023940623) (w := 11062728088) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 5232617950208) (A := 334558377027) (v := 2966656129941) (w := 189679366901) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 38038528000) (A := 2390051097) (v := 8556772567) (w := 537642352) (K := 4) (e := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inr sieve49_6)
      (g := 6) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 5365809856000) (A := 336997204677) (v := 1799438182387) (w := 113012882254) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 5365809856000) (A := 336997204677) (v := 32504691161) (w := 2041442085) (K := 0) (e := 3) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 5365809856000) (A := 336997204677) (v := 1864447564709) (w := 117095766424) (K := 0) (e := 7) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 2) (by decide) rfl (by decide) (by decide)
  · exact obstruct pp pq pr ps hp hpq hqr hrs (by decide) eq lt
      (M := 266364792320) (A := 16730357679) (v := 127795598001) (w := 8026834349) (K := 0) (e := 1) (J := 0) (rows := [])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (.inl rfl)
      (g := 6) (by decide) rfl (by decide) (by decide)

private def good (C S t e x v : ℕ) :=
  let A := 2*C*x^e
  let M := S*geom x e
  Nat.gcd M A ∣ t → v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v)

private instance (C S t e x v : ℕ) : Decidable (good C S t e x v) := by
  unfold good; infer_instance

private def checks (C S t e a : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | n+1, rs =>
    let x := a+n
    if x.gcd trial = 1 then
      match rs with
      | [] => false
      | r::rs => decide (good C S t e x r) && checks C S t e a n rs
    else checks C S t e a n rs

private lemma checks_good {C S t e a n x : ℕ} {rs : List ℕ} (h : checks C S t e a n rs = true)
    (left : a ≤ x) (right : x < a+n) (prime : x.gcd trial = 1) : ∃ r, good C S t e x r := by
  induction n generalizing rs with
  | zero => omega
  | succ n ih =>
    rw [checks.eq_def] at h
    dsimp only at h
    by_cases v : (a+n).gcd trial = 1
    · rw [if_pos v] at h
      cases rs with
      | nil => contradiction
      | cons r rs =>
        change (decide (good C S t e (a+n) r) && checks C S t e a n rs) = true at h
        obtain ⟨gg,more⟩ := Bool.and_eq_true_iff.mp h
        by_cases e : x = a+n
        · exact ⟨r,e.symm ▸ of_decide_eq_true gg⟩
        · exact ih more (by omega)
    · rw [if_neg v] at h
      have ne : x ≠ a+n := fun e => v (e ▸ prime)
      exact ih h (by omega)

private lemma force {x e T C S t : ℕ} {n : ℕ} {rs : List ℕ}
    (px : x.Prime) (lx : 49 ≤ x) (ux : x < 49+n) (ps : 0 < S)
    (dt : x^e ∣ T) (ds : σ 1 (x^e) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cert : checks C S t e 49 n rs = true) : False := by
  obtain ⟨v,ok⟩ := checks_good cert lx ux (no_small px lx)
  rw [sigma_one_apply_prime_pow px,← geom_eq] at ds
  obtain ⟨Y,hY⟩ := dt
  obtain ⟨W,hW⟩ := ds
  let A := 2*C*x^e
  let M := S*geom x e
  have hm : 0 < M := by
    have g : 0 < geom x e := by
      cases e with
      | zero => rw [geom]; decide
      | succ k => rw [geom]; have := px.pos; positivity
    exact Nat.mul_pos ps g
  have norm : A*Y+t = M*W := by
    unfold A M
    rw [hW,hY] at eq
    linarith only [eq]
  have cg : Nat.gcd M A ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right M A) Y)).mpr
    rw [norm]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  obtain ⟨vr,d,hb⟩ : v < M / M.gcd A ∧ M ∣ A*v+t ∧ 10^21 ≤ C*(x^e*v) := ok cg
  have n₁ : A*Y+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨W,norm⟩
  have n₂ : A*v+t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr d
  have j : Y%(M / M.gcd A) = v%(M / M.gcd A) := Nat.ModEq.cancel_left_div_gcd hm
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (n₁.trans n₂.symm))
  rw [Nat.mod_eq_of_lt vr] at j
  have h := Nat.mod_le Y (M / M.gcd A)
  rw [j] at h
  rw [hY] at lt
  exact lt.not_ge (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)))

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test1_6_2 : checks 146329659 285288960 6 2 49 12754
  [0,4512931535527087,0,0,2864513412246527,0,0,0,
   4830855417994327,0,0,4055306584961847,0,0,0,0,
   407986464102983,134066760761383,0,1139401089832783,0,2785833307222807,7276705321650663,0,
   124070304701023,0,0,0,0,0,0,0,
   0,0,0,0,0,867054658987167,0,0,
   0,4614874521297207,0,4249604470747423,0,5657000229627303,4611303849447767,0,
   0,3992701458008423,0,0,0,0,0,0,
   0,0,0,6937899935482007,0,0,0,0,
   5413091075462847,0,0,0,0,0,0,0,
   0,0,0,1947744872734223,5637036429780247,0,157893731807103,0,
   3349095440139143,4317711769537327,0,0,1005654668586367,0,0,0,
   0,0,0,591303225815367,0,6605711165059767,0,0,
   3929463120852167,0,0,798401606549183,0,0,0,1437160685336983,
   0,0,3279066527016183,0,0,3807892248582407,4892654994781663,0,
   0,6557807487706767,0,0,251456728404903,0,0,0,
   0,5571166790402287,0,6085757850649527,0,0,4950843762595367,0,
   0,0,0,0,0,0,0,0,
   2005376787860343,0,0,1368894190591583,0,2340673351142887,2287153727202583,5815112673017423,
   0,0,5844129163819047,0,0,0,0,0,
   0,5309448190257087,0,0,0,918645632082023,0,5742412434073607,
   0,0,3617655306454703,0,3191815006068487,0,1609939878834943,0,
   0,0,5032248606008663,0,4118760340863423,0,0,4029883548308463,
   2551984324764487,0,0,0,0,0,0,0,
   5092389791920263,0,0,0,0,0,0,3814004410756327,
   0,0,872703643871703,0,1025022190323007,0,0,0,
   0,0,0,0,0,0,1485625018140567,0,
   0,0,2293803204251127,0,4571756891870383,0,0,200463236071647,
   0,0,4757221858823887,0,1443213237046303,0,3155822241850167,0,
   398322381755503,0,192755410932663,0,3655930892821407,0,0,2993128650460687,
   0,2028089664021087,3843912221745287,0,0,0,0,0,
   0,0,0,0,2164946839334223,4957343766923303,576372310698047,0,
   0,0,510581259377903,0,2803758438672583,0,3045790784127423,0,
   344009416297047,0,3766739972297623,0,0,0,0,3816442376837807,
   1147232676520367,0,0,0,0,3248912067842047,0,0,
   0,4789538446387287,0,0,0,1364294592325103,0,0,
   2476608755496783,0,0,0,0,0,1165767475285343,0,
   0,0,24724697932127,0,0,0,0,2013138512688343,
   0,0,0,0,2033651491150263,0,5175403190238063,0,
   0,0,0,2039369828072103,0,928755870151887,2480075421973903,0,
   4505874000617063,0,0,0,0,1726172881385207,0,4825746476980327,
   0,0,0,0,4677689377368487,0,0,3784403060029807,
   0,4025457728563383,311103370495903,0,0,1618952275602703,0,3963892024123367,
   0,1184238130095743,0,0,0,0,2433869042321543,0,
   0,0,0,1041912159394127,4675408790521047,0,0,4691540904968007,
   4004125006425583,0,0,4365553576565447,0,2151124115560383,0,2298799580991063,
   2311899389525967,0,4363941845604503,0,0,2041073237923583,0,0,
   0,0,0,0,0,0,3309048304003943,0,
   2303684253474447,0,0,0,2823237344317727,0,0,0,
   0,0,4243447477559847,0,0,0,0,3251982366523743,
   0,0,0,0,0,0,0,0,
   3721428745864783,0,3786267059529767,0,0,0,2852922014689207,0,
   0,0,215737586534687,0,856440322586023,0,0,0,
   0,1833379031698143,3401452462013447,0,0,0,0,4418530460984823,
   0,0,887101075891863,0,49962542308047,0,0,0,
   0,0,3582769028961207,0,3929780002107207,0,0,1821847660800727,
   0,0,1817537447248767,27324741346183,0,1394747681079343,1013107721440047,0,
   1837468364803463,0,3474064093266967,438945215662863,0,980766772024023,0,1339434854604607,
   0,0,0,3856276859292527,0,0,0,0,
   2392873294785727,0,0,0,0,0,0,2496239085426943,
   0,0,3265370494511023,0,913916554128607,0,0,1967260974860903,
   0,0,0,711731908818343,0,0,0,1843577564045367,
   0,3867484397819063,3810239469997727,0,0,0,0,0,
   0,0,0,645397200099167,0,0,1809800107393143,0,
   0,0,0,0,0,0,0,0,
   0,340091065030383,0,707425022688567,0,0,2334722463159743,0,
   0,0,0,0,0,0,0,0,
   3530961792003247,1523327539254263,0,2803793138947327,0,0,0,561838319771343,
   0,0,0,1805277615759727,0,0,0,645144691501383,
   0,3212301910895167,0,0,1364645511579983,2109435286915607,0,0,
   1789941245206407,0,2660415773394807,0,2146201673654407,0,744700091676543,0,
   0,0,0,0,2216587558704703,207514056779167,0,3529339722026423,
   0,432862034737263,0,0,0,2039806612859303,0,0,
   1614363162638287,0,0,245780910432103,0,354216923496927,0,1602237805572527,
   0,0,1160599474767207,0,0,0,0,412960923572647,
   0,2536046791873823,0,0,0,0,0,0,
   0,1274097081271823,0,0,0,3289645921803567,0,0,
   0,1179164601685087,2062997358034047,0,0,498063850593063,0,0,
   0,0,0,0,1472819403757767,0,0,2591902319792983,
   0,3063139263458447,0,11426437311383,0,0,0,0,
   0,0,0,0,0,1656137646864527,0,2393639996169407,
   0,2840070239298503,0,8434111404527,0,0,0,2193607663745863,
   774073059509823,0,0,1599392429873743,1889855576884503,0,0,0,
   1513730747683703,0,0,0,1064765069001823,0,0,0,
   0,2179449650736167,0,0,0,0,0,1706157848887663,
   0,2287551878294047,0,0,0,0,197109089204367,1776212171093863,
   245750928288223,0,2494746043767287,2806221307008943,0,0,0,1740403875369167,
   0,0,0,0,0,2579152342036167,0,0,
   334502827007927,0,2587818402760863,0,0,1267471973710807,0,0,
   0,1766849486526847,0,0,0,0,0,0,
   2258950184512383,0,647712339897367,0,0,0,463189566416343,0,
   133289372400447,0,0,0,728863291216367,0,545205417792367,0,
   0,0,0,0,1012901800855383,0,0,0,
   2386331994683903,1386971521679607,0,0,0,0,0,0,
   1296102375179607,0,1270884894733343,0,0,0,1823665799380807,0,
   0,0,0,2135043344217167,0,416273563721567,0,0,
   0,1074156051197743,0,0,2248915350649183,0,0,1660626813357327,
   0,0,1032548860327463,0,0,0,995227486093367,0,
   0,287790829287847,0,0,0,0,120715693898927,0,
   1998903597603063,0,853853380862943,1112119367839487,1065117941115543,0,0,0,
   887985803768487,1297956505682623,0,0,750187804595143,0,975308864313967,0,
   1081574930498367,0,0,0,0,2079276455926287,0,704426467124247,
   0,0,0,1846203661580167,0,0,707172999382407,0,
   0,0,1699312339468047,0,1189579504178903,0,1723255018220863,869433232701767,
   0,108031760343223,0,0,0,330422041746343,0,0,
   0,0,0,0,0,0,0,0,
   149674776104367,0,0,0,0,1656067394857303,0,0,
   0,73109293604663,0,521639389753327,0,1608492274146743,0,0,
   1055821429421607,0,0,613567341457127,0,0,735692519092087,0,
   0,0,672609929107943,0,0,0,829005387804063,0,
   0,0,0,1255369578683703,0,0,0,251997508238423,
   0,0,939518259897487,0,0,0,1641567762892543,1152478188843527,
   0,0,0,0,1078486630203127,1527541593688327,0,0,
   0,917364908749263,0,0,1494692239530687,0,0,1061407814587887,
   0,1313155852092743,0,0,0,1225973825356623,0,0,
   0,0,771026506275703,0,1182331105726767,0,0,0,
   0,1132881408945127,0,0,0,0,0,0,
   0,185842730737263,332213839492127,0,0,0,766256426203287,0,
   0,0,0,0,0,1097321485916663,0,177477799664607,
   0,0,0,0,933458008341647,0,0,0,
   1297580212679967,0,514913043267383,0,0,0,0,0,
   0,0,1148887503248143,0,0,1445852114729567,0,0,
   0,0,0,0,0,0,886665971715607,0,
   0,0,0,0,0,0,528690097918263,0,
   135348694633407,0,0,593464329488983,0,658964437940223,0,0,
   365597281405703,516511986752687,0,176485932066223,0,0,770179110801407,0,
   734566917027983,0,0,0,0,0,0,0,
   864410090935607,0,0,0,961352891452487,0,660699571882303,0,
   324132563429143,0,533430962094687,0,0,771033570544943,0,608836139443847,
   0,0,394126538405863,0,0,0,455189957981087,0,
   0,0,0,0,0,400334923164327,0,915209138250703,
   0,1023254019597927,0,0,0,0,0,0,
   0,1123493346083687,578057486138263,0,0,0,0,0,
   31994596047303,0,0,0,0,163951848437407,0,0,
   0,857709396361487,0,0,0,0,989817899208327,0,
   0,1102569828406063,730547128193143,0,0,0,0,756051856378903,
   352430715051087,0,0,0,0,250616894402247,0,0,
   0,652164458202967,0,292191943742927,0,0,0,213588369350663,
   978369467219887,0,0,556316983840263,0,399090633379687,537615053225103,346015574573143,
   0,0,438987404494623,0,0,486693154254903,0,0,
   230273469583087,0,0,0,0,562654389680407,0,0,
   0,0,404778841726047,0,0,0,0,102666569744207,
   0,0,939222594741543,0,0,0,203116308273903,0,
   0,0,0,10004799321943,0,785172513740687,0,353412704971487,
   0,0,0,0,0,655249133705183,0,0,
   0,83620285188263,848790778227647,0,48998886114503,0,137179679793263,0,
   0,214431795113543,0,0,0,321136691509207,0,0,
   0,0,0,0,670960567043887,0,0,69401913757567,
   0,0,0,0,0,127783856619583,0,548618549645383,
   0,0,0,406855485474503,0,0,641877675680463,0,
   573062216273047,0,0,271513638116063,0,676541350673927,636380410634207,0,
   0,0,392765373656207,0,0,115746873360983,0,0,
   690760830535223,0,299951879790063,648038616615607,0,376077755555743,0,0,
   0,208564784947983,0,359490654289247,0,488033537844783,0,515472687671927,
   0,0,0,0,0,0,0,0,
   25892009642143,0,0,0,0,98663023771703,0,0,
   0,0,0,0,0,0,360020739801863,0,
   0,0,0,0,98877467186687,0,0,0,
   0,405701536933327,0,21801710850647,0,0,0,261797189796463,
   0,0,0,0,11215286894143,0,197057362696663,0,
   0,422956698309767,0,0,0,0,0,475691574504423,
   89412634022927,0,0,0,385717697352767,0,0,0,
   0,0,0,0,0,0,367015920348623,252759348461927,
   0,247437695639263,0,14776831428343,0,341834584334583,0,0,
   0,117133790504807,0,40988466909607,0,0,0,0,
   0,373498072032927,0,0,0,0,123953148497383,0,
   178449982216327,0,92983230475823,0,38654678161783,0,324542933038103,0,
   337504001207887,0,165285005923903,198184034562887,0,0,35969854569527,284072724445127,
   0,0,0,0,0,66501518234367,0,0,
   0,0,0,252271645962503,0,0,256110015673343,206377177134487,
   0,0,0,0,0,315092394908983,0,0,
   0,0,0,207730407650367,0,187482719939367,0,0,
   0,159014243988247,0,0,0,0,272221358999343,0,
   276578520570503,0,0,6588315999503,0,0,304004530664863,0,
   0,0,0,0,0,0,0,0,
   0,201637958995703,0,90982108592887,0,113884356909023,67776471370343,176923519589527,
   0,0,203386346277583,0,0,79816517262367,164433841217223,0,
   0,73332191210863,0,0,253209089584703,228955212090327,0,0,
   0,236260859222247,0,123947312418687,0,75465431203887,0,0,
   0,30685296386687,0,0,0,0,0,0,
   128857376238703,0,0,67688291805383,0,0,99213224111823,0,
   156363637713047,0,0,0,0,0,0,0,
   0,0,0,141782788499087,0,0,0,0,
   111780953758143,150338174445087,0,0,0,135716262730143,0,0,
   0,48137541211623,0,102636598325087,0,0,0,0,
   142149846838647,0,147004685116647,155849959739663,0,0,0,0,
   0,0,0,0,0,0,0,0,
   10304449908623,0,61019772356967,0,0,106651656694447,0,0,
   71389710966527,0,0,0,2783676348367,0,0,88733547578023,
   0,13681930916807,0,44503034291823,0,16786300167863,7560334932807,0,
   0,0,0,42763874141463,10361892192383,0,0,68660412899207,
   0,0,0,0,0,0,0,0,
   54832509123607,0,32051969916687,0,0,0,0,49111842984047,
   0,16926673437383,0,0,28031387802263,70378714659327,0,4446079374303,
   0,0,18558804366583,0,0,66007593561007,61091081245663,0,
   0,0,0,0,9398897418407,0,0,31787415423287,
   0,38709739582703,0,52093680219807,0,0,0,0,
   0,0,0,22518094984567,0,44551517733423,0,0,
   0,0,0,23908397515543,0,0,0,0,
   0,30279686764447,0,0,0,34931408623927,0,8986512643103,
   0,38156383271767,0,32810158837903,0,23703750397543,0,30168673546503,
   0,1002314159607,0,0,0,0,0,3767665633687,
   0,18999193750103,0,2425106989247,0,0,0,0,
   22154254881007,0,18792774235967,0,12559331039703,0,0,1859543423767,
   0,0,0,14626796480903,0,3156982020143,0,0,
   1751037647487,0,0,16268558862863,0,9196281444567,0,0,
   0,0,17523554422967,0,0,0,0,14396919427527,
   14278076191007,0,0,0,11535208322767,0,0,0,
   0,7895524600823,319820716463,7476322477047,0,9025141589983,0,5214242680423,
   0,0,2816049835983,0,829602510503,0,0,0,
   0,0,49308327023,0,0,0,0,1739500395047,
   0,0,0,0,0,0,0,0,
   0,0,0,0,0,2996491490687,0,234398104343,
   0,0,420189428303,0,1911624795687,1076597265983,0,0,
   0,0,709715170287,0,0,0,0,0,
   0,0,0,1249674982287,776203960727,0,0,0,
   0,0,0,136215828143,0,536832422407,0,0,
   0,355933490943,0,61281312663,0,0,0,69082694743,
   0,0,151280953023,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test1_6_3 : checks 146329659 285288960 6 3 49 65
  [0,38783945666027,0,45226532280529,0,0,0,0,
   16632759348297,11128032465599,0,0,10196928951003,0,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test47_2_2 : checks 6877493973 13414524640 2 2 49 224
  [0,460047794603003,0,112150918699027,123252425926923,0,0,0,
   0,43876705342667,0,0,0,0,0,0,
   0,0,33091522290747,82120485819907,0,0,0,0,
   0,0,20061541518123,0,57817150544227,0,0,0,
   36240607192203,0,577368880963,0,0,0,15387563874003,0,
   0,9066079541243,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test47_6_2 : checks 6877493973 13414524640 6 2 49 224
  [19618116088249,405833044681169,0,336452756097081,369757277780769,24523315749929,0,0,
   25350768391409,131630116028001,26917135824361,90674650325489,24842757670089,0,0,0,
   41445946140209,0,99274566872241,58175798547481,0,38665972832401,0,0,
   42311519804529,0,60184624554369,25733769629321,632130695561,0,0,22633757831561,
   39616897893649,8032471264201,1732106642889,0,0,3169473403401,11868459379849,0,
   0,3447822748609,0] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test47_14_2 : checks 6877493973 13414524640 14 2 49 224
  [0,297403544837501,64701711108549,340317988240949,14258054434541,0,0,30458619718389,
   0,307136937398669,0,0,0,0,0,11719890394821,
   0,860822775341,29731938416269,10286424002629,0,0,0,1052231345421,
   0,7757280590469,24442103327101,0,59081411935349,0,4129946976189,0,
   46369479296541,0,4041582166741,0,0,0,4830250391541,0,
   0,15961725038461,1324431796429] = true := by decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 2100000 in
private lemma test49_6_2 : checks 7170153291 14264448000 6 2 49 213
  [19277379642583,118790050643567,0,0,0,0,61638683854623,0,
   0,0,0,0,0,0,0,59849767845823,
   33666791596103,0,0,0,0,0,0,5573945422047,
   0,11137099055543,0,0,0,2886609733167,0,16683479878727,
   0,0,0,9894650702087,0,0,4820474804207,0] = true := by decide +kernel

private lemma no_repeat {C S t u x i T : ℕ} (px : x.Prime) (lx : 49 ≤ x) (ub : x^i ≤ u)
    (dt : x^(1+i) ∣ T) (ds : σ 1 (x^(1+i)) ∣ σ 1 T)
    (eq : S*σ 1 T = 2*(C*T)+t) (lt : C*T < 10^21)
    (cs : (C = 146329659 ∧ S = 285288960 ∧ t = 6 ∧ u ≤ 12802) ∨
        (C = 6877493973 ∧ S = 13414524640 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 272) ∨
        (C = 7170153291 ∧ S = 14264448000 ∧ t = 6 ∧ u ≤ 261) ∨ u < 49) : i = 0 := by
  by_contra h
  have ux := (Nat.le_self_pow h x).trans ub
  have small (u' : u ≤ 272) : i = 1 := by
    have hi : i ≤ 1 := by
      by_contra! bad
      exact (show ¬49^2 ≤ 272 by decide) (((Nat.pow_le_pow_left lx 2).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans u'))
    omega
  rcases cs with ⟨rfl,rfl,rfl,b⟩|⟨rfl,rfl,et,b⟩|⟨rfl,rfl,rfl,b⟩|b
  · have hi : i ≤ 2 := by
      by_contra! bad
      exact (show ¬49^3 ≤ 12802 by decide) (((Nat.pow_le_pow_left lx 3).trans
        (Nat.pow_le_pow_right px.pos bad)).trans (ub.trans b))
    have choices : i = 1 ∨ i = 2 := by omega
    rcases choices with rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test1_6_2
    have xu : x ≤ 113 := by
      by_contra! e
      exact (show ¬114^2 ≤ 12802 by decide) ((Nat.pow_le_pow_left e 2).trans (ub.trans b))
    exact force px lx (by omega) (by decide) dt ds eq lt test1_6_3
  · have := small (by omega)
    subst i
    rcases et with rfl|rfl|rfl
    · exact force px lx (by omega) (by decide) dt ds eq lt test47_2_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test47_6_2
    · exact force px lx (by omega) (by decide) dt ds eq lt test47_14_2
  · have := small (by omega)
    subst i
    exact force px lx (by omega) (by decide) dt ds eq lt test49_6_2
  · omega

private lemma gap {p q r s b c d i j k l t T u : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (pu : 0 < u) (ms : factor b c d*u ≤ 12802) (eu : u = p^i*q^j*r^k*s^l)
    (e : T = p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)) (cop : Nat.Coprime (B*factor b c d) T)
    (lt : B*factor b c d*T < 10^21) (eq : σ 1 (B*factor b c d*T) = 2*(B*factor b c d*T)+t) :
    t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 := by
  by_contra! bad
  rw [isMultiplicative_sigma.map_mul_of_coprime cop,prefix_sigma] at eq
  have dg : Nat.gcd (2*(B*factor b c d)) (total b c d) ∣ t := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left
      (Nat.gcd_dvd_left (2*(B*factor b c d)) (total b c d)) T)).mpr
    rw [mul_assoc 2,← eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have h := (Nat.le_mul_of_pos_right _ pu).trans ms
  have cases := exceptions h dg (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
  have cs : (B*factor b c d = 146329659 ∧ total b c d = 285288960 ∧ t = 6 ∧ u ≤ 12802) ∨
        (B*factor b c d = 6877493973 ∧ total b c d = 13414524640 ∧ (t = 2 ∨ t = 6 ∨ t = 14) ∧ u ≤ 272) ∨
        (B*factor b c d = 7170153291 ∧ total b c d = 14264448000 ∧ t = 6 ∧ u ≤ 261) ∨ u < 49 := by
    clear * - cases ms
    unfold B at *
    rcases cases with ⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩|⟨et,f,g⟩
    · rw [show factor b c d = 1 by omega] at ms; omega
    · rw [show factor b c d = 47 by omega] at ms; omega
    · rw [show factor b c d = 47 by omega] at ms; omega
    · rw [show factor b c d = 47 by omega] at ms; omega
    · rw [show factor b c d = 893 by omega] at ms; omega
    · rw [show factor b c d = 361 by omega] at ms; omega
    · rw [show factor b c d = 6859 by omega] at ms; omega
    · rw [show factor b c d = 49 by omega] at ms; omega
    · rw [show factor b c d = 2303 by omega] at ms; omega
    · rw [show factor b c d = 2303 by omega] at ms; omega
    · rw [show factor b c d = 2303 by omega] at ms; omega
    · rw [show factor b c d = 343 by omega] at ms; omega
  obtain ⟨u₁,u₂,u₃,u₄⟩ := parts (p^i) (q^j) (r^k) (s^l)
  rw [← eu] at u₁ u₂ u₃ u₄
  obtain ⟨d₁,d₂,d₃,d₄⟩ := parts (p^(1+i)) (q^(1+j)) (r^(1+k)) (s^(1+l))
  rw [← e] at d₁ d₂ d₃ d₄
  obtain ⟨w₁,w₂,w₃,w₄⟩ := parts (σ 1 (p^(1+i))) (σ 1 (q^(1+j))) (σ 1 (r^(1+k))) (σ 1 (s^(1+l)))
  rw [← product_pow_sigma pp pq pr ps hpq hqr hrs,← e] at w₁ w₂ w₃ w₄
  have zero0 := no_repeat pp (by omega) (Nat.le_of_dvd pu u₁) d₁ w₁ eq lt cs
  have zero1 := no_repeat pq (by omega) (Nat.le_of_dvd pu u₂) d₂ w₂ eq lt cs
  have zero2 := no_repeat pr (by omega) (Nat.le_of_dvd pu u₃) d₃ w₃ eq lt cs
  have zero3 := no_repeat ps (by omega) (Nat.le_of_dvd pu u₄) d₄ w₄ eq lt cs
  rw [zero0,zero1,zero2,zero3,add_zero,pow_one,pow_one,pow_one,pow_one] at e
  rw [e,product_sigma pp pq pr ps hpq hqr hrs,← mul_assoc 2] at eq
  rw [e] at lt
  exact plain pp pq pr ps hp hpq hqr hrs cases eq lt

private lemma tail_coprime {p : ℕ} (pp : p.Prime) (hp : 49 ≤ p) (b c d : ℕ) :
    Nat.Coprime (B*factor b c d) p := by
  apply (pp.coprime_iff_not_dvd.mpr ?_).symm
  unfold factor
  simp only [pp.dvd_mul]
  rintro (h|(h|h)|h)
  · exact coprime_B pp hp h
  · have := Nat.le_of_dvd (by decide : 0 < 7) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) (pp.dvd_of_dvd_pow h); omega
  · have := Nat.le_of_dvd (by decide : 0 < 47) (pp.dvd_of_dvd_pow h); omega

private lemma fill {n p q r s m t : ℕ} (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (ps : s.Prime)
    (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (ms : m ≤ 12802) (pos : 0 < n) (eq : σ 1 n = 2*n+t) (eqm : n = B*p*q*r*s*m)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) (lp : p ≤ 150000) (lqq : q ≤ 10000000)
    (size : r ≤ 500000000) (bound : s ≤ 900000000) (gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15) :
    Reaches n.divisors t := by
  have div : B*p*q*r*s ∣ n := ⟨m,eqm⟩
  have ds : s^1 ∣ n := by rw [pow_one,eqm]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bp : 0 < B := by decide
  have ls := ((hp.trans hpq.le).trans hqr.le).trans hrs.le
  by_cases h : t ≤ 100000000
  · apply (base_interval t h (.inr gapfree)).mono
    apply Nat.divisors_subset_of_dvd pos.ne'
    exact dvd_trans (by simp only [mul_assoc]; exact dvd_mul_right _ _) div
  have base : Covers B.divisors 16 100000000 := fun v l e => base_interval v e (.inl l)
  have cov := reach pp pq pr ps hp hpq hqr hrs bp coprime_B base le_rfl lp lqq size bound
  by_cases short : t ≤ 100000000*p*q*r*s
  · exact (cov t (by omega) short).mono (Nat.divisors_subset_of_dvd pos.ne' div)
  have lm : 16 ≤ m := by
    by_contra! l
    apply short
    apply bound_by_power pos prim eq eqm ps (by decide) ds
    rw [pow_one]
    clear * - l ls
    unfold B
    omega
  have pp' := pp.pos
  have pq' := pq.pos
  have pr' := pr.pos
  have ps' := ps.pos
  have room : 16*(m)+16 ≤ 100000000*p*q*r*s := by
    have low : 100000000*49 ≤ 100000000*p*q*r*s := by
      have qrs := Nat.le_mul_of_pos_right (100000000*p) (Nat.mul_pos (Nat.mul_pos pq' pr') ps')
      rw [← mul_assoc,← mul_assoc] at qrs
      exact (Nat.mul_le_mul_left _ hp).trans qrs
    omega
  have high := bound_by_power (H := 100000000*(m)) pos prim eq eqm ps (by decide) ds (by
    rw [pow_one,mul_assoc 100000000,mul_comm (m) s,← mul_assoc 100000000 s (m)]
    exact Nat.mul_le_mul_right (m) (show 2*B ≤ 100000000*s by clear * - ls; unfold B; omega))
  rw [eqm]
  exact rescale (by positivity) lm room cov t (by omega) (by linarith only [high])

set_option maxHeartbeats 1100000 in
private lemma no_weird {n p q r s b c f i j k l : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pr : r.Prime) (ps : s.Prime) (hp : 49 ≤ p) (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (e : n = 3^4*(7^b*(17^2*(19^c*(47^f*(p^i*(q^j*(r^k*s^l))))))))
    (lt : n < 10^21) (weird : n.Weird)
    (prim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have pos : 0 < n := weird.1.pos
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i from hi)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j from hj)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k from hk)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ l from hl)
  let d := factor x y z
  let u := p^i*q^j*r^k*s^l
  let T := p^(1+i)*q^(1+j)*r^(1+k)*s^(1+l)
  have eqT : n = B*d*T := by rw [e]; unfold B d T factor; ring
  have eT : T = p*q*r*s*u := by unfold T u; simp only [pow_add,pow_one]; ring
  have eqm : n = B*p*q*r*s*(d*u) := by rw [eqT,eT]; ring
  have pu : 0 < u := by
    have := pp.pos; have := pq.pos; have := pr.pos; have := ps.pos; unfold u; positivity
  have ms : d*u ≤ 12802 := mass (a := 38) pp pq pr ps hp hpq hqr hrs (by decide) coprime_B
    (by have hs : σ 1 B = 285288960 := by exact (prefix_sigma 0 0 0).trans (by decide)
        rw [hs]; decide) (by decide) (by decide) eqm lt prim
  have cop : Nat.Coprime (B*d) T := by
    have c₁ := tail_coprime pp hp x y z
    have c₂ := tail_coprime pq (hp.trans hpq.le) x y z
    have c₃ := tail_coprime pr ((hp.trans hpq.le).trans hqr.le) x y z
    have c₄ := tail_coprime ps (((hp.trans hpq.le).trans hqr.le).trans hrs.le) x y z
    exact (((c₁.pow_right (1+i)).mul_right (c₂.pow_right (1+j))).mul_right
      (c₃.pow_right (1+k))).mul_right (c₄.pow_right (1+l))
  have div : B*p*q*r*s ∣ n := ⟨d*u,eqm⟩
  have le := Nat.le_of_dvd pos div
  have bot := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
    (hp.trans hpq.le)) ((hp.trans hpq.le).trans hqr.le)
  have bound : s ≤ 900000000 := by
    have h := (Nat.mul_le_mul_right s bot).trans_lt (le.trans_lt lt)
    clear * - h; unfold B at h; omega
  have lp : p ≤ 150000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B h.le)
      (h.le.trans hpq.le)) (h.le.trans (hpq.le.trans hqr.le)))
      (h.le.trans (hpq.le.trans (hqr.le.trans hrs.le)))
    exact (show 10^21 ≤ B*150000*150000*150000*150000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have lqq : q ≤ 10000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp) h.le)
      (h.le.trans hqr.le)) (h.le.trans (hqr.le.trans hrs.le))
    exact (show 10^21 ≤ B*49*10000000*10000000*10000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  have size : r ≤ 500000000 := by
    by_contra! h
    have v := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp)
      (hp.trans hpq.le)) h.le) (h.le.trans hrs.le)
    exact (show 10^21 ≤ B*49*49*500000000*500000000 by decide).not_gt (v.trans_lt (le.trans_lt lt))
  let t := (∑ i ∈ n.properDivisors, i) - n
  have ab := weird.1
  unfold Nat.Abundant at ab
  have eq : σ 1 n = 2*n+t := by
    rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    clear * - ab t; unfold t; omega
  have gapfree : t ≠ 2 ∧ t ≠ 5 ∧ t ≠ 6 ∧ t ≠ 14 ∧ t ≠ 15 := by
    rw [eqT] at eq lt
    exact gap pp pq pr ps hp hpq hqr hrs (i := i) (j := j) (k := k) (l := l) (b := x) (c := y) (d := z) (u := u) (T := T) pu ms rfl rfl cop lt eq
  have ds : s^1 ∣ n := by
    rw [pow_one,eqm]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have strict : t < n := by
    have v := excess_bound pos ps (by decide : 0 < 1) ds prim
    rw [eq,pow_one] at v
    have low := Nat.mul_le_mul_left (n/s) (show 3 ≤ s by clear * - hp hpq hqr hrs; omega)
    have g : n/s*s ≤ n := Nat.div_mul_le_self n s
    clear * - v low g pos
    omega
  have reached := fill pp pq pr ps hp hpq hqr hrs ms pos eq eqm prim lp lqq size bound gapfree
  obtain ⟨S,hS,hs⟩ := reached
  have sub : S ⊆ n.properDivisors := by
    intro d hd
    have d₀ := (Nat.mem_divisors.mp (hS hd)).1
    have d₁ := single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    rw [hs] at d₁
    exact Nat.mem_properDivisors.mpr ⟨d₀,d₁.trans_lt strict⟩
  apply weird.2
  refine ⟨pos,n.properDivisors \ S,sdiff_subset,?_⟩
  have add := sum_sdiff sub (f := fun i : ℕ => i)
  rw [hs] at add
  clear * - add ab
  unfold t at add
  omega

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys h
  obtain ⟨slots,tail,len⟩ := h
  obtain ⟨⟨p,i⟩,⟨q,j⟩,⟨r,k⟩,⟨s,l⟩,rfl⟩ := List.length_eq_four.mp len
  rcases tail with ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,hs,_,ps,_,hl,_⟩
  cases slots
  rename_i h₁ slots
  cases slots
  rename_i h₂ slots
  cases slots
  rename_i h₃ slots
  cases slots
  rename_i h₄ slots
  cases slots
  rename_i h₅ slots
  cases slots
  intro _
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← h₁.2.1,← h₂.2.1,← h₃.2.1,← h₄.2.1,← h₅.2.1,
    ← h₁.2.2.2 rfl,← h₃.2.2.2 rfl]
  exact no_weird pp pq pr ps hp (by omega) (by omega) (by omega)
    h₂.2.2.1 h₄.2.2.1 h₅.2.2.1 hi hj hk hl rfl

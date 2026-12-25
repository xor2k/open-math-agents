import OMAReductions.R_OeisA230241_conjecture_R2_H1_R1

/-!
Finite certificate for OeisA230241.conjecture.R2.H1.R1.H1.
Covers all multiples of 3 in (6, 306]: for the 46 values with 6*n - 43 prime,
the hypothesis yields a contradiction; for the remaining 54 values, an explicit
witness p with p, 3*p - 10, and (p - 1)*(n - p) - 1 prime gives a(n) > 0.
All primes above 97 are certified via Lucas primality certificates.
-/

namespace OMA.Sol_OeisA230241_R2_H1_R1_H1

private def powModAcc (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, acc, _ => acc % m
  | fuel + 1, a, acc, e =>
    if e == 0 then acc % m
    else
      let acc' := if e % 2 == 1 then acc * a % m else acc
      powModAcc m fuel (a * a % m) acc' (e / 2)

private lemma powModAcc_eq (m fuel : ℕ) :
    ∀ (a acc e : ℕ), e < 2 ^ fuel →
      powModAcc m fuel a acc e = acc * a ^ e % m := by
  induction fuel with
  | zero =>
    intro a acc e he
    simp only [pow_zero] at he
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAcc]
  | succ f ih =>
    intro a acc e he
    simp only [powModAcc]
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hb0 : (e == 0) = false := beq_false_of_ne h0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
      rw [ih (a * a % m) (if e % 2 == 1 then acc * a % m else acc) (e / 2) he2]
      by_cases hodd : e % 2 = 1
      · have hb1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hb1, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        calc
          acc * a % m * (a * a % m) ^ (e / 2) % m
              = (acc * a) * (a * a) ^ (e / 2) % m := by
                  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = acc * a ^ e % m := by
                  congr 1
                  conv_rhs => rw [hdecomp]
                  rw [pow_succ, pow_mul, sq]
                  ring
      · have hb1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        have hdecomp : e = 2 * (e / 2) := by omega
        calc
          acc * (a * a % m) ^ (e / 2) % m
              = acc * (a * a) ^ (e / 2) % m := by
                  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = acc * a ^ e % m := by
                  congr 1
                  conv_rhs => rw [hdecomp]
                  rw [pow_mul, sq]

private def powMod (a e m : ℕ) : ℕ :=
  powModAcc m 16 (a % m) 1 e

private lemma powMod_eq (a e m : ℕ) (he : e < 65536) :
    powMod a e m = a ^ e % m := by
  unfold powMod
  rw [powModAcc_eq m 16 (a % m) 1 e (by omega), one_mul, ← Nat.pow_mod]

private lemma zmod_pow_eq_one {p a e : ℕ} (hp : 1 < p) (he : e < 65536)
    (h : powMod a e p = 1) : (a : ZMod p) ^ e = 1 := by
  rw [powMod_eq a e p he] at h
  rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff']
  rw [h, Nat.mod_eq_of_lt hp]

private lemma zmod_pow_ne_one {p a e : ℕ} (hp : 1 < p) (he : e < 65536)
    (h : powMod a e p ≠ 1) : (a : ZMod p) ^ e ≠ 1 := by
  rw [powMod_eq a e p he] at h
  intro heq
  rw [← Nat.cast_pow, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
    ZMod.natCast_eq_natCast_iff'] at heq
  apply h
  rwa [Nat.mod_eq_of_lt hp] at heq

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (qs : List ℕ), (∀ r ∈ qs, r.Prime) → q ∣ qs.prod → q ∈ qs
  | [], _, h => by
    simp only [List.prod_nil] at h
    exact absurd h hq.not_dvd_one
  | r :: rs, hqs, h => by
    simp only [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hqr | hqrs
    · have heq : q = r :=
        (Nat.prime_dvd_prime_iff_eq hq (hqs r List.mem_cons_self)).mp hqr
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons_of_mem r (mem_of_prime_dvd_prod hq rs
        (fun x hx => hqs x (List.mem_cons_of_mem r hx)) hqrs)

private lemma ap0 : ∀ q ∈ ([] : List ℕ), q.Prime := fun _ h => nomatch h
private lemma ap {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) :
    ∀ q ∈ p :: ps, q.Prime :=
  fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hp) (hps _)

private lemma prime_of_cert (p a : ℕ) (qs : List ℕ)
    (hp : 1 < p) (hpm : p - 1 < 65536)
    (hprod : qs.prod = p - 1)
    (hqs : ∀ q ∈ qs, q.Prime)
    (ha : powMod a (p - 1) p = 1)
    (hd : qs.all (fun q => !(powMod a ((p - 1) / q) p == 1)) = true) : p.Prime := by
  apply lucas_primality p (a : ZMod p) (zmod_pow_eq_one hp hpm ha)
  intro q hqp hqd
  have hq_mem : q ∈ qs := mem_of_prime_dvd_prod hqp qs hqs (hprod ▸ hqd)
  have hne_bool : (!(powMod a ((p - 1) / q) p == 1)) = true :=
    List.all_eq_true.mp hd q hq_mem
  have hne : powMod a ((p - 1) / q) p ≠ 1 := by
    intro h
    simp [h] at hne_bool
  exact zmod_pow_ne_one hp (lt_of_le_of_lt (Nat.div_le_self _ _) hpm) hne

private lemma wit (n p m q : ℕ) (hp1 : 1 ≤ p) (hpn : p < n)
    (hm : 3 * p - 10 = m) (hq : (p - 1) * (n - p) - 1 = q)
    (hp : p.Prime) (h3 : m.Prime) (hqp : q.Prime) :
    0 < OeisA230241.a n := by
  apply OMA.R_OeisA230241_conjecture_R2.a_pos_of_witness n p hp1 hpn
  rw [hm, hq]
  exact ⟨hp, h3, hqp⟩

private lemma c7 (n q : ℕ) (h7 : ¬ (6 * n - 43).Prime) (heq : 6 * n - 43 = q)
    (hq : q.Prime) : 0 < OeisA230241.a n := by
  rw [heq] at h7
  exact absurd hq h7

private lemma p2 : Nat.Prime 2 := by norm_num
private lemma p3 : Nat.Prime 3 := by norm_num
private lemma p5 : Nat.Prime 5 := by norm_num
private lemma p7 : Nat.Prime 7 := by norm_num
private lemma p11 : Nat.Prime 11 := by norm_num
private lemma p13 : Nat.Prime 13 := by norm_num
private lemma p17 : Nat.Prime 17 := by norm_num
private lemma p19 : Nat.Prime 19 := by norm_num
private lemma p23 : Nat.Prime 23 := by norm_num
private lemma p29 : Nat.Prime 29 := by norm_num
private lemma p31 : Nat.Prime 31 := by norm_num
private lemma p37 : Nat.Prime 37 := by norm_num
private lemma p41 : Nat.Prime 41 := by norm_num
private lemma p43 : Nat.Prime 43 := by norm_num
private lemma p47 : Nat.Prime 47 := by norm_num
private lemma p53 : Nat.Prime 53 := by norm_num
private lemma p59 : Nat.Prime 59 := by norm_num
private lemma p61 : Nat.Prime 61 := by norm_num
private lemma p67 : Nat.Prime 67 := by norm_num
private lemma p71 : Nat.Prime 71 := by norm_num
private lemma p73 : Nat.Prime 73 := by norm_num
private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p83 : Nat.Prime 83 := by norm_num
private lemma p89 : Nat.Prime 89 := by norm_num
private lemma p97 : Nat.Prime 97 := by norm_num

private lemma p101 : Nat.Prime 101 := prime_of_cert 101 2 [2, 2, 5, 5] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p5 ap0)))) rfl rfl
private lemma p107 : Nat.Prime 107 := prime_of_cert 107 2 [2, 53] (by decide) (by decide) rfl (ap p2 (ap p53 ap0)) rfl rfl
private lemma p109 : Nat.Prime 109 := prime_of_cert 109 6 [2, 2, 3, 3, 3] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p3 (ap p3 (ap p3 ap0))))) rfl rfl
private lemma p113 : Nat.Prime 113 := prime_of_cert 113 3 [2, 2, 2, 2, 7] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p7 ap0))))) rfl rfl
private lemma p127 : Nat.Prime 127 := prime_of_cert 127 3 [2, 3, 3, 7] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p3 (ap p7 ap0)))) rfl rfl
private lemma p131 : Nat.Prime 131 := prime_of_cert 131 2 [2, 5, 13] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p13 ap0))) rfl rfl
private lemma p137 : Nat.Prime 137 := prime_of_cert 137 3 [2, 2, 2, 17] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p17 ap0)))) rfl rfl
private lemma p149 : Nat.Prime 149 := prime_of_cert 149 2 [2, 2, 37] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p37 ap0))) rfl rfl
private lemma p157 : Nat.Prime 157 := prime_of_cert 157 5 [2, 2, 3, 13] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p3 (ap p13 ap0)))) rfl rfl
private lemma p163 : Nat.Prime 163 := prime_of_cert 163 2 [2, 3, 3, 3, 3] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p3 (ap p3 (ap p3 ap0))))) rfl rfl
private lemma p167 : Nat.Prime 167 := prime_of_cert 167 5 [2, 83] (by decide) (by decide) rfl (ap p2 (ap p83 ap0)) rfl rfl
private lemma p173 : Nat.Prime 173 := prime_of_cert 173 2 [2, 2, 43] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p43 ap0))) rfl rfl
private lemma p179 : Nat.Prime 179 := prime_of_cert 179 2 [2, 89] (by decide) (by decide) rfl (ap p2 (ap p89 ap0)) rfl rfl
private lemma p191 : Nat.Prime 191 := prime_of_cert 191 19 [2, 5, 19] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p19 ap0))) rfl rfl
private lemma p193 : Nat.Prime 193 := prime_of_cert 193 5 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p3 ap0))))))) rfl rfl
private lemma p199 : Nat.Prime 199 := prime_of_cert 199 3 [2, 3, 3, 11] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p3 (ap p11 ap0)))) rfl rfl
private lemma p223 : Nat.Prime 223 := prime_of_cert 223 3 [2, 3, 37] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p37 ap0))) rfl rfl
private lemma p227 : Nat.Prime 227 := prime_of_cert 227 2 [2, 113] (by decide) (by decide) rfl (ap p2 (ap p113 ap0)) rfl rfl
private lemma p229 : Nat.Prime 229 := prime_of_cert 229 6 [2, 2, 3, 19] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p3 (ap p19 ap0)))) rfl rfl
private lemma p239 : Nat.Prime 239 := prime_of_cert 239 7 [2, 7, 17] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p17 ap0))) rfl rfl
private lemma p241 : Nat.Prime 241 := prime_of_cert 241 7 [2, 2, 2, 2, 3, 5] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p3 (ap p5 ap0)))))) rfl rfl
private lemma p263 : Nat.Prime 263 := prime_of_cert 263 5 [2, 131] (by decide) (by decide) rfl (ap p2 (ap p131 ap0)) rfl rfl
private lemma p277 : Nat.Prime 277 := prime_of_cert 277 5 [2, 2, 3, 23] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p3 (ap p23 ap0)))) rfl rfl
private lemma p281 : Nat.Prime 281 := prime_of_cert 281 3 [2, 2, 2, 5, 7] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p5 (ap p7 ap0))))) rfl rfl
private lemma p283 : Nat.Prime 283 := prime_of_cert 283 3 [2, 3, 47] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p47 ap0))) rfl rfl
private lemma p293 : Nat.Prime 293 := prime_of_cert 293 2 [2, 2, 73] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p73 ap0))) rfl rfl
private lemma p317 : Nat.Prime 317 := prime_of_cert 317 2 [2, 2, 79] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p79 ap0))) rfl rfl
private lemma p349 : Nat.Prime 349 := prime_of_cert 349 2 [2, 2, 3, 29] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p3 (ap p29 ap0)))) rfl rfl
private lemma p353 : Nat.Prime 353 := prime_of_cert 353 3 [2, 2, 2, 2, 2, 11] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p11 ap0)))))) rfl rfl
private lemma p383 : Nat.Prime 383 := prime_of_cert 383 5 [2, 191] (by decide) (by decide) rfl (ap p2 (ap p191 ap0)) rfl rfl
private lemma p389 : Nat.Prime 389 := prime_of_cert 389 2 [2, 2, 97] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p97 ap0))) rfl rfl
private lemma p419 : Nat.Prime 419 := prime_of_cert 419 2 [2, 11, 19] (by decide) (by decide) rfl (ap p2 (ap p11 (ap p19 ap0))) rfl rfl
private lemma p443 : Nat.Prime 443 := prime_of_cert 443 2 [2, 13, 17] (by decide) (by decide) rfl (ap p2 (ap p13 (ap p17 ap0))) rfl rfl
private lemma p461 : Nat.Prime 461 := prime_of_cert 461 2 [2, 2, 5, 23] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p23 ap0)))) rfl rfl
private lemma p479 : Nat.Prime 479 := prime_of_cert 479 13 [2, 239] (by decide) (by decide) rfl (ap p2 (ap p239 ap0)) rfl rfl
private lemma p491 : Nat.Prime 491 := prime_of_cert 491 2 [2, 5, 7, 7] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p7 (ap p7 ap0)))) rfl rfl
private lemma p509 : Nat.Prime 509 := prime_of_cert 509 2 [2, 2, 127] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p127 ap0))) rfl rfl
private lemma p569 : Nat.Prime 569 := prime_of_cert 569 3 [2, 2, 2, 71] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p71 ap0)))) rfl rfl
private lemma p587 : Nat.Prime 587 := prime_of_cert 587 2 [2, 293] (by decide) (by decide) rfl (ap p2 (ap p293 ap0)) rfl rfl
private lemma p599 : Nat.Prime 599 := prime_of_cert 599 7 [2, 13, 23] (by decide) (by decide) rfl (ap p2 (ap p13 (ap p23 ap0))) rfl rfl
private lemma p641 : Nat.Prime 641 := prime_of_cert 641 3 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p5 ap0)))))))) rfl rfl
private lemma p653 : Nat.Prime 653 := prime_of_cert 653 2 [2, 2, 163] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p163 ap0))) rfl rfl
private lemma p659 : Nat.Prime 659 := prime_of_cert 659 2 [2, 7, 47] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p47 ap0))) rfl rfl
private lemma p677 : Nat.Prime 677 := prime_of_cert 677 2 [2, 2, 13, 13] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p13 (ap p13 ap0)))) rfl rfl
private lemma p683 : Nat.Prime 683 := prime_of_cert 683 5 [2, 11, 31] (by decide) (by decide) rfl (ap p2 (ap p11 (ap p31 ap0))) rfl rfl
private lemma p743 : Nat.Prime 743 := prime_of_cert 743 5 [2, 7, 53] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p53 ap0))) rfl rfl
private lemma p761 : Nat.Prime 761 := prime_of_cert 761 6 [2, 2, 2, 5, 19] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p5 (ap p19 ap0))))) rfl rfl
private lemma p809 : Nat.Prime 809 := prime_of_cert 809 3 [2, 2, 2, 101] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p101 ap0)))) rfl rfl
private lemma p821 : Nat.Prime 821 := prime_of_cert 821 2 [2, 2, 5, 41] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p41 ap0)))) rfl rfl
private lemma p839 : Nat.Prime 839 := prime_of_cert 839 11 [2, 419] (by decide) (by decide) rfl (ap p2 (ap p419 ap0)) rfl rfl
private lemma p857 : Nat.Prime 857 := prime_of_cert 857 3 [2, 2, 2, 107] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p107 ap0)))) rfl rfl
private lemma p911 : Nat.Prime 911 := prime_of_cert 911 17 [2, 5, 7, 13] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p7 (ap p13 ap0)))) rfl rfl
private lemma p929 : Nat.Prime 929 := prime_of_cert 929 3 [2, 2, 2, 2, 2, 29] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p29 ap0)))))) rfl rfl
private lemma p947 : Nat.Prime 947 := prime_of_cert 947 2 [2, 11, 43] (by decide) (by decide) rfl (ap p2 (ap p11 (ap p43 ap0))) rfl rfl
private lemma p983 : Nat.Prime 983 := prime_of_cert 983 5 [2, 491] (by decide) (by decide) rfl (ap p2 (ap p491 ap0)) rfl rfl
private lemma p1019 : Nat.Prime 1019 := prime_of_cert 1019 2 [2, 509] (by decide) (by decide) rfl (ap p2 (ap p509 ap0)) rfl rfl
private lemma p1091 : Nat.Prime 1091 := prime_of_cert 1091 2 [2, 5, 109] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p109 ap0))) rfl rfl
private lemma p1109 : Nat.Prime 1109 := prime_of_cert 1109 2 [2, 2, 277] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p277 ap0))) rfl rfl
private lemma p1163 : Nat.Prime 1163 := prime_of_cert 1163 5 [2, 7, 83] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p83 ap0))) rfl rfl
private lemma p1181 : Nat.Prime 1181 := prime_of_cert 1181 7 [2, 2, 5, 59] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p59 ap0)))) rfl rfl
private lemma p1217 : Nat.Prime 1217 := prime_of_cert 1217 3 [2, 2, 2, 2, 2, 2, 19] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p19 ap0))))))) rfl rfl
private lemma p1289 : Nat.Prime 1289 := prime_of_cert 1289 6 [2, 2, 2, 7, 23] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p7 (ap p23 ap0))))) rfl rfl
private lemma p1307 : Nat.Prime 1307 := prime_of_cert 1307 2 [2, 653] (by decide) (by decide) rfl (ap p2 (ap p653 ap0)) rfl rfl
private lemma p1319 : Nat.Prime 1319 := prime_of_cert 1319 13 [2, 659] (by decide) (by decide) rfl (ap p2 (ap p659 ap0)) rfl rfl
private lemma p1361 : Nat.Prime 1361 := prime_of_cert 1361 3 [2, 2, 2, 2, 5, 17] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p5 (ap p17 ap0)))))) rfl rfl
private lemma p1409 : Nat.Prime 1409 := prime_of_cert 1409 3 [2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p11 ap0)))))))) rfl rfl
private lemma p1427 : Nat.Prime 1427 := prime_of_cert 1427 2 [2, 23, 31] (by decide) (by decide) rfl (ap p2 (ap p23 (ap p31 ap0))) rfl rfl
private lemma p1433 : Nat.Prime 1433 := prime_of_cert 1433 3 [2, 2, 2, 179] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p179 ap0)))) rfl rfl
private lemma p1451 : Nat.Prime 1451 := prime_of_cert 1451 2 [2, 5, 5, 29] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p5 (ap p29 ap0)))) rfl rfl
private lemma p1487 : Nat.Prime 1487 := prime_of_cert 1487 5 [2, 743] (by decide) (by decide) rfl (ap p2 (ap p743 ap0)) rfl rfl
private lemma p1499 : Nat.Prime 1499 := prime_of_cert 1499 2 [2, 7, 107] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p107 ap0))) rfl rfl
private lemma p1523 : Nat.Prime 1523 := prime_of_cert 1523 2 [2, 761] (by decide) (by decide) rfl (ap p2 (ap p761 ap0)) rfl rfl
private lemma p1559 : Nat.Prime 1559 := prime_of_cert 1559 19 [2, 19, 41] (by decide) (by decide) rfl (ap p2 (ap p19 (ap p41 ap0))) rfl rfl
private lemma p1567 : Nat.Prime 1567 := prime_of_cert 1567 3 [2, 3, 3, 3, 29] (by decide) (by decide) rfl (ap p2 (ap p3 (ap p3 (ap p3 (ap p29 ap0))))) rfl rfl
private lemma p1583 : Nat.Prime 1583 := prime_of_cert 1583 5 [2, 7, 113] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p113 ap0))) rfl rfl
private lemma p1601 : Nat.Prime 1601 := prime_of_cert 1601 3 [2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p2 (ap p5 (ap p5 ap0)))))))) rfl rfl
private lemma p1613 : Nat.Prime 1613 := prime_of_cert 1613 3 [2, 2, 13, 31] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p13 (ap p31 ap0)))) rfl rfl
private lemma p1667 : Nat.Prime 1667 := prime_of_cert 1667 2 [2, 7, 7, 17] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p7 (ap p17 ap0)))) rfl rfl
private lemma p1721 : Nat.Prime 1721 := prime_of_cert 1721 3 [2, 2, 2, 5, 43] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p5 (ap p43 ap0))))) rfl rfl
private lemma p1823 : Nat.Prime 1823 := prime_of_cert 1823 5 [2, 911] (by decide) (by decide) rfl (ap p2 (ap p911 ap0)) rfl rfl
private lemma p1913 : Nat.Prime 1913 := prime_of_cert 1913 3 [2, 2, 2, 239] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p239 ap0)))) rfl rfl
private lemma p1931 : Nat.Prime 1931 := prime_of_cert 1931 2 [2, 5, 193] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p193 ap0))) rfl rfl
private lemma p1979 : Nat.Prime 1979 := prime_of_cert 1979 2 [2, 23, 43] (by decide) (by decide) rfl (ap p2 (ap p23 (ap p43 ap0))) rfl rfl
private lemma p2003 : Nat.Prime 2003 := prime_of_cert 2003 5 [2, 7, 11, 13] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p11 (ap p13 ap0)))) rfl rfl
private lemma p2039 : Nat.Prime 2039 := prime_of_cert 2039 7 [2, 1019] (by decide) (by decide) rfl (ap p2 (ap p1019 ap0)) rfl rfl
private lemma p2087 : Nat.Prime 2087 := prime_of_cert 2087 5 [2, 7, 149] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p149 ap0))) rfl rfl
private lemma p2141 : Nat.Prime 2141 := prime_of_cert 2141 2 [2, 2, 5, 107] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p107 ap0)))) rfl rfl
private lemma p2399 : Nat.Prime 2399 := prime_of_cert 2399 11 [2, 11, 109] (by decide) (by decide) rfl (ap p2 (ap p11 (ap p109 ap0))) rfl rfl
private lemma p2411 : Nat.Prime 2411 := prime_of_cert 2411 6 [2, 5, 241] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p241 ap0))) rfl rfl
private lemma p2819 : Nat.Prime 2819 := prime_of_cert 2819 2 [2, 1409] (by decide) (by decide) rfl (ap p2 (ap p1409 ap0)) rfl rfl
private lemma p2939 : Nat.Prime 2939 := prime_of_cert 2939 2 [2, 13, 113] (by decide) (by decide) rfl (ap p2 (ap p13 (ap p113 ap0))) rfl rfl
private lemma p3011 : Nat.Prime 3011 := prime_of_cert 3011 2 [2, 5, 7, 43] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p7 (ap p43 ap0)))) rfl rfl
private lemma p3083 : Nat.Prime 3083 := prime_of_cert 3083 2 [2, 23, 67] (by decide) (by decide) rfl (ap p2 (ap p23 (ap p67 ap0))) rfl rfl
private lemma p3119 : Nat.Prime 3119 := prime_of_cert 3119 7 [2, 1559] (by decide) (by decide) rfl (ap p2 (ap p1559 ap0)) rfl rfl
private lemma p3191 : Nat.Prime 3191 := prime_of_cert 3191 11 [2, 5, 11, 29] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p11 (ap p29 ap0)))) rfl rfl
private lemma p3203 : Nat.Prime 3203 := prime_of_cert 3203 2 [2, 1601] (by decide) (by decide) rfl (ap p2 (ap p1601 ap0)) rfl rfl
private lemma p3221 : Nat.Prime 3221 := prime_of_cert 3221 10 [2, 2, 5, 7, 23] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p5 (ap p7 (ap p23 ap0))))) rfl rfl
private lemma p3299 : Nat.Prime 3299 := prime_of_cert 3299 2 [2, 17, 97] (by decide) (by decide) rfl (ap p2 (ap p17 (ap p97 ap0))) rfl rfl
private lemma p3407 : Nat.Prime 3407 := prime_of_cert 3407 5 [2, 13, 131] (by decide) (by decide) rfl (ap p2 (ap p13 (ap p131 ap0))) rfl rfl
private lemma p3491 : Nat.Prime 3491 := prime_of_cert 3491 2 [2, 5, 349] (by decide) (by decide) rfl (ap p2 (ap p5 (ap p349 ap0))) rfl rfl
private lemma p3863 : Nat.Prime 3863 := prime_of_cert 3863 5 [2, 1931] (by decide) (by decide) rfl (ap p2 (ap p1931 ap0)) rfl rfl
private lemma p4283 : Nat.Prime 4283 := prime_of_cert 4283 2 [2, 2141] (by decide) (by decide) rfl (ap p2 (ap p2141 ap0)) rfl rfl
private lemma p4523 : Nat.Prime 4523 := prime_of_cert 4523 5 [2, 7, 17, 19] (by decide) (by decide) rfl (ap p2 (ap p7 (ap p17 (ap p19 ap0)))) rfl rfl
private lemma p4733 : Nat.Prime 4733 := prime_of_cert 4733 5 [2, 2, 7, 13, 13] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p7 (ap p13 (ap p13 ap0))))) rfl rfl
private lemma p4793 : Nat.Prime 4793 := prime_of_cert 4793 3 [2, 2, 2, 599] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p2 (ap p599 ap0)))) rfl rfl
private lemma p5639 : Nat.Prime 5639 := prime_of_cert 5639 7 [2, 2819] (by decide) (by decide) rfl (ap p2 (ap p2819 ap0)) rfl rfl
private lemma p6269 : Nat.Prime 6269 := prime_of_cert 6269 2 [2, 2, 1567] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p1567 ap0))) rfl rfl
private lemma p6983 : Nat.Prime 6983 := prime_of_cert 6983 5 [2, 3491] (by decide) (by decide) rfl (ap p2 (ap p3491 ap0)) rfl rfl
private lemma p7349 : Nat.Prime 7349 := prime_of_cert 7349 2 [2, 2, 11, 167] (by decide) (by decide) rfl (ap p2 (ap p2 (ap p11 (ap p167 ap0)))) rfl rfl
private lemma p9203 : Nat.Prime 9203 := prime_of_cert 9203 2 [2, 43, 107] (by decide) (by decide) rfl (ap p2 (ap p43 (ap p107 ap0))) rfl rfl
private lemma p14699 : Nat.Prime 14699 := prime_of_cert 14699 2 [2, 7349] (by decide) (by decide) rfl (ap p2 (ap p7349 ap0)) rfl rfl
private lemma p14879 : Nat.Prime 14879 := prime_of_cert 14879 7 [2, 43, 173] (by decide) (by decide) rfl (ap p2 (ap p43 (ap p173 ap0))) rfl rfl

private lemma block_3_22 (k : ℕ) (hlo : 3 ≤ k) (hhi : k ≤ 22)
    (h7 : ¬ (6 * (3 * k) - 43).Prime) : 0 < OeisA230241.a (3 * k) := by
  interval_cases k
  · exact c7 (3 * 3) 11 h7 rfl p11
  · exact c7 (3 * 4) 29 h7 rfl p29
  · exact c7 (3 * 5) 47 h7 rfl p47
  · exact wit (3 * 6) 13 29 59 (by decide) (by decide) rfl rfl p13 p29 p59
  · exact c7 (3 * 7) 83 h7 rfl p83
  · exact c7 (3 * 8) 101 h7 rfl p101
  · exact wit (3 * 9) 13 29 167 (by decide) (by decide) rfl rfl p13 p29 p167
  · exact c7 (3 * 10) 137 h7 rfl p137
  · exact wit (3 * 11) 31 83 59 (by decide) (by decide) rfl rfl p31 p83 p59
  · exact c7 (3 * 12) 173 h7 rfl p173
  · exact c7 (3 * 13) 191 h7 rfl p191
  · exact wit (3 * 14) 37 101 179 (by decide) (by decide) rfl rfl p37 p101 p179
  · exact c7 (3 * 15) 227 h7 rfl p227
  · exact wit (3 * 16) 13 29 419 (by decide) (by decide) rfl rfl p13 p29 p419
  · exact c7 (3 * 17) 263 h7 rfl p263
  · exact c7 (3 * 18) 281 h7 rfl p281
  · exact wit (3 * 19) 19 47 683 (by decide) (by decide) rfl rfl p19 p47 p683
  · exact c7 (3 * 20) 317 h7 rfl p317
  · exact wit (3 * 21) 13 29 599 (by decide) (by decide) rfl rfl p13 p29 p599
  · exact c7 (3 * 22) 353 h7 rfl p353

private lemma block_23_42 (k : ℕ) (hlo : 23 ≤ k) (hhi : k ≤ 42)
    (h7 : ¬ (6 * (3 * k) - 43).Prime) : 0 < OeisA230241.a (3 * k) := by
  interval_cases k
  · exact wit (3 * 23) 67 191 131 (by decide) (by decide) rfl rfl p67 p191 p131
  · exact c7 (3 * 24) 389 h7 rfl p389
  · exact wit (3 * 25) 13 29 743 (by decide) (by decide) rfl rfl p13 p29 p743
  · exact wit (3 * 26) 61 173 1019 (by decide) (by decide) rfl rfl p61 p173 p1019
  · exact c7 (3 * 27) 443 h7 rfl p443
  · exact c7 (3 * 28) 461 h7 rfl p461
  · exact c7 (3 * 29) 479 h7 rfl p479
  · exact wit (3 * 30) 79 227 857 (by decide) (by decide) rfl rfl p79 p227 p857
  · exact wit (3 * 31) 79 227 1091 (by decide) (by decide) rfl rfl p79 p227 p1091
  · exact wit (3 * 32) 67 191 1913 (by decide) (by decide) rfl rfl p67 p191 p1913
  · exact wit (3 * 33) 97 281 191 (by decide) (by decide) rfl rfl p97 p281 p191
  · exact c7 (3 * 34) 569 h7 rfl p569
  · exact c7 (3 * 35) 587 h7 rfl p587
  · exact wit (3 * 36) 19 47 1601 (by decide) (by decide) rfl rfl p19 p47 p1601
  · exact wit (3 * 37) 31 83 2399 (by decide) (by decide) rfl rfl p31 p83 p2399
  · exact c7 (3 * 38) 641 h7 rfl p641
  · exact c7 (3 * 39) 659 h7 rfl p659
  · exact c7 (3 * 40) 677 h7 rfl p677
  · exact wit (3 * 41) 13 29 1319 (by decide) (by decide) rfl rfl p13 p29 p1319
  · exact wit (3 * 42) 37 101 3203 (by decide) (by decide) rfl rfl p37 p101 p3203

private lemma block_43_62 (k : ℕ) (hlo : 43 ≤ k) (hhi : k ≤ 62)
    (h7 : ¬ (6 * (3 * k) - 43).Prime) : 0 < OeisA230241.a (3 * k) := by
  interval_cases k
  · exact wit (3 * 43) 19 47 1979 (by decide) (by decide) rfl rfl p19 p47 p1979
  · exact wit (3 * 44) 13 29 1427 (by decide) (by decide) rfl rfl p13 p29 p1427
  · exact wit (3 * 45) 19 47 2087 (by decide) (by decide) rfl rfl p19 p47 p2087
  · exact wit (3 * 46) 13 29 1499 (by decide) (by decide) rfl rfl p13 p29 p1499
  · exact wit (3 * 47) 31 83 3299 (by decide) (by decide) rfl rfl p31 p83 p3299
  · exact c7 (3 * 48) 821 h7 rfl p821
  · exact c7 (3 * 49) 839 h7 rfl p839
  · exact c7 (3 * 50) 857 h7 rfl p857
  · exact wit (3 * 51) 19 47 2411 (by decide) (by decide) rfl rfl p19 p47 p2411
  · exact wit (3 * 52) 37 101 4283 (by decide) (by decide) rfl rfl p37 p101 p4283
  · exact c7 (3 * 53) 911 h7 rfl p911
  · exact c7 (3 * 54) 929 h7 rfl p929
  · exact c7 (3 * 55) 947 h7 rfl p947
  · exact wit (3 * 56) 163 479 809 (by decide) (by decide) rfl rfl p163 p479 p809
  · exact c7 (3 * 57) 983 h7 rfl p983
  · exact wit (3 * 58) 13 29 1931 (by decide) (by decide) rfl rfl p13 p29 p1931
  · exact c7 (3 * 59) 1019 h7 rfl p1019
  · exact wit (3 * 60) 13 29 2003 (by decide) (by decide) rfl rfl p13 p29 p2003
  · exact wit (3 * 61) 13 29 2039 (by decide) (by decide) rfl rfl p13 p29 p2039
  · exact wit (3 * 62) 157 461 4523 (by decide) (by decide) rfl rfl p157 p461 p4523

private lemma block_63_82 (k : ℕ) (hlo : 63 ≤ k) (hhi : k ≤ 82)
    (h7 : ¬ (6 * (3 * k) - 43).Prime) : 0 < OeisA230241.a (3 * k) := by
  interval_cases k
  · exact c7 (3 * 63) 1091 h7 rfl p1091
  · exact c7 (3 * 64) 1109 h7 rfl p1109
  · exact wit (3 * 65) 193 569 383 (by decide) (by decide) rfl rfl p193 p569 p383
  · exact wit (3 * 66) 19 47 3221 (by decide) (by decide) rfl rfl p19 p47 p3221
  · exact c7 (3 * 67) 1163 h7 rfl p1163
  · exact c7 (3 * 68) 1181 h7 rfl p1181
  · exact wit (3 * 69) 199 587 1583 (by decide) (by decide) rfl rfl p199 p587 p1583
  · exact c7 (3 * 70) 1217 h7 rfl p1217
  · exact wit (3 * 71) 13 29 2399 (by decide) (by decide) rfl rfl p13 p29 p2399
  · exact wit (3 * 72) 157 461 9203 (by decide) (by decide) rfl rfl p157 p461 p9203
  · exact wit (3 * 73) 31 83 5639 (by decide) (by decide) rfl rfl p31 p83 p5639
  · exact c7 (3 * 74) 1289 h7 rfl p1289
  · exact c7 (3 * 75) 1307 h7 rfl p1307
  · exact wit (3 * 76) 223 659 1109 (by decide) (by decide) rfl rfl p223 p659 p1109
  · exact wit (3 * 77) 37 101 6983 (by decide) (by decide) rfl rfl p37 p101 p6983
  · exact c7 (3 * 78) 1361 h7 rfl p1361
  · exact wit (3 * 79) 229 677 1823 (by decide) (by decide) rfl rfl p229 p677 p1823
  · exact wit (3 * 80) 31 83 6269 (by decide) (by decide) rfl rfl p31 p83 p6269
  · exact wit (3 * 81) 229 677 3191 (by decide) (by decide) rfl rfl p229 p677 p3191
  · exact c7 (3 * 82) 1433 h7 rfl p1433

private lemma block_83_102 (k : ℕ) (hlo : 83 ≤ k) (hhi : k ≤ 102)
    (h7 : ¬ (6 * (3 * k) - 43).Prime) : 0 < OeisA230241.a (3 * k) := by
  interval_cases k
  · exact c7 (3 * 83) 1451 h7 rfl p1451
  · exact wit (3 * 84) 97 281 14879 (by decide) (by decide) rfl rfl p97 p281 p14879
  · exact c7 (3 * 85) 1487 h7 rfl p1487
  · exact wit (3 * 86) 13 29 2939 (by decide) (by decide) rfl rfl p13 p29 p2939
  · exact c7 (3 * 87) 1523 h7 rfl p1523
  · exact wit (3 * 88) 13 29 3011 (by decide) (by decide) rfl rfl p13 p29 p3011
  · exact c7 (3 * 89) 1559 h7 rfl p1559
  · exact wit (3 * 90) 13 29 3083 (by decide) (by decide) rfl rfl p13 p29 p3083
  · exact wit (3 * 91) 13 29 3119 (by decide) (by decide) rfl rfl p13 p29 p3119
  · exact c7 (3 * 92) 1613 h7 rfl p1613
  · exact wit (3 * 93) 13 29 3191 (by decide) (by decide) rfl rfl p13 p29 p3191
  · exact wit (3 * 94) 19 47 4733 (by decide) (by decide) rfl rfl p19 p47 p4733
  · exact c7 (3 * 95) 1667 h7 rfl p1667
  · exact wit (3 * 96) 283 839 1409 (by decide) (by decide) rfl rfl p283 p839 p1409
  · exact wit (3 * 97) 277 821 3863 (by decide) (by decide) rfl rfl p277 p821 p3863
  · exact c7 (3 * 98) 1721 h7 rfl p1721
  · exact wit (3 * 99) 13 29 3407 (by decide) (by decide) rfl rfl p13 p29 p3407
  · exact wit (3 * 100) 283 839 4793 (by decide) (by decide) rfl rfl p283 p839 p4793
  · exact wit (3 * 101) 283 839 5639 (by decide) (by decide) rfl rfl p283 p839 p5639
  · exact wit (3 * 102) 61 173 14699 (by decide) (by decide) rfl rfl p61 p173 p14699

end OMA.Sol_OeisA230241_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA230241_conjecture_R2_H1_R1.H1 := by
  intro n hlo hle hmod h7
  have hk : ∃ k : ℕ, 3 ≤ k ∧ k ≤ 102 ∧ n = 3 * k := ⟨n / 3, by omega, by omega, by omega⟩
  rcases hk with ⟨k, hk1, hk2, rfl⟩
  by_cases h1 : k ≤ 22
  · exact OMA.Sol_OeisA230241_R2_H1_R1_H1.block_3_22 k hk1 h1 h7
  by_cases h2 : k ≤ 42
  · exact OMA.Sol_OeisA230241_R2_H1_R1_H1.block_23_42 k (by omega) h2 h7
  by_cases h3 : k ≤ 62
  · exact OMA.Sol_OeisA230241_R2_H1_R1_H1.block_43_62 k (by omega) h3 h7
  by_cases h4 : k ≤ 82
  · exact OMA.Sol_OeisA230241_R2_H1_R1_H1.block_63_82 k (by omega) h4 h7
  · exact OMA.Sol_OeisA230241_R2_H1_R1_H1.block_83_102 k (by omega) hk2 h7

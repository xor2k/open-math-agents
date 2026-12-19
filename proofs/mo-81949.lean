import OMAStatements.S_mo_81949

namespace OMA.S_mo_81949.Proof
open OMA.S_mo_81949

theorem add_zero' (R : CommRing) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem neg_neg' (R : CommRing) (b : R.Carrier) : R.neg (R.neg b) = b := by
  calc R.neg (R.neg b) = R.add (R.neg (R.neg b)) R.zero := (add_zero' R _).symm
    _ = R.add (R.neg (R.neg b)) (R.add (R.neg b) b) := by rw [R.add_left_neg]
    _ = R.add (R.add (R.neg (R.neg b)) (R.neg b)) b := by rw [R.add_assoc]
    _ = b := by rw [R.add_left_neg, R.zero_add]

theorem neg_zero' (R : CommRing) : R.neg R.zero = R.zero := by
  rw [← add_zero' R (R.neg R.zero), R.add_left_neg]

theorem resp {R : CommRing} (I : Ideal R) (a b : R.Carrier) (h : QuotRel I a b) :
    I.mem a = I.mem b := by
  apply propext
  constructor
  · intro ha
    have h1 := I.add_mem (I.neg_mem ha) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    have h2 := I.neg_mem h1
    rwa [neg_neg'] at h2
  · intro hb
    have h1 := I.add_mem h hb
    rw [R.add_assoc, R.add_left_neg, add_zero'] at h1
    exact h1

theorem quot_iff {R : CommRing} (I : Ideal R) (a : R.Carrier) :
    quotMk I a = quotMk I R.zero ↔ I.mem a := by
  constructor
  · intro h
    have := congrArg (Quot.lift (fun a => I.mem a) (resp I) : QuotCarrier I → Prop) h
    change I.mem a = I.mem R.zero at this
    rw [this]; exact I.zero_mem
  · intro h
    apply Quot.sound
    show I.mem (R.add a (R.neg R.zero))
    rw [neg_zero', add_zero']; exact h

theorem pow_val_prime {R : CommRing} (sys : DivisorSystem R) (i : sys.Index) (x : R.Carrier) :
    ∀ k, sys.valGe i (R.pow x k) 1 → sys.valGe i x 1
  | 0, h => absurd (sys.valGe_one i 1 h) (by decide)
  | k+1, h => by
    rcases sys.valGe_prime i _ _ h with h' | h'
    · exact pow_val_prime sys i x k h'
    · exact h'

theorem pow_val_ge {R : CommRing} (sys : DivisorSystem R) (i : sys.Index) (x : R.Carrier)
    (hx : sys.valGe i x 1) : ∀ k, sys.valGe i (R.pow x k) k
  | 0 => sys.valGe_zero_exp i _
  | k+1 => sys.valGe_mul_ge i _ _ k 1 (pow_val_ge sys i x hx k) hx

def lsum {I : Type} (f : I → Nat) : List I → Nat
  | [] => 0
  | a :: l => f a + lsum f l

theorem le_lsum {I : Type} (f : I → Nat) : ∀ (l : List I) i, i ∈ l → f i ≤ lsum f l
  | [], i, h => by cases h
  | a :: l, i, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · show f i ≤ f i + lsum f l; omega
    · have := le_lsum f l i h'; show f i ≤ f a + lsum f l; omega

theorem rad_iff {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier) :
    radical (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  constructor
  · rintro ⟨k, hk, h⟩ i
    show sys.valGe i x (min (D.coeff i) 1)
    by_cases hc : D.coeff i = 0
    · have hm : min (D.coeff i) 1 = 0 := by omega
      rw [hm]; exact sys.valGe_zero_exp i x
    · have hm : min (D.coeff i) 1 = 1 := by omega
      rw [hm]
      exact pow_val_prime sys i x k (sys.valGe_mono i _ (by omega : 1 ≤ D.coeff i) (h i))
  · intro h
    refine ⟨lsum D.coeff D.support + 1, Nat.succ_pos _, fun i => ?_⟩
    have hi : sys.valGe i x (min (D.coeff i) 1) := h i
    by_cases hc : D.coeff i = 0
    · rw [hc]; exact sys.valGe_zero_exp i _
    · have hm : min (D.coeff i) 1 = 1 := by omega
      rw [hm] at hi
      have hle := le_lsum D.coeff D.support i (D.mem_support i (by omega))
      exact sys.valGe_mono i _ (by omega) (pow_val_ge sys i x hi _)

theorem nil_iff {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index) (x : R.Carrier) :
    IsNilpotentMod (divisorialIdeal sys D) x ↔ (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  rw [← rad_iff]
  unfold IsNilpotentMod radical
  simp only [quot_iff]

theorem redred {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index) :
    ∀ x : R.Carrier,
      (divisorialIdeal sys (EffDivisor.red (EffDivisor.red D))).mem x ↔
      (divisorialIdeal sys (EffDivisor.red D)).mem x := by
  have heq : ∀ i, D.red.red.coeff i = D.red.coeff i := fun i => by
    show min (min (D.coeff i) 1) 1 = min (D.coeff i) 1; omega
  intro x
  constructor
  · intro h i
    show sys.valGe i x (D.red.coeff i)
    rw [← heq i]; exact h i
  · intro h i
    show sys.valGe i x (D.red.red.coeff i)
    rw [heq i]; exact h i

theorem red_reduced {R : CommRing} (sys : DivisorSystem R) (D : EffDivisor sys.Index) :
    IsReducedQuot R (divisorialIdeal sys (EffDivisor.red D)) := by
  intro x hx
  rw [quot_iff]
  exact (redred sys D x).mp ((nil_iff sys D.red x).mp hx)

end OMA.S_mo_81949.Proof

open OMA.S_mo_81949 OMA.S_mo_81949.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_81949.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R sys D₁ D₂ hle x hx i
    exact sys.valGe_mono i x (hle i) (hx i)
  · intro R sys D₁ D₂ x y hx hy i
    exact sys.valGe_mul_ge i x y _ _ (hx i) (hy i)
  · intro R sys f D hc x
    constructor
    · exact hc.2 x
    · rintro ⟨q, rfl⟩ i
      have := sys.valGe_mul_ge i q f 0 (D.coeff i) (sys.valGe_zero_exp i q) (hc.1 i)
      rwa [Nat.zero_add] at this
  · intro R sys i
    exact ⟨fun h => absurd (sys.valGe_one i 1 h) (by decide), fun x y h => sys.valGe_prime i x y h⟩
  · exact fun R sys D x => rad_iff sys D x
  · exact fun R sys D => red_reduced sys D
  · exact fun R sys D x => nil_iff sys D x
  · intro R sys D
    exact ⟨fun i => Nat.min_le_left _ _, redred sys D⟩
  · refine ⟨?_, red_reduced intTwoSystem doublePointDivisor⟩
    intro hred
    have h2 := hred (2 : Int) ⟨2, by decide, (quot_iff _ _).mpr (fun _ => ⟨1, rfl⟩)⟩
    have := ((quot_iff _ _).mp h2) ()
    rcases this with ⟨q, hq⟩
    change (2 : Int) = 4 * q at hq
    omega

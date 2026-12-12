import OMAStatements.S_mo_451848
import Mathlib

namespace Conductor451848

variable {R : Type} [CommRing R]

def total (n : ℕ) (f : ℕ → R) : R :=
  Nat.rec 0 (fun k a => a + f k) n

def sums (T : R → Prop) (x : R) : Prop :=
  ∃ n f, (∀ i, i < n → T (f i)) ∧ x = total n f

variable {T : R → Prop}

lemma sums_zero : sums T 0 :=
  ⟨0, fun _ => 0, by simp, rfl⟩

lemma sums_step {x y : R} (hx : sums T x) (hy : T y) : sums T (x + y) := by
  obtain ⟨n, f, hf, rfl⟩ := hx
  let g := fun i => if i = n then y else f i
  have he : ∀ k, k ≤ n → total k g = total k f := by
    intro k
    induction k with
    | zero => intro; rfl
    | succ k ih =>
      intro hk
      change total k g + g k = total k f + f k
      rw [ih (by omega), show g k = f k from if_neg (by omega)]
  refine ⟨n + 1, g, ?_, ?_⟩
  · intro i hi
    by_cases h : i = n
    · simpa [g, h] using hy
    · simpa [g, h] using hf i (by omega)
  · change total n f + y = total n g + g n
    rw [he n le_rfl, show g n = y from if_pos rfl]

lemma sums_ind (P : R → Prop) (hz : P 0)
    (hs : ∀ x y, P x → T y → P (x + y)) {z : R} (h : sums T z) : P z := by
  obtain ⟨n, f, hf, rfl⟩ := h
  induction n with
  | zero => exact hz
  | succ k ih =>
    exact hs (total k f) (f k) (ih fun i hi => hf i (by omega)) (hf k (by omega))

lemma sums_add (x y : R) (hx : sums T x) (hy : sums T y) : sums T (x + y) := by
  refine sums_ind (fun z => sums T (x + z)) (by simpa using hx) ?_ hy
  intro u v hu hv
  rw [← add_assoc]
  exact sums_step hu hv

lemma sums_mul (ht : ∀ a b, T b → T (a * b)) (x y : R) (hy : sums T y) :
    sums T (x * y) := by
  refine sums_ind (fun z => sums T (x * z)) (by rw [mul_zero]; exact sums_zero) ?_ hy
  intro u v hu hv
  rw [mul_add]
  exact sums_step hu (ht x v hv)

def mix (F I : R → Prop) (x : R) : Prop :=
  ∃ a b, F a ∧ I b ∧ x = a + b

variable {F G I : R → Prop}

lemma mix_add (hf : ∀ a b, F a → F b → F (a + b))
    (hi : ∀ a b, I a → I b → I (a + b)) (x y : R)
    (hx : mix F I x) (hy : mix F I y) : mix F I (x + y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨_, _, hf a c ha hc, hi b d hb hd, add_add_add_comm a b c d⟩

lemma mix_neg (hf : ∀ a, F a → F (-a)) (hi : ∀ a, I a → I (-a))
    (x : R) (hx : mix F I x) : mix F I (-x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  exact ⟨_, _, hf a ha, hi b hb, by ring⟩

lemma mix_mul (hf : ∀ a b, F a → G b → G (a * b))
    (hi : ∀ a b, I a → I b → I (a + b)) (hm : ∀ a b, I b → I (a * b))
    (x y : R) (hx : mix F I x) (hy : mix G I y) : mix G I (x * y) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hx
  obtain ⟨c, d, hc, hd, rfl⟩ := hy
  exact ⟨_, _, hf a c ha hc, hi _ _ (hm c b hb) (hm (a + b) d hd), by ring⟩

lemma remove_summand (hf : ∀ a b, F a → F b → F (a + b))
    (hn : ∀ a, F a → F (-a)) {a b : R} (h : F (a + b)) (hb : F b) : F a := by
  simpa using hf _ _ h (hn _ hb)

def productR (n : ℕ) (f : ℕ → R) : R :=
  Nat.rec 1 (fun k a => a * f k) n

lemma product_mem (h1 : F 1) (hm : ∀ a b, F a → F b → F (a * b))
    (hgf : ∀ a, G a → F a) (hg : ∀ a b, F a → G b → G (a * b))
    (n : ℕ) (hn : 1 ≤ n) (f : ℕ → R) (h : ∀ i, i < n → G (f i)) :
    G (productR n f) := by
  have aux : ∀ k, k ≤ n → F (productR k f) := by
    intro k
    induction k with
    | zero => intro; exact h1
    | succ k ih =>
      intro hk
      exact hm _ _ (ih (by omega)) (hgf _ (h k hk))
  cases n with
  | zero => omega
  | succ k => exact hg _ _ (aux k (by omega)) (h k (by omega))

end Conductor451848

open Conductor451848

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_451848.main := by
  constructor
  · intro R zero one add mul neg ha _hac hz hn hm hc ho hd
    let : Zero R := ⟨zero⟩
    let : One R := ⟨one⟩
    let : Add R := ⟨add⟩
    let : Mul R := ⟨mul⟩
    let : Neg R := ⟨neg⟩
    let : CommRing R := CommRing.ofMinimalAxioms ha hz hn hm hc ho hd
    intro sumR prodR RF wp f1 fa fn fm wf w0 wa wn wm w1 wprime
    intro wpProd wpPowE Os qs s hs hcap
    let T := wpProd s
    let I := sums T
    let O := mix RF I
    let Q := mix wp I
    have it (a b : R) (h : T b) : T (a * b) := by
      obtain ⟨f, e, hf, rfl⟩ := h
      exact ⟨f, a * e, hf, mul_left_comm a (prodR s f) e⟩
    have iz : I 0 := sums_zero
    have ia : ∀ a b, I a → I b → I (a + b) := sums_add
    have im : ∀ a b, I b → I (a * b) := sums_mul it
    have ineg (a : R) (h : I a) : I (-a) := by simpa using im (-1) a h
    have fo (a : R) (h : RF a) : O a := ⟨a, 0, h, iz, (add_zero a).symm⟩
    have io (a : R) (h : I a) : O a := ⟨0, a, wf _ w0, h, (zero_add a).symm⟩
    have wq (a : R) (h : wp a) : Q a := ⟨a, 0, h, iz, (add_zero a).symm⟩
    have iq (a : R) (h : I a) : Q a := ⟨0, a, w0, h, (zero_add a).symm⟩
    have qo (x : R) (hx : Q x) : O x := by
      obtain ⟨a, b, h, k, rfl⟩ := hx
      exact ⟨a, b, wf _ h, k, rfl⟩
    have oa : ∀ a b, O a → O b → O (a + b) := mix_add fa ia
    have on' : ∀ a, O a → O (-a) := mix_neg fn ineg
    have om : ∀ a b, O a → O b → O (a * b) := mix_mul fm ia im
    have qa : ∀ a b, Q a → Q b → Q (a + b) := mix_add wa ia
    have qn : ∀ a, Q a → Q (-a) := mix_neg wn ineg
    have qm : ∀ a b, O a → Q b → Q (a * b) := mix_mul wm ia im
    have qf (a : R) (h : RF a) : Q a ↔ wp a := by
      refine ⟨?_, wq a⟩
      rintro ⟨b, c, hb, hci, rfl⟩
      have hcf : RF c := by
        apply remove_summand (F := RF) fa fn (b := b) _ (wf _ hb)
        rwa [add_comm]
      exact wa _ _ hb (hcap _ hcf hci)
    have qp (x y : R) (hx : O x) (hy : O y) (h : Q (x * y)) : Q x ∨ Q y := by
      obtain ⟨a, b, ha, hb, rfl⟩ := hx
      obtain ⟨c, d, hcf, hd, rfl⟩ := hy
      have hrest := iq _ (ia _ _ (im c b hb) (im (a + b) d hd))
      rw [show (a + b) * (c + d) = a * c + (c * b + (a + b) * d) by ring] at h
      have hprod := (qf _ (fm _ _ ha hcf)).mp (remove_summand qa qn h hrest)
      exact (wprime _ _ ha hcf hprod).imp
        (fun k => ⟨a, b, k, hb, rfl⟩) (fun k => ⟨c, d, k, hd, rfl⟩)
    have unique (J : R → Prop) (jo : ∀ a, J a → O a)
        (ja : ∀ a b, J a → J b → J (a + b)) (jn : ∀ a, J a → J (-a))
        (jm : ∀ a b, O a → J b → J (a * b))
        (jp : ∀ a b, O a → O b → J (a * b) → J a ∨ J b)
        (jf : ∀ a, RF a → (J a ↔ wp a)) (x : R) : J x ↔ Q x := by
      have wj (a : R) (h : wp a) : J a := (jf a (wf _ h)).mpr h
      have tj (t : R) (ht : T t) : J t := by
        have hI : I t := by simpa using sums_step iz ht
        have htO := io t hI
        suffices h : J (t * t) from (jp t t htO htO h).elim id id
        obtain ⟨f, e, hf, he⟩ := ht
        have hw : wp (prodR s f) := product_mem f1 fm wf wm s hs f hf
        have he' : t = prodR s f * e := he
        rw [show t * t = (e * t) * prodR s f by rw [he']; ring]
        exact jm _ _ (io _ (im e t hI)) (wj _ hw)
      have ij (b : R) (hb : I b) : J b :=
        sums_ind J (wj _ w0) (fun u v hu hv => ja u v hu (tj v hv)) hb
      constructor
      · intro hx
        obtain ⟨a, b, ha, hb, rfl⟩ := jo x hx
        exact ⟨a, b, (jf a ha).mp (remove_summand ja jn hx (ij b hb)), hb, rfl⟩
      · rintro ⟨a, b, ha, hb, rfl⟩
        exact ja a b (wj _ ha) (ij _ hb)
    have contract (P : R → Prop) (pa : ∀ a b, P a → P b → P (a + b))
        (pn : ∀ a, P a → P (-a)) (pm : ∀ a b, P b → P (a * b))
        (pp : ∀ a b, P (a * b) → P a ∨ P b)
        (pf : ∀ a, RF a → (P a ↔ wp a)) (x : R) : P x ∧ O x ↔ Q x := by
      apply unique (fun a => P a ∧ O a)
      · exact fun _ h => h.2
      · exact fun a b h k => ⟨pa a b h.1 k.1, oa a b h.2 k.2⟩
      · exact fun a h => ⟨pn a h.1, on' a h.2⟩
      · exact fun a b h k => ⟨pm a b k.1, om a b h k.2⟩
      · exact fun a b h k l => (pp a b l.1).imp (fun u => ⟨u, h⟩) (fun v => ⟨v, k⟩)
      · exact fun a h => ⟨fun k => (pf a h).mp k.1, fun k => ⟨(pf a h).mpr k, fo a h⟩⟩
    refine ⟨⟨⟨fo _ f1, oa, on', om, fo, io⟩,
      ⟨qo, wq _ w0, qa, qn, qm, qf, fun h => w1 ((qf _ f1).mp h), qp⟩, ?_⟩, ?_, ?_⟩
    · intro hmax x hx hnot
      obtain ⟨a, b, ha, hb, rfl⟩ := (show O x from hx)
      obtain ⟨c, d, hcf, hdw, he⟩ := hmax a ha (fun h => hnot ⟨a, b, h, hb, rfl⟩)
      refine ⟨c, d + -(c * b), fo _ hcf, ⟨d, _, hdw, ineg _ (im c b hb), rfl⟩, ?_⟩
      change (a + b) * c + (d + -(c * b)) = (1 : R)
      exact (show (a + b) * c + (d + -(c * b)) = a * c + d by ring).trans he
    · exact ⟨unique, contract⟩
    · intro M z plus act zz az ap aa am tors
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro m
        constructor
        · exact fun h => ⟨fun a ha => h _ (wq a ha), fun b hb => h _ (iq b hb)⟩
        · rintro ⟨hw, hi⟩ r ⟨a, b, ha, hb, rfl⟩
          rw [aa a b m (fo _ (wf _ ha)) (io _ hb), hw a ha, hi b hb, zz]
      · exact fun r hr => az _ (qo r hr)
      · intro m n h k r hr
        rw [ap r m n (qo _ hr), h r hr, k r hr, zz]
      · intro r m hr h a ha
        rw [← am a r m (qo _ ha) hr, hc a r]
        exact h _ (qm r a hr ha)
      · intro P₁ P₂ a₁ n₁ m₁ p₁ f₁ a₂ n₂ m₂ p₂ f₂ m
        have h₁ := contract P₁ a₁ n₁ m₁ p₁ f₁
        have h₂ := contract P₂ a₂ n₂ m₂ p₂ f₂
        exact ⟨fun h r hr => h r ((h₁ r).mpr ((h₂ r).mp hr)),
          fun h r hr => h r ((h₂ r).mpr ((h₁ r).mp hr))⟩
  · intro p hp p1 p2 OsZ qsZ pOsZ
    have h1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    refine ⟨⟨(0, 1), dvd_zero _, h1⟩, ⟨(1, 0), ?_, ?_⟩, ?_⟩
    · intro r hr
      exact ⟨dvd_mul_of_dvd_left hr _, by simp⟩
    · intro h
      exact h1 (by simpa using (h (1, 0) (dvd_zero _)).1)
    intro s hs
    let N : ℤ := ↑(p ^ s : ℕ)
    have hn : N ≠ 0 := by
      unfold N
      exact_mod_cast pow_ne_zero s hp.ne_zero
    have hd : (p : ℤ) ∣ N := by
      unfold N
      exact_mod_cast dvd_pow_self p (Nat.ne_of_gt hs)
    have ho : OsZ s (N, 0) := by
      change N ∣ N - 0
      simp
    have hnot : ¬ pOsZ s (N, 0) := by
      rintro ⟨u, hu, he⟩
      obtain ⟨k, hk⟩ := hu
      have he' : N - 0 = (p : ℤ) * u.1 - p * u.2 :=
        congrArg (fun z : ℤ × ℤ => z.1 - z.2) he
      rw [sub_zero, ← mul_sub, hk] at he'
      apply h1
      refine ⟨k, mul_left_cancel₀ hn ?_⟩
      calc
        N * 1 = N := mul_one _
        _ = (p : ℤ) * (N * k) := he'
        _ = N * (p * k) := mul_left_comm _ _ _
    refine ⟨?_, ?_, ho, hnot, ?_, ?_, ?_⟩
    · intro z
      exact ⟨fun h => ⟨h.2, h.1, (dvd_sub_right h.1).mp (hd.trans h.2)⟩,
        fun h => ⟨h.2.1, h.1⟩⟩
    · intro z
      exact ⟨fun h => ⟨h.2, (dvd_sub_left h.1).mp (hd.trans h.2), h.1⟩,
        fun h => ⟨h.2.2, h.1⟩⟩
    · intro r hr
      obtain ⟨k, hk⟩ := hr.2.1
      refine ⟨(k * N, 0), ?_, ?_⟩
      · change N ∣ k * N - 0
        rw [sub_zero]
        exact dvd_mul_left _ _
      · change (r.1 * N, r.2 * 0) = ((p : ℤ) * (k * N), (p : ℤ) * 0)
        rw [hk, mul_assoc, mul_zero, mul_zero]
    · change N ∣ (1 : ℤ) - 1
      simp
    · intro h
      exact hnot (by simpa using h (N, 0) ⟨ho, hd, dvd_zero _⟩)

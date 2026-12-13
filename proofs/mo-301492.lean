import OMAStatements.S_mo_301492
import Mathlib

namespace OMA.Mo301492
open OMA.S_mo_301492
open Set

private theorem endsLength (xs : List ℕ) : (ends xs).length ≤ 2 := by
  unfold ends
  split <;> simp

private theorem trimLength (k n : ℕ) (xs : List ℕ) :
    (trim k n xs).length ≤ (n.log2 + 1) * (2*k*2) := by
  unfold trim
  rw [List.length_flatMap]
  calc
    _ ≤ ((List.range (n.log2 + 1)).map (fun _ => 2*k*2)).sum := by
      apply List.sum_le_sum
      intro i _
      rw [List.length_flatMap]
      calc
        _ ≤ ((List.range (2*k)).map (fun _ => 2)).sum :=
          List.sum_le_sum (fun j _ => endsLength (bin k i j xs))
        _ = _ := by simp
    _ = _ := by simp

private theorem trimMem {k n x : ℕ} {xs : List ℕ}
    (hx : x ∈ trim k n xs) : x ∈ xs := by
  simp only [trim, List.mem_flatMap] at hx
  obtain ⟨i, _, j, _, hx⟩ := hx
  have hb : x ∈ bin k i j xs := by
    unfold ends at hx
    split at hx
    · simp at hx
    · rename_i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact List.min_mem h
      · exact List.max_mem h
  exact (List.mem_filter.mp hb).1

private theorem binEnds {k n x : ℕ} {xs : List ℕ} (hk : 0 < k)
    (hx : x ∈ xs) (hx0 : 0 < x) (hxn : x ≤ n) :
    ∃ a ∈ trim k n xs, ∃ b ∈ trim k n xs,
      a ≤ x ∧ x ≤ b ∧ k*b ≤ (k+1)*a := by
  let i := x.log2
  let j := k*x / 2^i
  let l := bin k i j xs
  have hxl : x ∈ l := by simp [l, bin, i, j, hx]
  have hl := List.ne_nil_of_mem hxl
  let a := l.min hl
  let b := l.max hl
  have hi : i ∈ List.range (n.log2+1) := by
    apply List.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Nat.le_log2 (by omega)).2
      (((Nat.le_log2 hx0.ne').1 le_rfl).trans hxn)
  have hj : j ∈ List.range (2*k) := by
    apply List.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    have hh := (Nat.log2_lt hx0.ne').1 (Nat.lt_succ_self i)
    rw [pow_succ] at hh
    dsimp [i] at hh ⊢
    calc
      k*x < k*(2^x.log2*2) := Nat.mul_lt_mul_of_pos_left hh hk
      _ = _ := by ring
  have hmem : ∀ z ∈ ends l, z ∈ trim k n xs := by
    intro z hz
    exact List.mem_flatMap.mpr ⟨i, hi, List.mem_flatMap.mpr ⟨j, hj, hz⟩⟩
  have ha : a ∈ l := List.min_mem hl
  have hb : b ∈ l := List.max_mem hl
  have ha' : a.log2 = i ∧ k*a / 2^i = j := by
    simpa [l, bin] using (List.mem_filter.mp ha).2
  have hb' : b.log2 = i ∧ k*b / 2^i = j := by
    simpa [l, bin] using (List.mem_filter.mp hb).2
  refine ⟨a, hmem a (by simp [ends, hl, a]), b, hmem b (by simp [ends, hl, b]),
    List.min_le_of_mem hxl, List.le_max_of_mem hxl, ?_⟩
  have ha0 : a ≠ 0 := by
    intro ha0
    have hj0 : j = 0 := by simpa [ha0] using ha'.2.symm
    have hi0 : i = 0 := by simpa [ha0] using ha'.1.symm
    simp [j, hi0] at hj0
    omega
  have hai : 2^i ≤ a := (Nat.le_log2 ha0).1 ha'.1.ge
  have hja : j*2^i ≤ k*a := (Nat.le_div_iff_mul_le (by positivity)).1 ha'.2.ge
  have hjb : k*b < (j+1)*2^i := (Nat.div_lt_iff_lt_mul (by positivity)).1 (by omega)
  rw [Nat.add_mul] at hjb ⊢
  omega

private theorem trimBracket {k n x a b : ℕ} {xs : List ℕ} (hk : 0 < k)
    (ha : a ∈ xs) (hb : b ∈ xs) (ha0 : 0 < a) (hb0 : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (hax : a ≤ x) (hxb : x ≤ b)
    (hab : k*b ≤ (k+1)*a) :
    ∃ l ∈ trim k n xs, ∃ r ∈ trim k n xs,
      l ≤ x ∧ x ≤ r ∧ k*r ≤ (k+1)*l := by
  obtain ⟨a₁, ha₁, a₂, ha₂, h₁, h₂, h₃⟩ := binEnds hk ha ha0 han
  obtain ⟨b₁, hb₁, b₂, hb₂, h₄, h₅, h₆⟩ := binEnds hk hb hb0 hbn
  by_cases hx : x ≤ a₂
  · exact ⟨a₁, ha₁, a₂, ha₂, h₁.trans hax, hx, h₃⟩
  by_cases hy : b₁ ≤ x
  · exact ⟨b₁, hb₁, b₂, hb₂, hy, hxb.trans h₅, h₆⟩
  · exact ⟨a₂, ha₂, b₁, hb₁, by omega, by omega,
      (Nat.mul_le_mul_left k h₄).trans (hab.trans (Nat.mul_le_mul_left (k+1) h₂))⟩

private theorem tableBounds {k : ℕ} (hk : 0 < k) {ps : List ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) :
    0 < ps.prod ∧
    (table k ps).length ≤ (ps.prod.log2+1)*(2*k*2) ∧
    (∀ x ∈ table k ps, x ∣ ps.prod) ∧
    (∀ x, x ∣ ps.prod → ∃ a ∈ table k ps, ∃ b ∈ table k ps,
      a ≤ x ∧ x ≤ b ∧ k*b ≤ (k+1)*a) := by
  induction ps with
  | nil =>
    simp [table]
    change 1 ≤ 1 * (2*k*2)
    omega
  | cons p ps ih =>
    have hp' := hp p (by simp)
    obtain ⟨hn, _, hd, hh⟩ := ih (fun q hq => hp q (by simp [hq]))
    have hn' : 0 < p*ps.prod := Nat.mul_pos hp'.pos hn
    simp only [table, List.prod_cons]
    refine ⟨hn', trimLength _ _ _, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp (trimMem hx) with hx | hx
      · exact (hd x hx).trans (dvd_mul_left _ _)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact Nat.mul_dvd_mul_left p (hd y hy)
    · intro x hx
      obtain ⟨s,t,hs,ht,rfl⟩ := Nat.dvd_mul.mp hx
      obtain ⟨a,ha,b,hb,hax,hxb,hab⟩ := hh t ht
      have extend : ∀ c ∈ table k ps,
          s*c ∈ table k ps ++ (table k ps).map (p * ·) ∧
          s*c ∣ p*ps.prod := by
        intro c hc
        refine ⟨?_, Nat.mul_dvd_mul hs (hd c hc)⟩
        rcases (Nat.dvd_prime hp').1 hs with rfl | rfl
        · simp [hc]
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      obtain ⟨ha', had⟩ := extend a ha
      obtain ⟨hb', hbd⟩ := extend b hb
      apply trimBracket hk ha' hb' (Nat.pos_of_dvd_of_pos had hn')
        (Nat.pos_of_dvd_of_pos hbd hn') (Nat.le_of_dvd hn' had) (Nat.le_of_dvd hn' hbd)
        (Nat.mul_le_mul_left s hax) (Nat.mul_le_mul_left s hxb)
      simpa only [mul_left_comm k s b, mul_left_comm (k+1) s a] using Nat.mul_le_mul_left s hab

private def window (g d q : ℝ) : Prop :=
  1 < q ∧ q < d ∧ q < g^2*(q-1)^2

private theorem hitWindow {g d : ℝ} {x y : ℕ} (hx : 0 < x) :
    hit g d x y ↔ window g d ((y:ℝ)/x) := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have h₁ : 1 < (y:ℝ)/x ↔ x < y := by
    rw [lt_div_iff₀ hx', one_mul]
    exact_mod_cast (Iff.rfl : ((x:ℝ) < y) ↔ ((x:ℝ) < y))
  have h₂ : (y:ℝ)/x < d ↔ (y:ℝ) < d*x := div_lt_iff₀ hx'
  have h₃ : (y:ℝ)/x < g^2*((y:ℝ)/x-1)^2 ↔
      (x:ℝ)*y < g^2*((y:ℝ)-x)^2 := by
    rw [← mul_lt_mul_iff_right₀ (sq_pos_of_pos hx')]
    field_simp
  simp only [hit, window, h₁, h₂, h₃]

private theorem gapUp {g r s : ℝ} (hr : 1 < r) (hrs : r ≤ s)
    (hg : r < g^2*(r-1)^2) : s < g^2*(s-1)^2 := by
  have hs : 0 < s := by linarith
  have hr' : 0 < r := by linarith
  have H : 0 ≤ g^2*((s-r)*(r*s-1)) := by
    apply mul_nonneg (sq_nonneg _)
    apply mul_nonneg (sub_nonneg.mpr hrs)
    have := mul_le_mul (show 1 ≤ r by linarith) (show 1 ≤ s by linarith)
      (by norm_num) hr'.le
    linarith
  apply (mul_lt_mul_iff_right₀ hr').1
  nlinarith only [H, mul_lt_mul_of_pos_right hg hs]

private noncomputable def ratio (n x : ℕ) : ℝ := (n:ℝ)/(x:ℝ)^2

private theorem ratioOf {n x y : ℕ} (hx : 0 < x) (h : x*y = n) :
    ratio n x = (y:ℝ)/x := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have h' : (x:ℝ)*y = n := by exact_mod_cast h
  rw [ratio, ← h']
  field_simp

private theorem ratioBound {n x y : ℕ} {f : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hf : 0 ≤ f) (h : (y:ℝ) ≤ f*x) : ratio n x ≤ f^2*ratio n y := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  rw [ratio, ratio, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos hx') (sq_pos_of_pos hy')]
  have hsq := (sq_le_sq₀ hy'.le (mul_nonneg hf hx'.le)).2 h
  rw [mul_pow] at hsq
  calc
    _ ≤ (n:ℝ)*(f^2*(x:ℝ)^2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

private theorem ratioMono {n x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) :
    ratio n y ≤ ratio n x := by
  simpa using ratioBound (n := n) (hx.trans_le hxy) hx (f := 1) (by norm_num)
    (by simpa using (show (x:ℝ) ≤ y by exact_mod_cast hxy))

private theorem recover {g d r c f : ℝ} (hr : 1 < r)
    (hg : r < g^2*(r-1)^2) (hf : 0 ≤ f)
    (hfc : f^2*r < c) (hfd : f^2*c < d)
    {n x a b : ℕ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hab : (b:ℝ) ≤ f*a) (hw : window g d (ratio n x)) :
    window g d (ratio n a) ∨ window g d (ratio n b) := by
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  have hxa := ratioMono (n := n) ha hax
  have hbx := ratioMono (n := n) hx hxb
  have haBound := ratioBound (n := n) ha hx hf
    ((show (x:ℝ) ≤ b by exact_mod_cast hxb).trans hab)
  have hbBound := ratioBound (n := n) hx hb hf
    (hab.trans (mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ x by exact_mod_cast hax) hf))
  by_cases hc : ratio n x < c
  · have htop : ratio n a < d := haBound.trans_lt
      ((mul_le_mul_of_nonneg_left hc.le (sq_nonneg f)).trans_lt hfd)
    exact Or.inl ⟨hw.1.trans_le hxa, htop, gapUp hw.1 hxa hw.2.2⟩
  · have hlow : r < ratio n b := by
      by_contra! h
      exact (not_lt_of_ge ((le_of_not_gt hc).trans
        (hbBound.trans (mul_le_mul_of_nonneg_left h (sq_nonneg f))))) hfc
    exact Or.inr ⟨hr.trans hlow, hbx.trans_lt hw.2.1, gapUp hr hlow.le hg⟩

private theorem tableCorrect (g d : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p) →
      (table k ps).length ≤ (ps.prod.log2 + 1) * (2*k*2) ∧
      (∀ x ∈ table k ps, x ∣ ps.prod) ∧
      (pi3 g d ps.prod ↔ ∃ x ∈ table k ps, hit g d x (ps.prod / x)) := by
  classical
  have make (k : ℕ) (hk : 0 < k)
      (h : ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p) → pi3 g d ps.prod →
        ∃ x ∈ table k ps, hit g d x (ps.prod / x)) :
      ∀ ps : List ℕ, (∀ p ∈ ps, Nat.Prime p) →
        (table k ps).length ≤ (ps.prod.log2 + 1) * (2*k*2) ∧
        (∀ x ∈ table k ps, x ∣ ps.prod) ∧
        (pi3 g d ps.prod ↔ ∃ x ∈ table k ps, hit g d x (ps.prod / x)) := by
    intro ps hp
    obtain ⟨_, hl, hd, _⟩ := tableBounds hk hp
    refine ⟨hl, hd, h ps hp, ?_⟩
    rintro ⟨x, hx, hh⟩
    exact ⟨x, ps.prod/x, (Nat.mul_div_cancel' (hd x hx)), hh⟩
  by_cases hw : ∃ c, window g d c
  · obtain ⟨c, hc₁, hc₂, hc₃⟩ := hw
    have hc : window g d c := ⟨hc₁, hc₂, hc₃⟩
    have hopen : IsOpen {q : ℝ | window g d q} :=
      (isOpen_lt continuous_const continuous_id).inter
        ((isOpen_lt continuous_id continuous_const).inter
          (isOpen_lt continuous_id (by fun_prop)))
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen c hc
    let r := c-ε/2
    have hrc : r < c := by dsimp [r]; linarith
    have hr : window g d r := hsub (by
      change dist r c < ε
      rw [Real.dist_eq, abs_lt]
      dsimp [r]
      constructor <;> linarith)
    have hr₀ : 0 < r := by linarith [hr.1]
    have hc₀ : 0 < c := by linarith
    have hd₀ : 0 < d := hc₀.trans hc₂
    let F := min (Real.sqrt (c/r)) (Real.sqrt (d/c))
    have hF : 1 < F := by
      apply lt_min
      · simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
          ((lt_div_iff₀ hr₀).2 (by simpa using hrc))
      · simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
          ((lt_div_iff₀ hc₀).2 (by simpa using hc₂))
    obtain ⟨k, hk⟩ := exists_nat_gt (1/(F-1))
    have hk' : (0:ℝ) < k := (one_div_pos.mpr (sub_pos.mpr hF)).trans hk
    have hk₀ : 0 < k := by exact_mod_cast hk'
    let f : ℝ := 1 + 1/k
    have hf : 0 ≤ f := by dsimp [f]; positivity
    have hfF : f < F := by
      have hh := (div_lt_iff₀ (sub_pos.mpr hF)).1 hk
      have hh' : 1/(k:ℝ) < F-1 :=
        (div_lt_iff₀ hk').2 (by simpa only [mul_comm] using hh)
      dsimp [f]
      linarith
    have sq_lt_sqrt {s : ℝ} (hs : 0 ≤ s) (h : f < Real.sqrt s) : f^2 < s := by
      calc
        f^2 < (Real.sqrt s)^2 := by
          nlinarith only [mul_pos (sub_pos.mpr h)
            (add_pos_of_pos_of_nonneg (lt_of_le_of_lt hf h) hf)]
        _ = s := Real.sq_sqrt hs
    have hfc : f^2*r < c := (lt_div_iff₀ hr₀).1
      (sq_lt_sqrt (by positivity) (hfF.trans_le (min_le_left _ _)))
    have hfd : f^2*c < d := (lt_div_iff₀ hc₀).1
      (sq_lt_sqrt (by positivity) (hfF.trans_le (min_le_right _ _)))
    refine ⟨k, hk₀, make k hk₀ ?_⟩
    rintro ps hp ⟨x, y, hxy, hh⟩
    obtain ⟨hn, _, hd, hbr⟩ := tableBounds hk₀ hp
    have hx : x ∣ ps.prod := ⟨y, hxy.symm⟩
    have hx₀ := Nat.pos_of_dvd_of_pos hx hn
    obtain ⟨a, ha, b, hb, hax, hxb, hab⟩ := hbr x hx
    have ha₀ := Nat.pos_of_dvd_of_pos (hd a ha) hn
    have hab' : (b:ℝ) ≤ f*a := by
      have hh : (k:ℝ)*b ≤ ((k:ℝ)+1)*a := by exact_mod_cast hab
      apply (mul_le_mul_iff_right₀ hk').1
      calc
        _ ≤ ((k:ℝ)+1)*a := hh
        _ = _ := by dsimp [f]; field_simp
    have hw : window g d (ratio ps.prod x) := by
      rw [ratioOf hx₀ hxy]
      exact (hitWindow hx₀).1 hh
    have finish (z : ℕ) (hz : z ∈ table k ps) (hw : window g d (ratio ps.prod z)) :
        ∃ z ∈ table k ps, hit g d z (ps.prod / z) := by
      have hz₀ := Nat.pos_of_dvd_of_pos (hd z hz) hn
      refine ⟨z, hz, (hitWindow hz₀).2 ?_⟩
      rwa [ratioOf hz₀ (Nat.mul_div_cancel' (hd z hz))] at hw
    rcases recover hr.1 hr.2.2 hf hfc hfd ha₀ hax hxb hab' hw with h | h
    · exact finish a ha h
    · exact finish b hb h
  · refine ⟨1, by decide, make 1 (by decide) ?_⟩
    rintro ps hp ⟨x, y, hxy, hh⟩
    have hx : x ∣ ps.prod := ⟨y, hxy.symm⟩
    have hx₀ := Nat.pos_of_dvd_of_pos hx (tableBounds (k := 1) (by decide) hp).1
    exact (hw ⟨_, (hitWindow hx₀).1 hh⟩).elim

private theorem closePrimes {t : ℝ} (ht : 1 < t) (ht' : t ≤ 3/2) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 3 ≤ q ∧ q < p ∧ (p:ℝ) < t*q := by
  classical
  by_contra hn
  let P := {p : ℕ // Nat.Prime p}
  have bounds (p : P) : ∃ k : ℕ, t^k ≤ (p.val:ℝ) ∧ (p.val:ℝ) < t^(k+1) :=
    exists_nat_pow_near (by exact_mod_cast p.property.one_lt.le) ht
  choose k hk using bounds
  have separate (q p : P) (hqp : q.val < p.val) (he : k q = k p) : False := by
    have hh := (hk p).2
    rw [← he, pow_succ] at hh
    have htp : 0 < t := by linarith
    have hclose : (p.val:ℝ) < t*q.val :=
      hh.trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hk q).1 htp.le)
    by_cases hq : 3 ≤ q.val
    · exact hn ⟨p.val,q.val,p.property,q.property,hq,hqp,hclose⟩
    · have hq₂ : q.val = 2 := by have := q.property.two_le; omega
      have hp₃ : (3:ℝ) ≤ p.val := by exact_mod_cast (show 3 ≤ p.val by omega)
      rw [hq₂] at hclose
      norm_num at hclose
      linarith
  have hinj : Function.Injective k := by
    intro p q he
    apply Subtype.ext
    rcases lt_trichotomy p.val q.val with h | h | h
    · exact (separate p q h he).elim
    · exact h
    · exact (separate q p h he.symm).elim
  have hg := summable_geometric_of_lt_one (r := t⁻¹) (by positivity)
    (inv_lt_one_of_one_lt₀ ht)
  have hs : Summable (fun p : P => 1/(p.val:ℝ)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hg.comp_injective hinj)
    intro p
    change 1/(p.val:ℝ) ≤ t⁻¹ ^ k p
    rw [inv_pow, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (hk p).1
  exact not_summable_one_div_on_primes (summable_subtype_iff_indicator.mp hs)

private theorem orderedFactors {p q m x y : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hqp : q ≤ p) (hgap : p^m < q^(m+1))
    (hxy : x*y = p^m*q^(m+1)) (h : x < y) : x ≤ p^m ∧ q^(m+1) ≤ y := by
  have hx : x ∣ p^m*q^(m+1) := ⟨y,hxy.symm⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).1 ha
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).1 hb
  have hy : y = p^(m-i)*q^(m+1-j) := by
    apply Nat.mul_left_cancel (n := p^i*q^j) (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))
    calc
      _ = p^m*q^(m+1) := hxy
      _ = _ := by
        rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
          Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
  have low (s t : ℕ) (hst : s+t ≤ m) : p^s*q^t ≤ p^m := by
    calc
      p^s*q^t ≤ p^s*p^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqp _)
      _ = p^(s+t) := (pow_add _ _ _).symm
      _ ≤ p^m := Nat.pow_le_pow_right hp.pos hst
  have high (s t : ℕ) (hst : m+1 ≤ s+t) : q^(m+1) ≤ p^s*q^t := by
    calc
      q^(m+1) ≤ q^(s+t) := Nat.pow_le_pow_right hq.pos hst
      _ = q^s*q^t := pow_add _ _ _
      _ ≤ p^s*q^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqp _)
  by_cases hij : i+j ≤ m
  · exact ⟨low i j hij, hy ▸ high (m-i) (m+1-j) (by omega)⟩
  · have h₁ := high i j (by omega)
    have h₂ : y ≤ p^m := hy ▸ low (m-i) (m+1-j) (by omega)
    omega

private theorem separateWindows (u v : ℝ) (hu : 2 < u) (huv : u < v) (hv : v < 3) :
    ∃ n : ℕ, ¬pi3 2 u n ∧ pi3 2 v n := by
  have hu₀ : 0 < u := by linarith
  have hv₀ : 0 < v := by linarith
  have ht : 1 < v/u := (lt_div_iff₀ hu₀).2 (by simpa using huv)
  have ht' : v/u ≤ 3/2 := (div_le_iff₀ hu₀).2 (by linarith)
  obtain ⟨p,q,hp,hq,hq₃,hqp,hclose⟩ := closePrimes ht ht'
  have hq₀ : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hs : 1 < (p:ℝ)/q := (lt_div_iff₀ hq₀).2
    (by simpa using (show (q:ℝ) < p by exact_mod_cast hqp))
  have hs' : (p:ℝ)/q < v/u := (div_lt_iff₀ hq₀).2 hclose
  have hqv : v ≤ q := hv.le.trans (by exact_mod_cast hq₃)
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near ((le_div_iff₀ hv₀).2 (by simpa using hqv)) hs
  have hUV : u*((p:ℝ)/q) < v := by
    have hh := (lt_div_iff₀ hu₀).1 hs'
    simpa only [mul_comm] using hh
  have hpow : 0 < ((p:ℝ)/q)^m := by positivity
  have hlow : u*((p:ℝ)/q)^(m+1) < q := by
    calc
      _ = (u*((p:ℝ)/q))*((p:ℝ)/q)^m := by rw [pow_succ]; ring
      _ < v*((p:ℝ)/q)^m := mul_lt_mul_of_pos_right hUV hpow
      _ ≤ _ := by simpa only [mul_comm] using (le_div_iff₀ hv₀).1 hm
  have hhigh : (q:ℝ) < v*((p:ℝ)/q)^(m+1) := by
    simpa only [mul_comm] using (div_lt_iff₀ hv₀).1 hm'
  let a := p^(m+1)
  let b := q^(m+2)
  have ha : 0 < a := pow_pos hp.pos _
  have hab₁ : u*(a:ℝ) < b := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (pow_pos hq₀ _)] at hlow
    simpa only [a, b, Nat.cast_pow, pow_succ' (q:ℝ) (m+1)] using hlow
  have hab₂ : (b:ℝ) < v*a := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (pow_pos hq₀ _)] at hhigh
    simpa only [a, b, Nat.cast_pow, pow_succ' (q:ℝ) (m+1)] using hhigh
  have ha₀ : (0:ℝ) < a := by exact_mod_cast ha
  have hab : a < b := by
    exact_mod_cast (show (a:ℝ) < b by nlinarith only [hab₁, mul_pos (show 0 < u-1 by linarith) ha₀])
  refine ⟨a*b, ?_, ⟨a,b,rfl,(hitWindow ha).2 ?_⟩⟩
  · rintro ⟨x,y,hxy,h⟩
    obtain ⟨hx,hy⟩ := orderedFactors hp hq hqp.le hab hxy h.1
    have hx' : (x:ℝ) ≤ a := by exact_mod_cast hx
    have hy' : (b:ℝ) ≤ y := by exact_mod_cast hy
    exact (not_lt_of_ge (hy'.trans' (hab₁.le.trans' (mul_le_mul_of_nonneg_left hx' hu₀.le)))) h.2.1
  · have h₂ : 2 < (b:ℝ)/a := hu.trans ((lt_div_iff₀ ha₀).2 hab₁)
    refine ⟨by linarith, (div_lt_iff₀ ha₀).2 hab₂, ?_⟩
    apply gapUp (r := 2) (by norm_num) h₂.le
    norm_num

private theorem manyWindows (family : ℕ → ℕ → Prop) :
    ∃ d : ℝ, 2 < d ∧ d < 3 ∧ ∀ i, pi3 2 d ≠ family i := by
  classical
  by_contra! h
  let e := orderIsoIooNegOneOne ℝ
  let f (x : ℝ) : ℝ := ((e x : ℝ) + 5)/2
  have hf₁ (x : ℝ) : 2 < f x := by
    have hh := (e x).property.1
    dsimp [f]
    linarith
  have hf₂ (x : ℝ) : f x < 3 := by
    have hh := (e x).property.2
    dsimp [f]
    linarith
  have hf : Function.Injective f := by
    intro x y he
    apply e.injective
    apply Subtype.ext
    dsimp [f] at he
    linarith
  choose i hi using fun x => h (f x) (hf₁ x) (hf₂ x)
  have different {u v : ℝ} (hu : 2 < u) (huv : u < v) (hv : v < 3) :
      pi3 2 u ≠ pi3 2 v := by
    intro he
    obtain ⟨n, hn, hn'⟩ := separateWindows u v hu huv hv
    exact hn (he ▸ hn')
  have hi' : Function.Injective i := by
    intro x y hxy
    have he : pi3 2 (f x) = pi3 2 (f y) := by rw [hi x, hi y, hxy]
    apply hf
    rcases lt_trichotomy (f x) (f y) with hlt | heq | hgt
    · exact (different (hf₁ x) hlt (hf₂ y) he).elim
    · exact heq
    · exact (different (hf₁ y) hgt (hf₂ x) he.symm).elim
  exact (not_countable_iff.mpr (inferInstance : Uncountable ℝ)) (Countable.mk ⟨i, hi'⟩)

end OMA.Mo301492

theorem OMA.solution : type_of% @OMA.S_mo_301492.main := by
  exact ⟨fun g d _ _ => OMA.Mo301492.tableCorrect g d,
    OMA.Mo301492.separateWindows, OMA.Mo301492.manyWindows⟩

import OMAStatements.S_mo_233946
import Mathlib
open OMA.S_mo_233946
open Set Finset
open scoped BigOperators ComplexConjugate

namespace PolygonProof
variable {n : ℕ} [NeZero n]

lemma shadow_iff (a k : ℝ) :
    shadowHit a k ↔ ∃ s ∈ Ico (0 : ℝ) 1, a + s*k ∈ Ico (0 : ℝ) 1 := by
  unfold shadowHit
  split_ifs with hp hn
  · constructor
    · rintro ⟨ha, hak⟩
      by_cases h : 0 ≤ a
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using And.intro h ha⟩
      · refine ⟨-a/k, ⟨div_nonneg (by linarith) hp.le, (div_lt_iff₀ hp).2 (by linarith)⟩, ?_⟩
        rw [div_mul_cancel₀ _ hp.ne', add_neg_cancel]
        exact ⟨le_rfl, zero_lt_one⟩
    · rintro ⟨s, ⟨hs, hs'⟩, hy, hy'⟩
      have h₁ := mul_nonneg hs hp.le
      have h₂ := mul_lt_mul_of_pos_right hs' hp
      constructor <;> linarith
  · constructor
    · rintro ⟨ha, hak⟩
      by_cases h : a < 1
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by simpa using And.intro ha h⟩
      · let y := max 0 ((1+a+k)/2)
        have h₁ : 0 ≤ y := le_max_left ..
        have h₂ : y < 1 := max_lt zero_lt_one (by linarith)
        have h₃ : a+k < y := lt_of_lt_of_le (by linarith) (le_max_right ..)
        have h₄ : y ≤ a := by linarith
        refine ⟨(y-a)/k, ⟨(div_nonneg_iff.mpr (Or.inr ⟨by linarith,hn.le⟩)), (div_lt_iff_of_neg hn).2 (by linarith)⟩, ?_⟩
        rw [div_mul_cancel₀ _ hn.ne]
        have : a + (y-a) = y := by ring
        rw [this]
        exact ⟨h₁,h₂⟩
    · rintro ⟨s, ⟨hs, hs'⟩, hy, hy'⟩
      have h₁ := mul_nonpos_of_nonneg_of_nonpos hs hn.le
      have h₂ := mul_lt_mul_of_neg_right hs' hn
      constructor <;> linarith
  · have : k = 0 := by linarith
    subst k
    simp only [mul_zero, add_zero]
    exact ⟨fun h => ⟨0, ⟨le_rfl, zero_lt_one⟩, h⟩, fun ⟨_, _, h⟩ => h⟩

lemma normal_iff (A V : ℂ) :
    hitNormal A V ↔ ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, A + (s:ℂ)*V = (t:ℂ) := by
  have E (s t : ℝ) : A + (s:ℂ)*V = (t:ℂ) ↔
      A.re+s*V.re = t ∧ A.im+s*V.im = 0 := by
    rw [Complex.ext_iff]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  simp only [E]
  unfold hitNormal
  split_ifs with h
  · simp only [h, mul_zero, add_zero, shadow_iff]
    constructor
    · rintro ⟨hi,s,hs,ht⟩
      exact ⟨s,hs,_,ht,rfl,hi⟩
    · rintro ⟨s,hs,t,ht,rfl,hi⟩
      exact ⟨hi,s,hs,ht⟩
  · constructor
    · rintro ⟨hs,ht⟩
      refine ⟨_, hs, _, ht, rfl, ?_⟩
      rw [div_mul_cancel₀ _ h, add_neg_cancel]
    · rintro ⟨s,hs,t,ht,rfl,hi⟩
      have he : s = -A.im / V.im := (eq_div_iff h).2 (by linarith)
      subst s
      exact ⟨hs,ht⟩

lemma normal_edges (a b c d : ℂ) (h : b-a ≠ 0) :
    hitNormal (star (b-a)*(c-a)/(star (b-a)*(b-a)))
      (star (b-a)*(d-c)/(star (b-a)*(b-a))) ↔
    ∃ s ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, edgePoint c d s = edgePoint a b t := by
  rw [normal_iff]
  have hc : star (b-a) ≠ 0 := fun H => h (by simpa only [star_star, star_zero] using congrArg star H)
  have cancel (w : ℂ) : star (b-a)*w/(star (b-a)*(b-a)) = w/(b-a) := by
    field_simp
  simp only [cancel]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  rw [← mul_div_assoc, ← add_div, div_eq_iff h]
  unfold edgePoint
  constructor <;> intro H <;> linear_combination H

lemma simple_iff {ι : Type*} (next : ι → ι) (x : ι → ℂ) :
    simpleWalk next x ↔ simpleFromGram next (fun a b c d => star (x b-x a)*(x d-x c)) := by
  classical
  constructor
  · intro hinj
    have hn (i : ι) : x (next i)-x i ≠ 0 := by
      intro hz
      have he := hinj (a₁ := (i, ⟨0, by constructor <;> norm_num⟩))
        (a₂ := (i, ⟨1/2, by constructor <;> norm_num⟩)) (by simp [edgePoint, hz])
      have hh := congrArg (fun p : ι × Ico (0 : ℝ) 1 => (p.2 : ℝ)) he
      norm_num at hh
    refine ⟨fun i => mul_ne_zero (fun H => hn i (by simpa only [star_star, star_zero] using congrArg star H)) (hn i), ?_⟩
    intro i j hij hh
    obtain ⟨s,hs,t,ht,he⟩ := (normal_edges _ _ _ _ (hn i)).1 hh
    exact hij (congrArg Prod.fst (hinj (a₁ := (j,⟨s,hs⟩)) (a₂ := (i,⟨t,ht⟩)) he)).symm
  · rintro ⟨hn, hh⟩ ⟨i,t⟩ ⟨j,s⟩ he
    have hz (k : ι) : x (next k)-x k ≠ 0 := fun h => hn k (by simp [h])
    by_cases hij : i = j
    · subst j
      congr 1
      apply Subtype.ext
      change edgePoint (x i) (x (next i)) t = edgePoint (x i) (x (next i)) s at he
      unfold edgePoint at he
      have H := (mul_right_cancel₀ (hz i)) (add_left_cancel he)
      exact Complex.ofReal_injective H
    · exact False.elim (hh i j hij ((normal_edges _ _ _ _ (hz i)).2
        ⟨s,s.property,t,t.property,he.symm⟩))

lemma halfplane (w a : ℂ) (σ : ℝ) :
    Convex ℝ {z : ℂ | 0 ≤ σ*(star w*(z-a)).im} := by
  intro z hz y hy p q hp hq hpq
  change 0 ≤ σ*(star w*(z-a)).im at hz
  change 0 ≤ σ*(star w*(y-a)).im at hy
  change 0 ≤ σ*(star w*(p • z + q • y-a)).im
  have H : star w*(p • z + q • y-a) =
      (p:ℂ)*(star w*(z-a)) + (q:ℂ)*(star w*(y-a)) := by
    rw [Complex.real_smul, Complex.real_smul]
    have hc : (p:ℂ)+(q:ℂ)=1 := by exact_mod_cast hpq
    linear_combination (star w*a)*hc
  rw [H]
  simp only [Complex.add_im]
  have T (r : ℝ) (u : ℂ) : ((r:ℂ)*u).im = r*u.im := by simp [Complex.mul_im]
  rw [T,T]
  have h₁ := mul_nonneg hp hz
  have h₂ := mul_nonneg hq hy
  nlinarith only [h₁, h₂]

lemma support_iff {ι : Type*} (next : ι → ι) (x : ι → ℂ) :
    supportsHull next x ↔
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧ ∀ i j, 0 ≤ σ*(star (x (next i)-x i)*(x j-x i)).im := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    exact ⟨σ,hσ,fun i j => h i (x j) (subset_convexHull ℝ _ ⟨j,rfl⟩)⟩
  · rintro ⟨σ,hσ,h⟩
    refine ⟨σ,hσ,fun i => ?_⟩
    exact fun z hz => convexHull_min (by rintro _ ⟨j,rfl⟩; exact h i j)
      (halfplane (x (next i)-x i) (x i) σ) hz

lemma im_real_mul (r : ℝ) (z : ℂ) : ((r:ℂ)*z).im = r*z.im := by simp [Complex.mul_im]

noncomputable abbrev ch (j : ZMod n) : ℂ := ZMod.stdAddChar j

lemma ch_add (a b : ZMod n) : ch (a+b) = ch a * ch b :=
  AddChar.map_add_eq_mul _ _ _

lemma ch_norm (a : ZMod n) : ‖ch a‖ = 1 := by
  change ‖ZMod.stdAddChar a‖ = 1
  rw [ZMod.stdAddChar_apply]
  exact (Circle.norm_coe _)

lemma ch_star (a : ZMod n) : star (ch a) = ch (-a) := by
  have H : star (ch a) * ch a = 1 := by
    change conj (ch a) * ch a = _
    rw [Complex.conj_mul', ch_norm]
    norm_num
  have J : ch (-a) * ch a = 1 := by rw [← ch_add, neg_add_cancel]; exact AddChar.map_zero_eq_one _
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [ch_norm]; norm_num)) (H.trans J.symm)

noncomputable def ev (X : ZMod n → ℂ) (i : ZMod n) : ℂ := ∑ k, ch (k*i)*X k

lemma ev_dft (x : ZMod n → ℂ) (i : ZMod n) : ev (ZMod.dft x) i = (n:ℂ)*x i := by
  have H := congrFun (ZMod.dft_dft x) (-i)
  simpa [ev, ZMod.dft_apply, smul_eq_mul] using H

lemma ev_inj (f g : ZMod n → ℂ) (H : ev f = ev g) : f = g := by
  obtain ⟨x,rfl⟩ := ZMod.dft.surjective f
  obtain ⟨y,rfl⟩ := ZMod.dft.surjective g
  congr 1
  funext i
  have h := congrFun H i
  rw [ev_dft,ev_dft] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) h

lemma gram_eq (x : ZMod n → ℂ) (a b c d : ZMod n) :
    chordGram (ZMod.dft x) a b c d = star (x b-x a)*(x d-x c) := by
  let X := ZMod.dft x
  have E (u v : ZMod n) : (∑ k, X k * charDiff k u v) = (n:ℂ)*(x v-x u) := by
    simp only [charDiff, mul_sub, sum_sub_distrib]
    simp_rw [mul_comm (X _)]
    change ev X v - ev X u = _
    rw [ev_dft, ev_dft]
  change ((n:ℂ)^2)⁻¹ * (∑ k, ∑ l, star (X k)*X l*star (charDiff k a b)*charDiff l c d) = _
  calc
    _ = ((n:ℂ)^2)⁻¹ * (star (∑ k, X k * charDiff k a b) * ∑ l, X l * charDiff l c d) := by
      congr 1
      rw [star_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [star_mul]
      ring
    _ = _ := by
      rw [E, E, star_mul, star_natCast]
      have h : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      field_simp

lemma ev_shift (X : ZMod n → ℂ) (r i : ZMod n) :
    ev (edgeSpectrum ZMod.stdAddChar X r) i = ev X (i+r)-ev X i := by
  unfold ev
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  change ch (k*i)*((ch (r*k)-1)*X k) = ch (k*(i+r))*X k-ch (k*i)*X k
  rw [mul_add, ch_add, mul_comm k r]
  ring

lemma ev_conv (V E : ZMod n → ℂ) (i : ZMod n) :
    ev (freqConv V E) i = ev V i * ev E i := by
  classical
  unfold ev freqConv
  conv_rhs => rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  calc
    (∑ k, ch (k*i)*(V l*E (k-l))) = ∑ m, ch ((m+l)*i)*(V l*E m) := by
      apply Fintype.sum_equiv (Equiv.subRight l)
      intro k
      simp
    _ = _ := by
      apply sum_congr rfl
      intro m _
      rw [add_mul, ch_add]
      ring

lemma dft_parseval (f g : ZMod n → ℂ) :
    (∑ k, star (ZMod.dft f k)*ZMod.dft g k) = (n:ℂ)*∑ i, star (f i)*g i := by
  calc
    _ = ∑ k, ∑ i, star (f i)*(ch (i*k)*ZMod.dft g k) := by
      apply sum_congr rfl
      intro k _
      rw [ZMod.dft_apply, star_sum, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [smul_eq_mul, star_mul, ch_star, neg_neg, mul_assoc]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum]
      simp_rw [mul_comm i]
      change star (f i)*ev (ZMod.dft g) i = _
      rw [ev_dft]
      ring

lemma conv_edge (v x : ZMod n → ℂ) (r : ZMod n) :
    freqConv (ZMod.dft v) (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r) =
    ZMod.dft (fun i => (n:ℂ)*v i*(x (i+r)-x i)) := by
  apply ev_inj
  funext i
  rw [ev_conv, ev_shift, ev_dft, ev_dft, ev_dft, ev_dft]
  ring

lemma turn_iff (x : ZMod n → ℂ) (r : ZMod n) (σ : ℝ) :
    turnPSD ZMod.stdAddChar (ZMod.dft x) r σ ↔
    ∀ i, 0 ≤ σ*(star (x (i+1)-x i)*(x (i+r)-x i)).im := by
  classical
  let B (i : ZMod n) := σ*(star (x (i+1)-x i)*(x (i+r)-x i)).im
  have E (v : ZMod n → ℂ) :
      σ*(∑ k, star (freqConv (ZMod.dft v) (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) 1) k)*
        freqConv (ZMod.dft v) (edgeSpectrum ZMod.stdAddChar (ZMod.dft x) r) k).im =
        (n:ℝ)^3 * ∑ i, ‖v i‖^2 * B i := by
    rw [conv_edge, conv_edge, dft_parseval]
    rw [← Complex.ofReal_natCast, im_real_mul]
    have IS (f : ZMod n → ℂ) : (∑ i, f i).im = ∑ i, (f i).im :=
      map_sum Complex.imAddGroupHom f _
    rw [IS]
    change σ*((n:ℝ)*∑ i, (star ((n:ℂ)*v i*(x (i+1)-x i))*((n:ℂ)*v i*(x (i+r)-x i))).im) = _
    rw [← mul_assoc, mul_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [star_mul, star_mul, star_natCast]
    have H : star (v i) * v i = ((‖v i‖^2 : ℝ):ℂ) := by
      change conj (v i) * v i = _
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' (v i)
    have J : star (x (i+1)-x i) * (star (v i) * (n:ℂ)) * ((n:ℂ)*v i*(x (i+r)-x i)) =
        ((n:ℂ)*(n:ℂ)*(star (v i)*v i))*(star (x (i+1)-x i)*(x (i+r)-x i)) := by ring
    rw [J,H, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, im_real_mul]
    unfold B
    ring
  have hn : 0 < (n:ℝ)^3 := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))) _
  constructor
  · intro H i
    have h := H (ZMod.dft (fun j => if j=i then 1 else 0))
    rw [E] at h
    have hh := nonneg_of_mul_nonneg_right h hn
    change 0 ≤ B i
    simpa [apply_ite, mul_ite, Finset.sum_ite_eq'] using hh
  · intro H V
    obtain ⟨v,rfl⟩ := ZMod.dft.surjective V
    rw [E]
    exact mul_nonneg hn.le (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (H i))

lemma psd_iff (x : ZMod n → ℂ) : supportsHull (·+1) x ↔ psdSupport (ZMod.dft x) := by
  rw [support_iff]
  constructor
  · rintro ⟨σ,hσ,h⟩
    exact ⟨σ,hσ,fun r => (turn_iff x r σ).2 (fun i => h i (i+r))⟩
  · rintro ⟨σ,hσ,h⟩
    refine ⟨σ,hσ,fun i j => ?_⟩
    simpa using (turn_iff x (j-i) σ).1 (h (j-i)) i

noncomputable def cis (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*Complex.I)

lemma cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma cis_ne (s : ℝ) : cis s ≠ 0 := Complex.exp_ne_zero _

lemma cis_chord (s : ℝ) :
    cis (2*s)-1 = cis s * ((2*Real.sin s:ℝ):ℂ)*Complex.I := by
  have H : cis (-s) = conj (cis s) := by
    unfold cis
    rw [← Complex.exp_conj]
    congr 1
    simp
  have J : cis s * cis (-s) = 1 := by rw [← cis_add, add_neg_cancel]; simp [cis]
  have K : cis s - cis (-s) = ((2*Real.sin s:ℝ):ℂ)*Complex.I := by
    rw [H, Complex.sub_conj]
    rw [cis, Complex.exp_ofReal_mul_I_im]
  rw [mul_assoc, ← K, show 2*s = s+s by ring, cis_add, mul_sub, J]

lemma ch_cis (r : ZMod n) : ch r = cis (2*(Real.pi*r.val/n)) := by
  change ZMod.stdAddChar r = _
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, cis]
  congr 1
  push_cast
  ring

lemma ch_ne_one (r : ZMod n) (hr : r ≠ 0) : ch r ≠ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hv : (0:ℝ) < r.val := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hr (by simpa [h] using (ZMod.natCast_zmod_val r).symm))
  have hv' : (r.val:ℝ) < n := by exact_mod_cast ZMod.val_lt r
  have hs : 0 < Real.pi * r.val / n := div_pos (mul_pos Real.pi_pos hv) hn
  have hs' : Real.pi * r.val / n < Real.pi :=
    (div_lt_iff₀ hn).2 (mul_lt_mul_of_pos_left hv' Real.pi_pos)
  have H := Real.sin_pos_of_pos_of_lt_pi hs hs'
  apply sub_ne_zero.mp
  rw [ch_cis, cis_chord]
  exact mul_ne_zero (mul_ne_zero (cis_ne _) (by exact_mod_cast (mul_pos (by norm_num : (0:ℝ)<2) H).ne')) Complex.I_ne_zero

lemma ch_inj : Function.Injective (ch (n := n)) := by
  intro i j h
  by_contra hn
  apply ch_ne_one (i-j) (sub_ne_zero.mpr hn)
  rw [sub_eq_add_neg, ch_add, h, ← ch_add, add_neg_cancel]
  exact AddChar.map_zero_eq_one _

lemma root_pos (hn : 3 ≤ n) (i j : ZMod n) (h₀ : j ≠ i) (h₁ : j ≠ i+1) :
    0 < ((ch j-ch i)/(ch (i+1)-ch i)).im := by
  let r := j-i
  have R : j = i+r := by dsimp [r]; ring
  have r₀ : r ≠ 0 := sub_ne_zero.mpr h₀
  have r₁ : r ≠ 1 := fun h => h₁ (by simpa [h] using R)
  have hn' : 1 < n := by omega
  letI : Fact (1 < n) := ⟨hn'⟩
  have hv : 1 < r.val := by
    have H := ZMod.natCast_zmod_val r
    have h0 : r.val ≠ 0 := fun h => r₀ (by simpa [h] using H.symm)
    have h1 : r.val ≠ 1 := fun h => r₁ (by simpa [h] using H.symm)
    omega
  have hnr : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let s : ℝ := Real.pi/n
  let t : ℝ := Real.pi*r.val/n
  have hs : 0 < s := div_pos Real.pi_pos hnr
  have ht : s < t := by
    apply div_lt_div_of_pos_right _ hnr
    have h : (1:ℝ) < r.val := by exact_mod_cast hv
    simpa using mul_lt_mul_of_pos_left h Real.pi_pos
  have htp : t < Real.pi := (div_lt_iff₀ hnr).2
    (mul_lt_mul_of_pos_left (by exact_mod_cast ZMod.val_lt r) Real.pi_pos)
  have ss := Real.sin_pos_of_pos_of_lt_pi hs (ht.trans htp)
  have st := Real.sin_pos_of_pos_of_lt_pi (hs.trans ht) htp
  have sd := Real.sin_pos_of_pos_of_lt_pi (show 0 < t-s by linarith) (show t-s < Real.pi by linarith)
  have H : (ch j-ch i)/(ch (i+1)-ch i) = (ch r-1)/(ch (1:ZMod n)-1) := by
    rw [R, ch_add, ch_add]
    have hi : ch i ≠ 0 := norm_ne_zero_iff.mp (by rw [ch_norm]; norm_num)
    have h1n : (1:ZMod n) ≠ 0 := by
      intro H
      have HH := congrArg ZMod.val H
      simp [ZMod.val_one] at HH
    have hch := sub_ne_zero.mpr (ch_ne_one (1:ZMod n) h1n)
    rw [← mul_sub_one, ← mul_sub_one]
    exact mul_div_mul_left _ _ hi
  have hcs : ch (1:ZMod n) = cis (2*s) := by rw [ch_cis, ZMod.val_one]; simp [s]
  have hct : ch r = cis (2*t) := ch_cis r
  rw [H,hcs,hct,cis_chord,cis_chord]
  have HH : (cis t * ((2*Real.sin t:ℝ):ℂ)*Complex.I) /
      (cis s * ((2*Real.sin s:ℝ):ℂ)*Complex.I) =
      ((Real.sin t/Real.sin s:ℝ):ℂ)*cis (t-s) := by
    have HC : cis (t-s)*cis s = cis t := by rw [← cis_add, sub_add_cancel]
    have hsin : (Real.sin s:ℂ) ≠ 0 := by exact_mod_cast ss.ne'
    push_cast
    field_simp [cis_ne s, hsin, Complex.I_ne_zero]
    rw [← HC]
    <;> ring
  rw [HH, im_real_mul]
  rw [cis, Complex.exp_ofReal_mul_I_im]
  exact mul_pos (div_pos st ss) sd

lemma circle_ratio (a b c : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (hab : b-a ≠ 0) :
    2*|((c-a)/(b-a)).im| = ‖(c-a)/(b-a)‖*‖c-b‖ := by
  have A : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have B : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  have C : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  have U (z : ℂ) (h : ‖z‖=1) : conj z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul',h]
    norm_num
  have S : conj ((c-a)/(b-a)) = (b/c)*((c-a)/(b-a)) := by
    simp only [map_div₀,map_sub,U _ ha,U _ hb,U _ hc]
    have E : b⁻¹-a⁻¹ = -(b-a)/(a*b) := by field_simp; ring
    rw [E]
    have F : -(b-a)/(a*b) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hab) (mul_ne_zero A B)
    field_simp [A,B,C,hab,F]
    <;> ring
  let w := (c-a)/(b-a)
  have K : w-conj w = (w*(c-b))/c := by
    rw [show conj w = (b/c)*w from S]
    field_simp
    <;> ring
  have HH := congrArg norm ((Complex.sub_conj w).symm.trans K)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_I,
    norm_div, norm_mul, hc, div_one, mul_one] at HH
  norm_num at HH ⊢
  simpa [w, norm_div] using HH

lemma turn_ratio (u v : ℂ) (hu : u ≠ 0) :
    (star u * v).im = ‖u‖^2 * (v/u).im := by
  have H : star u * v = ((‖u‖^2:ℝ):ℂ)*(v/u) := by
    have E : star u * u = ((‖u‖^2:ℝ):ℂ) := by
      change conj u * u = _
      simpa only [Complex.ofReal_pow] using Complex.conj_mul' u
    rw [← E]
    field_simp
    <;> ring
  rw [H, im_real_mul]

def pdiv (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => b*pdiv a b k+a^k

def qdiv (a b c : ℂ) : ℕ → ℂ
  | 0 => 0
  | k+1 => c*qdiv a b c k+pdiv a b k

lemma pd_eq (a b : ℂ) (k : ℕ) : b^k-a^k = (b-a)*pdiv a b k := by
  induction k with
  | zero => simp [pdiv]
  | succ k ih =>
    simp only [pow_succ, pdiv]
    linear_combination b*ih

lemma qd_eq (a b c : ℂ) (k : ℕ) : pdiv a c k-pdiv a b k = (c-b)*qdiv a b c k := by
  induction k with
  | zero => simp [pdiv,qdiv]
  | succ k ih =>
    simp only [pdiv,qdiv]
    linear_combination c*ih

lemma pd_bound (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (k : ℕ) : ‖pdiv a b k‖ ≤ k := by
  induction k with
  | zero => simp [pdiv]
  | succ k ih =>
    simp only [pdiv,Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, ha,hb,one_mul,one_pow]
    linarith

lemma qd_bound (a b c : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) (k : ℕ) :
    2*‖qdiv a b c k‖ ≤ (k:ℝ)*((k:ℝ)-1) := by
  induction k with
  | zero => simp [qdiv]
  | succ k ih =>
    have H := norm_add_le (c*qdiv a b c k) (pdiv a b k)
    rw [norm_mul,hc,one_mul] at H
    simp only [qdiv,Nat.cast_succ]
    nlinarith only [H,ih,pd_bound a b ha hb k]

lemma ch_pow (i : ZMod n) (k : ℕ) : ch ((k:ZMod n)*i) = ch i^k := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact AddChar.map_zero_eq_one _
  | succ k ih => rw [Nat.cast_succ, add_mul, ch_add, ih, one_mul, pow_succ]

def tail (n : ℕ) : Finset ℕ := (range n).filter (fun k => 2 ≤ k)

noncomputable def poly (X : ZMod n → ℂ) (z : ℂ) : ℂ :=
  X 0+X 1*z+∑ k ∈ tail n, X (k:ZMod n)*z^k

lemma poly_eval (hn : 3 ≤ n) (x : ZMod n → ℂ) (i : ZMod n) :
    poly (ZMod.dft x) (ch i) = (n:ℂ)*x i := by
  classical
  rw [← ev_dft]
  let X := ZMod.dft x
  have E : ev X i = ∑ k ∈ range n, X (k:ZMod n)*ch i^k := by
    unfold ev
    apply sum_bij (fun j _ => j.val)
    · intro a _
      exact mem_range.mpr (ZMod.val_lt a)
    · intro a _ b _ h
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
    · intro b hb
      exact ⟨(b:ZMod n),mem_univ _,by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hb)]⟩
    · intro a _
      rw [← ch_pow, ZMod.natCast_zmod_val, mul_comm]
  change poly X (ch i) = ev X i
  rw [E]
  have H : range n = ({0,1}:Finset ℕ) ∪ tail n := by
    ext k
    simp only [tail, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_filter, Finset.mem_range]
    omega
  have D : Disjoint ({0,1}:Finset ℕ) (tail n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have := (mem_filter.mp hk').2
    omega
  rw [H, sum_union D, sum_insert (by simp), sum_singleton]
  simp [poly]

noncomputable def dp (X : ZMod n → ℂ) (a b : ℂ) : ℂ :=
  X 1+∑ k ∈ tail n, X (k:ZMod n)*pdiv a b k

noncomputable def dq (X : ZMod n → ℂ) (a b c : ℂ) : ℂ :=
  ∑ k ∈ tail n, X (k:ZMod n)*qdiv a b c k

lemma poly_sub (X : ZMod n → ℂ) (a b : ℂ) :
    poly X b-poly X a = (b-a)*dp X a b := by
  unfold poly dp
  rw [mul_add,mul_sum]
  have H : (∑ k ∈ tail n, X (k:ZMod n)*b^k) - (∑ k ∈ tail n, X (k:ZMod n)*a^k) =
      ∑ k ∈ tail n, (b-a)*(X (k:ZMod n)*pdiv a b k) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← mul_sub,pd_eq]
    ring
  linear_combination H

lemma dp_sub (X : ZMod n → ℂ) (a b c : ℂ) :
    dp X a c-dp X a b = (c-b)*dq X a b c := by
  unfold dp dq
  rw [add_sub_add_left_eq_sub,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rw [← mul_sub,qd_eq]
  ring

lemma dp_dom (X : ZMod n → ℂ) (H : dominatedModes X) (a b c : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    2*‖dq X a b c‖ < ‖dp X a b‖ := by
  let S := tail n
  let P := ∑ k ∈ S, X (k:ZMod n)*pdiv a b k
  let Q := ∑ k ∈ S, X (k:ZMod n)*qdiv a b c k
  have E (k : ℕ) :
      ‖X (k:ZMod n)*pdiv a b k‖ + 2*‖X (k:ZMod n)*qdiv a b c k‖ ≤
        (k:ℝ)^2*‖X (k:ZMod n)‖ := by
    rw [norm_mul,norm_mul]
    have T := mul_le_mul_of_nonneg_right
      (add_le_add (pd_bound a b ha hb k) (qd_bound a b c ha hb hc k)) (norm_nonneg (X (k:ZMod n)))
    calc
      _ = ((‖pdiv a b k‖ + 2*‖qdiv a b c k‖)*‖X (k:ZMod n)‖) := by ring
      _ ≤ _ := T.trans_eq (by ring)
  have HP := norm_sum_le S (fun k => X (k:ZMod n)*pdiv a b k)
  have HQ := norm_sum_le S (fun k => X (k:ZMod n)*qdiv a b c k)
  change ‖P‖ ≤ _ at HP
  change ‖Q‖ ≤ _ at HQ
  have HS := sum_le_sum (s := S) (fun k _ => E k)
  rw [sum_add_distrib,← mul_sum] at HS
  have HT := norm_add_le (X 1+P) (-P)
  rw [add_neg_cancel_right,norm_neg] at HT
  change (∑ k ∈ S, (k:ℝ)^2*‖X (k:ZMod n)‖) < ‖X 1‖ at H
  change 2*‖Q‖ < ‖X 1+P‖
  linarith

lemma poly_turn (X : ZMod n → ℂ) (H : dominatedModes X) (a b c : ℂ)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (h : 0 < ((c-a)/(b-a)).im) :
    0 < ((poly X c-poly X a)/(poly X b-poly X a)).im := by
  let R := (c-a)/(b-a)
  let D := dp X a b
  let Q := dq X a b c
  have hd : 2*‖Q‖ < ‖D‖ := dp_dom X H a b c ha hb hc
  have hd' : 0 < ‖D‖ := lt_of_le_of_lt (by positivity) hd
  have dn : D ≠ 0 := norm_ne_zero_iff.mp hd'.ne'
  have bn : b-a ≠ 0 := by
    intro hz
    simp [hz] at h
  have E : (poly X c-poly X a)/(poly X b-poly X a) =
      R + R*((c-b)*Q/D) := by
    rw [poly_sub, poly_sub]
    have K : dp X a c = D+(c-b)*Q := by
      have K' := dp_sub X a b c
      change dp X a c-D = (c-b)*Q at K'
      linear_combination K'
    rw [K]
    change (c-a)*(D+(c-b)*Q)/((b-a)*D) = (c-a)/(b-a)+(c-a)/(b-a)*((c-b)*Q/D)
    field_simp [bn,dn]
    <;> ring
  change 0 < R.im at h
  have N : 2*R.im = ‖R‖*‖c-b‖ := by
    simpa [R, abs_of_pos h] using circle_ratio a b c ha hb hc bn
  have Hq : 2*‖Q‖/‖D‖ < 1 := (div_lt_iff₀ hd').2 (by simpa using hd)
  have L : |(R*((c-b)*Q/D)).im| < R.im := calc
    _ ≤ ‖R*((c-b)*Q/D)‖ := Complex.abs_im_le_norm _
    _ = R.im*(2*‖Q‖/‖D‖) := by
      rw [norm_mul R, norm_div ((c-b)*Q) D, norm_mul (c-b), div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← N]
      ring
    _ < _ := by simpa using mul_lt_mul_of_pos_left Hq h
  have L' := (abs_lt.mp L).1
  rw [E,Complex.add_im]
  linarith

lemma strict_simple {ι : Type*} (next : ι → ι) (x : ι → ℂ)
    (hn : ∀ i, next (next i) ≠ i)
    (he : ∀ i, x (next i)-x i ≠ 0)
    (ht : ∀ i j, j ≠ i → j ≠ next i →
      0 < (star (x (next i)-x i)*(x j-x i)).im) :
    simpleWalk next x ∧ supportsHull next x := by
  let side (i : ι) (z : ℂ) := (star (x (next i)-x i)*(z-x i)).im
  have z₀ (i : ι) : side i (x i) = 0 := by simp [side]
  have z₁ (i : ι) : side i (x (next i)) = 0 := by
    change (star (x (next i)-x i)*(x (next i)-x i)).im = 0
    rw [turn_ratio _ _ (he i),div_self (he i)]
    simp
  have nonneg (i j : ι) : 0 ≤ side i (x j) := by
    by_cases h : j=i
    · subst j; rw [z₀]
    by_cases hj : j=next i
    · subst j; rw [z₁]
    exact (ht i j h hj).le
  have aff (i : ι) (a b : ℂ) (s : ℝ) :
      side i (edgePoint a b s) = (1-s)*side i a+s*side i b := by
    have H : star (x (next i)-x i)*(edgePoint a b s-x i) =
        ((1-s:ℝ):ℂ)*(star (x (next i)-x i)*(a-x i))+
          (s:ℂ)*(star (x (next i)-x i)*(b-x i)) := by
      unfold edgePoint
      push_cast
      ring
    simp only [side, H, Complex.add_im, im_real_mul]
  have nohit (i j : ι) (hij : j ≠ i) (hij' : j ≠ next i)
      (t s : Ico (0:ℝ) 1) :
      edgePoint (x i) (x (next i)) t ≠ edgePoint (x j) (x (next j)) s := by
    intro h
    have E := congrArg (side i) h
    rw [aff,aff,z₀,z₁,mul_zero,mul_zero,add_zero] at E
    have T : 0 < (1-(s:ℝ))*side i (x j) :=
      mul_pos (sub_pos.mpr s.property.2) (ht i j hij hij')
    have S := mul_nonneg s.property.1 (nonneg i (next j))
    linarith
  refine ⟨?_,(support_iff _ _).2 ⟨1,Or.inl rfl,fun i j => by simpa only [one_mul] using nonneg i j⟩⟩
  rintro ⟨i,t⟩ ⟨j,s⟩ E
  change edgePoint (x i) (x (next i)) t = edgePoint (x j) (x (next j)) s at E
  by_cases h : j=i
  · subst j
    congr 1
    apply Subtype.ext
    unfold edgePoint at E
    exact Complex.ofReal_injective (mul_right_cancel₀ (he i) (add_left_cancel E))
  · by_cases h' : j=next i
    · subst j
      exact False.elim (nohit (next i) i (Ne.symm h) (Ne.symm (hn i)) s t E.symm)
    · exact False.elim (nohit i j h h' t s E)

lemma dominant (hn : 3 ≤ n) (x : ZMod n → ℂ) (H : dominatedModes (ZMod.dft x)) :
    simpleConvex x := by
  let X := ZMod.dft x
  have hnC : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have oneN : (1:ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have E : (1:ZMod n).val = 1 := by
      letI : Fact (1 < n) := ⟨by omega⟩
      exact ZMod.val_one n
    rw [E] at hv
    simpa using hv
  have succN (i : ZMod n) : i+1 ≠ i := by
    intro h
    apply oneN
    linear_combination h
  have hd (i : ZMod n) : x (i+1)-x i ≠ 0 := by
    have H' := dp_dom X H (ch i) (ch (i+1)) (ch i) (ch_norm _) (ch_norm _) (ch_norm _)
    have D : dp X (ch i) (ch (i+1)) ≠ 0 := norm_ne_zero_iff.mp
      (ne_of_gt (lt_of_le_of_lt (by positivity) H'))
    have C : ch (i+1)-ch i ≠ 0 := sub_ne_zero.mpr (fun h => succN i (ch_inj h))
    have K := mul_ne_zero C D
    rw [← poly_sub, poly_eval hn, poly_eval hn, ← mul_sub] at K
    exact fun h => K (by simp [h])
  refine strict_simple (·+1) x ?_ hd ?_
  · intro i hi
    have h : (2:ZMod n)=0 := by
      change (i+1)+1=i at hi
      linear_combination hi
    have hv := congrArg ZMod.val h
    change ((↑(2:ℕ):ZMod n).val) = (0:ZMod n).val at hv
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
    simpa using hv
  · intro i j h₀ h₁
    have T := poly_turn X H (ch i) (ch (i+1)) (ch j) (ch_norm _) (ch_norm _) (ch_norm _)
      (root_pos hn i j h₀ h₁)
    rw [poly_eval hn, poly_eval hn, poly_eval hn, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hnC] at T
    rw [turn_ratio _ _ (hd i)]
    exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hd i))) T

end PolygonProof

open PolygonProof

theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n inst hn x
  have hs : simpleWalk (·+1) x ↔ gramSimple (ZMod.dft x) := by
    have G : chordGram (ZMod.dft x) = (fun a b c d => star (x b-x a)*(x d-x c)) := by
      funext a b c d
      exact gram_eq x a b c d
    rw [gramSimple, G]
    exact simple_iff (·+1) x
  have hc : supportsHull (·+1) x ↔ gramSupport (ZMod.dft x) := by
    simpa only [gramSupport, gram_eq] using support_iff (·+1) x
  exact ⟨hs,hc,psd_iff x,and_congr hs hc,dominant hn x⟩

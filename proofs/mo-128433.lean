import OMAStatements.S_mo_128433
open OMA.S_mo_128433
open Finset
namespace Wolstenholme

lemma cast_ne {p i : ℕ} (hi : 0 < i) (hp : i < p) : (i : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_natCast_iff i 0 p).mp (by simpa using h)
  exact (not_le_of_gt hp) (Nat.le_of_dvd hi (Nat.modEq_zero_iff_dvd.mp hd))

lemma sum_inv_sq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∑ z : ZMod p, (z⁻¹)^2 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p := p) (i := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p := p) (i := 3) (by omega) (by omega)
  let S := ∑ z : ZMod p, z^2
  have he : (4 : ZMod p) * S = S := by
    calc
      (4 : ZMod p) * S = ∑ z : ZMod p, ((2 : ZMod p) * z)^2 := by
        dsimp [S]
        rw [mul_sum]
        congr 1
        funext z
        ring
      _ = S := Equiv.sum_comp (Equiv.mulLeft₀ 2 h2) (fun z : ZMod p => z^2)
  have hz : (3 : ZMod p) * S = 0 := by linear_combination he
  change (∑ z : ZMod p, (Equiv.inv (ZMod p) z)^2) = 0
  exact (Equiv.sum_comp (Equiv.inv (ZMod p)) (fun z : ZMod p => z^2)).trans
    ((mul_eq_zero.mp hz).resolve_left h3)

lemma sum_half (p m : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hm : p = 2*m+1) :
    ∑ i ∈ range m, (((i+1 : ℕ) : ZMod p)⁻¹)^2 = 0 := by
  let f (i : ℕ) : ZMod p := ((i : ZMod p)⁻¹)^2
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => i.val
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun i => Fin.ext (by
        change (i.val : ZMod p).val = i.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
      right_inv := ZMod.natCast_zmod_val }
  have h : ∑ i ∈ range p, f i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact (Equiv.sum_comp e (fun z : ZMod p => (z⁻¹)^2)).trans (sum_inv_sq p hp)
  have hfull : ∑ i ∈ range (m+m), f (i+1) = 0 := by
    have hs : (∑ i ∈ range (m+m+1), f i) = 0 :=
      (congrArg (fun k : ℕ => ∑ i ∈ range k, f i) (show m+m+1 = p by omega)).trans h
    rw [sum_range_succ'] at hs
    simpa [f] using hs
  have hr : ∑ i ∈ range m, f (m+i+1) = ∑ i ∈ range m, f (i+1) := by
    rw [← sum_range_reflect (fun i => f (m+i+1)) m]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hnat : m + (m - 1 - i) + 1 + (i + 1) = p := by omega
    have hcast : ((m + (m - 1 - i) + 1 : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, hnat, ZMod.natCast_self]
    simp only [f, hcast, inv_neg, neg_sq]
  rw [sum_range_add] at hfull
  change (∑ i ∈ range m, f (i+1)) + (∑ i ∈ range m, f (m+i+1)) = 0 at hfull
  rw [hr, ← two_mul] at hfull
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne (p := p) (i := 2) (by omega) (by omega)
  exact (mul_eq_zero.mp hfull).resolve_left h2

def coeff (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => coeff f n * f n + ∏ i ∈ range n, f i

lemma prod_expand (f : ℕ → ℕ) (d n : ℕ) :
    ∃ t : ℕ, (∏ i ∈ range n, (f i+d)) =
      (∏ i ∈ range n, f i) + d*coeff f n + d^2*t := by
  induction n with
  | zero => exact ⟨0, by simp [coeff]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨coeff f n + t*(f n+d), ?_⟩
    rw [prod_range_succ, prod_range_succ, ht, coeff]
    ring

lemma cast_coeff (p : ℕ) (f : ℕ → ℕ) (g : ℕ → ZMod p) (n : ℕ)
    (hg : ∀ i < n, (f i : ZMod p) * g i = 1) :
    (coeff f n : ZMod p) = (∏ i ∈ range n, (f i : ZMod p)) * ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff, Nat.cast_add, Nat.cast_mul, Nat.cast_prod, ih (fun i hi => hg i (by omega)),
        prod_range_succ, sum_range_succ]
    have hn := hg n (Nat.lt_succ_self n)
    rw [mul_add, mul_assoc (∏ i ∈ range n, (f i : ZMod p)) _ (g n), hn, mul_one]
    ring

lemma coeff_dvd (p m : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hm : p = 2*m+1) :
    p ∣ coeff (fun i => (i+1)*(2*m-i)) m := by
  let f (i : ℕ) := (i+1)*(2*m-i)
  let g (i : ℕ) : ZMod p := -(((i+1 : ℕ) : ZMod p)⁻¹)^2
  have hg (i : ℕ) (hi : i < m) : (f i : ZMod p) * g i = 1 := by
    have he : 2*m-i+(i+1) = p := by omega
    have hc : ((2*m-i : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, he, ZMod.natCast_self]
    have hn := cast_ne (p := p) (i := i+1) (by omega) (by omega)
    simp only [f, g, Nat.cast_mul, hc, mul_neg, neg_mul, neg_neg]
    rw [← pow_two, ← mul_pow, mul_inv_cancel₀ hn, one_pow]
  apply Nat.modEq_zero_iff_dvd.mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (coeff f m : ZMod p) = (0 : ℕ)
  rw [cast_coeff p f g m hg]
  have hs : ∑ i ∈ range m, g i = 0 := by
    exact (sum_neg_distrib (s := range m) (fun i : ℕ => (((i+1 : ℕ) : ZMod p)⁻¹)^2)).trans
      (by rw [sum_half p m hp hm, neg_zero])
  rw [hs, mul_zero, Nat.cast_zero]

def block (p x : ℕ) : ℕ := ∏ i ∈ range (p-1), (x*p+i+1)

lemma block_pair (p m x : ℕ) (hm : p = 2*m+1) :
    block p x = ∏ i ∈ range m, ((i+1)*(2*m-i) + p^2*x*(x+1)) := by
  unfold block
  rw [show p-1 = m+m by omega, prod_range_add,
    ← prod_range_reflect (fun i => x*p+(m+i)+1) m, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hj : m+(m-1-i)+1 = 2*m-i := by omega
  have hh : i+1+(2*m-i) = p := by omega
  rw [show x*p+(m+(m-1-i))+1 = x*p+(2*m-i) by omega, ← hh]
  ring

lemma block_congr (p m x : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hm : p = 2*m+1) :
    block p x ≡ block p 0 [MOD p^3] := by
  rw [block_pair p m x hm, block_pair p m 0 hm]
  simp only [mul_zero, zero_mul, add_zero]
  let f (i : ℕ) := (i+1)*(2*m-i)
  obtain ⟨t, ht⟩ := prod_expand f (p^2*x*(x+1)) m
  obtain ⟨c, hc⟩ := coeff_dvd p m hp hm
  change coeff f m = p*c at hc
  change (∏ i ∈ range m, (f i+p^2*x*(x+1))) ≡ (∏ i ∈ range m, f i) [MOD p^3]
  rw [ht, hc]
  have he : p^2*x*(x+1)*(p*c) + (p^2*x*(x+1))^2*t =
      p^3*(x*(x+1)*c+p*x^2*(x+1)^2*t) := by ring
  rw [add_assoc, he]
  exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))

lemma factorial_shift (x k : ℕ) :
    (x+k).factorial = x.factorial * ∏ i ∈ range k, (x+i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Nat.factorial_succ, ih, prod_range_succ]
    ring

lemma block_zero (p : ℕ) : block p 0 = (p-1).factorial := by
  have he := factorial_shift 0 (p-1)
  simp only [zero_add, Nat.factorial_zero, one_mul] at he
  simpa only [block, zero_mul, zero_add] using he.symm

def blocks (p a : ℕ) : ℕ := ∏ x ∈ range a, block p x

lemma blocks_congr (p m a : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hm : p = 2*m+1) :
    blocks p a ≡ (block p 0)^a [MOD p^3] := by
  induction a with
  | zero => simpa only [blocks, range_zero, prod_empty, pow_zero] using
      (Nat.ModEq.refl (n := p^3) 1)
  | succ a ih =>
    rw [blocks, prod_range_succ, pow_succ]
    exact ih.mul (block_congr p m a hp hm)

lemma factorial_blocks (p a : ℕ) (hp : 0 < p) :
    (a*p).factorial = p^a * (a.factorial * blocks p a) := by
  induction a with
  | zero => simp [blocks]
  | succ a ih =>
    have he : (a+1)*p = (a*p+(p-1))+1 := by rw [Nat.add_mul, one_mul]; omega
    have hb : blocks p (a+1) = blocks p a * block p a := prod_range_succ _ _
    have hd : (∏ i ∈ range (p-1), (a*p+i+1)) = block p a := rfl
    rw [he, Nat.factorial_succ, factorial_shift (a*p) (p-1), ih, hd, ← he,
      Nat.factorial_succ, Nat.add_mul, one_mul, pow_succ, hb]
    ring

end Wolstenholme

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_128433.main := by
  intro p hp h a b
  let _ : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < p := hp.pos
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hm' : p = 2*m+1 := by omega
  by_cases hab : b ≤ a
  · let c := a-b
    have hc : b+c = a := by omega
    have hcp : a*p-b*p = c*p := by rw [Nat.sub_mul]
    have hbp : b*p ≤ a*p := Nat.mul_le_mul_right p hab
    have he := Nat.choose_mul_factorial_mul_factorial hbp
    rw [hcp, Wolstenholme.factorial_blocks p b hpos, Wolstenholme.factorial_blocks p c hpos,
      Wolstenholme.factorial_blocks p a hpos] at he
    have hx : p^b*p^c = p^a := by rw [← pow_add, hc]
    have hy : a.choose b * b.factorial * c.factorial = a.factorial :=
      Nat.choose_mul_factorial_mul_factorial hab
    have he' : p^a * (b.factorial * c.factorial *
        ((a*p).choose (b*p) * (Wolstenholme.blocks p b * Wolstenholme.blocks p c))) =
        p^a * (b.factorial * c.factorial * (a.choose b * Wolstenholme.blocks p a)) := by
      calc
        _ = (a*p).choose (b*p) * (p^b * (b.factorial * Wolstenholme.blocks p b)) *
            (p^c * (c.factorial * Wolstenholme.blocks p c)) := by rw [← hx]; ring
        _ = p^a * (a.factorial * Wolstenholme.blocks p a) := he
        _ = _ := by rw [← hy]; ring
    have he'' := Nat.mul_left_cancel (pow_pos hpos a) he'
    have hz := Nat.mul_left_cancel (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) he''
    have hba := Wolstenholme.blocks_congr p m b h hm'
    have hca := Wolstenholme.blocks_congr p m c h hm'
    have haa := Wolstenholme.blocks_congr p m a h hm'
    have hbc := hba.mul hca
    rw [← pow_add, hc] at hbc
    have hleft := (Nat.ModEq.refl ((a*p).choose (b*p))).mul hbc
    have hright := (Nat.ModEq.refl (a.choose b)).mul haa
    rw [hz] at hleft
    have hcon := hleft.symm.trans hright
    have hcop : p.Coprime (Wolstenholme.block p 0) := by
      rw [Wolstenholme.block_zero, hp.coprime_iff_not_dvd, hp.dvd_factorial]
      omega
    have hcop' : (p^3).Coprime ((Wolstenholme.block p 0)^a) :=
      (hcop.pow_left 3).pow_right a
    apply Nat.ModEq.cancel_left_of_coprime hcop'
    simpa only [Nat.mul_comm ((Wolstenholme.block p 0)^a)] using hcon
  · have hlt : a < b := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right hlt hpos)]

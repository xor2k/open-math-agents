import OMAStatements.S_mo_248213

namespace OMA.P248213

open Matrix S_mo_248213

private abbrev block := S_mo_248213.toBlock
private abbrev Index := Fin 2 ⊕ Fin 2
private abbrev indexEquiv : Index ≃ Fin 4 := finSumFinEquiv
private abbrev Sp := Matrix.symplecticGroup (Fin 2) ℤ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℤ

private def generated : Subgroup Sp :=
  Subgroup.closure {g : Sp | ∃ M : Mat, IsGen M ∧ (g : Matrix Index Index ℤ) = block M}

private def flat (g : Sp) : Mat :=
  (g : Matrix Index Index ℤ).submatrix indexEquiv.symm indexEquiv.symm

private theorem toBlock_flat (g : Sp) : block (flat g) = (g : Matrix Index Index ℤ) := by
  ext i j
  simp [S_mo_248213.toBlock, flat, Matrix.submatrix_apply]

private theorem flat_injective : Function.Injective flat := by
  intro g h e
  apply Subtype.ext
  exact (toBlock_flat g).symm.trans ((congrArg block e).trans (toBlock_flat h))

private theorem flat_toBlock (M : Mat) (h : block M ∈ Sp) :
    flat ⟨block M, h⟩ = M := by
  ext i j
  simp [S_mo_248213.toBlock, flat, Matrix.submatrix_apply]

private theorem toBlock_mul (M N : Mat) : block (M * N) = block M * block N :=
  (Matrix.submatrix_mul_equiv M N _ indexEquiv _).symm

private theorem flat_mul (g h : Sp) : flat (g * h) = flat g * flat h :=
  (Matrix.submatrix_mul_equiv (g : Matrix Index Index ℤ) (h : Matrix Index Index ℤ) _ indexEquiv.symm _).symm

private def J₄ : Mat := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

private theorem toBlock_J₄ : block J₄ = Matrix.J (Fin 2) ℤ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> decide

private theorem block_mem {M : Mat} (h : Mᵀ * J₄ * M = J₄) : block M ∈ Sp := by
  apply SymplecticGroup.mem_iff'.2
  rw [← toBlock_J₄]
  have hT : (block M)ᵀ = block Mᵀ := rfl
  rw [hT, ← toBlock_mul, ← toBlock_mul, h]

private theorem mem_flat (g : Sp) : (flat g)ᵀ * J₄ * flat g = J₄ := by
  have he := SymplecticGroup.mem_iff'.1 g.property
  have hh := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ =>
    M.submatrix indexEquiv.symm indexEquiv.symm) he
  rw [← toBlock_J₄] at hh
  rw [← Matrix.submatrix_mul_equiv _ _ _ indexEquiv.symm _,
    ← Matrix.submatrix_mul_equiv _ _ _ indexEquiv.symm _] at hh
  change (flat g)ᵀ *
    ((block J₄).submatrix indexEquiv.symm indexEquiv.symm) * flat g =
    (block J₄).submatrix indexEquiv.symm indexEquiv.symm at hh
  have hJ : (block J₄).submatrix indexEquiv.symm indexEquiv.symm = J₄ := by
    ext i j
    simp [S_mo_248213.toBlock, Matrix.submatrix_apply]
  simpa only [hJ] using hh

private theorem s_mem (a b c d : ℤ) (h : a * d - b * c = 1) : block (gS a b c d) ∈ Sp := by
  apply block_mem
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gS, J₄, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith only [h]

private theorem h_mem (l m : ℤ) : block (gH l m) ∈ Sp := by
  apply block_mem
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gH, J₄, Matrix.mul_apply, Fin.sum_univ_four]
  ring

private theorem w_mem : block gW ∈ Sp := by
  apply block_mem
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private def first (a b c d : ℤ) (h : a * d - b * c = 1) : Sp :=
  ⟨block (gS a b c d), s_mem a b c d h⟩

private def shear (l m : ℤ) : Sp := ⟨block (gH l m), h_mem l m⟩

private def swap : Sp := ⟨block gW, w_mem⟩

private def second (a b c d : ℤ) (h : a * d - b * c = 1) : Sp :=
  swap * first a b c d h * swap

private theorem first_generated (a b c d : ℤ) (h : a * d - b * c = 1) :
    first a b c d h ∈ generated :=
  Subgroup.subset_closure ⟨_, Or.inl ⟨a, b, c, d, h, rfl⟩, rfl⟩

private theorem shear_generated (l m : ℤ) : shear l m ∈ generated :=
  Subgroup.subset_closure ⟨_, Or.inr (Or.inl ⟨l, m, rfl⟩), rfl⟩

private theorem swap_generated : swap ∈ generated :=
  Subgroup.subset_closure ⟨_, Or.inr (Or.inr rfl), rfl⟩

private theorem second_generated (a b c d : ℤ) (h : a * d - b * c = 1) :
    second a b c d h ∈ generated :=
  generated.mul_mem (generated.mul_mem swap_generated (first_generated a b c d h))
    swap_generated

private def act (g : Sp) (v : Fin 4 → ℤ) : Fin 4 → ℤ := flat g *ᵥ v

private theorem act_mul (g h : Sp) (v : Fin 4 → ℤ) :
    act (g * h) v = act g (act h v) := by
  rw [act, flat_mul, ← Matrix.mulVec_mulVec]
  rfl

private theorem act_first (a b c d : ℤ) (h : a * d - b * c = 1) (x y z w : ℤ) :
    act (first a b c d h) ![x, y, z, w] = ![a * x + b * z, y, c * x + d * z, w] := by
  unfold act first
  rw [flat_toBlock]
  funext i
  fin_cases i <;> simp [gS, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem act_shear (l m x y z w : ℤ) :
    act (shear l m) ![x, y, z, w] = ![x + m * w, l * x + y + m * z, z - l * w, w] := by
  unfold act shear
  rw [flat_toBlock]
  funext i
  fin_cases i <;> simp [gH, Matrix.mulVec, dotProduct, Fin.sum_univ_four, sub_eq_add_neg]

private theorem act_swap (x y z w : ℤ) : act swap ![x, y, z, w] = ![y, x, w, z] := by
  unfold act swap
  rw [flat_toBlock]
  funext i
  fin_cases i <;> simp [gW, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private theorem act_second (a b c d : ℤ) (h : a * d - b * c = 1) (x y z w : ℤ) :
    act (second a b c d h) ![x, y, z, w] = ![x, a * y + b * w, z, c * y + d * w] := by
  simp only [second, act_mul, act_swap, act_first]

private def Moves (v w : Fin 4 → ℤ) : Prop :=
  ∃ g ∈ generated, act g v = w

private theorem Moves.trans {u v w : Fin 4 → ℤ} (hu : Moves u v) (hv : Moves v w) :
    Moves u w := by
  obtain ⟨g, hg, hgu⟩ := hu
  obtain ⟨k, hk, hkv⟩ := hv
  exact ⟨k * g, generated.mul_mem hk hg, by rw [act_mul, hgu, hkv]⟩

private theorem bezout_move (x z : ℤ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ a * x + b * z = (x.gcd z : ℤ) ∧ c * x + d * z = 0 := by
  by_cases hg : x.gcd z = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hg
    exact ⟨1, 0, 0, 1, by decide, by decide, by decide⟩
  · obtain ⟨p, q, hpq, hx, hz⟩ := Int.exists_gcd_one (Nat.pos_of_ne_zero hg)
    have h := Int.gcd_eq_gcd_ab p q
    rw [hpq, Nat.cast_one] at h
    refine ⟨p.gcdA q, p.gcdB q, -q, p, ?_, ?_, ?_⟩
    · linear_combination -h
    · rw [congrArg₂ (fun u v => p.gcdA q * u + p.gcdB q * v) hx hz]
      linear_combination -(x.gcd z : ℤ) * h
    · rw [congrArg₂ (fun u v => -q * u + p * v) hx hz]
      ring

-- Shears and swaps implement Euclidean division in the first two coordinates.
private theorem reduce_plane (x y : ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ Moves ![x, y, 0, 0] ![t, 0, 0, 0] := by
  suffices hh : ∀ n : ℕ, ∀ x y : ℤ, x.natAbs = n →
      ∃ t : ℤ, 0 ≤ t ∧ Moves ![x, y, 0, 0] ![t, 0, 0, 0] from hh x.natAbs x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hn
    by_cases hx : x = 0
    · subst x
      have hs : Moves ![0, y, 0, 0] ![y, 0, 0, 0] := ⟨swap, swap_generated, act_swap _ _ _ _⟩
      by_cases hy : 0 ≤ y
      · exact ⟨y, hy, hs⟩
      · have hd : (-1 : ℤ) * (-1) - 0 * 0 = 1 := by decide
        refine ⟨-y, by omega, hs.trans ⟨first (-1) 0 0 (-1) hd, first_generated _ _ _ _ hd, ?_⟩⟩
        simp [act_first]
    · have hlt : (y % x).natAbs < n := by
        rw [← hn]
        exact_mod_cast (show (↑(y % x).natAbs : ℤ) < ↑x.natAbs by
          rw [Int.natAbs_of_nonneg (Int.emod_nonneg y hx), Int.natCast_natAbs]
          exact Int.emod_lt_abs y hx)
      have hs : Moves ![x, y, 0, 0] ![y % x, x, 0, 0] := by
        refine ⟨swap * shear (-(y / x)) 0, generated.mul_mem swap_generated (shear_generated _ _), ?_⟩
        rw [act_mul, act_shear, act_swap]
        simp [Int.emod_def, sub_eq_add_neg, mul_comm, add_comm]
      obtain ⟨t, ht, hm⟩ := ih _ hlt (y % x) x rfl
      exact ⟨t, ht, hs.trans hm⟩

private theorem reduce_vector (x y z w : ℤ) :
    ∃ t : ℤ, 0 ≤ t ∧ Moves ![x, y, z, w] ![t, 0, 0, 0] := by
  obtain ⟨a, b, c, d, hd, hx, hz⟩ := bezout_move x z
  obtain ⟨a', b', c', d', hd', hy, hw⟩ := bezout_move y w
  have h₁ : Moves ![x, y, z, w] ![↑(x.gcd z), y, 0, w] := by
    exact ⟨first a b c d hd, first_generated _ _ _ _ hd, by rw [act_first, hx, hz]⟩
  have h₂ : Moves ![↑(x.gcd z), y, 0, w] ![↑(x.gcd z), ↑(y.gcd w), 0, 0] := by
    exact ⟨second a' b' c' d' hd', second_generated _ _ _ _ hd', by rw [act_second, hy, hw]⟩
  obtain ⟨t, ht, hm⟩ := reduce_plane (x.gcd z) (y.gcd w)
  exact ⟨t, ht, h₁.trans (h₂.trans hm)⟩

private def col (g : Sp) (j : Fin 4) : Fin 4 → ℤ := fun i => flat g i j

private theorem col_mul (g k : Sp) (j : Fin 4) : col (g * k) j = act g (col k j) := by
  funext i
  simp only [col, act, flat_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem col_coords (g : Sp) (j : Fin 4) :
    col g j = ![flat g 0 j, flat g 1 j, flat g 2 j, flat g 3 j] := by
  funext i
  fin_cases i <;> rfl

private def pairing (v w : Fin 4 → ℤ) : ℤ :=
  v 2 * w 0 + v 3 * w 1 - v 0 * w 2 - v 1 * w 3

private theorem pairing_col (g : Sp) (i j : Fin 4) : pairing (col g i) (col g j) = J₄ i j := by
  have he := congrArg (fun M : Mat => M i j) (mem_flat g)
  simpa [pairing, col, Matrix.mul_apply, Fin.sum_univ_four, J₄, neg_mul, sub_eq_add_neg] using he

-- The first and third columns pair to -1, so a nonnegative axis coordinate must be 1.
private theorem reduce_first (g : Sp) :
    ∃ k ∈ generated, col (k * g) 0 = ![1, 0, 0, 0] := by
  obtain ⟨t, ht, k, hk, hact⟩ :=
    reduce_vector (flat g 0 0) (flat g 1 0) (flat g 2 0) (flat g 3 0)
  have hc : col (k * g) 0 = ![t, 0, 0, 0] := by
    rw [col_mul, col_coords g 0, hact]
  have hp := pairing_col (k * g) 0 2
  rw [hc] at hp
  have hunit : t * flat (k * g) 2 2 = 1 := by
    simpa [pairing, col, J₄] using hp
  obtain rfl := Int.eq_one_of_mul_eq_one_right ht hunit
  exact ⟨k, hk, hc⟩

-- These operations clear the third column while fixing the first basis vector.
private theorem clear_partner (x y w : ℤ) :
    ∃ k ∈ generated, act k ![1, 0, 0, 0] = ![1, 0, 0, 0] ∧
      act k ![x, y, 1, w] = ![0, 0, 1, 0] := by
  have hrot : (0 : ℤ) * 0 - 1 * (-1) = 1 := by decide
  have hup : (1 : ℤ) * 1 - (-(x + -y * w)) * 0 = 1 := by simp
  let k := first 1 (-(x + -y * w)) 0 1 hup *
    (shear 0 (-w) * (second 0 1 (-1) 0 hrot * shear 0 (-y)))
  refine ⟨k, generated.mul_mem (first_generated _ _ _ _ hup)
    (generated.mul_mem (shear_generated _ _)
      (generated.mul_mem (second_generated _ _ _ _ hrot) (shear_generated _ _))), ?_, ?_⟩
  · simp [k, act_mul, act_first, act_second, act_shear]
  · simp [k, act_mul, act_first, act_second, act_shear]

private theorem reduce_partner (g : Sp) (h0 : col g 0 = ![1, 0, 0, 0]) :
    ∃ k ∈ generated, col (k * g) 0 = ![1, 0, 0, 0] ∧ col (k * g) 2 = ![0, 0, 1, 0] := by
  have hp := pairing_col g 0 2
  rw [h0] at hp
  have hz : flat g 2 2 = 1 := by simpa [pairing, col, J₄] using hp
  obtain ⟨k, hk, hk0, hk2⟩ := clear_partner (flat g 0 2) (flat g 1 2) (flat g 3 2)
  exact ⟨k, hk, by rw [col_mul, h0, hk0], by rw [col_mul, col_coords g 2, hz, hk2]⟩

private theorem flat_second (a b c d : ℤ) (h : a * d - b * c = 1) :
    flat (second a b c d h) = !![1, 0, 0, 0; 0, a, 0, b; 0, 0, 1, 0; 0, c, 0, d] := by
  simp only [second, flat_mul, first, swap, flat_toBlock]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gW, gS, Matrix.mul_apply, Fin.sum_univ_four]

-- The remaining two columns lie in the complementary symplectic plane.
private theorem mem_of_fixed_pair (g : Sp)
    (h0 : col g 0 = ![1, 0, 0, 0]) (h2 : col g 2 = ![0, 0, 1, 0]) : g ∈ generated := by
  have h01 := pairing_col g 0 1
  have h03 := pairing_col g 0 3
  have h21 := pairing_col g 2 1
  have h23 := pairing_col g 2 3
  rw [h0] at h01 h03
  rw [h2] at h21 h23
  simp [pairing, J₄, col] at h01 h03 h21 h23
  have hd : flat g 1 1 * flat g 3 3 - flat g 1 3 * flat g 3 1 = 1 := by
    have hh := pairing_col g 1 3
    simp [pairing, J₄, col, h01, h03, h21, h23] at hh
    linear_combination -hh
  have he : g = second (flat g 1 1) (flat g 1 3) (flat g 3 1) (flat g 3 3) hd := by
    apply flat_injective
    rw [flat_second]
    ext i j
    fin_cases j
    · fin_cases i <;> exact congrFun h0 _
    · fin_cases i <;> first | exact h21 | exact h01 | rfl
    · fin_cases i <;> exact congrFun h2 _
    · fin_cases i <;> first | exact h23 | exact h03 | rfl
  rw [he]
  exact second_generated _ _ _ _ hd

private theorem generation : generated = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨k, hk, h0⟩ := reduce_first g
  obtain ⟨l, hl, h0', h2'⟩ := reduce_partner (k * g) h0
  have hh := mem_of_fixed_pair (l * (k * g)) h0' h2'
  have hg := generated.mul_mem (generated.inv_mem hk)
    (generated.mul_mem (generated.inv_mem hl) hh)
  simpa [mul_assoc] using hg

end OMA.P248213

theorem OMA.solution : type_of% @OMA.S_mo_248213.main :=
  OMA.P248213.generation

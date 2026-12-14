import OMAStatements.S_mo_481769
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Coprime.Lemmas

open OMA.S_mo_481769

namespace OMA.Sol_mo_481769

private lemma nat_coprime {a b : Nat} (h : Coprime a b) : Nat.Coprime a b := by
  obtain ⟨u, v, huv⟩ := h
  apply Nat.isCoprime_iff_coprime.mp
  refine ⟨u, v, ?_⟩
  rw [Int.mul_comm u, Int.mul_comm v]
  exact huv

private lemma crt_unique {a b : Nat} (hc : Coprime a b) (x y : Nat)
    (hx : x < a * b) (hy : y < a * b)
    (ha : x % a = y % a) (hb : x % b = y % b) : x = y := by
  have h : Nat.ModEq (a * b) x y :=
    (Nat.modEq_and_modEq_iff_modEq_mul (nat_coprime hc)).mp ⟨ha, hb⟩
  exact h.eq_of_lt_of_lt hx hy

private lemma gpow_one (G : GroupData) (n : Nat) : gpow G G.one n = G.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gpow, ih, G.one_mul]

private lemma gpow_add (G : GroupData) (g : G.carrier) (m n : Nat) :
    gpow G g (m + n) = G.mul (gpow G g m) (gpow G g n) := by
  induction n with
  | zero => simp [gpow, G.mul_one]
  | succ n ih => rw [Nat.add_succ, gpow, ih, gpow, G.mul_assoc]

private lemma gpow_mul (G : GroupData) (g : G.carrier) (m n : Nat) :
    gpow G g (m * n) = gpow G (gpow G g m) n := by
  induction n with
  | zero => simp [gpow]
  | succ n ih => rw [Nat.mul_succ, gpow_add, ih, gpow]

private lemma gpow_swap (G : GroupData) (g : G.carrier) (m n : Nat) :
    gpow G (gpow G g m) n = gpow G (gpow G g n) m := by
  rw [← gpow_mul, ← gpow_mul, Nat.mul_comm m n]

private lemma gpow_mod {G : GroupData} {g : G.carrier} {m : Nat}
    (h : gpow G g m = G.one) (k : Nat) :
    gpow G g (k % m) = gpow G g k := by
  calc
    gpow G g (k % m) = gpow G g (k % m + m * (k / m)) := by
      rw [gpow_add, gpow_mul G g m, h, gpow_one, G.mul_one]
    _ = gpow G g k := by rw [Nat.mod_add_div]

private lemma projected_order {G : GroupData} {g : G.carrier} {d m : Nat}
    (hd : 0 < d) (hm : 0 < m) (h : HasExactOrder G g (d * m)) :
    HasExactOrder G (gpow G g d) m := by
  refine ⟨hm, (gpow_mul G g d m).symm.trans h.2.1, ?_⟩
  intro i j hi hj hij
  rw [← gpow_mul, ← gpow_mul] at hij
  exact Nat.mul_left_cancel hd (h.2.2 _ _ (Nat.mul_lt_mul_of_pos_left hi hd)
    (Nat.mul_lt_mul_of_pos_left hj hd) hij)

end OMA.Sol_mo_481769

open OMA.Sol_mo_481769

theorem OMA.solution : type_of% @OMA.S_mo_481769.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b r s ha hb hc
    have co := nat_coprime hc
    exact ⟨⟨(Nat.chineseRemainder co r s).val,
      Nat.chineseRemainder_lt_mul co r s ha.ne' hb.ne',
      (Nat.chineseRemainder co r s).property⟩, crt_unique hc⟩
  · intro G g h a b x ha hb hc hord hx hh
    subst h
    have oa := projected_order hb ha (g := g) (by rwa [Nat.mul_comm b a])
    have ob := projected_order ha hb hord
    have ea := (gpow_mod oa.2.1 x).trans (gpow_swap G g b x)
    have eb := (gpow_mod ob.2.1 x).trans (gpow_swap G g a x)
    refine ⟨⟨ea, eb⟩, ?_⟩
    intro y hy hya hyb
    exact crt_unique hc y x hy hx
      (oa.2.2 _ _ (Nat.mod_lt y ha) (Nat.mod_lt x ha) (hya.trans ea.symm))
      (ob.2.2 _ _ (Nat.mod_lt y hb) (Nat.mod_lt x hb) (hyb.trans eb.symm))
  · intro H ζ d m hd hm hord
    have ho := projected_order hd hm hord
    refine ⟨?_, ?_, ?_⟩
    · intro k
      refine ⟨gpow_swap H ζ k d, ?_⟩
      rw [gpow_swap H ζ k d, gpow_swap H (gpow H ζ d) k m, ho.2.1, gpow_one]
    · intro i j hij
      apply ho.2.2 _ _ (Nat.mod_lt i hm) (Nat.mod_lt j hm)
      rw [gpow_mod ho.2.1 i, gpow_mod ho.2.1 j, hij]
    · intro k
      refine ⟨k % (d * m) / m, (Nat.div_lt_iff_lt_mul hm).mpr
        (Nat.mod_lt k (Nat.mul_pos hd hm)), ?_⟩
      have h := Nat.mod_add_div (k % (d * m)) m
      rw [Nat.mod_mod_of_dvd k (dvd_mul_left m d), Nat.mul_comm m (k % (d * m) / m)] at h
      exact h.symm
  · intro F α p d m _ hpm hα
    have hu := (gpow_mul F α (p - 1) (p + 1)).symm.trans hα
    exact ⟨hu, by rw [← gpow_mul, ← hpm, hu]⟩

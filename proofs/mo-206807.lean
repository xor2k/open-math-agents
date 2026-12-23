import OMAStatements.S_mo_206807
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_206807

def pad (k : ℕ) (x : W) : W := List.replicate ((x.length + 2) ^ k) false ++ (true :: x)

theorem strip_pad (k : ℕ) (x : W) : strip (pad k x) = x := by
  unfold strip pad
  generalize (x.length + 2) ^ k = m
  induction m with
  | zero => simp
  | succ m ih => simpa [List.replicate_succ] using ih

theorem fp_pad (k : ℕ) : FP (fun x (_ : W) => pad k x) :=
  FP.seq FP.append (FP.zeros k) (FP.seq FP.append (FP.const [true]) FP.fst)

theorem card_short (m : ℕ) (S : Finset W) (h : ∀ x ∈ S, x.length ≤ m) : S.card ≤ 3 ^ m := by
  have : S.card ≤ (Finset.univ : Finset (Fin m → Option Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun x (i : Fin m) => x[(i : ℕ)]?)
    · intro x _; simp
    · intro x hx y hy hxy
      apply List.ext_getElem?
      intro i
      by_cases hi : i < m
      · have := congrFun hxy ⟨i, hi⟩
        simpa using this
      · rw [List.getElem?_eq_none (by have := h x hx; omega),
          List.getElem?_eq_none (by have := h y hy; omega)]
  simpa using this

end OMA_Helpers

open OMA.S_mo_206807 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_206807.main := by
  refine ⟨?_, ?_⟩
  · intro A hA ⟨x0, hx0⟩ ⟨y0, hy0⟩ hnc
    by_contra hcon
    push_neg at hcon
    apply hnc
    refine ⟨hA, fun L hL => ?_⟩
    obtain ⟨f, hf, hfL⟩ := hcon L hL
    refine ⟨fun x => if f x = [true] then x0 else y0, ?_, fun x => ?_⟩
    · exact FP.branch hf (FP.const [true]) (FP.const x0) (FP.const y0)
    · rw [hfL x]; by_cases h : f x = [true] <;> simp [h, hx0, hy0]
  · intro A hA
    obtain ⟨⟨v, ⟨hvFP, hv⟩, d, hd⟩, hred⟩ := hA
    let k := 2 * d + 4
    let B : Lang := fun y => A (strip y) ∧ pad k (strip y) = y
    let v' : Op := fun y w => if pad k (strip y) = y then v (strip y) w else [false]
    have hp1 : FP (fun y (_ : W) => pad k (strip y)) :=
      @FP.seq (fun x _ => pad k x) (fun x _ => strip x) (fun x _ => strip x)
        (fp_pad k) FP.skip FP.skip
    have hp2 : FP (fun y w => v (strip y) w) :=
      @FP.seq v (fun x _ => strip x) (fun _ y => y) hvFP FP.skip FP.snd
    have hv'FP : FP v' := FP.branch hp1 FP.fst hp2 (FP.const [false])
    have hver : Verifies B v' := by
      refine ⟨hv'FP, fun y => ?_⟩
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, hw⟩ := (hv _).1 h1
        exact ⟨w, by simp only [v', if_pos h2, hw]⟩
      · rintro ⟨w, hw⟩
        simp only [v'] at hw
        split_ifs at hw with h2
        · exact ⟨(hv _).2 ⟨w, hw⟩, h2⟩
        · simp at hw
    have hbound : ∀ y w, v' y w = [true] → w.length ≤ y.length.sqrt := by
      intro y w hw
      simp only [v'] at hw
      split_ifs at hw with h2
      · have h3 := hd _ _ hw
        rw [Nat.le_sqrt]
        have hl := congrArg List.length h2
        simp only [pad, List.length_append, List.length_replicate, List.length_cons] at hl
        set t := (strip y).length + 2
        have : t ^ d * t ^ d ≤ t ^ k := by
          rw [show k = d + d + 4 by omega, pow_add, pow_add]
          have := Nat.one_le_pow 4 t (by omega)
          nlinarith [Nat.zero_le (t ^ d * t ^ d)]
        nlinarith [Nat.mul_le_mul h3 h3]
      · simp at hw
    refine ⟨B, ⟨⟨v', hver, 1, fun y w hw => (hbound y w hw).trans
        ((Nat.sqrt_le_self _).trans (by rw [pow_one]; omega))⟩, fun L hL => ?_⟩,
      ⟨pad k, fp_pad k, fun x => by simp only [B, strip_pad, and_true]⟩, ?_, ⟨v', hver, hbound⟩⟩
    · obtain ⟨f, hf, hfL⟩ := hred L hL
      refine ⟨fun x => pad k (f x), ?_, fun x => ?_⟩
      · exact @FP.seq (fun x _ => pad k x) (fun x _ => f x) (fun x _ => f x) (fp_pad k) hf hf
      simp only [B, strip_pad, and_true]
      exact hfL x
    · intro n S hS
      have hinj : Set.InjOn strip (S : Set W) := by
        intro x hx y hy hxy
        calc x = pad k (strip x) := (hS x hx).1.2.symm
          _ = pad k (strip y) := by rw [hxy]
          _ = y := (hS y hy).1.2
      have key : ∀ z ∈ S.image strip, z.length ≤ n.sqrt / 2 := by
        simp only [Finset.mem_image]
        rintro z ⟨x, hx, rfl⟩
        obtain ⟨⟨_, h2⟩, hlen⟩ := hS x hx
        have hl := congrArg List.length h2
        simp only [pad, List.length_append, List.length_replicate, List.length_cons] at hl
        set t := (strip x).length + 2 with ht
        have h4 : t ^ 2 * t ^ 2 ≤ t ^ k := by
          rw [show k = 2 * d + 2 + 2 by omega, pow_add, pow_add]
          have := Nat.one_le_pow (2 * d) t (by omega)
          nlinarith [Nat.zero_le (t ^ 2 * t ^ 2)]
        have h5 : t ^ 2 ≤ n.sqrt := Nat.le_sqrt.2 (by omega)
        have h6 : 2 * (strip x).length ≤ t ^ 2 := by rw [ht]; nlinarith
        omega
      rw [← Finset.card_image_of_injOn hinj]
      calc (S.image strip).card ≤ 3 ^ (n.sqrt / 2) := card_short _ _ key
        _ ≤ 4 ^ (n.sqrt / 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (2 * (n.sqrt / 2)) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (n.sqrt + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

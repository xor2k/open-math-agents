import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1

namespace Erdos101PivotChart

lemma projection_injective {u v : Fin 3 → ℝ}
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧ v 2 < 1)
    (hx : u 0 / (1 - u 2) = v 0 / (1 - v 2))
    (hy : u 1 / (1 - u 2) = v 1 / (1 - v 2)) : u = v := by
  have identity (w : Fin 3 → ℝ)
      (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 ∧ w 2 < 1) :
      ((w 0 / (1 - w 2)) ^ 2 + (w 1 / (1 - w 2)) ^ 2) * (1 - w 2) =
        1 + w 2 := by
    have hd : 1 - w 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hw.2)
    calc
      _ = (w 0 ^ 2 + w 1 ^ 2) / (1 - w 2) := by
        field_simp [hd] <;> ring
      _ = 1 + w 2 := by
        apply (div_eq_iff hd).2
        linear_combination hw.1
  have hu' := identity u hu
  have hv' := identity v hv
  rw [← hx, ← hy] at hv'
  let s := (u 0 / (1 - u 2)) ^ 2 + (u 1 / (1 - u 2)) ^ 2
  change s * (1 - u 2) = 1 + u 2 at hu'
  change s * (1 - v 2) = 1 + v 2 at hv'
  have hs : 0 < s + 1 := by
    dsimp [s]
    positivity
  have he : (s + 1) * (u 2 - v 2) = 0 := by
    linear_combination hv' - hu'
  have h₂ : u 2 = v 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hs))
  rw [h₂] at hx hy
  have hd : 1 - v 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv.2)
  have h₀ : u 0 = v 0 := by
    simpa only [div_mul_cancel₀ _ hd] using
      congrArg (fun t : ℝ => t * (1 - v 2)) hx
  have h₁ : u 1 = v 1 := by
    simpa only [div_mul_cancel₀ _ hd] using
      congrArg (fun t : ℝ => t * (1 - v 2)) hy
  funext i
  fin_cases i <;> assumption

lemma normal_determinant {a b x₁ y₁ x₂ y₂ : ℝ}
    (hn : a ^ 2 + b ^ 2 = 1) (h₁ : a * x₁ + b * y₁ = 0)
    (h₂ : a * x₂ + b * y₂ = 0) :
    x₁ * y₂ - x₂ * y₁ = 0 := by
  linear_combination (a * y₂ - b * x₂) * h₁ + (b * x₁ - a * y₁) * h₂ -
    (x₁ * y₂ - x₂ * y₁) * hn

end Erdos101PivotChart

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  unfold H1
  intro U C canon B hSphere hB hC p hp q hq hpq z g h T f P
  let x (v : Fin 3 → ℝ) : ℝ := v 0 / (1 - v 2)
  let y (v : Fin 3 → ℝ) : ℝ := v 1 / (1 - v 2)
  let A := x q - x p
  let D := y q - y p
  let S := U \ T
  have hden (v : Fin 3 → ℝ) (hv : v ∈ U) : 1 - v 2 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (hSphere v hv).2)
  have hBplane (n v : Fin 3 → ℝ) :
      v ∈ B n ↔ v ∈ U ∧ n 0 * x v + n 1 * y v + n 2 = 0 := by
    simp only [B, Finset.mem_filter]
    have scale (hv : v ∈ U) :
        n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) =
          (n 0 * x v + n 1 * y v + n 2) * (1 - v 2) := by
      simp only [x, y, add_mul, mul_assoc, div_mul_cancel₀ _ (hden v hv)]
    constructor
    · rintro ⟨hv, he⟩
      rw [scale hv] at he
      exact ⟨hv, (mul_eq_zero.mp he).resolve_right (hden v hv)⟩
    · rintro ⟨hv, he⟩
      exact ⟨hv, by rw [scale hv, he, zero_mul]⟩
  have line_bound (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      (U.filter (fun v => a * x v + b * y v + c = 0)).card ≤ 4 := by
    have positive_bound (a b c : ℝ)
        (hsign : 0 < a ∨ (a = 0 ∧ 0 < b)) :
        (U.filter (fun v => a * x v + b * y v + c = 0)).card ≤ 4 := by
      have hs : 0 < a ^ 2 + b ^ 2 := by
        rcases hsign with ha | ⟨_, hb⟩
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (ne_of_gt ha)) (sq_nonneg b)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero (ne_of_gt hb))
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      have hr : 0 < r := Real.sqrt_pos.2 hs
      have hrsq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (le_of_lt hs)
      let n : Fin 3 → ℝ := ![a / r, b / r, c / r]
      have hn₀ : n 0 = a / r := by first | rfl | simp [n]
      have hn₁ : n 1 = b / r := by first | rfl | simp [n]
      have hn₂ : n 2 = c / r := by first | rfl | simp [n]
      have hn : canon n := by
        change n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))
        rw [hn₀, hn₁]
        constructor
        · calc
            _ = (a ^ 2 + b ^ 2) / r ^ 2 := by simp only [div_pow, add_div]
            _ = 1 := by rw [← hrsq, div_self (pow_ne_zero 2 (ne_of_gt hr))]
        · rcases hsign with ha | ⟨ha, hb⟩
          · exact Or.inl (div_pos ha hr)
          · exact Or.inr ⟨by rw [ha, zero_div], div_pos hb hr⟩
      refine (Finset.card_le_card ?_).trans (hB n hn)
      intro v hv
      obtain ⟨hvU, he⟩ := Finset.mem_filter.mp hv
      refine (hBplane n v).mpr ⟨hvU, ?_⟩
      rw [hn₀, hn₁, hn₂]
      calc
        _ = (a * x v + b * y v + c) / r := by
          field_simp [ne_of_gt hr] <;> ring
        _ = 0 := by rw [he, zero_div]
    by_cases hsign : 0 < a ∨ (a = 0 ∧ 0 < b)
    · exact positive_bound a b c hsign
    · have hneg : 0 < -a ∨ (-a = 0 ∧ 0 < -b) := by
        rcases lt_trichotomy a 0 with ha | ha | ha
        · exact Or.inl (neg_pos.mpr ha)
        · have hb₀ : b ≠ 0 := hab.resolve_left (fun h => h ha)
          have hb : b ≤ 0 := le_of_not_gt (fun h => hsign (Or.inr ⟨ha, h⟩))
          exact Or.inr ⟨by rw [ha, neg_zero], neg_pos.mpr (lt_of_le_of_ne hb hb₀)⟩
        · exact False.elim (hsign (Or.inl ha))
      refine (Finset.card_le_card ?_).trans (positive_bound (-a) (-b) (-c) hneg)
      intro v hv
      obtain ⟨hvU, he⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvU, by linear_combination -he⟩
  have hAD : A ≠ 0 ∨ D ≠ 0 := by
    by_cases ha : A = 0
    · right
      intro hd
      have hx : x q = x p := sub_eq_zero.mp ha
      have hy : y q = y p := sub_eq_zero.mp hd
      exact hpq (Erdos101PivotChart.projection_injective
        (hSphere q hq) (hSphere p hp) hx hy).symm
    · exact Or.inl ha
  have hnorm : 0 < A ^ 2 + D ^ 2 := by
    rcases hAD with ha | hd
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg D)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg A) (sq_pos_of_ne_zero hd)
  have hg (v : Fin 3 → ℝ) :
      g v = A * (x v - x p) + D * (y v - y p) := rfl
  have hh (v : Fin 3 → ℝ) :
      h v = A * (y v - y p) - D * (x v - x p) := rfl
  have hgp : g p = 0 := by simp only [hg, sub_self, mul_zero, add_zero]
  have hhp : h p = 0 := by simp only [hh, sub_self, mul_zero]
  have hhq : h q = 0 := by
    change A * D - D * A = 0
    ring
  have hgq : g q ≠ 0 := by
    have he : g q = A ^ 2 + D ^ 2 := by
      change A * A + D * D = A ^ 2 + D ^ 2
      ring
    rw [he]
    exact ne_of_gt hnorm
  have chart_bound (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
      (U.filter (fun v => a * g v + b * h v + c = 0)).card ≤ 4 := by
    let L := a * A - b * D
    let M := a * D + b * A
    have hLM : L ≠ 0 ∨ M ≠ 0 := by
      by_cases hL : L = 0
      · right
        intro hM
        have ha : a * (A ^ 2 + D ^ 2) = 0 := calc
          _ = A * L + D * M := by dsimp [L, M]; ring
          _ = 0 := by simp [hL, hM]
        have hb : b * (A ^ 2 + D ^ 2) = 0 := calc
          _ = A * M - D * L := by dsimp [L, M]; ring
          _ = 0 := by simp [hL, hM]
        exact hab.elim
          (fun h => h ((mul_eq_zero.mp ha).resolve_right (ne_of_gt hnorm)))
          (fun h => h ((mul_eq_zero.mp hb).resolve_right (ne_of_gt hnorm)))
      · exact Or.inl hL
    refine (Finset.card_le_card ?_).trans (line_bound L M (c - L * x p - M * y p) hLM)
    intro v hv
    obtain ⟨hvU, he⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨hvU, ?_⟩
    calc
      _ = a * g v + b * h v + c := by simp only [hg, hh, L, M] <;> ring
      _ = 0 := he
  have hT : T.card ≤ 4 := by
    refine (Finset.card_le_card ?_).trans (chart_bound 0 1 0 (Or.inr one_ne_zero))
    intro v hv
    have he : v ∈ U ∧ h v = 0 := by simpa only [T, Finset.mem_filter] using hv
    exact Finset.mem_filter.mpr ⟨he.1, by
      simpa only [zero_mul, one_mul, zero_add, add_zero] using he.2⟩
  have hS (v : Fin 3 → ℝ) : v ∈ S ↔ v ∈ U ∧ h v ≠ 0 := by
    simp only [S, T, Finset.mem_sdiff, Finset.mem_filter] <;> tauto
  have chart_injective (v w : Fin 3 → ℝ) (hv : v ∈ U) (hw : w ∈ U)
      (heG : g v = g w) (heH : h v = h w) : v = w := by
    have heX : (A ^ 2 + D ^ 2) * (x v - x w) = 0 := calc
      _ = A * (g v - g w) - D * (h v - h w) := by simp only [hg, hh] <;> ring
      _ = 0 := by simp [heG, heH]
    have heY : (A ^ 2 + D ^ 2) * (y v - y w) = 0 := calc
      _ = D * (g v - g w) + A * (h v - h w) := by simp only [hg, hh] <;> ring
      _ = 0 := by simp [heG, heH]
    have hx : x v = x w :=
      sub_eq_zero.mp ((mul_eq_zero.mp heX).resolve_left (ne_of_gt hnorm))
    have hy : y v = y w :=
      sub_eq_zero.mp ((mul_eq_zero.mp heY).resolve_left (ne_of_gt hnorm))
    exact Erdos101PivotChart.projection_injective (hSphere v hv) (hSphere w hw) hx hy
  have hf : Set.InjOn f ↑S := by
    intro v hv w hw he
    have hv' := (hS v).mp (show v ∈ S from hv)
    have hw' := (hS w).mp (show w ∈ S from hw)
    have h₁ : g v / h v = g w / h w := congrArg Prod.fst he
    have h₂ : (g v - g q) / h v = (g w - g q) / h w := congrArg Prod.snd he
    have h₁' := (div_eq_div_iff hv'.2 hw'.2).mp h₁
    have h₂' := (div_eq_div_iff hv'.2 hw'.2).mp h₂
    have heH : g q * (h v - h w) = 0 := by linear_combination h₂' - h₁'
    have heH' : h v = h w := sub_eq_zero.mp ((mul_eq_zero.mp heH).resolve_left hgq)
    rw [heH'] at h₁'
    have heG : (g v - g w) * h w = 0 := by linear_combination h₁'
    exact chart_injective v w hv'.1 hw'.1
      (sub_eq_zero.mp ((mul_eq_zero.mp heG).resolve_right hw'.2)) heH'
  have fiber_bound (r : Fin 3 → ℝ) (hr : r ∈ U) (hhr : h r = 0) (a : ℝ) :
      (S.filter (fun v => (g v - g r) / h v = a)).card ≤ 3 := by
    let F := S.filter (fun v => (g v - g r) / h v = a)
    let L := U.filter (fun v => 1 * g v + (-a) * h v + (-g r) = 0)
    have hL : L.card ≤ 4 := chart_bound 1 (-a) (-g r) (Or.inl one_ne_zero)
    have hin : insert r F ⊆ L := by
      intro v hv
      change v ∈ U.filter (fun w => 1 * g w + (-a) * h w + (-g r) = 0)
      apply Finset.mem_filter.mpr
      rcases Finset.mem_insert.mp hv with rfl | hvF
      · exact ⟨hr, by simp [hhr]⟩
      · change v ∈ S.filter (fun w => (g w - g r) / h w = a) at hvF
        obtain ⟨hvS, hev⟩ := Finset.mem_filter.mp hvF
        have hv' := (hS v).mp hvS
        have he := (div_eq_iff hv'.2).mp hev
        exact ⟨hv'.1, by linear_combination he⟩
    have hnot : r ∉ F := by
      intro hrF
      change r ∈ S.filter (fun w => (g w - g r) / h w = a) at hrF
      exact ((hS r).mp (Finset.mem_filter.mp hrF).1).2 hhr
    have hle := (Finset.card_le_card hin).trans hL
    rw [Finset.card_insert_of_notMem hnot] at hle
    change F.card ≤ 3
    omega
  have fiber_exact (r u n : Fin 3 → ℝ) (hr : r ∈ B n) (hhr : h r = 0)
      (hu : u ∈ S) (huB : u ∈ B n) (hn : n ∈ C)
      (a : ℝ) (ha : (g u - g r) / h u = a) :
      (S.filter (fun v => (g v - g r) / h v = a)).card = 3 := by
    have hrU := ((hBplane n r).mp hr).1
    have hhu := ((hS u).mp hu).2
    have hn' := hC n hn
    have hnNorm : n 0 ^ 2 + n 1 ^ 2 = 1 := hn'.1.1
    have line_diff (v : Fin 3 → ℝ) (hv : v ∈ B n) :
        n 0 * (x v - x r) + n 1 * (y v - y r) = 0 := by
      have hv' := ((hBplane n v).mp hv).2
      have hr' := ((hBplane n r).mp hr).2
      linear_combination hv' - hr'
    have cross (v : Fin 3 → ℝ) (hv : v ∈ B n) :
        (g v - g r) * h u = (g u - g r) * h v := by
      have hdet := Erdos101PivotChart.normal_determinant hnNorm
        (line_diff v hv) (line_diff u huB)
      apply sub_eq_zero.mp
      calc
        _ = (g v - g r) * (h u - h r) - (g u - g r) * (h v - h r) := by
          simp only [hhr, sub_zero]
        _ = (A ^ 2 + D ^ 2) *
            ((x v - x r) * (y u - y r) - (x u - x r) * (y v - y r)) := by
          simp only [hg, hh] <;> ring
        _ = 0 := by rw [hdet, mul_zero]
    have hin : (B n).erase r ⊆ S.filter (fun v => (g v - g r) / h v = a) := by
      intro v hv
      obtain ⟨hvr, hvB⟩ := Finset.mem_erase.mp hv
      have hvU := ((hBplane n v).mp hvB).1
      have hcross := cross v hvB
      have hhv : h v ≠ 0 := by
        intro hz
        have he : (g v - g r) * h u = 0 := by simpa only [hz, mul_zero] using hcross
        have heG := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hhu)
        exact hvr (chart_injective v r hvU hrU heG (hz.trans hhr.symm))
      exact Finset.mem_filter.mpr
        ⟨(hS v).mpr ⟨hvU, hhv⟩, ((div_eq_div_iff hhv hhu).mpr hcross).trans ha⟩
    have hbelow := Finset.card_le_card hin
    have herase : ((B n).erase r).card = 3 := by
      have he := Finset.card_erase_add_one hr
      rw [hn'.2] at he
      omega
    rw [herase] at hbelow
    exact le_antisymm (fiber_bound r hrU hhr a) hbelow
  have fiber_card (r : Fin 3 → ℝ) (c : ℝ × ℝ → ℝ)
      (hc : ∀ v, c (f v) = (g v - g r) / h v) (a : ℝ) :
      (P.filter (fun v => c v = a)).card =
        (S.filter (fun v => (g v - g r) / h v = a)).card := by
    have he : P.filter (fun v => c v = a) =
        (S.filter (fun v => (g v - g r) / h v = a)).image f := by
      ext v
      simp only [P, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hwa⟩
        exact ⟨w, ⟨hw, (hc w).symm.trans hwa⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hwa⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, (hc w).trans hwa⟩
    rw [he]
    apply Finset.card_image_of_injOn
    intro v hv w hw hvw
    change v ∈ S.filter (fun t => (g t - g r) / h t = a) at hv
    change w ∈ S.filter (fun t => (g t - g r) / h t = a) at hw
    exact hf (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hw).1 hvw
  have hfx (v : Fin 3 → ℝ) : (f v).1 = (g v - g p) / h v := by
    change g v / h v = (g v - g p) / h v
    rw [hgp, sub_zero]
  have hfy (v : Fin 3 → ℝ) : (f v).2 = (g v - g q) / h v := rfl
  refine ⟨hT, hf, ?_, ?_⟩
  · intro a
    exact ⟨(fiber_card p Prod.fst hfx a).trans_le (fiber_bound p hp hhp a),
      (fiber_card q Prod.snd hfy a).trans_le (fiber_bound q hq hhq a)⟩
  · intro u hu n hn huB
    constructor
    · intro hpB
      exact (fiber_card p Prod.fst hfx (f u).1).trans
        (fiber_exact p u n hpB hhp hu huB hn (f u).1 (hfx u).symm)
    · intro hqB
      exact (fiber_card q Prod.snd hfy (f u).2).trans
        (fiber_exact q u n hqB hhq hu huB hn (f u).2 (hfy u).symm)

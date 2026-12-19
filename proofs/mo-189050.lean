import OMAStatements.S_mo_189050
import Mathlib

namespace OMA_Helpers
open Filter Topology

lemma key (f : ℂ × ℂ → ℂ × ℂ) (L : ℂ × ℂ →L[ℂ] ℂ × ℂ) (hf0 : f 0 = 0)
    (hL : HasFDerivAt f L 0) (v : ℂ × ℂ)
    (hv : ∀ᶠ t in 𝓝 (0:ℂ), (f (t • v)).1 * (f (t • v)).2 = 0) :
    (L v).1 * (L v).2 = 0 := by
  have hl : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0:ℂ)).smul_const v
  have hd : HasDerivAt (fun t : ℂ => f (t • v)) (L v) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h2 := ((continuous_fst.tendsto _).comp hd).mul ((continuous_snd.tendsto _).comp hd)
  have h3 : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (0:ℂ) = (fun t => (slope (fun t : ℂ => f (t • v)) 0 t).1
        * (slope (fun t : ℂ => f (t • v)) 0 t).2) t := by
    filter_upwards [nhdsWithin_le_nhds hv] with t ht
    simp only [slope_def_module, zero_smul, hf0, sub_zero, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    linear_combination (-(t⁻¹ * t⁻¹)) * ht
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr' h3)

lemma ev (f : ℂ × ℂ → ℂ × ℂ) (v : ℂ × ℂ) (hb : ∀ t : ℂ, OMA.S_mo_189050.boundary (t • v))
    (hev : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), OMA.S_mo_189050.boundary p → (f p).1 * (f p).2 = 0) :
    ∀ᶠ t in 𝓝 (0:ℂ), (f (t • v)).1 * (f (t • v)).2 = 0 := by
  have hc : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
  filter_upwards [hc.eventually hev] with t ht
  exact ht (hb t)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_189050.main := by
  rintro ⟨f, L, hf0, hL, hs, hev⟩
  have ha := OMA_Helpers.key f L hf0 hL (1, 0)
    (OMA_Helpers.ev f _ (fun t => by simp [OMA.S_mo_189050.boundary]) hev)
  have hb := OMA_Helpers.key f L hf0 hL (0, 1)
    (OMA_Helpers.ev f _ (fun t => by simp [OMA.S_mo_189050.boundary]) hev)
  have hc := OMA_Helpers.key f L hf0 hL (1, 1)
    (OMA_Helpers.ev f _ (fun t => by simp [OMA.S_mo_189050.boundary]) hev)
  have hsplit : ∀ p : ℂ × ℂ, L p = p.1 • L (1, 0) + p.2 • L (0, 1) := by
    intro p
    have : p = p.1 • ((1:ℂ), (0:ℂ)) + p.2 • ((0:ℂ), (1:ℂ)) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
  have h11 : L (1, 1) = L (1, 0) + L (0, 1) := by
    rw [hsplit]; simp
  rw [h11] at hc
  obtain ⟨p, hp⟩ := hs (1, 0)
  obtain ⟨q, hq⟩ := hs (0, 1)
  rw [hsplit] at hp hq
  have e1 := congrArg Prod.fst hp
  have e2 := congrArg Prod.snd hp
  have e3 := congrArg Prod.fst hq
  have e4 := congrArg Prod.snd hq
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e1 e2 e3 e4 hc
  set a1 := (L (1, 0)).1
  set a2 := (L (1, 0)).2
  set b1 := (L (0, 1)).1
  set b2 := (L (0, 1)).2
  have hdet : (a1 * b2 - a2 * b1) * (p.1 * q.2 - q.1 * p.2) = 1 := by
    linear_combination (q.1 * a2 + q.2 * b2) * e1 + e4 - (q.1 * a1 + q.2 * b1) * e2
  have hx : a1 * b2 + b1 * a2 = 0 := by linear_combination hc - ha - hb
  rcases mul_eq_zero.1 ha with h | h
  · have : a2 * b1 = 0 := by rw [h] at hx; linear_combination hx
    rw [h] at hdet
    have : (0:ℂ) = 1 := by rw [← hdet]; linear_combination (p.1 * q.2 - q.1 * p.2) * this
    exact zero_ne_one this
  · have : a1 * b2 = 0 := by rw [h] at hx; linear_combination hx
    rw [h] at hdet
    have : (0:ℂ) = 1 := by rw [← hdet]; linear_combination (-(p.1 * q.2 - q.1 * p.2)) * this
    exact zero_ne_one this

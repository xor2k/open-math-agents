import OMAStatements.S_mo_83004

open OMA.S_mo_83004
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_83004.main := by
  intro x y a b e ha hb he
  constructor
  · intro hxy
    have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hsmall : ∀ᶠ n in atTop, (e n : ℝ) < |x - y| / 4 :=
      he.eventually (Iio_mem_nhds (by linarith : 0 < |x - y| / 4))
    filter_upwards [hsmall] with n hn
    have h₁ := abs_add_le (x - (a n : ℝ)) ((a n : ℝ) - (b n : ℝ))
    have h₂ := abs_add_le (x - (a n : ℝ) + ((a n : ℝ) - (b n : ℝ))) ((b n : ℝ) - y)
    rw [show x - (a n : ℝ) + ((a n : ℝ) - (b n : ℝ)) + ((b n : ℝ) - y) =
      x - y by ring, abs_sub_comm (b n : ℝ) y] at h₂
    have hcert : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      linarith [ha n, hb n]
    exact_mod_cast hcert
  · intro hcert hxy
    subst y
    obtain ⟨n, hn⟩ := hcert.exists
    have hn' : 2 * (e n : ℝ) < |(a n : ℝ) - (b n : ℝ)| := by
      exact_mod_cast hn
    have h := abs_add_le ((a n : ℝ) - x) (x - (b n : ℝ))
    rw [show (a n : ℝ) - x + (x - (b n : ℝ)) = (a n : ℝ) - (b n : ℝ) by ring,
      abs_sub_comm (a n : ℝ) x] at h
    linarith [ha n, hb n]

import OMAStatements.S_mo_143830
import Mathlib

def OMA.evenIm : Subring (ℤ√2) where
  carrier := {z | 2 ∣ z.im}
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨a.re * y + x * b.re, ?_⟩
    simp only [Zsqrtd.im_mul, hx, hy]; ring
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by simp [hx, hy]; ring⟩
  zero_mem' := by simp
  neg_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨-x, by simp [hx]⟩

theorem OMA.solution : type_of% @OMA.S_mo_143830.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have hle : Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} ≤ OMA.evenIm := by
      rw [Subring.closure_le]
      intro z hz
      have hn : z.re * z.re - 2 * z.im * z.im = 1 := by simpa [Zsqrtd.norm_def] using hz
      show 2 ∣ z.im
      by_contra hne
      have hodd : z.im % 2 = 1 := by omega
      have h8 : (z.re * z.re - 2 * z.im * z.im) % 8 = 1 := by rw [hn]; rfl
      have hr : z.re % 8 = 0 ∨ z.re % 8 = 1 ∨ z.re % 8 = 2 ∨ z.re % 8 = 3 ∨ z.re % 8 = 4 ∨ z.re % 8 = 5 ∨ z.re % 8 = 6 ∨ z.re % 8 = 7 := by omega
      have hi : z.im % 8 = 1 ∨ z.im % 8 = 3 ∨ z.im % 8 = 5 ∨ z.im % 8 = 7 := by omega
      rcases hr with h | h | h | h | h | h | h | h <;> rcases hi with h' | h' | h' | h' <;>
        simp [Int.sub_emod, Int.mul_emod, h, h'] at h8
    have : (⟨0, 1⟩ : ℤ√2) ∈ Subring.closure {z : ℤ√2 | Zsqrtd.norm z = 1} := by rw [h]; trivial
    have h := hle this
    obtain ⟨x, hx⟩ := h
    simp at hx
    omega
  · rw [eq_top_iff]
    intro z _
    have h1 : (⟨2, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} :=
      Subring.subset_closure (by simp [Zsqrtd.norm_def])
    have h2 : ((2:ℤ√3)) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by simpa using intCast_mem (Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1}) (2:ℤ)
    have h3 : (⟨0, 1⟩ : ℤ√3) ∈ Subring.closure {z : ℤ√3 | Zsqrtd.norm z = 1} := by
      have := Subring.sub_mem _ h1 h2
      convert this using 1
      ext <;> simp
    have : z = z.re + z.im * ⟨0, 1⟩ := by ext <;> simp
    rw [this]
    exact Subring.add_mem _ (intCast_mem _ _) (Subring.mul_mem _ (intCast_mem _ _) h3)

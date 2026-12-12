import OMAStatements.S_mo_193415

open OMA.S_mo_193415
namespace YoungProof
open Finset
open scoped Classical
noncomputable section
variable {D : YoungDiagram}

lemma inside (g : BoxPerm D)
    (h : Function.Injective (fun p => (row (g p), col p))) (p : Box D) :
    (row (g p), col p) ∈ D.cells := by
  classical
  let f (q : ℕ × ℕ) : ℤ := (D.rowLen q.1 : ℤ) - q.2 - 1
  let u (q : Box D) := (row (g q), col q)
  let S := univ.image u
  have hf (q : ℕ × ℕ) : q ∈ D.cells ↔ 0 ≤ f q := by
    rcases q with ⟨i,j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    dsimp [f]
    omega
  have he : ∑ q ∈ S, f q = ∑ q ∈ D.cells, f q := by
    rw [sum_image h.injOn, ← sum_attach D.cells f]
    change (∑ q : Box D, ((D.rowLen (row (g q)) : ℤ) - col q - 1)) =
      ∑ q : Box D, ((D.rowLen (row q) : ℤ) - col q - 1)
    simp only [sum_sub_distrib]
    rw [Equiv.sum_comp g (fun q => (D.rowLen (row q) : ℤ))]
  have hl : ∑ q ∈ S ∩ D.cells, f q ≤ ∑ q ∈ D.cells, f q :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun q hq _ => (hf q).mp hq)
  by_contra hp
  have hn (q) (hq : q ∈ S \ D.cells) : f q < 0 :=
    lt_of_not_ge (mt (hf q).mpr (mem_sdiff.mp hq).2)
  have ht : ∑ q ∈ S \ D.cells, f q < 0 :=
    sum_neg' (fun q hq => (hn q hq).le)
      ⟨u p, mem_sdiff.mpr ⟨mem_image_of_mem u (mem_univ p), hp⟩,
        lt_of_not_ge (mt (hf _).mpr hp)⟩
  have := sum_inter_add_sum_sdiff S D.cells f
  omega

lemma factor (g : BoxPerm D)
    (h : Function.Injective (fun p => (row (g p), col p))) :
    ∃ r : rowGroup D, ∃ c : colGroup D, g = r.val * c.val := by
  let u (p : Box D) : Box D := ⟨_, inside g h p⟩
  have hu : Function.Injective u := fun _ _ he => h (congrArg Subtype.val he)
  let c : BoxPerm D := Equiv.ofBijective u ⟨hu, Finite.injective_iff_surjective.mp hu⟩
  have hr : g * c⁻¹ ∈ rowGroup D := by
    intro p
    obtain ⟨q,rfl⟩ := c.surjective p
    rw [Equiv.Perm.mul_apply, show c⁻¹ (c q) = q from c.symm_apply_apply q]
    rfl
  exact ⟨⟨_, hr⟩, ⟨c, fun _ => rfl⟩, (inv_mul_cancel_right g c).symm⟩

lemma act (g h : BoxPerm D) (v : Vectors D) :
    shift (g * h) v = shift g (shift h v) := rfl

lemma avg (H : Subgroup (BoxPerm D)) (v : Vectors D) :
    average H v = ∑ h : H, shift h.val v := by
  classical
  simp [average, LinearMap.sum_apply]

lemma absorb (H : Subgroup (BoxPerm D)) (r : H) (v : Vectors D) :
    average H (shift r.val v) = average H v := by
  classical
  rw [avg, avg]
  exact Equiv.sum_comp (Equiv.mulRight r) (fun h : H => shift h.val v)

def sgn (c : colGroup D) : ℂ := (((Equiv.Perm.sign c.val : ℤˣ) : ℤ) : ℂ)

lemma alt (c : colGroup D) :
    shift c.val (polytabloid D) = sgn c • polytabloid D := by
  classical
  funext t
  change polytabloid D (t ∘ c.val) = sgn c * polytabloid D t
  unfold polytabloid
  change (∑ d : colGroup D, if t ∘ c.val = row ∘ d.val then sgn d else 0) = _
  rw [← Equiv.sum_comp (Equiv.mulRight c) (fun d : colGroup D =>
    if t ∘ c.val = row ∘ d.val then sgn d else 0), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hi : t ∘ c.val = row ∘ (d.val * c.val) ↔ t = row ∘ d.val :=
    by
      constructor
      · intro he
        funext p
        obtain ⟨q,rfl⟩ := c.val.surjective p
        exact congrFun he q
      · rintro rfl
        rfl
  change (if t ∘ c.val = row ∘ (d.val * c.val) then sgn (d*c) else 0) =
    sgn c * (if t = row ∘ d.val then sgn d else 0)
  rw [if_congr hi rfl rfl]
  split <;> simp [sgn, mul_comm]

lemma base (D : YoungDiagram) : polytabloid D row = 1 := by
  classical
  unfold polytabloid
  rw [sum_eq_single (1 : colGroup D)]
  · simp
  · intro c _ hc
    apply if_neg
    intro he
    apply hc
    apply Subtype.ext
    apply Equiv.ext
    intro p
    exact Subtype.ext (Prod.ext (congrFun he p).symm (c.property p))
  · simp

lemma swap_pres {α β : Type} [DecidableEq α] (f : α → β) {p q : α}
    (h : f p = f q) (x : α) : f (Equiv.swap p q x) = f x := by
  by_cases hp : x = p
  · simp [hp, h]
  by_cases hq : x = q
  · simp [hq, h]
  rw [Equiv.swap_apply_of_ne_of_ne hp hq]

lemma gen (g : BoxPerm D) :
    ∃ z : ℂ, average (rowGroup D) (shift g (polytabloid D)) =
      z • average (rowGroup D) (polytabloid D) := by
  by_cases h : Function.Injective (fun p => (row (g p), col p))
  · obtain ⟨r,c,rfl⟩ := factor g h
    exact ⟨sgn c, by rw [act, absorb, alt, map_smul]⟩
  unfold Function.Injective at h
  push Not at h
  obtain ⟨p,q,he,hne⟩ := h
  have h₁ : row (g p) = row (g q) := Prod.mk.inj he |>.1
  have h₂ : col p = col q := Prod.mk.inj he |>.2
  let c : colGroup D := ⟨Equiv.swap p q, swap_pres col h₂⟩
  have hr : g * c.val * g⁻¹ ∈ rowGroup D := by
    intro x
    obtain ⟨y,rfl⟩ := g.surjective x
    rw [Equiv.Perm.mul_apply, show g⁻¹ (g y) = y from g.symm_apply_apply y]
    exact swap_pres (row ∘ g) h₁ y
  have hs : sgn c = -1 := by simp [sgn, c, Equiv.Perm.sign_swap hne]
  have hh := absorb (rowGroup D) ⟨_,hr⟩ (shift g (polytabloid D))
  change average (rowGroup D) (shift (g * c.val * g⁻¹ * g) (polytabloid D)) = _ at hh
  rw [inv_mul_cancel_right, act, alt, hs, neg_one_smul, map_neg, map_neg] at hh
  refine ⟨0, ?_⟩
  rw [zero_smul]
  funext t
  have ht := congrFun hh t
  simp only [Pi.neg_apply] at ht
  change _ = (0 : ℂ)
  linear_combination -ht / 2

lemma line {v : Vectors D} (hv : v ∈ specht D) :
    ∃ z : ℂ, average (rowGroup D) v = z • average (rowGroup D) (polytabloid D) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact gen g
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b, by rw [map_add, ha, hb, add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨b,hb⟩ := hx
    exact ⟨a*b, by rw [map_smul, hb, mul_smul]⟩

lemma stable (g : BoxPerm D) {v : Vectors D} (hv : v ∈ specht D) :
    shift g v ∈ specht D := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h,rfl⟩ := hx
    exact Submodule.subset_span ⟨g*h, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma poly_mem (D : YoungDiagram) : polytabloid D ∈ specht D :=
  Submodule.subset_span ⟨1,rfl⟩

lemma avg_row (v : Vectors D) :
    average (rowGroup D) v row = (Fintype.card (rowGroup D) : ℂ) * v row := by
  rw [avg, Finset.sum_apply]
  have h (r : rowGroup D) : shift r.val v row = v row :=
    congrArg v (funext r.property : row ∘ r.val = row)
  simp [h]

lemma coeff {v : Vectors D} (hv : v ∈ specht D) :
    average (rowGroup D) v = 0 ↔ v row = 0 := by
  obtain ⟨z,hz⟩ := line hv
  have he := congrFun hz row
  rw [avg_row, Pi.smul_apply, smul_eq_mul, avg_row, base, mul_one, mul_comm z] at he
  have hc : (Fintype.card (rowGroup D) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := ↥(rowGroup D))).ne'
  have hvz := mul_left_cancel₀ hc he
  constructor
  · intro h
    have := congrFun h row
    rw [avg_row, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hc
  · intro h
    rw [hz, ← hvz, h, zero_smul]

variable (h : D.transpose = D)

def flipBox (h : D.transpose = D) (p : Box D) : Box D :=
  ⟨p.val.swap, by
    rw [YoungDiagram.mem_cells, ← YoungDiagram.mem_transpose, h]
    exact p.property⟩

def tr (h : D.transpose = D) : BoxPerm D :=
  ⟨flipBox h, flipBox h, fun _ => rfl, fun _ => rfl⟩

def conjGroups (h : D.transpose = D) : colGroup D ≃ rowGroup D where
  toFun c := ⟨tr h * c.val * tr h, fun p => c.property (tr h p)⟩
  invFun r := ⟨tr h * r.val * tr h, fun p => r.property (tr h p)⟩
  left_inv c := by apply Subtype.ext; apply Equiv.ext; intro p; rfl
  right_inv r := by apply Subtype.ext; apply Equiv.ext; intro p; rfl

include h in
lemma conjugate (v : Vectors D) :
    average (colGroup D) v = shift (tr h) (average (rowGroup D) (shift (tr h) v)) := by
  rw [avg, avg, map_sum, ← Equiv.sum_comp (conjGroups h)
    (fun r : rowGroup D => shift (tr h) (shift r.val (shift (tr h) v)))]
  rfl

lemma count (D : YoungDiagram) :
    average (rowGroup D) (polytabloid D) col = (signedFillings D : ℂ) := by
  rw [avg, Finset.sum_apply]
  simp only [signedFillings, Int.cast_sum, Int.cast_ite, Int.cast_zero]
  exact sum_congr rfl fun _ _ => rfl

include h in
lemma criterion :
    average (rowGroup D) (shift (tr h) (average (rowGroup D) (polytabloid D))) = 0 ↔
      signedFillings D = 0 := by
  have hm : average (rowGroup D) (polytabloid D) ∈ specht D := by
    rw [avg]
    exact Submodule.sum_mem _ (fun r _ => stable r.val (poly_mem D))
  rw [coeff (stable (tr h) hm)]
  change average (rowGroup D) (polytabloid D) col = 0 ↔ _
  rw [count, Int.cast_eq_zero]

end
end YoungProof

open YoungProof

theorem OMA.solution : type_of% @OMA.S_mo_193415.main := by
  intro D h
  constructor
  · rintro ⟨v,hv,hn⟩ he
    obtain ⟨z,hz⟩ := line (stable (tr h) hv)
    apply hn
    rw [conjugate h, hz, map_smul, map_smul, (criterion h).mpr he, smul_zero]
  · intro hn
    refine ⟨shift (tr h) (polytabloid D), stable _ (poly_mem D), ?_⟩
    rw [conjugate h]
    exact mt (criterion h).mp hn

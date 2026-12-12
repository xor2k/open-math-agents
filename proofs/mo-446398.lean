import OMAStatements.S_mo_446398

open OMA.S_mo_446398
open Filter Topology

namespace OMA.Mo446398

private theorem veq {x y : V} (ht : x.t = y.t) (ha : x.a = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d)
    (he : x.e = y.e) (hf : x.f = y.f) : x = y := by
  cases x
  cases y
  simp_all

private theorem exceptional : exceptionalExample := by
  have hc : ∀ p q r s u w, derivation (central p q r s u w) := by
    intro p q r s u w
    refine ⟨?_, ?_, ?_⟩
    · intros
      apply veq <;> simp [central, lin] <;> ring
    · intros
      simp [central, scalarPart]
      ring
    · intros
      apply veq <;> simp [central, crossPart, lin] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : central 0 0 0 0 0 1 = D := by
      funext x
      apply veq <;> simp [central, D]
    rw [← h]
    exact hc ..
  · intro x
    apply veq <;> simp [D, zeroV]
  · refine ⟨⟨0,0,0,0,1,0,0⟩, ?_⟩
    intro h
    have := congrArg V.a h
    norm_num [D, zeroV] at this
  · intro p q r s u w
    refine ⟨hc .., fun x => ?_⟩
    apply veq <;> simp [D, central] <;> ring
  · intro p q r s u w h
    have h₁ := h ⟨0,0,1,0,0,0,0⟩
    have h₂ := h ⟨0,0,0,1,0,0,0⟩
    have hp := congrArg V.a h₁
    have hq := congrArg V.a h₂
    have hr := congrArg V.b h₁
    have hs := congrArg V.b h₂
    have hu := congrArg V.c h₁
    have hw := congrArg V.e h₂
    simpa [central, zeroV] using And.intro hp (And.intro hq (And.intro hr (And.intro hs (And.intro hu hw))))

private theorem coordinates {x y : V} (h : springer x y) :
    x.t = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0 ∧ y.t = 0 ∧ y.d = 0 := by
  obtain ⟨_, _, hy, hxy, hx, k, hk⟩ := h
  have ht := congrArg V.a hx
  have hb := congrArg V.f hx
  have hc := congrArg V.e hx
  have hd := congrArg V.t hx
  simp [D, zeroV] at ht hb hc hd
  have hya := congrArg V.a hk
  have hye := congrArg V.e hk
  have hyf := congrArg V.f hk
  have hyd := congrArg V.t hk
  simp [D, sm, ht] at hya hye hyf hyd
  have ha := hxy.2.2.1
  simp [ht] at ha
  have hyq := hy
  simp [sqZero, hyd] at hyq
  have hz : y.t ^ 2 = 0 := by
    linear_combination (k * ha - y.t * hya - y.f * hye + y.e * hyf + hyq) / 3
  exact ⟨ht, hb, hc, hd, (mul_eq_zero.mp (by simpa [pow_two] using hz)).elim id id, hyd⟩

private theorem pairScale {m n M N : ℂ} (h : nz m n) (e : m*N = n*M) :
    ∃ r : ℂ, M = r*m ∧ N = r*n := by
  rcases h with hm | hn
  · refine ⟨M/m, (div_mul_cancel₀ _ hm).symm, ?_⟩
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hm).2 (by linear_combination e)
  · refine ⟨N/n, ?_, (div_mul_cancel₀ _ hn).symm⟩
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hn).2 (by linear_combination -e)

private theorem sameScale {m n r s : ℂ} (h : nz m n)
    (e : r*m = s*m) (f : r*n = s*n) : r = s := by
  rcases h with h | h
  · exact mul_right_cancel₀ h e
  · exact mul_right_cancel₀ h f

private theorem pairMulZero {m n r : ℂ} (h : nz m n)
    (e : r*m = 0) (f : r*n = 0) : r = 0 :=
  sameScale h (by simpa using e) (by simpa using f)

private theorem sm_vec (s m n a r l : ℂ) :
    sm s (vec m n a r l) = vec m n (s*a) (s*r) (s*l) := by
  apply veq <;> simp [sm, vec] <;> ring

private theorem lin_vec (m n a r l A R K s t : ℂ) :
    lin s t (vec m n a r l) (vec m n A R K) =
      vec m n (s*a+t*A) (s*r+t*R) (s*l+t*K) := by
  apply veq <;> simp [lin, vec] <;> ring

private theorem vec_inj {m n a r l A R K : ℂ} (h : nz m n)
    (e : vec m n a r l = vec m n A R K) : a = A ∧ r = R ∧ l = K := by
  refine ⟨congrArg V.a e, sameScale h (congrArg V.e e) (congrArg V.f e), ?_⟩
  apply sameScale h (congrArg V.c e)
  simpa [vec] using congrArg (fun z : V => -z.b) e

private theorem vec_zero (m n : ℂ) : vec m n 0 0 0 = zeroV := by
  apply veq <;> simp [vec, zeroV]

private theorem frame_vec {m n a r A h l : ℂ} (hm : nz m n) (hal : a*l = 0) :
    frame (vec m n a r 0) (vec m n A h l) ↔ nz (a*h-r*A) (r*l) := by
  constructor
  · intro hf
    by_contra hn
    obtain ⟨hd, hr⟩ : a*h-r*A = 0 ∧ r*l = 0 := by
      simpa only [nz, not_or, not_ne_iff] using hn
    by_cases ha : a = 0
    · have hne : r ≠ 0 := by
        intro e
        exact hf.1 (by rw [ha, e, vec_zero])
      have hA : A = 0 := by simpa [ha, hne] using hd
      have hl := (mul_eq_zero.mp hr).resolve_left hne
      apply hf.2 (h/r)
      rw [sm_vec]
      simp [ha, hA, hl, hne]
    · have hl := (mul_eq_zero.mp hal).resolve_left ha
      have eh : h = A/a*r := by
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff ha).2
        linear_combination hd
      apply hf.2 (A/a)
      rw [sm_vec, mul_zero, div_mul_cancel₀ _ ha, ← eh, hl]
  · intro hn
    refine ⟨?_, ?_⟩
    · intro e
      rw [← vec_zero m n] at e
      obtain ⟨rfl,rfl,_⟩ := vec_inj hm e
      simp [nz] at hn
    · intro s e
      rw [sm_vec, mul_zero] at e
      obtain ⟨rfl,rfl,rfl⟩ := vec_inj hm e
      have hd : a*(s*r)-r*(s*a) = 0 := by ring
      simp [nz, hd] at hn

private theorem normal {x y : V} (hs : springer x y) :
    ∃ m n a r A h l, nz m n ∧ x = vec m n a r 0 ∧ y = vec m n A h l ∧
      nz (a*h-r*A) (r*l) ∧ a*l = 0 := by
  obtain ⟨xt, xb, xc, xd, yt, yd⟩ := coordinates hs
  have E := hs.2.2.2.1
  have Elow : x.e*y.f = x.f*y.e := by
    have H := E.2.2.1
    simp [xt, yt] at H
    linear_combination -H
  have Eup : x.e*y.b = -(x.f*y.c) := by
    have H := E.2.1
    simp [xt, xd] at H
    linear_combination H
  have Ey : y.e*y.b = -(y.f*y.c) := by
    have H := hs.2.2.1
    simp [sqZero, yt, yd] at H
    linear_combination H
  have hxvec (m n r : ℂ) (e : x.e = r*m) (f : x.f = r*n) :
      x = vec m n x.a r 0 := by
    apply veq <;> simp [vec, xt, xb, xc, xd, e, f]
  have hyvec (m n h l : ℂ) (e : y.e = h*m) (f : y.f = h*n)
      (b : -y.b = l*n) (c : y.c = l*m) : y = vec m n y.a h l := by
    have eb : y.b = -l*n := by linear_combination -b
    apply veq <;> simp [vec, yt, yd, e, f, eb, c]
  have H : ∃ m n a r A h l, nz m n ∧ x = vec m n a r 0 ∧ y = vec m n A h l := by
    by_cases Hx : nz x.e x.f
    · obtain ⟨h, e, f⟩ := pairScale Hx Elow
      obtain ⟨l, c, b⟩ := pairScale Hx (M := y.c) (N := -y.b) (by linear_combination -Eup)
      exact ⟨x.e,x.f,x.a,1,y.a,h,l,Hx,hxvec _ _ _ (by simp) (by simp),
        hyvec _ _ _ _ e f b c⟩
    · obtain ⟨e, f⟩ : x.e = 0 ∧ x.f = 0 := by simpa [nz] using Hx
      have ha : x.a ≠ 0 := by
        intro h
        apply hs.1.1
        exact (hxvec 0 0 0 (by simpa using e) (by simpa using f)).trans (by rw [h, vec_zero])
      obtain ⟨k,hk⟩ := hs.2.2.2.2.2
      have yb : y.b = 0 := by simpa [D, sm, f] using congrArg V.f hk
      have yc : y.c = 0 := by simpa [D, sm, e] using congrArg V.e hk
      have Hy : nz y.e y.f := by
        by_contra hn
        obtain ⟨ye,yf⟩ : y.e = 0 ∧ y.f = 0 := by simpa [nz] using hn
        apply hs.1.2 (y.a / x.a)
        apply veq <;> simp [sm, xt, xb, xc, xd, yt, yd, yb, yc, e, f, ye, yf, ha]
      exact ⟨y.e,y.f,x.a,0,y.a,1,0,Hy,hxvec _ _ _ (by simpa using e) (by simpa using f),
        hyvec _ _ _ _ (by simp) (by simp) (by simp [yb]) (by simp [yc])⟩
  obtain ⟨m,n,a,r,A,h,l,Hm,rfl,rfl⟩ := H
  have Hal : a*l = 0 := by
    have E₁ := E.2.2.2.2.2.2.1
    have E₂ := E.2.2.2.2.2.2.2
    apply pairMulZero Hm
    · simp only [vec, zero_mul, sub_zero, zero_add, zero_sub] at E₁
      linear_combination -E₁
    · simp only [vec, zero_mul, sub_zero, zero_add] at E₂
      linear_combination -E₂
  exact ⟨m,n,a,r,A,h,l,Hm,rfl,rfl,(frame_vec Hm Hal).mp hs.1,Hal⟩

private theorem in_line (x : V) : x ∈ line x :=
  ⟨1, by apply veq <;> simp [sm]⟩

private theorem left_plane (x y : V) : x ∈ plane x y :=
  ⟨1,0,by apply veq <;> simp [lin]⟩

private theorem right_plane (x y : V) : y ∈ plane x y :=
  ⟨0,1,by apply veq <;> simp [lin]⟩

private theorem plane_le {x y X Y : V} (hx : x ∈ plane X Y)
    (hy : y ∈ plane X Y) : plane x y ⊆ plane X Y := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  rintro z ⟨s,t,rfl⟩
  exact ⟨s*a+t*c,s*b+t*d,by apply veq <;> simp [lin] <;> ring⟩

private theorem line_scaled (x : V) {k : ℂ} (hk : k ≠ 0) :
    line (sm k x) = line x := by
  ext z
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s*k,by apply veq <;> simp [sm] <;> ring⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s/k,by apply veq <;> simp [sm, ← mul_assoc, div_mul_cancel₀ _ hk]⟩

private theorem D_lin (s t : ℂ) (x y : V) :
    D (lin s t x y) = lin s t (D x) (D y) := exceptional.1.1 s t x y

private theorem D_sm (s : ℂ) (x : V) : D (sm s x) = sm s (D x) := by
  apply veq <;> simp [D,sm] <;> ring

private theorem sm_eq_zero {s : ℂ} (hs : s ≠ 0) {x : V} (h : sm s x = zeroV) :
    x = zeroV := by
  apply veq
  all_goals
    first
    | simpa [sm,zeroV,hs] using congrArg V.t h
    | simpa [sm,zeroV,hs] using congrArg V.a h
    | simpa [sm,zeroV,hs] using congrArg V.b h
    | simpa [sm,zeroV,hs] using congrArg V.c h
    | simpa [sm,zeroV,hs] using congrArg V.d h
    | simpa [sm,zeroV,hs] using congrArg V.e h
    | simpa [sm,zeroV,hs] using congrArg V.f h

private theorem ann_vec {m n a r l A R K : ℂ} (h : a*K = A*l) :
    annihilate (vec m n a r l) (vec m n A R K) := by
  simp only [annihilate, vec]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    first | (ring; done) | linear_combination m*h | linear_combination -m*h |
      linear_combination n*h | linear_combination -n*h

private theorem stable_iff (L P : Set V) : stableFlag L P ↔ fibre L P := by
  constructor
  · rintro ⟨⟨x,y,hf,rfl,rfl⟩, ha, hl, hp⟩
    have hxy := ha x (left_plane x y) y (right_plane x y)
    have hxx : sqZero x := by
      simpa [sqZero, pow_two] using (ha x (left_plane x y) x (left_plane x y)).1
    have hyy : sqZero y := by
      simpa [sqZero, pow_two] using (ha y (right_plane x y) y (right_plane x y)).1
    obtain ⟨k,hk⟩ := hl x (in_line x)
    have nil (z : V) := exceptional.2.1 z
    have hx : D x = zeroV := by
      by_cases hk0 : k = 0
      · rw [hk,hk0]
        apply veq <;> simp [sm, zeroV]
      · have hk₂ : D (D x) = sm k (D x) := (congrArg D hk).trans (D_sm k x)
        have hk₃ : zeroV = sm k (D (D x)) :=
          (nil x).symm.trans ((congrArg D hk₂).trans (D_sm k (D x)))
        have h₁ := sm_eq_zero hk0 hk₃.symm
        exact sm_eq_zero hk0 (hk₂.symm.trans h₁)
    obtain ⟨s,t,hy⟩ := hp y (right_plane x y)
    have h₂ : D (D y) = sm t (D y) := by
      conv_lhs => rw [hy, D_lin, hx]
      apply veq <;> simp [lin, sm, zeroV]
    refine ⟨x,y,⟨hf,hxx,hyy,hxy,hx,?_⟩,rfl,rfl⟩
    by_cases ht : t = 0
    · exact ⟨s, by rw [hy,ht]; apply veq <;> simp [lin,sm]⟩
    · refine ⟨0, ?_⟩
      have h₃ : zeroV = sm t (D (D y)) :=
        (nil y).symm.trans ((congrArg D h₂).trans (D_sm t (D y)))
      rw [sm_eq_zero ht (h₂.symm.trans (sm_eq_zero ht h₃.symm))]
      apply veq <;> simp [zeroV, sm]
  · rintro ⟨x,y,hs,rfl,rfl⟩
    obtain ⟨m,n,a,r,A,h,l,_,rfl,rfl,_,Hal⟩ := normal hs
    refine ⟨⟨_,_,hs.1,rfl,rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨s,t,rfl⟩ _ ⟨S,T,rfl⟩
      simp only [lin_vec, mul_zero, zero_add]
      apply ann_vec
      linear_combination (s*T-S*t)*Hal
    · rintro _ ⟨s,rfl⟩
      exact ⟨0,by apply veq <;> simp [D,sm,vec]⟩
    · rintro _ ⟨s,t,rfl⟩
      obtain ⟨k,hk⟩ := hs.2.2.2.2.2
      refine ⟨t*k,0,?_⟩
      rw [D_lin, hs.2.2.2.2.1, hk]
      apply veq <;> simp [lin,sm,zeroV] <;> ring

private theorem in_atlas_plane {m n b l : ℂ} {z : V} :
    z ∈ plane (vec m n 0 1 0) (vec m n b 0 l) ↔
      ∃ s t : ℂ, z = vec m n (t*b) s (t*l) := by
  simp [plane, lin_vec]

private theorem lower_mem {m n a r A h l : ℂ}
    (hi : nz (a*h-r*A) (r*l)) (ha : a*l = 0) :
    vec m n 0 1 0 ∈ plane (vec m n a r 0) (vec m n A h l) := by
  by_cases ea : a = 0
  · have hr : r ≠ 0 := by
      intro er
      simp [nz, ea, er] at hi
    refine ⟨1/r,0,?_⟩
    rw [lin_vec]
    simp [ea, hr]
  · have hl := (mul_eq_zero.mp ha).resolve_left ea
    have hd : a*h-r*A ≠ 0 := by simpa [nz, hl] using hi
    refine ⟨-A / (a*h-r*A), a / (a*h-r*A), ?_⟩
    rw [lin_vec]
    have e₁ : -A / (a*h-r*A)*a + a / (a*h-r*A)*A = 0 := by
      field_simp
      ring
    have e₂ : -A / (a*h-r*A)*r + a / (a*h-r*A)*h = 1 := by
      calc
        _ = (a*h-r*A)/(a*h-r*A) := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
          congr 1
          ring
        _ = 1 := div_self hd
    simp [e₁,e₂,hl]

private theorem plane_chart {m n a r A h l : ℂ}
    (hi : nz (a*h-r*A) (r*l)) (ha : a*l = 0) (hb : nz A l) :
    plane (vec m n a r 0) (vec m n A h l) =
      plane (vec m n 0 1 0) (vec m n A 0 l) := by
  apply Set.Subset.antisymm
  · apply plane_le
    · apply in_atlas_plane.mpr
      by_cases ea : a = 0
      · exact ⟨r,0,by simp [ea]⟩
      · have hl := (mul_eq_zero.mp ha).resolve_left ea
        have hA : A ≠ 0 := by simpa [nz,hl] using hb
        exact ⟨r,a/A,by simp [hA,hl]⟩
    · exact in_atlas_plane.mpr ⟨h,1,by simp⟩
  · have H := lower_mem (m := m) (n := n) hi ha
    apply plane_le H
    exact plane_le H (right_plane _ _) ⟨-h,1,by rw [lin_vec]; simp⟩

private theorem plane_flat {m n a r A h b : ℂ}
    (hi : nz (a*h-r*A) (r*0)) (hb : b ≠ 0) :
    plane (vec m n a r 0) (vec m n A h 0) =
      plane (vec m n 0 1 0) (vec m n b 0 0) := by
  apply Set.Subset.antisymm
  · apply plane_le
    · exact in_atlas_plane.mpr ⟨r,a/b,by simp [hb]⟩
    · exact in_atlas_plane.mpr ⟨h,A/b,by simp [hb]⟩
  · have H := lower_mem (m := m) (n := n) hi (mul_zero a)
    apply plane_le H
    by_cases ea : a = 0
    · have hA : A ≠ 0 := by
        intro e
        simp [nz,ea,e] at hi
      exact plane_le H (right_plane _ _)
        ⟨-(b/A*h), b/A, by rw [lin_vec]; simp [hA]⟩
    · exact plane_le H (left_plane _ _)
        ⟨-(b/a*r), b/a, by rw [lin_vec]; simp [ea]⟩

private theorem springer_vec {m n a r A h l : ℂ}
    (hm : nz m n) (ha : a*l = 0) (hi : nz (a*h-r*A) (r*l)) :
    springer (vec m n a r 0) (vec m n A h l) := by
  refine ⟨(frame_vec hm ha).mpr hi, ?_, ?_, ?_, ?_, ?_⟩
  · simp [sqZero,vec]
  · simp [sqZero,vec]
    ring
  · exact ann_vec (ha.trans (mul_zero A).symm)
  · apply veq <;> simp [D,vec,zeroV]
  · by_cases hl : l = 0
    · exact ⟨0,by apply veq <;> simp [D,vec,sm,hl]⟩
    · have ea := (mul_eq_zero.mp ha).resolve_right hl
      have hr : r ≠ 0 := by
        intro er
        simp [nz,ea,er] at hi
      refine ⟨l/r, ?_⟩
      rw [sm_vec,ea, mul_zero, div_mul_cancel₀ _ hr]
      apply veq <;> simp [D,vec]

private theorem atlas_lift {m n a r b l : ℂ} (H : atlas m n a r b l) (s t : ℂ)
    (hi : nz (a*s-r*(t*b)) (r*(t*l))) :
    springer (vec m n a r 0) (vec m n (t*b) s (t*l)) ∧
      (line (vec m n a r 0), plane (vec m n a r 0) (vec m n (t*b) s (t*l))) =
        flag m n a r b l := by
  have ha : a*(t*l) = 0 := by rcases H.2.2.2 with e | e <;> simp [e]
  refine ⟨springer_vec H.1 ha hi,Prod.ext rfl ?_⟩
  change _ = plane (vec m n 0 1 0) (vec m n b 0 l)
  by_cases hl : l = 0
  · have hb : b ≠ 0 := by simpa [nz,hl] using H.2.2.1
    simp only [hl, mul_zero] at hi ⊢
    exact plane_flat (by simpa using hi) hb
  · have ea := H.2.2.2.resolve_left hl
    have ht : t ≠ 0 := by
      intro e
      simp [nz,ea,e] at hi
    rw [plane_chart hi ha (Or.inr (mul_ne_zero ht hl))]
    apply Set.Subset.antisymm
    · apply plane_le (left_plane _ _)
      exact in_atlas_plane.mpr ⟨0,t,rfl⟩
    · apply plane_le (left_plane _ _)
      exact in_atlas_plane.mpr ⟨0,t⁻¹,by simp [ht]⟩

private theorem lift_params {m n a r b l : ℂ} (H : atlas m n a r b l) :
    ∃ s t : ℂ, nz (a*s-r*(t*b)) (r*(t*l)) := by
  by_cases ea : a = 0
  · have hr : r ≠ 0 := by simpa [nz,ea] using H.2.1
    exact ⟨0,1,by simpa [nz,ea,hr] using H.2.2.1⟩
  · exact ⟨1,0,by simp [nz,ea]⟩

private theorem atlas_iff (L P : Set V) : fibre L P ↔
    ∃ m n a r b l, atlas m n a r b l ∧ (L,P) = flag m n a r b l := by
  constructor
  · rintro ⟨x,y,hs,rfl,rfl⟩
    obtain ⟨m,n,a,r,A,h,l,Hm,rfl,rfl,hi,ha⟩ := normal hs
    have Har : nz a r := by
      by_contra H
      obtain ⟨ea,er⟩ : a = 0 ∧ r = 0 := by simpa [nz] using H
      simp [nz,ea,er] at hi
    by_cases hb : nz A l
    · exact ⟨m,n,a,r,A,l,⟨Hm,Har,hb,(mul_eq_zero.mp ha).symm⟩,
        Prod.ext rfl (plane_chart hi ha hb)⟩
    · obtain ⟨eA,el⟩ : A = 0 ∧ l = 0 := by simpa [nz] using hb
      subst l
      exact ⟨m,n,a,r,1,0,⟨Hm,Har,Or.inl one_ne_zero,Or.inl rfl⟩,
        Prod.ext rfl (plane_flat hi one_ne_zero)⟩
  · rintro ⟨m,n,a,r,b,l,H,hp⟩
    obtain ⟨s,t,hi⟩ := lift_params H
    obtain ⟨hs,he⟩ := atlas_lift H s t hi
    have e := hp.trans he.symm
    exact ⟨_,_,hs,congrArg Prod.fst e,congrArg Prod.snd e⟩

private theorem scale_base (z m n a r l : ℂ) :
    vec (z*m) (z*n) a r l = vec m n a (r*z) (l*z) := by
  apply veq <;> simp [vec] <;> ring

private theorem plane_scale {x y : V} {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) :
    plane (sm s x) (sm t y) = plane x y := by
  ext z
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨a*s,b*t,by apply veq <;> simp [lin,sm] <;> ring⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a/s,b/t,by apply veq <;> simp [lin,sm, ← mul_assoc, div_mul_cancel₀ _ hs,
      div_mul_cancel₀ _ ht]⟩

private theorem same_flag {m n a r b l M N A R B K : ℂ}
    (H : atlas m n a r b l) (H' : atlas M N A R B K) :
    flag m n a r b l = flag M N A R B K ↔ transition m n a r b l M N A R B K := by
  constructor
  · intro E
    have ep := (congrArg Prod.snd E).symm
    have el := (congrArg Prod.fst E).symm
    have hp := left_plane (vec M N 0 1 0) (vec M N B 0 K)
    change vec M N 0 1 0 ∈ (flag M N A R B K).2 at hp
    rw [ep] at hp
    obtain ⟨z,t,hz⟩ := in_atlas_plane.mp hp
    have hm : M = z*m := by simpa [vec] using congrArg V.e hz
    have hn : N = z*n := by simpa [vec] using congrArg V.f hz
    have hz0 : z ≠ 0 := by
      intro e
      simpa [nz,hm,hn,e] using H'.1
    refine ⟨z,hz0,hm,hn,?_,?_⟩
    · have hL := in_line (vec M N A R 0)
      change vec M N A R 0 ∈ (flag M N A R B K).1 at hL
      rw [el] at hL
      obtain ⟨s,hs⟩ := hL
      rw [hm, hn, scale_base, sm_vec] at hs
      obtain ⟨ha,hr,_⟩ := vec_inj H.1 hs
      refine ⟨s,?_ ,ha,hr⟩
      intro e
      have ea : A = 0 := by simpa [e] using ha
      have er : R = 0 := by simpa [e,hz0] using hr
      simpa [nz,ea,er] using H'.2.1
    · have hp' := right_plane (vec M N 0 1 0) (vec M N B 0 K)
      change vec M N B 0 K ∈ (flag M N A R B K).2 at hp'
      rw [ep] at hp'
      obtain ⟨j,s,hs⟩ := in_atlas_plane.mp hp'
      rw [hm, hn, scale_base] at hs
      obtain ⟨hb,_,hk⟩ := vec_inj H.1 hs
      refine ⟨s,?_ ,hb,hk⟩
      intro e
      have eb : B = 0 := by simpa [e] using hb
      have ek : K = 0 := by simpa [e,hz0] using hk
      simpa [nz,eb,ek] using H'.2.2.1
  · rintro ⟨z,hz,rfl,rfl,⟨s,hs,hA,hR⟩,⟨t,ht,hB,hK⟩⟩
    symm
    apply Prod.ext
    · change line (vec (z*m) (z*n) A R 0) = line (vec m n a r 0)
      have e : sm s (vec m n a r 0) = vec m n (s*a) (s*r) 0 := by
        simp only [sm_vec, mul_zero]
      rw [scale_base,hA,hR,zero_mul, ← e]
      exact line_scaled _ hs
    · change plane (vec (z*m) (z*n) 0 1 0) (vec (z*m) (z*n) B 0 K) = _
      rw [scale_base,scale_base,hB,hK]
      simpa [flag,sm_vec] using (plane_scale (x := vec m n 0 1 0) (y := vec m n b 0 l) hz ht)

private theorem loci {m n a r b l : ℂ} (H : atlas m n a r b l) :
    (killed (flag m n a r b l).2 ↔ l = 0) ∧
    (lowerLine (flag m n a r b l).1 ↔ a = 0) := by
  constructor
  · constructor
    · intro h
      have e := h _ (right_plane (vec m n 0 1 0) (vec m n b 0 l))
      apply pairMulZero H.1
      · simpa [D,vec,zeroV] using congrArg V.e e
      · simpa [D,vec,zeroV] using congrArg V.f e
    · intro h z hz
      obtain ⟨s,t,rfl⟩ := in_atlas_plane.mp hz
      apply veq <;> simp [D,vec,zeroV,h]
  · constructor
    · intro h
      exact h _ (in_line (vec m n a r 0))
    · rintro h z ⟨s,rfl⟩
      simp [sm,vec,h]

private theorem common (L P : Set V) :
    stableFlag L P ∧ killed P ∧ lowerLine L ↔
      ∃ m n, nz m n ∧ (L,P) = flag m n 0 1 1 0 := by
  constructor
  · rintro ⟨hq,hk,hl⟩
    obtain ⟨m,n,a,r,b,l,H,E⟩ := (atlas_iff L P).mp ((stable_iff L P).mp hq)
    have h₁ : l = 0 := (loci H).1.mp (congrArg Prod.snd E ▸ hk)
    have h₂ : a = 0 := (loci H).2.mp (congrArg Prod.fst E ▸ hl)
    subst l
    subst a
    have hr : r ≠ 0 := by simpa [nz] using H.2.1
    have hb : b ≠ 0 := by simpa [nz] using H.2.2.1
    refine ⟨m,n,H.1,E.trans ((same_flag H ⟨H.1,Or.inr one_ne_zero,Or.inl one_ne_zero,
      Or.inl rfl⟩).mpr ?_)⟩
    refine ⟨1,one_ne_zero,by simp,by simp,⟨r⁻¹,inv_ne_zero hr,by simp,by simp [hr]⟩,
      ⟨b⁻¹,inv_ne_zero hb,by simp [hb],by simp⟩⟩
  · rintro ⟨m,n,Hm,E⟩
    have H : atlas m n 0 1 1 0 :=
      ⟨Hm,Or.inr one_ne_zero,Or.inl one_ne_zero,Or.inl rfl⟩
    refine ⟨(stable_iff L P).mpr ((atlas_iff L P).mpr ⟨m,n,0,1,1,0,H,E⟩),
      ?_, ?_⟩
    · rw [show P = (flag m n 0 1 1 0).2 from congrArg Prod.snd E]
      exact (loci H).1.mpr rfl
    · rw [show L = (flag m n 0 1 1 0).1 from congrArg Prod.fst E]
      exact (loci H).2.mpr rfl

private def chooseV (j : Bool) (x y : V) : V := if j then x else y
private def lower (i : Bool) (x : V) : ℂ := if i then x.e else x.f
private def upper (i : Bool) (x : V) : ℂ := if i then x.c else -x.b

private theorem choose_tends {X Y : ℕ → V} {x y : V} (hx : tends X x) (hy : tends Y y)
    (j : Bool) : tends (fun n => chooseV j (X n) (Y n)) (chooseV j x y) := by
  cases j <;> assumption

private theorem lower_tends {X : ℕ → V} {x : V} (h : tends X x) (i : Bool) :
    Tendsto (fun n => lower i (X n)) atTop (𝓝 (lower i x)) := by
  cases i
  · exact h.2.2.2.2.2.2
  · exact h.2.2.2.2.2.1

private theorem upper_tends {X : ℕ → V} {x : V} (h : tends X x) (i : Bool) :
    Tendsto (fun n => upper i (X n)) atTop (𝓝 (upper i x)) := by
  cases i
  · exact h.2.2.1.neg
  · exact h.2.2.2.1

private theorem encode {x y : V} (hs : springer x y) (i j k : Bool)
    (hp : lower i (chooseV j x y) ≠ 0)
    (hq : nz (chooseV k x y).a (upper i (chooseV k x y))) :
    let m := (chooseV j x y).e
    let n := (chooseV j x y).f
    let p := lower i (chooseV j x y)
    let a := x.a*p
    let r := lower i x
    let b := (chooseV k x y).a*p
    let l := upper i (chooseV k x y)
    atlas m n a r b l ∧ (line x,plane x y) = flag m n a r b l := by
  obtain ⟨m,n,a,r,A,h,l,Hm,rfl,rfl,Hi,Ha⟩ := normal hs
  let z := if j then r else h
  let d := if i then m else n
  let b := if k then a else A
  let L := if k then 0 else l
  have Hm' : (chooseV j (vec m n a r 0) (vec m n A h l)).e = z*m := by
    cases j <;> rfl
  have Hn' : (chooseV j (vec m n a r 0) (vec m n A h l)).f = z*n := by
    cases j <;> rfl
  have Hp' : lower i (chooseV j (vec m n a r 0) (vec m n A h l)) = z*d := by
    cases j <;> cases i <;> rfl
  have Hr' : lower i (vec m n a r 0) = r*d := by cases i <;> rfl
  have Hb' : (chooseV k (vec m n a r 0) (vec m n A h l)).a = b := by cases k <;> rfl
  have Hl' : upper i (chooseV k (vec m n a r 0) (vec m n A h l)) = L*d := by
    cases k <;> cases i <;> simp [upper,chooseV,vec,L,d]
  rw [Hp'] at hp
  rw [Hb',Hl'] at hq
  have hz := (mul_ne_zero_iff.mp hp).1
  have hd := (mul_ne_zero_iff.mp hp).2
  have Hb : nz b L := by simpa [nz,hd] using hq
  have Har : nz a r := by
    by_contra H
    obtain ⟨ea,er⟩ : a = 0 ∧ r = 0 := by simpa [nz] using H
    simp [nz,ea,er] at Hi
  have hbr : L = 0 ∨ a = 0 := by
    cases k
    · exact (mul_eq_zero.mp Ha).symm
    · exact Or.inl rfl
  have H : atlas m n a r b L := ⟨Hm,Har,Hb,hbr⟩
  have H' : atlas (z*m) (z*n) (a*(z*d)) (r*d) (b*(z*d)) (L*d) :=
    ⟨by simpa [nz,hz] using Hm, by simpa [nz,hp,hd] using Har,
      by simpa [nz,hp,hd] using Hb,
      hbr.elim (fun e => Or.inl (by rw [e,zero_mul])) (fun e => Or.inr (by rw [e,zero_mul]))⟩
  have hP : plane (vec m n a r 0) (vec m n A h l) = (flag m n a r b L).2 := by
    cases k
    · exact plane_chart Hi Ha Hb
    · have ea : a ≠ 0 := by simpa [nz,b,L] using Hb
      have hl := (mul_eq_zero.mp Ha).resolve_left ea
      subst l
      exact plane_flat Hi ea
  dsimp only
  rw [Hm',Hn',Hp',Hr',Hb',Hl']
  refine ⟨H', (Prod.ext (by rfl) hP).trans ((same_flag H H').mpr ?_)⟩
  exact ⟨z,hz,rfl,rfl,⟨z*d,hp,by ring,by ring⟩,⟨z*d,hp,by ring,by ring⟩⟩

private theorem nz_eventually {F G : ℕ → ℂ} {f g : ℂ}
    (hf : Tendsto F atTop (𝓝 f)) (hg : Tendsto G atTop (𝓝 g)) (h : nz f g) :
    ∀ᶠ n in atTop, nz (F n) (G n) := by
  rcases h with h | h
  · exact (hf.eventually_ne h).mono (fun _ e => Or.inl e)
  · exact (hg.eventually_ne h).mono (fun _ e => Or.inr e)

private theorem vec_tends {M N A R K : ℕ → ℂ} {m n a r l : ℂ}
    (hm : Tendsto M atTop (𝓝 m)) (hn : Tendsto N atTop (𝓝 n))
    (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (hl : Tendsto K atTop (𝓝 l)) :
    tends (fun i => vec (M i) (N i) (A i) (R i) (K i)) (vec m n a r l) :=
  ⟨tendsto_const_nhds,ha,hl.neg.mul hn,hl.mul hm,tendsto_const_nhds,hr.mul hm,hr.mul hn⟩

private theorem indices {x y : V} (hs : springer x y) :
    ∃ i j k, lower i (chooseV j x y) ≠ 0 ∧
      nz (chooseV k x y).a (upper i (chooseV k x y)) := by
  obtain ⟨m,n,a,r,A,h,l,Hm,rfl,rfl,Hi,Ha⟩ := normal hs
  have Hrh : nz r h := by
    by_contra e
    obtain ⟨er,eh⟩ : r = 0 ∧ h = 0 := by simpa [nz] using e
    simp [nz,er,eh] at Hi
  have HaA : a ≠ 0 ∨ nz A l := by
    by_contra e
    obtain ⟨ea,eA,el⟩ : a = 0 ∧ A = 0 ∧ l = 0 := by simpa [nz] using e
    simp [nz,ea,eA,el] at Hi
  obtain ⟨i,hi⟩ : ∃ i : Bool, (if i then m else n) ≠ 0 := by
    rcases Hm with e | e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  obtain ⟨j,hj⟩ : ∃ j : Bool, (if j then r else h) ≠ 0 := by
    rcases Hrh with e | e
    · exact ⟨true,e⟩
    · exact ⟨false,e⟩
  have H : lower i (chooseV j (vec m n a r 0) (vec m n A h l)) ≠ 0 := by
    cases i <;> cases j <;> exact mul_ne_zero hj hi
  rcases HaA with e | e
  · exact ⟨i,j,true,H,Or.inl e⟩
  · refine ⟨i,j,false,H,?_⟩
    rcases e with e | e
    · exact Or.inl e
    · apply Or.inr
      cases i
      · simpa [chooseV,upper,vec] using mul_ne_zero e hi
      · exact mul_ne_zero e hi

private theorem topology (U : Set (Set V × Set V)) : frameOpen U ↔ atlasOpen U := by
  constructor
  · intro H m n a r b l HA HU M N A R B K hm hn ha hr hb hk hAt
    obtain ⟨s,t,hi⟩ := lift_params HA
    obtain ⟨hs,he⟩ := atlas_lift HA s t hi
    have hh := nz_eventually ((ha.mul tendsto_const_nhds).sub
      (hr.mul (tendsto_const_nhds.mul hb))) (hr.mul (tendsto_const_nhds.mul hk)) hi
    have hLift := hAt.and hh
    have hup := H _ _ hs (he ▸ HU) _ _
      (vec_tends hm hn ha hr tendsto_const_nhds)
      (vec_tends hm hn (tendsto_const_nhds.mul hb) tendsto_const_nhds
        (tendsto_const_nhds.mul hk))
      (hLift.mono (fun _ h => (atlas_lift h.1 s t h.2).1))
    filter_upwards [hLift,hup] with i h h'
    exact (atlas_lift h.1 s t h.2).2 ▸ h'
  · intro H x y hs hU X Y hx hy hAt
    obtain ⟨i,j,k,hp,hq⟩ := indices hs
    have hj := choose_tends hx hy j
    have hk := choose_tends hx hy k
    have hpl := lower_tends hj i
    have hku := upper_tends hk i
    have hh := (hpl.eventually_ne hp).and
      (nz_eventually hk.2.1 hku hq)
    have e := encode hs i j k hp hq
    have hLift := hAt.and hh
    have hup := H _ _ _ _ _ _ e.1 (e.2 ▸ hU) _ _ _ _ _ _
      hj.2.2.2.2.2.1 hj.2.2.2.2.2.2 (hx.2.1.mul hpl) (lower_tends hx i)
      (hk.2.1.mul hpl) hku
      (hLift.mono (fun _ h => (encode h.1 i j k h.2.1 h.2.2).1))
    filter_upwards [hLift,hup] with n h h'
    exact (encode h.1 i j k h.2.1 h.2.2).2.symm ▸ h'

private theorem span3_le {a b c : Poly} {I : Ideal Poly}
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) :
    Ideal.span ({a,b,c} : Set Poly) ≤ I := by
  rw [Ideal.span_le]
  intro x hx
  rcases (show x = a ∨ x = b ∨ x = c by simpa using hx) with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem mem_span3 {p a b c : Poly} (hp : p ∈ Ideal.span ({a,b,c} : Set Poly)) :
    ∃ A B C : Poly, p = A*a+B*b+C*c := by
  rw [Ideal.mem_span_insert] at hp
  obtain ⟨A,z,hz,rfl⟩ := hp
  rw [Ideal.mem_span_insert] at hz
  obtain ⟨B,w,hw,rfl⟩ := hz
  rw [Ideal.mem_span_singleton] at hw
  obtain ⟨C,rfl⟩ := hw
  exact ⟨A,B,C,by ring⟩

private theorem total_in {I : Ideal Poly} (h₀ : base^2 ∈ I)
    (hu : u^2-base*u ∈ I) (hv : v^2-base*v ∈ I) (hx : u*v ∈ I) :
    totalIdeal ≤ I := by
  rw [totalIdeal, Ideal.span_le]
  intro x h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl <;> assumption

private theorem mem_gen {I : Ideal Poly} {x y : Poly} (h : x ∈ I) :
    x^2-y*x ∈ I := by
  have e : x^2-y*x = (x-y)*x := by ring
  rw [e]
  exact I.mul_mem_left _ h

private theorem total_le_A : totalIdeal ≤ surfaceA := by
  have hv : v ∈ surfaceA := Ideal.subset_span (by simp)
  exact total_in (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    (mem_gen hv) (surfaceA.mul_mem_left _ hv)

private theorem total_le_B : totalIdeal ≤ surfaceB := by
  have hu : u ∈ surfaceB := Ideal.subset_span (by simp)
  apply total_in (Ideal.subset_span (by simp)) (mem_gen hu) (Ideal.subset_span (by simp))
  exact (mul_comm v u) ▸ surfaceB.mul_mem_left v hu

private theorem A_le_section : surfaceA ≤ sectionIdeal :=
  span3_le (Ideal.subset_span (by simp))
    (mem_gen (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp))

private theorem B_le_section : surfaceB ≤ sectionIdeal :=
  span3_le (Ideal.subset_span (by simp))
    (mem_gen (Ideal.subset_span (by simp))) (Ideal.subset_span (by simp))

private noncomputable def qm : Poly →+* (Poly ⧸ totalIdeal) := Ideal.Quotient.mk totalIdeal

private noncomputable def evalAt (x y : Poly ⧸ totalIdeal) : Poly →+* (Poly ⧸ totalIdeal) :=
  MvPolynomial.eval₂Hom (qm.comp MvPolynomial.C) ![qm base,x,y]

private theorem eval_base (x y : Poly ⧸ totalIdeal) : evalAt x y base = qm base := by
  simp [evalAt,base,MvPolynomial.eval₂Hom_X']

private theorem eval_u (x y : Poly ⧸ totalIdeal) : evalAt x y u = x := by
  simp [evalAt,u,MvPolynomial.eval₂Hom_X']

private theorem eval_v (x y : Poly ⧸ totalIdeal) : evalAt x y v = y := by
  simp [evalAt,v,MvPolynomial.eval₂Hom_X']

private theorem quotient_rels :
    qm base ^ 2 = 0 ∧ qm u ^ 2 - qm base * qm u = 0 ∧
    qm v ^ 2 - qm base * qm v = 0 ∧ qm u * qm v = 0 := by
  simp only [← map_pow, ← map_mul, ← map_sub, qm, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp),
    Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩

private theorem eval_decomp (p : Poly) :
    let fA := evalAt (qm u) 0
    let fB := evalAt 0 (qm v)
    let f₀ := evalAt 0 0
    qm p = fA p + fB p - f₀ p ∧
      qm u * (fB p - f₀ p) = 0 ∧ qm v * (fA p - f₀ p) = 0 := by
  dsimp only
  have huv := quotient_rels.2.2.2
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [evalAt]
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨?_,?_,?_⟩
    · linear_combination hp.1 + hq.1
    · linear_combination hp.2.1 + hq.2.1
    · linear_combination hp.2.2 + hq.2.2
  | mul_X p i hp =>
    fin_cases i
    · change qm (p * base) = evalAt (qm u) 0 (p * base) + evalAt 0 (qm v) (p * base) -
        evalAt 0 0 (p * base) ∧ qm u * (evalAt 0 (qm v) (p * base) - evalAt 0 0 (p * base)) = 0 ∧
        qm v * (evalAt (qm u) 0 (p * base) - evalAt 0 0 (p * base)) = 0 
      simp only [map_mul, eval_base]
      refine ⟨?_,?_,?_⟩
      · linear_combination qm base * hp.1
      · linear_combination qm base * hp.2.1
      · linear_combination qm base * hp.2.2
    · change qm (p * u) = evalAt (qm u) 0 (p * u) + evalAt 0 (qm v) (p * u) -
        evalAt 0 0 (p * u) ∧ qm u * (evalAt 0 (qm v) (p * u) - evalAt 0 0 (p * u)) = 0 ∧
        qm v * (evalAt (qm u) 0 (p * u) - evalAt 0 0 (p * u)) = 0
      simp only [map_mul, eval_u, mul_zero, sub_zero, add_zero, sub_self]
      refine ⟨?_,by simp,?_⟩
      · linear_combination qm u * hp.1 + hp.2.1
      · linear_combination evalAt (qm u) 0 p * huv
    · change qm (p * v) = evalAt (qm u) 0 (p * v) + evalAt 0 (qm v) (p * v) -
        evalAt 0 0 (p * v) ∧ qm u * (evalAt 0 (qm v) (p * v) - evalAt 0 0 (p * v)) = 0 ∧
        qm v * (evalAt (qm u) 0 (p * v) - evalAt 0 0 (p * v)) = 0
      simp only [map_mul, eval_v, mul_zero, sub_zero, zero_add, sub_self]
      refine ⟨?_,?_,by simp⟩
      · linear_combination qm v * hp.1 + hp.2.2
      · linear_combination evalAt 0 (qm v) p * huv

private theorem intersection_mem {p : Poly} (ha : p ∈ surfaceA) (hb : p ∈ surfaceB) :
    qm p = 0 := by
  obtain ⟨h₀,hu,hv,_⟩ := quotient_rels
  have ka : surfaceA ≤ RingHom.ker (evalAt (qm u) 0) := by
    apply span3_le <;> rw [RingHom.mem_ker]
    · simpa [eval_base] using h₀
    · simpa [eval_u,eval_base] using hu
    · exact eval_v _ _
  have kb : surfaceB ≤ RingHom.ker (evalAt 0 (qm v)) := by
    apply span3_le <;> rw [RingHom.mem_ker]
    · simpa [eval_base] using h₀
    · simpa [eval_v,eval_base] using hv
    · exact eval_u _ _
  have k₀ : sectionIdeal ≤ RingHom.ker (evalAt 0 0) := by
    apply span3_le <;> rw [RingHom.mem_ker]
    · simpa [eval_base] using h₀
    · exact eval_u _ _
    · exact eval_v _ _
  have h := (eval_decomp p).1
  rwa [RingHom.mem_ker.mp (ka ha), RingHom.mem_ker.mp (kb hb),
    RingHom.mem_ker.mp (k₀ (A_le_section ha)), add_zero, sub_zero] at h

private theorem gluing_thm : gluing := by
  let g : Poly →+* (Poly ⧸ surfaceA) × (Poly ⧸ surfaceB) :=
    (Ideal.Quotient.mk surfaceA).prod (Ideal.Quotient.mk surfaceB)
  have hg (x : Poly) (hx : x ∈ totalIdeal) : g x = 0 :=
    Prod.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (total_le_A hx))
      (Ideal.Quotient.eq_zero_iff_mem.mpr (total_le_B hx))
  let f := Ideal.Quotient.lift totalIdeal g hg
  have hf (p : Poly) :
      f (qm p) = (Ideal.Quotient.mk surfaceA p, Ideal.Quotient.mk surfaceB p) := rfl
  refine ⟨f,hf,?_,?_⟩
  · apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hz : f (qm p) = 0 := RingHom.mem_ker.mp hx
    rw [hf] at hz
    exact Ideal.mem_bot.mpr (intersection_mem
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hz))
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.snd hz)))
  · intro p q
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
      change f (qm r) = _ at hx
      rw [hf] at hx
      exact (Ideal.Quotient.eq.mpr (A_le_section (Ideal.Quotient.eq.mp
        (congrArg Prod.fst hx)))).symm.trans
        (Ideal.Quotient.eq.mpr (B_le_section (Ideal.Quotient.eq.mp (congrArg Prod.snd hx))))
    · intro hpq
      obtain ⟨A,B,C,h⟩ := mem_span3 (Ideal.Quotient.eq.mp hpq)
      refine ⟨qm (p-C*v),?_⟩
      rw [hf]
      apply Prod.ext
      · change Ideal.Quotient.mk surfaceA (p-C*v) = Ideal.Quotient.mk surfaceA p
        rw [Ideal.Quotient.eq]
        have e : (p-C*v)-p = (-C)*v := by ring
        rw [e]
        exact surfaceA.mul_mem_left _ (Ideal.subset_span (by simp))
      · change Ideal.Quotient.mk surfaceB (p-C*v) = Ideal.Quotient.mk surfaceB q
        rw [Ideal.Quotient.eq]
        have e : (p-C*v)-q = A*base^2+B*u := by linear_combination h
        rw [e]
        exact surfaceB.add_mem (surfaceB.mul_mem_left _ (Ideal.subset_span (by simp)))
          (surfaceB.mul_mem_left _ (Ideal.subset_span (by simp)))

end OMA.Mo446398

theorem OMA.solution : type_of% @OMA.S_mo_446398.main :=
  ⟨OMA.Mo446398.exceptional,
   OMA.Mo446398.stable_iff,
   fun L P => (OMA.Mo446398.stable_iff L P).trans (OMA.Mo446398.atlas_iff L P),
   fun _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 => OMA.Mo446398.same_flag h1 h2,
   fun _ _ _ _ _ _ h => OMA.Mo446398.loci h,
   OMA.Mo446398.common,
   OMA.Mo446398.topology,
   OMA.Mo446398.gluing_thm⟩

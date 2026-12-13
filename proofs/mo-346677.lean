import OMAStatements.S_mo_346677
open OMA.S_mo_346677 Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Geo
abbrev D := ℂ →L[ℝ] ℂ
abbrev a := complexLinearPart
abbrev b := complexAntilinearPart
def m (d : D) := b d / a d
def K (r : ℝ) := (1+r)/(1-r)
def P (l : ℝ) := (l-1)/(l+1)
lemma pn {l : ℝ} (h : 1 ≤ l) : 0 ≤ P l := div_nonneg (by linarith) (by linarith)
lemma pl {l : ℝ} (h : 1 ≤ l) : P l < 1 := by
  unfold P
  rw [div_lt_iff₀ (by linarith : 0 < l+1)]
  linarith
lemma kp {l : ℝ} (h : 1 ≤ l) : K (P l) = l := by
  unfold K P
  have := show 0 < l+1 by linarith
  field_simp
  ring
lemma pk {r : ℝ} (h : r < 1) : P (K r) = r := by
  unfold P K
  have := show 0 < 1-r by linarith
  field_simp
  ring
lemma kl {r : ℝ} (h : r < 1) (hr : 0 ≤ r) : 1 ≤ K r := by
  unfold K
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  linarith
lemma pm {l k : ℝ} (hl : 1 ≤ l) (hk : 1 ≤ k) :
    P (l*k) = (P l + P k)/(1+P l*P k) := by
  have := pn hl
  have := pn hk
  rw [eq_div_iff (by positivity : 1+P l*P k ≠ 0)]
  have l' : 0 < l := by linarith
  have k' : 0 < k := by linarith
  unfold P
  field_simp
  ring
lemma pd {l k : ℝ} (hl : 1 ≤ l) (hk : l ≤ k) :
    P (k/l) = (P k - P l)/(1-P l*P k) := by
  have h := mul_lt_one_of_nonneg_of_lt_one_left (pn hl) (pl hl) (pl (hl.trans hk)).le
  rw [eq_div_iff (by linarith : 1-P l*P k ≠ 0)]
  have l' : 0 < l := by linarith
  have k' : 0 < k := by linarith
  unfold P
  field_simp
  ring
def T (u w : ℂ) := ‖w-u‖ / ‖1-w*conj u‖
lemma den {u w : ℂ} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    0 < 1-‖u‖*‖w‖ ∧ 1-‖u‖*‖w‖ ≤ ‖1-w*conj u‖ ∧
    ‖1-w*conj u‖ ≤ 1+‖u‖*‖w‖ := by
  refine ⟨sub_pos.mpr ?_, ?_, ?_⟩
  · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu hw.le
  · simpa [mul_comm] using norm_sub_norm_le (1 : ℂ) (w*conj u)
  · simpa [mul_comm] using norm_sub_le (1 : ℂ) (w*conj u)
lemma gap (u w : ℂ) :
    ‖1-w*conj u‖^2 - ‖w-u‖^2 = (1+‖u‖*‖w‖)^2 - (‖u‖+‖w‖)^2 := by
  have h : ‖1-w*conj u‖^2 - ‖w-u‖^2 = (1-‖u‖^2)*(1-‖w‖^2) := by
    simp [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul]
    ring
  rw [h]
  ring
lemma upper {u w : ℂ} (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    T u w ≤ (‖u‖+‖w‖)/(1+‖u‖*‖w‖) := by
  obtain ⟨h,i,j⟩ := den hu hw
  have p := h.trans_le i
  have q : 0 < 1+‖u‖*‖w‖ := by positivity
  unfold T
  rw [div_le_div_iff₀ p q]
  apply le_of_sq_le_sq _ (by positivity)
  have e : 0 ≤ (1+‖u‖*‖w‖)^2 - (‖u‖+‖w‖)^2 := by
    rw [sq_sub_sq]
    exact mul_nonneg (by positivity) (by nlinarith)
  rw [mul_pow,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le j 2) e,
    congrArg (fun x => x * (1+‖u‖*‖w‖)^2) (gap u w)]
lemma aligned {u w : ℂ} {l k : ℝ} (hl : 1 ≤ l) (hk : l ≤ k)
    (hu : ‖u‖ = P l) (hw : ‖w‖ = P k) :
    T u w = P (k/l) ↔ ‖w-u‖ = P k - P l := by
  obtain ⟨h,i,_⟩ := den (hu ▸ pl hl : ‖u‖ < 1) (hw ▸ pl (hl.trans hk) : ‖w‖ < 1)
  have e := gap u w
  rw [hu, hw] at h i e
  have g : ‖1-w*conj u‖^2 - ‖w-u‖^2 = (1-P l*P k)^2 - (P k-P l)^2 := by
    rw [e]; ring
  have p := h.trans_le i
  constructor
  · intro ht
    have hh := pl (show 1 ≤ k/l from (one_le_div (by linarith : 0 < l)).mpr hk)
    have nn := pn (show 1 ≤ k/l from (one_le_div (by linarith : 0 < l)).mpr hk)
    have v := pd hl hk
    have r := (div_eq_iff p.ne').mp ht
    have s := (div_eq_iff h.ne').mp v.symm
    rw [r,s,mul_pow,mul_pow] at g
    have eq : ‖1-w*conj u‖^2 = (1-P l*P k)^2 := by
      apply mul_left_cancel₀ (show 1-P (k/l)^2 ≠ 0 by nlinarith)
      linarith
    rw [r,s,show ‖1-w*conj u‖ = 1-P l*P k by nlinarith]
  · intro ht
    have d : ‖1-w*conj u‖ = 1-P l*P k := by rw [ht] at g; nlinarith
    unfold T
    rw [ht,d,pd hl hk]
lemma direction {u w : ℂ} (h : ‖w-u‖ = ‖w‖ - ‖u‖) :
    (‖w‖ : ℂ)*u = (‖u‖ : ℂ)*w := by
  have e := norm_add_eq_iff_real.mp (show ‖u+(w-u)‖ = ‖u‖ + ‖w-u‖ by
    rw [add_sub_cancel,h]; ring)
  rw [h,Complex.real_smul,Complex.real_smul,Complex.ofReal_sub] at e
  linear_combination e
def Good (d : D) := ‖b d‖ < ‖a d‖
lemma az {d : D} (h : Good d) : a d ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
lemma bm {d : D} (h : Good d) : b d = m d * a d := (div_mul_cancel₀ _ (az h)).symm
lemma ml {d : D} (h : Good d) : ‖m d‖ < 1 := by
  rw [m,norm_div,div_lt_one (norm_pos_iff.mpr (az h))]
  exact h
lemma act (d : D) (z : ℂ) : d z = a d*z + b d*conj z := by
  have e := congrArg d (Complex.re_add_im z).symm
  rw [show (z.re : ℂ) + z.im * Complex.I = z.re • (1 : ℂ) + z.im • Complex.I by
    simp [Complex.real_smul],map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul] at e
  rw [e,a,b,complexLinearPart,complexAntilinearPart]
  apply Complex.ext <;> simp <;> ring
lemma inj {d : D} (h : Good d) : Function.Injective d := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra hn
  rw [act,add_eq_zero_iff_eq_neg] at hz
  have e := congrArg norm hz
  simp only [norm_mul,norm_neg,Complex.norm_conj] at e
  exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)).ne e.symm
lemma parts (d f : D) :
    a (d.comp f) = a d*a f + b d*conj (b f) ∧
    b (d.comp f) = a d*b f + b d*conj (a f) := by
  unfold a b complexLinearPart complexAntilinearPart
  simp only [ContinuousLinearMap.comp_apply,act d (f 1),act d (f Complex.I)]
  unfold a b complexLinearPart complexAntilinearPart
  simp [map_div₀,map_ofNat]
  constructor <;> ring
lemma relative {f g d : D} (hf : Good f) (hg : Good g) (e : g = d.comp f) :
    Good d ∧ ‖m d‖ = T (m f) (m g) := by
  obtain ⟨i,j⟩ := parts d f
  rw [← e,bm hf,map_mul] at i
  rw [← e,bm hg,bm hf] at j
  have t : b d * conj (a f) * (1-m g*conj (m f)) = a d * a f * (m g-m f) := by
    linear_combination m g * i - j
  have n := congrArg norm t
  simp only [norm_mul,Complex.norm_conj] at n
  have r := mul_right_cancel₀ (norm_pos_iff.mpr (az hf)).ne'
    (show ‖b d‖ * ‖1-m g*conj (m f)‖ * ‖a f‖ = ‖a d‖ * ‖m g-m f‖ * ‖a f‖ by
      linear_combination n)
  obtain ⟨h,l,_⟩ := den (ml hf) (ml hg)
  have p := h.trans_le l
  have z : 0 < ‖a d‖ := by
    by_contra! hz
    have za := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    rw [za,norm_zero,zero_mul] at r
    have zb := norm_eq_zero.mp ((mul_eq_zero.mp r).resolve_right p.ne')
    exact az hg (by simp [i,za,zb])
  have q : ‖m d‖ = T (m f) (m g) := by
    rw [m,norm_div,T,div_eq_div_iff z.ne' p.ne',mul_comm _ ‖a d‖]
    exact r
  refine ⟨?_,q⟩
  have s := upper (ml hf) (ml hg)
  have v : ‖m d‖ < 1 := by
    rw [q]
    apply s.trans_lt
    rw [div_lt_iff₀ (by positivity : 0 < 1+‖m f‖*‖m g‖)]
    nlinarith [ml hf,ml hg]
  rwa [m,norm_div,div_lt_one z] at v
universe u
variable {S : Type u} [TopologicalSpace S]
abbrev Ch (S : Type u) [TopologicalSpace S] := OpenPartialHomeomorph S ℂ
def F (e i : Ch S) (f : S ≃ₜ S) :=
  e.symm.trans (f.toOpenPartialHomeomorph.trans i)
abbrev J (e i : Ch S) (f : S ≃ₜ S) (x : S) := fderiv ℝ (F e i f) (e x)
variable {A B C : ComplexAtlas S} {f g : S ≃ₜ S} {l k : ℝ}
def At (A B : ComplexAtlas S) (f : S ≃ₜ S) (Q : Ch S → S → D → Prop) :=
  ∀ᶠ x in cofinite, ∀ e ∈ A.charts, x ∈ e.source → ∀ i ∈ B.charts, f x ∈ i.source →
    ContDiffAt ℝ 1 (F e i f) (e x) ∧ Good (J e i f x) ∧ Q e x (J e i f x)
structure H (A B : ComplexAtlas S) (f : S ≃ₜ S) (l : ℝ) : Prop where
  hom : markingHomotopic f
  le : 1 ≤ l
  reg : At A B f (fun _ _ d => ‖m d‖ = P l)
lemma bound (hl : 1 ≤ l) {d : D} (hd : Good d) :
    ‖a d‖ + ‖b d‖ ≤ l*(‖a d‖-‖b d‖) ↔ ‖m d‖ ≤ P l := by
  rw [m,norm_div,P,div_le_div_iff₀ (norm_pos_iff.mpr (az hd)) (by linarith)]
  constructor <;> intro <;> linarith
lemma toB (hl : 1 ≤ l) (h : At A B f (fun _ _ d => ‖m d‖ ≤ P l)) :
    HasDilatationBound A B f l := by
  classical
  have t := eventually_cofinite.mp h
  refine ⟨hl,t.toFinset,fun x hx e he a i hi b => ?_⟩
  have r := of_not_not (fun z => hx (t.mem_toFinset.mpr z))
  obtain ⟨c,d,v⟩ := r e he a i hi b
  exact ⟨c,d,(bound hl d).mpr v⟩
lemma fromB (h : HasDilatationBound A B f l) :
    At A B f (fun _ _ d => ‖m d‖ ≤ P l) := by
  obtain ⟨hl,E,h⟩ := h
  filter_upwards [E.finite_toSet.compl_mem_cofinite] with x hx
  intro e he a i hi b
  obtain ⟨c,d,v⟩ := h x hx e he a i hi b
  exact ⟨c,d,(bound hl d).mp v⟩
lemma H.bd (h : H A B f l) : HasDilatationBound A B f l := by
  apply toB h.le
  filter_upwards [h.reg] with x hx
  intro e he a i hi b
  obtain ⟨c,d,v⟩ := hx e he a i hi b
  exact ⟨c,d,v.le⟩
lemma src {e i : Ch S} {x : S} (a : x ∈ e.source) (b : f x ∈ i.source) :
    e x ∈ (F e i f).source := by
  exact ⟨e.map_source a, trivial, show f (e.symm (e x)) ∈ i.source by rwa [e.left_inv a]⟩
lemma valF {e : Ch S} {x : S} (a : x ∈ e.source) (i : Ch S) (f : S ≃ₜ S) :
    F e i f (e x) = i (f x) := by
  change i (f (e.symm (e x))) = _
  rw [e.left_inv a]
lemma invC {p : OpenPartialHomeomorph ℂ ℂ} {z : ℂ} (hz : z ∈ p.source)
    (c : ContDiffAt ℝ 1 p z) (d : Good (fderiv ℝ p z)) :
    ContDiffAt ℝ 1 p.symm (p z) := by
  let L := fderiv ℝ p z
  have hi := inj d
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  apply p.contDiffAt_symm (f₀' := E) (p.map_source hz)
  · rw [p.left_inv hz]
    exact (c.differentiableAt one_ne_zero).hasFDerivAt
  · rwa [p.left_inv hz]
lemma localRel {e i j : Ch S} {x : S} (a : x ∈ e.source) (b : f x ∈ i.source)
    (cf : ContDiffAt ℝ 1 (F e i f) (e x)) (df : Good (J e i f x))
    (cg : ContDiffAt ℝ 1 (F e j g) (e x)) (dg : Good (J e j g x)) :
    let h := f.symm.trans g
    ContDiffAt ℝ 1 (F i j h) (i (f x)) ∧ Good (J i j h (f x)) ∧
    ‖m (J i j h (f x))‖ = T (m (J e i f x)) (m (J e j g x)) := by
  let p := F e i f
  let q := F e j g
  let r := F i j (f.symm.trans g)
  have hz := src a b
  have v : p (e x) = i (f x) := valF a i f
  have c : ContDiffAt ℝ 1 r (p (e x)) := by
    have t := (show ContDiffAt ℝ 1 q (p.symm (p (e x))) by rwa [p.left_inv hz]).comp
      (p (e x)) (invC hz cf df)
    apply t.congr_of_eventuallyEq
    filter_upwards [p.open_target.mem_nhds (p.map_source hz)] with y hy
    change j (g (f.symm (i.symm y))) = j (g (e.symm (e (f.symm (i.symm y)))))
    rw [e.left_inv (show f.symm (i.symm y) ∈ e.source from hy.2)]
  have eq : q =ᶠ[𝓝 (e x)] r ∘ p := by
    filter_upwards [p.open_source.mem_nhds hz] with y hy
    change j (g (e.symm y)) = j (g (f.symm (i.symm (i (f (e.symm y))))))
    rw [i.left_inv (show f (e.symm y) ∈ i.source from hy.2.2), f.symm_apply_apply]
  have z := relative df dg (eq.fderiv_eq.trans
    (fderiv_comp _ (c.differentiableAt one_ne_zero) (cf.differentiableAt one_ne_zero)))
  rw [v] at c z
  exact ⟨c,z⟩
lemma mhInv (h : markingHomotopic f) : markingHomotopic f.symm := by
  unfold markingHomotopic at *
  have t := h.comp (ContinuousMap.Homotopic.refl (⟨f.symm,f.symm.continuous⟩ : C(S,S)))
  have e : (⟨f,f.continuous⟩ : C(S,S)).comp ⟨f.symm,f.symm.continuous⟩ = ContinuousMap.id S :=
    ContinuousMap.ext fun x => f.apply_symm_apply x
  rw [e] at t
  exact t.symm
lemma mhComp (h : markingHomotopic f) (j : markingHomotopic g) :
    markingHomotopic (f.trans g) := ContinuousMap.Homotopic.comp j h
lemma relAt {R : ℝ → Prop} (hf : H A B f l) (hg : H A C g k)
    (t : ∀ᶠ x in cofinite, ∀ e ∈ A.charts, x ∈ e.source →
      ∀ i ∈ B.charts, f x ∈ i.source → ∀ j ∈ C.charts, g x ∈ j.source →
      R (T (m (J e i f x)) (m (J e j g x)))) :
    At B C (f.symm.trans g) (fun _ _ d => R ‖m d‖) := by
  filter_upwards [f.symm.injective.tendsto_cofinite.eventually
    ((hf.reg.and hg.reg).and t)] with y hy
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [f.symm_apply_apply] at hy
  intro i hi b j hj c
  rw [Homeomorph.trans_apply,f.symm_apply_apply] at c
  obtain ⟨e,he,a⟩ := A.covers x
  obtain ⟨cf,df,_⟩ := hy.1.1 e he a i hi b
  obtain ⟨cg,dg,_⟩ := hy.1.2 e he a j hj c
  obtain ⟨ch,dh,v⟩ := localRel a b cf df cg dg
  exact ⟨ch,dh,v.symm ▸ hy.2 e he a i hi b j hj c⟩
lemma relB (hf : H A B f l) (hg : H A C g k) :
    HasDilatationBound B C (f.symm.trans g) (l*k) := by
  apply toB (one_le_mul_of_one_le_of_one_le hf.le hg.le)
  apply relAt (R := fun r => r ≤ P (l*k)) hf hg
  filter_upwards [hf.reg,hg.reg] with x u v
  intro e he a i hi b j hj c
  obtain ⟨_,d,r⟩ := u e he a i hi b
  obtain ⟨_,z,s⟩ := v e he a j hj c
  rw [pm hf.le hg.le,← r,← s]
  exact upper (ml d) (ml z)
lemma holoF (h : HolomorphicBetween A B f) {e i : Ch S} (he : e ∈ A.charts)
    (hi : i ∈ B.charts) : DifferentiableOn ℂ (F e i f) (F e i f).source := by
  apply (h e he i hi).mono
  exact fun _ hz => ⟨hz.1,hz.2.2⟩
lemma holH (hf : markingHomotopic f) (h : HolomorphicBetween A B f)
    (v : HolomorphicBetween B A f.symm) : H A B f 1 := by
  refine ⟨hf,le_rfl,Eventually.of_forall fun x e he a i hi b => ?_⟩
  let p := F e i f
  have hz : e x ∈ p.source := src a b
  have d := holoF h he hi
  have c : ContDiffAt ℂ 1 p (e x) :=
    (d.contDiffOn p.open_source).contDiffAt (p.open_source.mem_nhds hz)
  have r := differentiableAt_complex_iff_differentiableAt_real.mp (c.differentiableAt one_ne_zero)
  have z : Geo.b (J e i f x) = 0 := by
    change ((fderiv ℝ p (e x)) 1 + Complex.I * (fderiv ℝ p (e x)) Complex.I)/2 = 0
    rw [r.2,smul_eq_mul,← mul_assoc,Complex.I_mul_I]
    ring
  have u : DifferentiableAt ℝ p.symm (p (e x)) := by
    rw [show p (e x) = i (f x) from valF a i f]
    exact ((holoF v hi he).differentiableAt ((F i e f.symm).open_source.mem_nhds
      (src b (by simpa using a)))).restrictScalars ℝ
  have w : p.symm ∘ p =ᶠ[𝓝 (e x)] id := by
    filter_upwards [p.open_source.mem_nhds hz] with y hy using p.left_inv hy
  have t := w.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ u r.1,fderiv_id] at t
  have n : Geo.a (J e i f x) ≠ 0 := by
    intro hn
    have eq := congrArg (fun L : D => L 1) t
    change fderiv ℝ p.symm (p (e x)) (J e i f x 1) = 1 at eq
    simp [act (J e i f x) 1,hn,z] at eq
  refine ⟨c.restrict_scalars ℝ,?_,?_⟩
  · unfold Good
    rw [z,norm_zero]
    exact norm_pos_iff.mpr n
  · simp [m,z,P]
lemma ident (A : ComplexAtlas S) : H A A (Homeomorph.refl S) 1 :=
  holH (ContinuousMap.Homotopic.refl _) A.holomorphicTransition A.holomorphicTransition
lemma H.inv (hf : H A B f l) : H B A f.symm l := by
  refine ⟨mhInv hf.hom,hf.le,?_⟩
  have h := ident A
  change At B A (f.symm.trans (Homeomorph.refl S)) _
  apply relAt (R := fun r => r = P l) hf h
  filter_upwards [hf.reg,h.reg] with x u v
  intro e he a i hi b j hj c
  have q := (v e he a j hj c).2.2
  simp [P] at q
  simp [T,q,(u e he a i hi b).2.2]
lemma H.holo (hf : H A B f 1) : HolomorphicBetween A B f := by
  classical
  intro e he i hi z hz
  let p := F e i f
  have hz' : z ∈ p.source := ⟨hz.1,trivial,hz.2⟩
  suffices DifferentiableAt ℂ p z from this.differentiableWithinAt
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (p.continuousAt hz')
  have E := (eventually_cofinite.mp hf.reg).image e
  have U := (E.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
    (show z ∈ (_ \ {z} : Set ℂ)ᶜ from fun h => h.2 rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (p.open_source.mem_nhds hz'),
    mem_nhdsWithin_of_mem_nhds U, self_mem_nhdsWithin] with y hy u v
  have r := of_not_not (fun h => u ⟨⟨e.symm y,h,e.right_inv hy.1⟩,v⟩)
  obtain ⟨c,d,t⟩ := r e he (e.map_target hy.1) i hi hy.2.2
  rw [P,sub_self,zero_div,norm_eq_zero,m,div_eq_zero_iff] at t
  have q := t.resolve_right (az d)
  unfold J Geo.b complexAntilinearPart at q
  rw [e.right_inv hy.1,div_eq_zero_iff] at q
  rw [e.right_inv hy.1] at c
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨c.differentiableAt one_ne_zero,?_⟩
  rw [smul_eq_mul,eq_neg_of_add_eq_zero_left (q.resolve_right two_ne_zero),
    mul_neg,← mul_assoc,Complex.I_mul_I]
  ring
variable {base : ComplexAtlas S} {X Y Z : MarkedStructures base}
abbrev proj (X : MarkedStructures base) : TeichmullerSpace base := Quot.mk _ X
lemma same (h : H X.val Y.val f 1) : proj X = proj Y :=
  Quot.sound ⟨f,h.hom,h.holo,h.inv.holo⟩
lemma infiniteS [Nonempty S] (A : ComplexAtlas S) : Infinite S := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨e,_,h⟩ := A.covers x
  have i := infinite_of_mem_nhds (e x) (e.open_target.mem_nhds (e.map_source h))
  by_contra! h
  exact i (Set.toFinite (range e) |>.subset fun y hy => ⟨e.symm y,e.right_inv hy⟩)
def cost (X Y : MarkedStructures base) : ℝ :=
  sInf {l : ℝ | ∃ f : S ≃ₜ S, markingHomotopic f ∧ HasDilatationBound X.val Y.val f l}
lemma minEq (h : IsExtremal X.val Y.val f) :
    HasDilatationBound X.val Y.val f (cost X Y) ∧
    ∀ g : S ≃ₜ S, ∀ k, markingHomotopic g → HasDilatationBound X.val Y.val g k →
      cost X Y ≤ k := by
  obtain ⟨hf,l,b,r⟩ := h
  have e : cost X Y = l := IsLeast.csInf_eq
    ⟨⟨f,hf,b⟩,fun k ⟨g,u,v⟩ => r g k u v⟩
  rw [e]
  exact ⟨b,r⟩
def phase (c : ℂ) := star c / (‖c‖ : ℂ)
lemma phaseN {c : ℂ} (h : c ≠ 0) : ‖phase c‖ = 1 := by
  simp [phase,norm_ne_zero_iff.mpr h]
def Ray (A B : ComplexAtlas S) (f : S ≃ₜ S) (q : QuadraticDifferential A) (l : ℝ) :=
  At A B f (fun e x d => m d = (P l : ℂ)*phase (q.coeff e (e x)))
variable [Nonempty S]
lemma initial {q : QuadraticDifferential X.val} (hf : IsExtremal X.val Y.val f)
    (hk : k ∈ Ioo (0 : ℝ) 1) (v : HasInitialDifferential (B := Y.val) f q k) :
    cost X Y = K k ∧ H X.val Y.val f (cost X Y) ∧ Ray X.val Y.val f q (cost X Y) := by
  obtain ⟨b,t⟩ := minEq hf
  obtain ⟨E,v⟩ := v
  have r : At X.val Y.val f (fun e x d =>
      ‖m d‖ = k ∧ m d = (k : ℂ)*phase (q.coeff e (e x))) := by
    filter_upwards [fromB b,E.finite_toSet.compl_mem_cofinite] with x u hx
    intro e he a i hi c
    obtain ⟨p,d,_⟩ := u e he a i hi c
    obtain ⟨n,w⟩ := v x hx e he a i hi c
    have j : m (J e i f x) = (k : ℂ)*phase (q.coeff e (e x)) := by
      rw [phase,← mul_div_assoc]
      exact w
    exact ⟨p,d,by rw [j,norm_mul,phaseN n,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hk.1,mul_one],j⟩
  have le : cost X Y ≤ K k := by
    apply t f _ hf.1
    apply toB (kl hk.2 hk.1.le)
    filter_upwards [r] with x u
    intro e he a i hi c
    obtain ⟨p,d,w,_⟩ := u e he a i hi c
    exact ⟨p,d,by rw [w,pk hk.2]⟩
  have := infiniteS base
  obtain ⟨x,u,v⟩ := (r.and (fromB b)).exists
  obtain ⟨e,he,a⟩ := X.val.covers x
  obtain ⟨i,hi,c⟩ := Y.val.covers (f x)
  have w := (v e he a i hi c).2.2
  dsimp only at w
  rw [(u e he a i hi c).2.2.1,P,le_div_iff₀ (by linarith [b.1] : 0 < cost X Y+1)] at w
  have eq : cost X Y = K k := le.antisymm (by
    rw [K,div_le_iff₀ (by linarith [hk.2] : 0 < 1-k)]
    linarith)
  refine ⟨eq,⟨hf.1,b.1,?_⟩,?_⟩
  · filter_upwards [r] with y z
    intro e he a i hi c
    obtain ⟨p,d,w,_⟩ := z e he a i hi c
    exact ⟨p,d,by rw [eq,pk hk.2,w]⟩
  · unfold Ray
    filter_upwards [r] with y z
    intro e he a i hi c
    obtain ⟨p,d,_,w⟩ := z e he a i hi c
    exact ⟨p,d,by rw [eq,pk hk.2,w]⟩
variable (th : TeichmullerTheorem base)
include th
lemma extH (hf : IsExtremal X.val Y.val f) : H X.val Y.val f (cost X Y) := by
  rcases th.2.1 X Y f hf with h|⟨q,k,_,r,v⟩
  · have eq := le_antisymm ((minEq hf).2 f 1 hf.1 h) (minEq hf).1.1
    rw [eq]
    refine ⟨hf.1,le_rfl,?_⟩
    filter_upwards [fromB h] with x u
    intro e he a i hi c
    obtain ⟨p,d,w⟩ := u e he a i hi c
    exact ⟨p,d,w.antisymm (by simp [P])⟩
  · exact (initial hf r v).2.1
lemma realize (X Y : MarkedStructures base) : ∃ f, H X.val Y.val f (cost X Y) := by
  obtain ⟨f,h,_⟩ := th.1 X Y
  exact ⟨f,extH th h⟩
lemma low (X Y : MarkedStructures base) : 1 ≤ cost X Y :=
  (realize th X Y).choose_spec.le
omit [Nonempty S] in
lemma best (h : markingHomotopic f) (b : HasDilatationBound X.val Y.val f k) :
    cost X Y ≤ k := by
  obtain ⟨_,u,_⟩ := th.1 X Y
  exact (minEq u).2 f k h b
lemma flipLe (X Y : MarkedStructures base) : cost Y X ≤ cost X Y := by
  obtain ⟨f,h⟩ := realize th X Y
  exact best th h.inv.hom h.inv.bd
lemma flip (X Y : MarkedStructures base) : cost Y X = cost X Y :=
  (flipLe th X Y).antisymm (flipLe th Y X)
lemma tri (X Y Z : MarkedStructures base) : cost X Z ≤ cost X Y * cost Y Z := by
  obtain ⟨f,h⟩ := realize th X Y
  obtain ⟨g,j⟩ := realize th Y Z
  exact best th (mhComp h.hom j.hom) (relB h.inv j)
lemma diag (X : MarkedStructures base) : cost X X = 1 :=
  (best th (ident X.val).hom (ident X.val).bd).antisymm (low th X X)
lemma zeroEq (h : cost X Y = 1) : proj X = proj Y := by
  obtain ⟨f,u⟩ := realize th X Y
  rw [h] at u
  exact same u
lemma eqcost (h : proj X = proj Y) : cost X Y = 1 := by
  have r := Quot.eqvGen_exact h
  clear h
  induction r with
  | rel X Y r =>
    obtain ⟨f,a,b,c⟩ := r
    exact (best th a (holH a b c).bd).antisymm (low th X Y)
  | refl X => exact diag th X
  | symm X Y _ ih => rw [flip th X Y,ih]
  | trans X Y Z _ _ i j =>
    exact le_antisymm (by simpa [i,j] using tri th X Y Z) (low th X Z)
def L (X Y : MarkedStructures base) := Real.log (cost X Y)/2
lemma pos (X Y : MarkedStructures base) : 0 < cost X Y :=
  lt_of_lt_of_le zero_lt_one (low th X Y)
lemma nonneg (X Y : MarkedStructures base) : 0 ≤ L X Y :=
  div_nonneg (Real.log_nonneg (low th X Y)) (by norm_num)
lemma expL (X Y : MarkedStructures base) : Real.exp (2*L X Y) = cost X Y := by
  rw [L,mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),Real.exp_log (pos th X Y)]
lemma Lt (X Y Z : MarkedStructures base) : L X Z ≤ L X Y + L Y Z := by
  have t := Real.log_le_log (pos th X Z) (tri th X Y Z)
  rw [Real.log_mul (pos th X Y).ne' (pos th Y Z).ne'] at t
  unfold L
  linarith
lemma changeL (h : proj X = proj Y) (Z : MarkedStructures base) : L X Z = L Y Z := by
  have i : L X Y = 0 := by simp [L,eqcost th h]
  have j : L Y X = 0 := by simp [L,eqcost th h.symm]
  linarith [Lt th X Y Z,Lt th Y X Z]
lemma distL (X Y : MarkedStructures base) : teichmullerDist (proj X) (proj Y) = L X Y := by
  change L (Quot.out (proj X)) (Quot.out (proj Y)) = _
  rw [changeL th (show proj (Quot.out (proj X)) = proj X from Quot.out_eq _) _]
  have v := changeL th (show proj (Quot.out (proj Y)) = proj Y from Quot.out_eq _) X
  unfold L at *
  rwa [flip th X _,flip th X Y] at v
omit th [Nonempty S] in
lemma inc {l k : ℝ} (hl : 1 ≤ l) (hk : l ≤ k) : P l ≤ P k := by
  unfold P
  rw [div_le_div_iff₀ (by linarith : 0 < l+1) (by linarith : 0 < k+1)]
  linarith
omit th [Nonempty S] in
lemma rayDiff {c u w : ℂ} (hl : 1 ≤ l) (hk : l ≤ k)
    (hu : ‖u‖ = P l) (hw : ‖w‖ = P k)
    (a : u = (P l : ℂ)*c) (b : w = (P k : ℂ)*c) : T u w = P (k/l) := by
  apply (aligned hl hk hu hw).mpr
  rw [a,b,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (inc hl hk)),sub_mul]
  rw [a,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pn hl)] at hu
  rw [b,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pn (hl.trans hk))] at hw
  exact congrArg₂ (· - ·) hw hu
lemma rayL {q : QuadraticDifferential X.val}
    (hf : H X.val Y.val f (cost X Y)) (hg : H X.val Z.val g (cost X Z))
    (rf : Ray X.val Y.val f q (cost X Y)) (rg : Ray X.val Z.val g q (cost X Z))
    (le : L X Y ≤ L X Z) : L Y Z = L X Z - L X Y := by
  have lk : cost X Y ≤ cost X Z := by
    rw [← expL th X Y,← expL th X Z]
    exact Real.exp_le_exp.mpr (by linarith)
  have b : HasDilatationBound Y.val Z.val (f.symm.trans g) (cost X Z/cost X Y) := by
    apply toB ((one_le_div (pos th X Y)).mpr lk)
    apply relAt (R := fun r => r ≤ P (cost X Z/cost X Y)) hf hg
    filter_upwards [hf.reg,hg.reg,rf,rg] with x u v s t
    intro e he a i hi b j hj c
    exact (rayDiff hf.le lk (u e he a i hi b).2.2 (v e he a j hj c).2.2
      (s e he a i hi b).2.2 (t e he a j hj c).2.2).le
  have h := best th (mhComp hf.inv.hom hg.hom) b
  have t := Real.log_le_log (pos th Y Z) h
  rw [Real.log_div (pos th X Z).ne' (pos th X Y).ne'] at t
  have i := Lt th X Y Z
  unfold L at *
  linarith
omit th [Nonempty S] in
lemma forceDir {c u w : ℂ} (hl : 1 ≤ l) (hk : l ≤ k) (p : 0 < P k)
    (hu : ‖u‖ = P l) (hw : ‖w‖ = P k) (b : w = (P k : ℂ)*c)
    (h : T u w = P (k/l)) : u = (P l : ℂ)*c := by
  have v := direction (show ‖w-u‖ = ‖w‖ - ‖u‖ by
    rw [hw,hu]; exact (aligned hl hk hu hw).mp h)
  rw [hw,hu,b] at v
  apply mul_left_cancel₀ (show (P k : ℂ) ≠ 0 by exact_mod_cast p.ne')
  rw [v]
  ring
def OnRay (X : MarkedStructures base) (q : QuadraticDifferential X.val)
    (Z : MarkedStructures base) :=
  ∃ f, H X.val Z.val f (cost X Z) ∧ Ray X.val Z.val f q (cost X Z)
lemma through {q : QuadraticDifferential X.val} (hf : IsExtremal X.val Y.val f)
    (r : Ray X.val Y.val f q (cost X Y)) (p : 0 < P (cost X Y))
    (h : L X Y = L X Z + L Z Y) : OnRay X q Z := by
  have eq : cost X Y = cost X Z * cost Z Y := by
    rw [← expL th X Y,← expL th X Z,← expL th Z Y,h,mul_add,Real.exp_add]
  have lk : cost X Z ≤ cost X Y := by
    rw [eq]
    exact le_mul_of_one_le_right (pos th X Z).le (low th Z Y)
  obtain ⟨u,hu⟩ := realize th X Z
  obtain ⟨v,hv⟩ := realize th Z Y
  have hm := mhComp hu.hom hv.hom
  have ex : IsExtremal X.val Y.val (u.trans v) := by
    refine ⟨hm,cost X Y,?_,(minEq hf).2⟩
    rw [eq]
    exact relB hu.inv hv
  have ef := (th.1 X Y).unique ex hf
  subst f
  refine ⟨u,hu,?_⟩
  have hy := extH th hf
  unfold Ray
  filter_upwards [hu.reg,hy.reg,r,u.injective.tendsto_cofinite.eventually hv.reg]
    with x U W R V
  intro e he a i hi b
  obtain ⟨j,hj,c⟩ := Y.val.covers (v (u x))
  obtain ⟨cu,du,mu⟩ := U e he a i hi b
  obtain ⟨cw,dw,mw⟩ := W e he a j hj c
  have t := (localRel a b cu du cw dw).2.2
  have vv : u.symm.trans (u.trans v) = v := by ext; simp
  rw [vv] at t
  refine ⟨cu,du,forceDir hu.le lk p mu mw (R e he a j hj c).2.2 ?_⟩
  rw [← t,eq,mul_div_cancel_left₀ _ (pos th X Z).ne']
  exact (V i hi b j hj c).2.2
lemma point (X : MarkedStructures base) (q : QuadraticDifferential X.val)
    (hq : q.IsNonzero) (t : ℝ) (ht : 0 ≤ t) :
    ∃ Z, OnRay X q Z ∧ L X Z = t := by
  rcases ht.eq_or_lt with h|h
  · subst t
    refine ⟨X,⟨Homeomorph.refl S,?_,?_⟩,by simp [L,diag th]⟩
    · rw [diag th]; exact ident _
    · rw [diag th]
      unfold Ray
      filter_upwards [(ident X.val).reg] with x u
      intro e he a i hi b
      obtain ⟨c,d,v⟩ := u e he a i hi b
      simp [P] at v
      exact ⟨c,d,by simp [v,P]⟩
  · let l := Real.exp (2*t)
    have hl : 1 < l := Real.one_lt_exp_iff.mpr (by linarith)
    have hp : P l ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith),pl hl.le⟩
    obtain ⟨Z,f,hf,v⟩ := th.2.2 X q (P l) hq hp
    obtain ⟨e,u,r⟩ := initial hf hp v
    refine ⟨Z,⟨f,u,r⟩,?_⟩
    rw [L,e,kp hl.le,show l = Real.exp (2*t) from rfl,Real.log_exp]
    ring
lemma separated (h : L X Y = 0) : proj X = proj Y := by
  apply zeroEq th
  rw [← expL th X Y,h,mul_zero,Real.exp_zero]
lemma rayUnique {q : QuadraticDifferential X.val} (u : OnRay X q Z)
    (v : OnRay X q Y) (h : L X Z = L X Y) : proj Z = proj Y := by
  obtain ⟨_,a,b⟩ := u
  obtain ⟨_,c,d⟩ := v
  apply separated th
  rw [rayL th a c b d h.le,h,sub_self]
lemma segment (X Y : MarkedStructures base) :
    ∃! γ : Icc (0 : ℝ) (teichmullerDist (proj X) (proj Y)) → TeichmullerSpace base,
      GeodesicBetween (proj X) (proj Y) γ := by
  let d := teichmullerDist (proj X) (proj Y)
  let I := Icc (0 : ℝ) d
  have ed : d = L X Y := distL th X Y
  have hd : 0 ≤ d := ed.symm ▸ nonneg th X Y
  let s : I := ⟨0,le_rfl,hd⟩
  let t : I := ⟨d,hd,le_rfl⟩
  have ends : ∀ γ : I → TeichmullerSpace base, GeodesicBetween (proj X) (proj Y) γ →
      γ s = proj X ∧ γ t = proj Y := by
    rintro γ ⟨⟨a,h,r⟩,⟨b,i,j⟩,_⟩
    exact ⟨(congrArg γ (Subtype.ext h.symm : s = a)).trans r,
      (congrArg γ (Subtype.ext i.symm : t = b)).trans j⟩
  by_cases z : d = 0
  · have eq := separated th (ed.symm.trans z)
    have all (i : I) : i = s := Subtype.ext (le_antisymm (i.property.2.trans_eq z) i.property.1)
    refine ⟨fun _ => proj X,⟨⟨s,rfl,rfl⟩,⟨t,rfl,eq⟩,?_⟩,?_⟩
    · intro a b
      rw [all a,all b,dist_self,distL th]
      simp [L,diag th]
    · intro γ h
      funext a
      rw [all a]
      exact (ends γ h).1
  obtain ⟨f,hf,_⟩ := th.1 X Y
  rcases th.2.1 X Y f hf with h|⟨q,k,hq,hk,v⟩
  · have eq := (best th hf.1 h).antisymm (low th X Y)
    exact (z (by simp [ed,L,eq])).elim
  obtain ⟨e,w,r⟩ := initial hf hk v
  have pp : 0 < P (cost X Y) := by rw [e,pk hk.2]; exact hk.1
  choose Z R E using fun i : I => point th X q hq i i.property.1
  have ord (a b : I) (h : (a : ℝ) ≤ b) : L (Z a) (Z b) = dist (a : ℝ) b := by
    obtain ⟨_,i,j⟩ := R a
    obtain ⟨_,u,v⟩ := R b
    rw [rayL th i u j v (by rwa [E,E]),E,E,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
  refine ⟨fun i => proj (Z i),⟨⟨s,rfl,?_⟩,⟨t,rfl,?_⟩,?_⟩,?_⟩
  · exact (separated th (E s)).symm
  · exact rayUnique th (R t) ⟨f,w,r⟩ ((E t).trans ed)
  · intro a b
    rw [distL th]
    rcases le_total (a : ℝ) (b : ℝ) with h|h
    · exact ord a b h
    · rw [dist_comm,← ord b a h,L,L,flip th]
  · intro γ h
    funext a
    let W := Quot.out (γ a)
    have ew : proj W = γ a := Quot.out_eq _
    obtain ⟨i,j⟩ := ends γ h
    have u : L X W = a := by
      have r₁ := h.2.2 s a
      rw [i] at r₁
      rw [← distL th,ew,r₁,Real.dist_eq]
      change |0 - (a : ℝ)| = _
      rw [zero_sub,abs_neg,abs_of_nonneg a.property.1]
    have v : L W Y = d - a := by
      have r₂ := h.2.2 a t
      rw [j] at r₂
      rw [← distL th,ew,r₂,Real.dist_eq,abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr a.property.2)
    have b := through th hf r pp (Z := W) (by rw [u,v,← ed]; ring)
    exact ew.symm.trans (rayUnique th b (R a) (u.trans (E a).symm))
end Geo

theorem OMA.solution : type_of% @OMA.S_mo_346677.main := by
  intro S _ _ _ _ base _ th X Y
  induction X using Quot.inductionOn with
  | _ X =>
    induction Y using Quot.inductionOn with
    | _ Y => exact Geo.segment th X Y

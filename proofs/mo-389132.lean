import OMAStatements.S_mo_389132

open OMA.S_mo_389132
namespace McCarty

lemma disj (n : ℕ) : ¬ (insepA n ∧ insepB n) := by
  rintro ⟨ha, hb⟩
  have h : Part.some 0 = Part.some (1 : ℕ) := ha.symm.trans hb
  simp at h

open Nat.Partrec.Code in
lemma inseparable : ¬ ∃ f : ℕ → Bool, Computable f ∧
    (∀ n, insepA n → f n = true) ∧ (∀ n, insepB n → f n = false) := by
  rintro ⟨f, hf, ha, hb⟩
  have hg := Computable.cond hf (Computable.const (1 : ℕ)) (Computable.const 0)
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.nat_iff.mp hg)
  let n := Encodable.encode c
  have he : ofNatCode n = c := by
    rw [← ofNatCode_eq]
    exact Denumerable.ofNat_encode c
  have e : (ofNatCode n).eval n = Part.some (cond (f n) 1 0) := by
    rw [he]
    exact congrFun hc n
  cases h : f n with
  | false => simp [h] at e; exact Bool.false_ne_true (h.symm.trans (ha n e))
  | true => simp [h] at e; exact (Ne.symm Bool.false_ne_true) (h.symm.trans (hb n e))

variable (M : HAModel)

lemma pred (a : M.carrier) : a = M.zero ∨ ∃ b, a = M.succ b := by
  have h := M.ind (.or (.eq (.var 0) .zero)
    (.ex 1 (.eq (.var 0) (.succ (.var 1))))) 0 (fun _ => M.zero)
  simp [ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] at h
  exact h a

lemma zadd (b : M.carrier) : M.add M.zero b = b := by
  have h := M.ind (.eq (.add .zero (.var 0)) (.var 0)) 0 (fun _ => M.zero)
  simp [ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] at h
  apply h (M.add_zero _) _ b
  intro x ih
  rw [M.add_succ, ih]

lemma large (a : M.carrier) (ha : ¬ M.isStd a) (n : ℕ) :
    M.lt (M.numeral n) a := by
  induction n with
  | zero =>
    rcases pred M a with h | ⟨b, h⟩
    · exact (ha ⟨0, h.symm⟩).elim
    · exact ⟨b, (zadd M _).trans h.symm⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rcases pred M z with rfl | ⟨b, rfl⟩
    · rw [M.add_succ, M.add_zero] at hz
      exact (ha ⟨n+1, hz⟩).elim
    · refine ⟨b, ?_⟩
      have h := M.ind (.eq (.add (.succ (.var 1)) (.var 0))
        (.succ (.add (.var 1) (.var 0)))) 0 (fun _ => M.numeral n)
      simp [ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] at h
      rw [ArithStruct.numeral, ← hz, M.add_succ (M.numeral n)]
      apply h
      · simp [M.add_zero]
      · intro x ih
        rw [M.add_succ, M.add_succ, ih]

lemma small (a : M.carrier) (n : ℕ) (h : M.lt a (M.numeral n)) :
    ∃ k : ℕ, a = M.numeral k ∧ stdStruct.lt k n := by
  induction n with
  | zero =>
    obtain ⟨z, hz⟩ := h
    rw [M.add_succ] at hz
    exact (M.succ_ne_zero _ hz).elim
  | succ n ih =>
    obtain ⟨z, hz⟩ := h
    rw [M.add_succ, ArithStruct.numeral] at hz
    have e := M.succ_inj _ _ hz
    rcases pred M z with rfl | ⟨b, rfl⟩
    · rw [M.add_zero] at e
      exact ⟨n, e, Nat.zero, rfl⟩
    · obtain ⟨k, hk, w, hw⟩ := ih ⟨b, e⟩
      exact ⟨k, hk, Nat.succ w, congrArg Nat.succ hw⟩

lemma inj : Function.Injective M.numeral := by
  intro m n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact fun _ => rfl
    | succ n => exact fun h => (M.succ_ne_zero _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact fun h => (M.succ_ne_zero _ h).elim
    | succ n => exact fun h => congrArg Nat.succ (ih (M.succ_inj _ _ h))

lemma plus (m n : ℕ) : M.numeral (m+n) = M.add (M.numeral m) (M.numeral n) := by
  induction n with
  | zero => exact (M.add_zero _).symm
  | succ n ih => rw [Nat.add_succ, ArithStruct.numeral, ih, ArithStruct.numeral, M.add_succ]

lemma times (m n : ℕ) : M.numeral (m*n) = M.mul (M.numeral m) (M.numeral n) := by
  induction n with
  | zero => exact (M.mul_zero _).symm
  | succ n ih => rw [Nat.mul_succ, plus, ih, ArithStruct.numeral, M.mul_succ]

lemma liftLt {m n : ℕ} (h : stdStruct.lt m n) : M.lt (M.numeral m) (M.numeral n) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨M.numeral z, (plus M m (Nat.succ z)).symm.trans (congrArg M.numeral hz)⟩

lemma term (ρ : ℕ → ℕ) (t : ArithTerm) :
    M.evalTerm (fun k => M.numeral (ρ k)) t = M.numeral (stdStruct.evalTerm ρ t) := by
  induction t with
  | var | zero => rfl
  | succ t ih => exact congrArg M.succ ih
  | add s t hs ht => exact (congrArg₂ M.add hs ht).trans (plus M _ _).symm
  | mul s t hs ht => exact (congrArg₂ M.mul hs ht).trans (times M _ _).symm

lemma avoid (S : ArithStruct) (ρ : ℕ → S.carrier) (v : ℕ) (x : S.carrier)
    (t : ArithTerm) (h : termAvoids v t) :
    S.evalTerm (updateEnv ρ v x) t = S.evalTerm ρ t := by
  induction t with
  | var k => exact if_neg (show k ≠ v from h)
  | zero => rfl
  | succ t ih => exact congrArg S.succ (ih h)
  | add s t hs ht => exact congrArg₂ S.add (hs h.1) (ht h.2)
  | mul s t hs ht => exact congrArg₂ S.mul (hs h.1) (ht h.2)

lemma bound (S : ArithStruct) (ρ : ℕ → S.carrier) {v z : ℕ} (x : S.carrier)
    {t : ArithTerm} (hne : v ≠ z) (hz : termAvoids z t) (hv : termAvoids v t) :
    S.Sat (updateEnv ρ v x) (.ex z (.eq (.add (.var v) (.succ (.var z))) t)) ↔
      S.lt x (S.evalTerm ρ t) := by
  simp only [ArithStruct.Sat, ArithStruct.evalTerm, avoid S _ z _ t hz,
    avoid S _ v _ t hv, ArithStruct.lt]
  simp [updateEnv, hne]

lemma upd (ρ : ℕ → ℕ) (v x : ℕ) :
    updateEnv (fun k => M.numeral (ρ k)) v (M.numeral x) =
      fun k => M.numeral (updateEnv ρ v x k) := by
  funext k
  by_cases h : k = v <;> simp [updateEnv, h]

lemma delta {φ : ArithFormula} (h : IsDelta0 φ) (ρ : ℕ → ℕ) :
    stdStruct.Sat ρ φ ↔ M.Sat (fun k => M.numeral (ρ k)) φ := by
  induction h generalizing ρ with
  | eq s t => simp only [ArithStruct.Sat, term]; exact (inj M).eq_iff.symm
  | bot => rfl
  | imp _ _ ih ig => exact imp_congr (ih ρ) (ig ρ)
  | and _ _ ih ig => exact and_congr (ih ρ) (ig ρ)
  | or _ _ ih ig => exact or_congr (ih ρ) (ig ρ)
  | @ball v z t φ hn hz hv _ ih =>
    simp only [ArithStruct.Sat.eq_6, ArithStruct.Sat.eq_3,
      bound M.toArithStruct _ _ hn hz hv, term]
    have bs := fun k => bound stdStruct ρ k hn hz hv
    constructor
    · intro h x hx
      obtain ⟨k, rfl, hk⟩ := small M x _ hx
      erw [upd M ρ]
      exact (ih _).mp (h k ((bs k).mpr hk))
    · intro h k hk
      have e := h _ (liftLt M ((bs k).mp hk))
      erw [upd M ρ] at e
      exact (ih _).mpr e
  | @bex v z t φ hn hz hv _ ih =>
    simp only [ArithStruct.Sat.eq_7, ArithStruct.Sat.eq_4,
      bound M.toArithStruct _ _ hn hz hv, term]
    have bs := fun k => bound stdStruct ρ k hn hz hv
    constructor
    · rintro ⟨k, hk, h⟩
      refine ⟨M.numeral k, liftLt M ((bs k).mp hk), ?_⟩
      erw [upd M ρ]
      exact (ih _).mp h
    · rintro ⟨x, hx, h⟩
      obtain ⟨k, rfl, hk⟩ := small M x _ hx
      erw [upd M ρ] at h
      exact ⟨k, (bs k).mpr hk, (ih _).mpr h⟩

lemma sigma {φ : ArithFormula} (h : IsSigma1 φ) (ρ : ℕ → ℕ) :
    stdStruct.Sat ρ φ → M.Sat (fun k => M.numeral (ρ k)) φ := by
  induction h generalizing ρ with
  | delta0 h => exact (delta M h ρ).mp
  | and _ _ ih ig => exact And.imp (ih ρ) (ig ρ)
  | or _ _ ih ig => exact Or.imp (ih ρ) (ig ρ)
  | ex v _ ih =>
    simp only [ArithStruct.Sat]
    rintro ⟨x, hx⟩
    refine ⟨M.numeral x, ?_⟩
    erw [upd M ρ]
    exact ih _ hx

lemma noCT (ct : ChurchThesis0) : False := by
  have ht : ∀ n : ℕ, ∃ b : Bool, (insepA n → b = true) ∧ (insepB n → b = false) := by
    intro n
    by_cases h : insepA n
    · exact ⟨true, fun _ => rfl, fun hb => (disj n ⟨h, hb⟩).elim⟩
    · exact ⟨false, fun ha => (h ha).elim, fun _ => rfl⟩
  obtain ⟨f, hf, he⟩ := ct _ ht
  exact inseparable ⟨f, hf, fun n => (he n).1, fun n => (he n).2⟩

end McCarty

open McCarty

theorem OMA.solution : type_of% @OMA.S_mo_389132.main := by
  exact ⟨large, fun _ _ _ _ _ h => h (fun _ _ => Classical.em _),
    ⟨disj, inseparable⟩, fun M _ ρ h => sigma M h ρ,
    fun ct => (noCT ct).elim, fun ct => (noCT ct).elim⟩

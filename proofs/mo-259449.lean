import OMAStatements.S_mo_259449
import Mathlib.Tactic

open OMA.S_mo_259449
namespace PW

variable {k : Nat} {A B C : PropForm k}

lemma sem (R : (Fin k → Nat) → Bool) (e : Nat → Nat) (p : BForm k) :
    evalProp R (pwTrans e p) = evalBForm R e p := by
  induction p generalizing e with
  | eq | lt => simp only [pwTrans, evalBForm]; split <;> simp_all [evalProp]
  | ball x t p ih =>
    simp only [pwTrans, evalBForm]
    induction evalTerm e t <;> simp_all [bigAnd, boolAll, evalProp]
  | bex x t p ih =>
    simp only [pwTrans, evalBForm]
    induction evalTerm e t <;> simp_all [bigOr, boolAny, evalProp]
  | _ => simp_all [pwTrans, evalProp, evalBForm]

lemma sound (h : ∃ n, ProvableIn n A) (R : (Fin k → Nat) → Bool) :
    evalProp R A = true := by
  obtain ⟨_, d, hd⟩ := h
  clear hd
  induction d with
  | mp _ _ ih hj => simpa [evalProp, hj] using ih
  | axS a b c | axOrE a b c =>
    simp only [evalProp]
    cases evalProp R a <;> cases evalProp R b <;> cases evalProp R c <;> rfl
  | axK a b | axAndI a b | axAndEL a b | axAndER a b | axOrIL a b | axOrIR a b =>
    simp only [evalProp]
    cases evalProp R a <;> cases evalProp R b <;> rfl
  | axDNE a => simp [evalProp]
  | axBot | axTop => rfl

open HilbertProof

def ident (a : PropForm k) : HilbertProof (.imp a a) :=
  mp (mp (axS a (.imp a a) a) (axK a (.imp a a))) (axK a a)

def comp (d : HilbertProof (.imp B C)) (f : HilbertProof (.imp A B)) :
    HilbertProof (.imp A C) :=
  mp (mp (axS A B C) (mp (axK _ A) d)) f

def Cert (a : PropForm k) (v : Bool) : Prop :=
  ProvableIn (16 * propSize a) (if v then a else .imp a .bot)

lemma topCert : Cert (PropForm.top (k := k)) true :=
  ⟨axTop, by simp [proofSize, propSize]⟩

lemma botCert : Cert (PropForm.bot (k := k)) false :=
  ⟨ident .bot, by simp [proofSize, propSize, ident]⟩

variable {u v : Bool}

lemma conjCert (ha : Cert A u) (hb : Cert B v) : Cert (.and A B) (u && v) := by
  cases u <;> cases v <;> simp [Cert, ProvableIn] at ha hb ⊢
  all_goals
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
  · refine ⟨comp a (axAndEL A B), ?_⟩
    simp only [comp, proofSize, propSize]; omega
  · refine ⟨comp a (axAndEL A B), ?_⟩
    simp only [comp, proofSize, propSize]; omega
  · refine ⟨comp b (axAndER A B), ?_⟩
    simp only [comp, proofSize, propSize]; omega
  · refine ⟨mp (mp (axAndI A B) a) b, ?_⟩
    simp only [proofSize, propSize]; omega

lemma disjCert (ha : Cert A u) (hb : Cert B v) : Cert (.or A B) (u || v) := by
  cases u <;> cases v <;> simp [Cert, ProvableIn] at ha hb ⊢
  all_goals
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
  · refine ⟨mp (mp (axOrE A B .bot) a) b, ?_⟩
    simp only [proofSize, propSize]; omega
  · refine ⟨mp (axOrIR A B) b, ?_⟩
    simp only [proofSize, propSize]; omega
  · refine ⟨mp (axOrIL A B) a, ?_⟩
    simp only [proofSize, propSize]; omega
  · refine ⟨mp (axOrIL A B) a, ?_⟩
    simp only [proofSize, propSize]; omega

lemma impCert (ha : Cert A u) (hb : Cert B v) : Cert (.imp A B) (!u || v) := by
  cases u <;> cases v <;> simp [Cert, ProvableIn] at ha hb ⊢
  all_goals
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
  · refine ⟨comp (axBot B) a, ?_⟩
    simp only [comp, proofSize, propSize]; omega
  · refine ⟨mp (axK B A) b, ?_⟩
    simp only [proofSize, propSize]; omega
  · refine ⟨comp b (mp (mp (axS (.imp A B) A B) (ident _)) (mp (axK A _) a)), ?_⟩
    simp only [comp, ident, proofSize, propSize]; omega
  · refine ⟨mp (axK B A) b, ?_⟩
    simp only [proofSize, propSize]; omega

lemma complete (R : (Fin k → Nat) → Bool) (e : Nat → Nat) (p : BForm k)
    (h : IsRFree p) : Cert (pwTrans e p) (evalBForm R e p) := by
  induction p generalizing e with
  | eq | lt =>
    simp only [pwTrans, evalBForm]
    split <;> simp_all only [decide_eq_true] <;> first | exact topCert | exact botCert
  | rel => simp [IsRFree] at h
  | and a b i j => exact conjCert (i e h.1) (j e h.2)
  | or a b i j => exact disjCert (i e h.1) (j e h.2)
  | imp a b i j => exact impCert (i e h.1) (j e h.2)
  | ball x t p ih =>
    simp only [pwTrans, evalBForm]
    induction evalTerm e t with
    | zero => exact topCert
    | succ n i => exact conjCert i (ih (updateEnv e x n) h)
  | bex x t p ih =>
    simp only [pwTrans, evalBForm]
    induction evalTerm e t with
    | zero => exact botCert
    | succ n i => exact disjCert i (ih (updateEnv e x n) h)

lemma taut (f : Nat → PropForm k) (n : Nat) :
    ProvableIn (8 * n + 1) (bigAnd n (fun i => .imp (f i) (f i))) := by
  induction n with
  | zero => exact ⟨axTop, by simp [proofSize]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    rw [bigAnd]
    refine ⟨mp (mp (axAndI _ _) d) (ident (f n)), ?_⟩
    simp only [ident, proofSize]
    omega

end PW

open PW

theorem OMA.solution : type_of% @OMA.S_mo_259449.main := by
  refine ⟨fun _ => sem, fun _ _ => sound, ?_, ?_, ?_⟩
  · intro k e p h R
    rw [← sem]
    exact sound h R
  · intro k R e p h
    constructor
    · intro ht
      have hc := complete R e p h
      rw [ht] at hc
      obtain ⟨d, hd⟩ := hc
      exact ⟨d, Nat.le_succ_of_le hd⟩
    · intro hp
      rw [← sem]
      exact sound ⟨_, hp⟩ R
  · intro e
    dsimp only
    constructor
    · exact taut (fun i => PropForm.atom (k := 1) (fun _ =>
        evalTerm (updateEnv e 0 i) (.var 0))) (e 1)
    · intro hn hp
      have hf := sound hp (fun _ => false)
      simp only [pwTrans, evalTerm] at hf
      generalize e 1 = n at hn hf
      cases n with
      | zero => omega
      | succ n => simp [bigAnd, evalProp] at hf

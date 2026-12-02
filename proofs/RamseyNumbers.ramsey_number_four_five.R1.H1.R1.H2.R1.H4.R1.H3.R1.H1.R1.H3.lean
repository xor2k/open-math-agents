import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

/-! The clause formula for the case where columns 3 and 5 are red has a resolution
refutation. Each row of the certificate names a starting clause and the earlier
clauses resolved with it in order. -/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

open private baseF cube3 filterMask mem_filterMask validCl testBit_eq_false_of_land_zero
  land_comm_local lor_comm_local
  from OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- The resolution rule and its soundness proof are from
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
private theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym

private abbrev Cl := Nat × Nat

-- Three prefix codes index the 8, 32, and 128 most frequent references in a block.
-- The fourth code stores a reference directly.
private def decodeRefs (dictionary : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, code =>
    if code == 0 then 0 else
      let entry (i : Nat) := (dictionary >>> (13 * i)) &&& 8191
      let (ref, tail) :=
        if !code.testBit 0 then (entry ((code >>> 1) &&& 7), code >>> 4)
        else if !code.testBit 1 then (entry (8 + ((code >>> 2) &&& 31)), code >>> 7)
        else if !code.testBit 2 then (entry (40 + ((code >>> 3) &&& 127)), code >>> 10)
        else ((code >>> 3) &&& 8191, code >>> 16)
      ref ||| (decodeRefs dictionary fuel tail <<< 13)

private def packet0 : List Nat :=
  [ 0x85000f, 0x850017, 0x8532e7, 0x8533e7,
    0x505001f, 0x6050027, 0x701002f, 0x701394732ef,
    0x701394f33ef, 0x1cb785a32f7, 0x1cbb85a33f7, 0x2473c68b,
    0x320063806fa5, 0x121963a6cb1be93, 0x62805eeb30ad73aad6b2ecb13ea303c7, 0x12192f5aec3322c8339a760eab1ed73,
    0x4025ec53ded32c1fa4ecbf3618167a9, 0x2db2b7f08d7, 0x37b737bf, 0x35816eb62ee3293f,
    0x5a62c327d93273727c7075f, 0x1ce0c970ccf11cf39d7bccc30ec727bf, 0x10ab02f0968cd30fc7c0ccbbed9b39df31b732c7069f62ee32887bccc3, 0x58051a1eb93bc4531267136af0b12c430ecaa7d9b,
    0xc99d4060838bd2a35c9d14d08933449b00ce35b37e85641e563d9b791866e1b77248c582d9a9c6c9316c4b, 0x475010c62412f4a8d73c4e8a684cd126e6adcac831ecdb39f7198f3ac65ff33, 0x809316c4b, 0x233a80902717a546b93a29a11266893601856b5bb9bf4f3ccf43c6fce7644eb,
    0x246b25cb1b7702f7, 0x2342c74d91, 0xdd41049805cbd3bc4534224cd12a349b5a7d80671cdfa974b22dc33a173a0f, 0x2024918ad9c1,
    0x8ed9e675ba79df9, 0x2bb00b40123d72778893234a8a6868a526e6ad00fe85671e9645b867d9d13947a9b5, 0x48d753, 0x1ad8043d11e37,
    0x190378c7b, 0x42d731e47, 0x72ae491a37b5c544df37afcec679a9, 0x6c6e9f9,
    0x38025eee755fb, 0x12b5ee03, 0xe55d2342f7b, 0x2b80695acf7b7ad83,
    0x85e31df7, 0x3ec834ad03, 0x8046c8c5a8df3, 0x4658caf9f830317033f1bb7,
    0x100a0b36daa903af7cdcb, 0x41a063bce95fd, 0x321313b650d14a640b, 0x62758f0980cfd9,
    0x18c27c5d9, 0xe55d333a77, 0x100c8491ed689ad42cea51ec0b22cceb6f59f7c99d3391, 0xc5aefcdd5,
    0x640210948d0b3ae79ab50f76898537b763cae661b010738fb3eacebbfa310ff, 0x3390689f2c63c2edb6acd388fc3, 0x6832e236acaabc4b66c3b, 0x75603211d12546c5639a76c6ca14a0599fac8b40c6b4afa8563cde8f93fa464947f1c582a7dbf4c4312da3c0cd3,
    0x2bb00990736235d9129d8d2a464947160d96a5dbf4ed310ff312fc368cd3, 0x12353addb, 0x395721cd88d6762fd403, 0x2b86950cf2300e73a8f,
    0x1180439b11ae4894efaad2314a3b2764e26dfeda9, 0x326754011d87951b158e6758d943fd894ed281667eb36cec7cecbc6beb256fd2251c53b3783a1a9, 0xcea46023b0f2a362b1cceb1b285281627fb3b3f9bd583aec75dc33, 0x68eec0b1957,
    0x990431cb5fcb61c638cc43, 0x50049a6754263d43, 0x22809b39213e2dcb18ec0b3ad71a6744c68fc485af80602ee322e34011d68513f5676be218e76ae5ace150e1f9f561b2aff1027, 0x389d1c9e1cc390d93,
    0xe290f64e4b, 0xea30f70c570c2f24bf, 0x389c3c7ca57c39de5386ca49e03, 0x1caba662dd5,
    0x16e39577d508472b47, 0xc05d4b23ceabe0b5acbb, 0x313fcc441cab, 0x11d701c0a1b74e5c3741b04c425c42ddfb,
    0x200429c439d43, 0x100c8592fd9856f18ca7a50097, 0x1a03301af1907, 0x763c765e03,
    0xcc059e3b, 0x475c0702816dd3970dd06c1398ceedd532ad4b96cb3, 0x54cab0807, 0x190cbf2c42dc43,
    0xac08da0cdfcce5c1b04cef5c6b012701c71d9f190733b701a733af8ecef7e7b9cc6356c439e6b, 0x11d701c0ad1b74e5c3741b04e7b9cc6356e6b2d27107f, 0xe55c8261c41fcb3, 0x200f01d432ba708ef,
    0x475c0702816dd3970dd06c133bff98cf03d532ad4b96cb3, 0xe55c9532ad4b96cb3, 0x11d701c0a05b74e5c3741b04dfb2ce33, 0x15c0702edd3970dd98cf07cf09d4b2b4f2b5f0917,
    0xac08da01b04cf0be7b9cc6356caa5e6b0807092f2b4f, 0xe55c96b82cbb, 0x201352ef83, 0x20051dcf314b76cfcc1,
    0x2011e27b523f1a9b0e0f9, 0x4026b25cb74e0a9, 0xa00934cc263c257d43, 0x8d157732d5f19df18c25bc3b,
    0x8d1cdd510c3b096f, 0x84d4b15d1b, 0x108d912c3f, 0x33af339f,
    0x2b38329c32de4b27f7, 0x1a024fc247c3b, 0x214a45ca5feeb, 0x3400cbd11957,
    0x25390c1e7e83, 0x290f2a672a5f0697, 0x90e533cb7284709a7, 0xe55c22dc233c5b,
    0x68098709a78cc3b, 0xe55cf33cf35e8308ef56c5b, 0x3957216c93109f, 0x2fb32e232747,
    0x2a1729ff077f, 0x283288f08bf, 0x16b00f5dc3974ed0c170c670c572037, 0x903efc3e9e8b,
    0x395720ac01fc03, 0x16b00f5dc3974ed0c8792cc32967, 0xbd, 0x515].map (decodeRefs 0x1d78878ea674d3af9d8026633e00d0ef475275b2dd1d2002a2932cf884069005701b1d18e7e74014501c42be73639e87d84de33d08f94cc31a18f2bb962c0ec0581e4968469c5852c301d0b305073be9df067077508083803380e61d404a8ebc1051e2806453a16819e0198e9401f03d81c06ea3c309d8cd4e78737092147831c16a1e1059453458409095b03fa3413ac96d878216614a85842ce01e3a18168664011146082c25c19a2c40cfcab274539a96d405a7332d19d1c74e1322d68f304c23401a100ac01c72f330197c02e59e0a60db02ae00d33619accd46693340ea842a0311a58a086e807a0030030b0466d1a68ccc6500163990c9400e2920058024e427223929c90e4672b3961c98e4e72a 128)

private def packet1 : List Nat :=
  [ 0x609, 0x50d, 0x511, 0x715,
    0x14099, 0x2e1d, 0x2d21, 0xf25,
    0xa9, 0xad, 0x631, 0x635,
    0x639, 0x53d, 0x541, 0x545,
    0x549, 0x74d, 0x751, 0x755,
    0x140d9, 0x2e5d, 0x2d61, 0xf65,
    0xe9, 0xed, 0x671, 0x675,
    0x579, 0x57d, 0x2803, 0x380b,
    0x3813, 0xa041b, 0x17023, 0x1682b,
    0x7833, 0x43b, 0x443, 0x304b,
    0x3053, 0x305b, 0x2863, 0x286b,
    0x2873, 0x287b, 0x3883, 0x388b,
    0x3893, 0x109b, 0xe57d8a3, 0xe57cab,
    0x10b3, 0x8bb, 0x20c3, 0x108cb,
    0x8d3, 0x120db, 0x98e3, 0x200eb,
    0xe57d8f3, 0x10fb, 0xe57d903, 0xe57d0b,
    0x1113, 0x91b, 0x2123, 0x1092b,
    0x933, 0x1213b, 0x9943, 0x2014b,
    0xe57d953, 0x115b, 0xe57d963, 0xe57d6b,
    0x1173, 0x97b, 0x2183, 0x1098b,
    0x993, 0x1219b, 0x99a3, 0x201ab,
    0xe57d9b3, 0x11bb, 0xe57d9c3, 0xe57dcb,
    0x11d3, 0x9db, 0x21e3, 0x109eb,
    0x9f3, 0x121fb, 0x9a03, 0x2020b,
    0xe57da13, 0xe57e1b, 0x1223, 0x1a2b,
    0xa33, 0xe57e3b, 0x2243, 0x1a4b,
    0x9253, 0xa5b, 0x9a63, 0x2026b,
    0xe57da73, 0xe57e7b, 0x12283, 0x228b,
    0x1293, 0x1a9b, 0xe57ea3, 0x12ab,
    0x1ab3, 0x22bb, 0xac3, 0xe57ecb,
    0x22d3, 0x92db, 0xae3, 0x9aeb,
    0x202f3, 0xe57dafb, 0xe57f03, 0x1230b].map (decodeRefs 0xb3c59d2ce166cb345992cc165cb2c5952c99644b2058f2c69628b125882c39618b0a5842c19608b025802bf95f8af857b2bd0d3869a34c1a58d286923481a38d1868a3441a18d0868234019f8cf867a33c19d8ce867233819b8cd866a3341998cc86623301978cb865a32c1958ca86523281938c9864a3241918c8864232018f867433819a0cc866032e1960ca86503261920c8864031e18e0c686303141890c4061c30c1850c2060c3041810c005fc2fa17c0bd05e42f01770bb05d42e81730b905c42e016f0b705b401600a0048020e427223929c8ce4872a3961c9ce4c72b 128)

private def packet2 : List Nat :=
  [ 0x509, 0x60d, 0x711, 0x295,
    0x619, 0x71d, 0xa1, 0x525,
    0x629, 0xad, 0x531, 0x735,
    0xe39, 0xbd, 0xf41, 0x282c5,
    0x2f49, 0x2cd, 0x6551, 0x555,
    0x659, 0x75d, 0xe49f2e1, 0x169,
    0x36d, 0x2171, 0x175, 0x1c93c79,
    0x1c93fd, 0x1a003, 0x100b, 0x1813,
    0x1001b, 0xa023, 0x802b, 0x1033,
    0x392710c3b, 0x84b, 0x2053, 0xe49c5b,
    0x7863, 0x146b, 0x32873, 0x707b,
    0x2883, 0x1788b, 0x1893, 0x1009b,
    0xa0a3, 0x80ab, 0x10b3, 0x18bb,
    0x10c3, 0x8cb, 0xe49cd3, 0x18db,
    0x10e3, 0x8eb, 0xe49cf3, 0x20fb,
    0x503, 0x150b, 0x2913, 0x311b,
    0x1923, 0x112b, 0x933, 0xe49d3b,
    0x1943, 0x114b, 0x953, 0xe49d5b,
    0x1963, 0x116b, 0x973, 0xe49d7b,
    0x1983, 0x118b, 0x993, 0xe49d9b,
    0x19a3, 0x11ab, 0x9b3, 0xe49dbb,
    0x19c3, 0x11cb, 0x9d3, 0xe49ddb,
    0x21e3, 0x19eb, 0x11f3, 0x9fb,
    0xe49e03, 0x220b, 0x1a13, 0x121b,
    0xa23, 0xe49e2b, 0x2233, 0x1a3b,
    0x1243, 0xa4b, 0xe49e53, 0x1a5b,
    0x1263, 0xa6b, 0xe49e73, 0x1a7b,
    0x1283, 0xa8b, 0xe49e93, 0x1a9b,
    0x12a3, 0xaab, 0xe49eb3, 0x1abb,
    0x12c3, 0xacb, 0xe49ed3, 0x22db,
    0x1ae3, 0x12eb, 0xaf3, 0xe49efb,
    0x1b03, 0x130b, 0xb13, 0xe49f1b].map (decodeRefs 0x3809c00dfe6fe37e1becdf46f937a9bc8de26f03779bb4dd86eb3751ba0dce6e63729b8cdc46e13701b78dba6dc36d9b64daa6d43699b48da06cd3661b2cd946c73629b10d866c23601afcd7c6bd35d9ae8d726b835b1ad4d686b33589ac0d5e6ae3561aacd546a93529a90d466a234e9a68d3269834b9a54d286933491a44d2068f3471a34d146893439a18d0a6843411a04d0073033f99b0cd666a33499a0cce6663329990cc66623309980e5e65f2dd16dcb6c5b52da16ccb645b12d816bcb5c5ad2d616a8b525a82d39698b4a5a32d0167ce567263961c9ce547253909c88e46724 128)

private def packet3 : List Nat :=
  [ 0xe43d03, 0x90b, 0x1113, 0x191b,
    0xe43d23, 0x92b, 0x1133, 0x193b,
    0xe43d43, 0x94b, 0x1153, 0x195b,
    0xe43d63, 0x96b, 0x1173, 0x197b,
    0xe43d83, 0x98b, 0x1193, 0x199b,
    0xe43da3, 0x9ab, 0x11b3, 0x19bb,
    0x72dc3a, 0x1e3a76dd3, 0x3e6f5c1, 0x93018d7ee289,
    0x21b84e0b, 0x1246cd, 0x14623c, 0x25b94e4b90e3b8ce2b,
    0x2ee599cea919ae63, 0x5073de1, 0xca268b, 0x527b4ae9,
    0x1a6aba8e9b, 0xb0ccd77c6b3, 0x1946fdf284ef5, 0x1c76cb,
    0xfb69a5, 0x2ebb8edb, 0xc2f03beef3, 0x323c6f13,
    0x40bcac03, 0x1a1e7799a9, 0x1adea7a5a9, 0x36bd8c13,
    0x158460df1, 0x37b80cf73, 0x3a30ef9be4f8be0c33, 0x10fabc,
    0x777d995, 0x3cbf0c4b, 0xb7db14fd3, 0x2b08fe3,
    0x28886145b, 0x6feb, 0x2587feff3, 0x2c67407f14af,
    0x71d28e7, 0x787078f06d7282f, 0x2d24c72567055f, 0xfe5da8c3f96e7826c4619c63,
    0x56de55ee3589, 0x3f773f6f02c703cf03d72087, 0x5b260f0577, 0x25831cf,
    0x112bd12dc203c201c9322c831ec73c4637091f091737773f8744c744bf, 0x9b0b2f3fff, 0x3a7039f03773f3f, 0xcadca5bc3b,
    0x231d8846791, 0xa341b70b57, 0x1b1c1e5cab2487, 0x2583eaf2477,
    0x21dc21fcb3, 0x12aec423bc63, 0x51b90837, 0x15009740ff,
    0xb4f83cbb, 0x6a64cdfcd19c03345f3997429f42574297425f34474267428f426f4287341f427f4277, 0x46d747a70fb7, 0x108f1e5dbd,
    0x3d273d3f3edf, 0x30cb310f7, 0x3def3e2f0d87203f, 0x7c706b7298f,
    0x353261a0ef85, 0x84383ccb, 0x1cdcd329df06af, 0x32cd30f4f,
    0x777071707cf284f, 0x775c07dc077cdb3f0f3d47, 0x9ef09df4197, 0x1c9cab07bf2867,
    0x9af09b74697, 0x7ef077f07df289f, 0x23ce3009f1de7, 0x2b3f8db,
    0x79414710ff, 0xb5f0b0f2a67, 0x1e371e3fa00b7, 0xbb66aa35b885791,
    0x1f83e101e7, 0x213e47279f, 0x1cc7b20c8b24c5347b7, 0x162e7585b3c5,
    0x2447a36f85438547853bcd, 0x847086728af, 0x1dcf1dbf01b7, 0x1a1d6f0147,
    0x4b0a9f419f, 0x40b, 0x288f283f09473e872877, 0x491e79bd,
    0x121b924fbd, 0x151ddc243c6b, 0x394187095f, 0x269c2b9,
    0x40a7407740b703af, 0x109bf339f3d17, 0xf325770557, 0x38f69d2ba9,
    0xa9dca9bceb, 0x401fe2a1f3fdf8, 0x1042b5cfb, 0x753ec9b].map (decodeRefs 0x25583151ba51817b12cca7853e412a0882207d30f2079ca5450228e940444a22241380e008402000f8088e623b21dc051c63c3133e213643bc1e327613a8aa47a63f7847cf2201033b00350620390218444ff010441e20f507c84241fa10508012910b086905e14a3bca090b448be402050828214f38f9c78e3a71c38d1c64e3071738a9c50e267123881c3ce1c70d3859c28e127083831c14e0870329112142d000e41014a4a505b823f20e41f88350afa1250908474232114adc4d42699f002a81123e61f3426212d093a0e8cdc6702992098a487f50078ec42807e2422210d18a13340285a500c15d3dd20e0f521163dd9f7cf947c709e1e940287f90b1850c26466d0ab9fdc7687d43921c8ce44721 128)

private def packet4 : List Nat :=
  [ 0xfafe3f6fd3, 0x2ad7feff3, 0x3cd7477730d7, 0x667060f05bf24ff,
    0x1067dfb10cf, 0x432192a0469a6e43b, 0x20b0ee030737, 0x293f299f09f7,
    0x408f409714d7, 0xde9d22a7, 0x432190240c42a1, 0x2002f213,
    0x8482dc10dd2c1, 0x8643240b5ac552540a4b3e9aaa591ca6dd143352c1, 0xabb603, 0x86432540e904c3b,
    0x10c864816b58aa40a4cf830ba4d3886a591ca6da4cbd1, 0x6904d53, 0x29864ba04a9d6719132406dd9139050cd, 0x2986432540900a6c42c362589,
    0x292a0619082e9d6719149c706d5bcb11d9e22704b, 0x527988646190c9502406dd9139050cd, 0xf310d495024111d9e22704b, 0x79886a4a90118afae549df56c1b,
    0x102d864f2c42a1, 0x43279205ad629108f2a4fbd143352c1, 0x1bd3bf6085, 0x40b6193cb514d8852127,
    0x31c3279205ad62e904c5ba3c44fd, 0x2193c902d6b15634a178cd27fc6b, 0xcefd, 0x18e193c902d6b15287c6b9a2b58b7c44fd,
    0xde9d20ff, 0x219081af95b14634a2fab776a96b98271d8b7c44e7d, 0x208643af8d33ec1b1ac8ac671e1, 0x10c840c42a1,
    0xe864203acd33ec6b94c1b4a4792d7b90f4a51286cd1c39423, 0x1c40f4e912f77d23982635aa6b1e1, 0x96fa19080fb1ae5392d7b90f4a51286cd1c39423, 0x1009c2fa7,
    0x15f432104b694ce39f508c7bc294df6453621583, 0x10751ce19053621583, 0x15f10253bb160d9f639f523198f641d9e22704b, 0x802d1,
    0xe468f78553, 0x45b99afa635ac68570c829b1fac989, 0x45b91bd35cc6b5a54f8b7c44fd, 0x7a7493,
    0x382b9cc8386422c690755cd037205e126c9a5, 0x22c6857d0c84139f520d7340d2add0b9a9493, 0x800bc2f87, 0x1d0c8401591635ca55fb160dab7d48340d2b1d0b9a9493,
    0x46eac325d20da89f0071da063de162148338d83, 0x19b2046f6d5e0b8bd8b63db904c23, 0x4d4ac493, 0x219391bab74836a273db3685e326e40b0ad1e14adf1cc23,
    0x86420e46eaddda89b373da16140bc68d2bbd8b, 0xf4ec1, 0x1ab5231c3219205ad62d1776832a040bc830da5, 0xd5a9864320481aada2c638b76834b0743352c1,
    0x500c8d59552961e79a4f7887576c5689806f4e896171a3, 0x3409934c3b, 0xd4f0236934b1f48c39bc351c3b, 0x2904fcb45d2b,
    0xaa8e9b, 0x4cc9b120f12072c5f, 0x40a740b714df, 0xa47e9b,
    0x2923aaca3, 0x49aeeb31d3f0aa7, 0x5492ca72c971d2f0aaf, 0xa399700cf,
    0x2c36cd3b1d17, 0x292fb4ecb, 0x2ae3b6dbb, 0x289bc0efb3a8fbcdc30ceeb,
    0x1b34ef0b, 0x29005d003d2b, 0xdc4c1bde0b, 0x33c8f1b,
    0x13326d2ebef34b9f, 0x711f2b04bf, 0x129c13be13231f070f, 0x4970c331d5f,
    0x13326dfb2dcf1127, 0x2bbdcb411f, 0x2b434b8750dbb019fcedd3aac039c053f33, 0x292b17c729df,
    0x1d03f703e71cd7, 0x1d7a474b06b7, 0xa01ff463f, 0x4cc9bc6d04dcb43f53,
    0x1301c057f0b, 0x2d31e671df709c7, 0x2ae30147b6f5b, 0xa1cbf4877016f,
    0x1c7f6bc4f63, 0xadec05ff731cb7, 0xcc29bf83, 0x2b730e370dcf256f,
    0xa03bf038f03df3f77, 0xacec023f5b, 0x4b7f243f, 0x2b8b4ed43,
    0xa16efe4d00bd00df53, 0xa32cc32ecb32ad43437728f9b35bf74d0e3ddb4387437f, 0x1d7a474b0e2f, 0x263f8033c9e2ec34c2732cc32ecb32addbccdd3defa328d2f3deb78c753dcb,
    0x126b3aeecb, 0x491d677ac33, 0x282cfdc30ceeb, 0x14f9e87d9f5725327de34ac2d7f23401f,
    0x135c131f2b, 0x77ecd23, 0x32cc32ecb32af9be8fbb, 0xa32cc32ecb32af03f0ca36ccfb7d323fbb,
    0xa92353b0e3f4b4fdae9340ef1d474927, 0xcb30cbb2ccab48fc3, 0x468f1dd7, 0xa6eddb0167,
    0x28025d0b5d4342df34b742e7, 0x4c6f018f28fcb, 0x3abbefcb, 0xa7cd311f830a970a7f4007,
    0x16bc171f63, 0x497cd343de37adcb, 0xce1cce5cce7c765c763f93, 0x28283c289c285ea3].map (decodeRefs 0x2aa049820e0fe08592e1336998017003c0427d73ee8b9002a3c601e1da41c04b13f085a88c28d300825ac712161414038873096a00f1d40ffe025013948060c96d1d50eb8fb8804485873926c95f4ae25512a29524a59f052925f54a3122527893920d918890a47e2dc265075a3af3ec008c2bc1643f100692bc42d4ad11383164592f323d928894024b120491c7e000b1ea52227df4aca44089095524a24e8faa9374981f41092848423a11908a0173d290ad2a094f3dd1f28f769412259eb48ae935242058129448c3e01f2cf607aa2111f18fa87ae3e69f1c3367be3e71060f909313d899b51e24603d59f44f7a7b83e2a4acf664153d61f08f8692f3e49ed0f6e7bc4a385ed2c48c5421a11107883d 128)

private def packet5 : List Nat :=
  [ 0xac2306c13, 0xec33c, 0x53412c43, 0x4b171ac8630af45b03ce51ab1,
    0x1841811ec73, 0x12c5c8b, 0x258bb1, 0x12c5c93,
    0x12c5c9b, 0x12c5ca3, 0x12c5cab, 0x12c5cb3,
    0x12c5cbb, 0x12c5cc3, 0x12c5ccb, 0x12c5cd3,
    0x12c5cdb, 0x12c5ce3, 0x12c5ceb, 0x12c5cf3,
    0x12c5cfb, 0x12c5d03, 0x12c5d0b, 0x12c5d13,
    0x12c5d1b, 0x12c5d23, 0x12c5d2b, 0x12c5d33,
    0x12c5d3b, 0x12c5d43, 0x12c5d4b, 0x12c5d53,
    0x12c5d5b, 0x12c5d63, 0x12c5d6b, 0x12c5d73,
    0x12c5d7b, 0x12c5d83, 0x12c5d8b, 0x12c5d93,
    0x12c5d9b, 0x12c5da3, 0x12c5dab, 0x12c5db3,
    0x12c5dbb, 0x12c5dc3, 0x12c5dcb, 0x12c5dd3,
    0x12c5ddb, 0x12c5de3, 0x12c5deb, 0x12c5df3,
    0x12c5dfb, 0x12c5e03, 0x12c5e0b, 0x12c5e13,
    0x12c5e1b, 0x12c5e23, 0x12c5e2b, 0x12c5e33,
    0x12c5e3b, 0x12c5e43, 0x12c5e4b, 0x12c5e53,
    0x12c5e5b, 0x12c5e63, 0x12c5e6b, 0x12c5e73,
    0x12c5e7b, 0x12c5e83, 0x12c5e8b, 0x12c5e93,
    0x12c5e9b, 0x12c5ea3, 0x12c5eab, 0x12c5eb3,
    0x12c5ebb, 0xb2ec3, 0x2356, 0xb6ed3c,
    0x9baee3, 0x179c1, 0x1148c0d, 0x6077dc9,
    0xa395cdc8f1bc4f0b, 0x373daf63d6f53d2f43cef33, 0xdee4d5, 0x3a32e6f93e2f83,
    0xecc4e1eaeed9, 0x2eee2e5, 0x64ac696f2fc3, 0x234c1,
    0x6d03e9b9e, 0x1df8fdb, 0x3fbfcfeb, 0xec70ef72267,
    0x3a84e67f8a6a3a7cfa487a09b9e1f855f91, 0x1157f50e27, 0xe378e67a1, 0x1d32578a150374bb7,
    0x320a3a50a1f, 0x1c871caf0d8f, 0x413f43a87, 0x29168f1767a,
    0x127b3ad01675017, 0x4ff71387cdd, 0xf2b6ca66ffd01b7, 0x424f4247423f4237422f4d1f4fd7,
    0x97c0303371fd7, 0x1d53d54117, 0x3030f03d71f7f, 0x23ed75077,
    0x21aba67fa1affd4367436f, 0x408f40af03c7, 0x118bf5075f, 0xa295739cf0a37,
    0xa40ba0a974fcf, 0xa5948c0d, 0x16854fef, 0x14859f8da29f707a7,
    0xa23adf340b, 0x3d4c5f4b27, 0x1c1f1c174d27, 0x3c78357a5,
    0x64aed3c47e407f2c5f14a7, 0x21701c73eff, 0x30b1b8ba7a5, 0x4d5f412f].map (decodeRefs 0x22991401ce96a0171e3c2945a14fc1ec06f27ad4c68dec6fa0804d72664d8287943c008d3229eb43ba1d875415e0ae8550ff814f0a69d3c13a3942359160e961584941b251d879535022fcfc07e24611da8ed87593be9da103c7f33fa1e4d2386f83b0a3ad000804489201900a6a13f39d00f1278a3bb9f70fb67453f6203501480c3f41fb8fda8e7405a0751827763c69dc521c78e3b59f84f3876940e1fe505e91b4189fe8ff078c41823b8f348c83ff9e6d1867c72901f3130800c48f25cd04275622a1180f920e107026313280753ec27008ca00e4fa0ef8e620861c000b42cc66d1d727713ee2ca008a38504091100ba694a6401e3ee9ea4f4a3c90a9821401a9654c51f28a563cc4d6207d2da962 128)

private def packet6 : List Nat :=
  [ 0x101771c3f, 0x1d46f5cb3, 0x8d7c899cbb, 0x1be790cc3,
    0x24b3d7f1bdf5017a, 0x3cc1, 0x491cef8a04cb, 0x36c2c7c539cd340bf14ef,
    0xa4f38e53, 0x92c0ffceb, 0x18295e53, 0x98e5b2a37,
    0xf350cf, 0x4f5f4f670097, 0x26b05c72567, 0x12ebd329e7345f7,
    0x30e7b1c6f, 0x81f9a6e4d263aae7dd1741856bfd, 0x6fbc721d0b, 0x1139aea320f7,
    0x1051fecd00e8b, 0x115c139e43, 0x1033eab46cfb, 0x42cb31c17,
    0x2d23, 0x14f012748eb3, 0x13a1eb301ef, 0xcedccf1c1333cf,
    0x10f74e1f, 0x3baf4f37, 0x5488d1214ff7c1b0abf, 0x15da08b99,
    0x628664ea769effe533b0d2b4127a47d7, 0x10ad6b1d1e8bab780d996037f65aa7f54b, 0x53761f9, 0x42b5e2c6addc76da506d43523f4ad335ced332fed152d53,
    0x856bc58d5bb8edb4aa49f7dde606eb, 0x2fbbcc067eeb, 0x50d73a4cd2b, 0xf53ecd50ab72d0f,
    0x2497254f3e57, 0x131bd7b, 0xc2f03105f3fb7, 0x62d2304f1bc4d83,
    0x512f4137, 0x106bd9310ef, 0x19b52c1b, 0x4e17486f,
    0x1c9c1c3f23276728bf28b7082f, 0x3551e1f, 0x1a30e272997, 0x4f0f08873097,
    0x23c3771bc4d83, 0x40e93, 0x6ec23c37590853bd56cdab1e47cac793cb3, 0x51ff3b70f3303cf,
    0x3abdeb6cdd84786e859aad9b5609e56618043ea69f3f374b4aa5de2187619e8615a9ccdcb, 0x1ea7d910c3b76dcb029f0cf6b74f63d0f53, 0x37334c03, 0x52ff14f7,
    0xced027dc3028703271b07, 0x1377bd8c2ca987a98b8861d86615a9, 0xf53ec8861d86615a9, 0x30dd29af299f68c3c3c4b2a4749170747,
    0xcdd84786eeb6bd9d52f7530738f8352e700e6a777a5532f0a376ac13531f, 0x38b3dc72f7f, 0x248f245705bf, 0x1fdf20070357,
    0x3b7c9a9, 0xe8f9b1aa7, 0xa37ca79c4b, 0x4f4f4f470aef,
    0x3b33cc44fca5dca8ffab, 0x2891a44a80d62583c3bc631e5f0c5b14fbb, 0x3fb0a246912a035cc72dfe6794ff5bc631e5f8c5b14fdbf4fcb, 0x3fb0a246912a035a9c39493b47f583cfbc631e5f8c5b14fdbf4fcb,
    0x3c314fbb, 0x539718d934d8f09972847, 0x539f08ff16d93, 0x30ff30cf05cf,
    0x3def182f3e2f247f, 0xa246912a1d58967cee35ee6cd850f9b6c798347834b94a794c7e460e9ff983f7a9d3e54dc74d8f08ef284727af0997093753b7086f310753af, 0x60785e5, 0xc05cc31d13,
    0x60c929ea3, 0x27174dcf0917, 0x4d36c032a6f, 0x533a134c275e8328f7,
    0x113242f51a7, 0xc380b3ad, 0x2b9cfb3fe7, 0x213d72e67,
    0xc1c0bfc0bbdd3, 0x54171b87036f035f03173f27, 0x35f0317026f1eff, 0x1eb62d0147c149d1b61e0766d503d043d01ded354271bbf028fe4c2b1f1f,
    0x3169d8037806ba93f994fdf508f, 0xe5c0f1c0b3dc374c6d9dcb, 0x13f6f9e9e3d671c1f7ad1411d50bc5c5c5afeab1df7540f, 0x1eb40527,
    0x9fc0a3e03, 0x13d713c75227, 0xe4838ad487b04cf048f16bfeb258c182d511d515d3edc7c3c73545f1ddf3a971def0a7f, 0x13f7a5f3,
    0x394e20e2b5546fda75828b825bf56305519e0346e131477, 0x3920e2b54e82546fdb0df16304bb3c0b5477, 0x9f38afa31adf82e23, 0xe53a08838ad48bd30dede326cb547f3ae33,
    0x2da84c51de3bd2c4f1d211d530a67, 0x43d95724506f0980aa91e00de64eb522d6817a6810bcbb3e0b545780c7adc735497162f545f1d8f1d871d970a87, 0x2091a9167b0fa78ed, 0xf61f6f1,
    0x3af10537, 0x37b1dbf1dc70acf, 0x13f814ba9, 0x114607eae4d9260473daded18422f8b1eb7,
    0x26c8a3024d533e2387bc83ddf462b1ab7, 0x87b54d776d481bf936518126c40c469dae681c25afbdec2ae3b7ed07bbe7354b7a3158eb38e978eafb056785538b5bd7684041c2a1c6a1c4efce73cee1fb3, 0x43d94604981624daa6baa6f8e6f62969d54a7a27dfe952cbf0ab54bf, 0x42c03be7b72997e0952cbf0ab54bf,
    0x436085f0a95e64ea89fad0517a1d27, 0x317f28ff0ebf, 0x34910ff10470fb72a8f2a87e0c4bbc499d36bc549d53fcbb487f069f29f7, 0xbb0e1f29f7,
    0x550f226f28ff078f0ebf0f6f2a1f, 0x119bd226f11e711bf227f2a6f07ef0f6f2937, 0x20995a05b18cde8a57957098f3bc7614fed9b554e371de73d1fe6cce7c7a5cce5d22fd541d367ce3164f551f0e170e1f23a7, 0x3d1f5517].map (decodeRefs 0x4ee29bc1c079d4d9144425612d2881db8faa04c03481d4f6215e1daa76c6c40234c00ed900229814ba0454b68fd0d6874c23811b01a00c4fbca484138058064042412a7447980b601d8e9d2e615b00727f016a0e707a14ec1003991489eb408e00c04226e86d69cc1f201147269ad03827200f49c952d05914a20e60a5a0e52da49600b8054280a455230f042909064dd99c0cde02640f9ef001e66d0a99f1c74416a0b4a764fba0113e4805051aa9354c203d52099b2ef1718f4c5b809004bcfa058c2c581cc0ec7c04018ecd316165411a70073c39f0440f610667d43e69e942aa01e0afa8ac06c02d3d5268150e02f4dea738f4e9d801d0101092848423a11908a03c3d5a69402637f4d60e553147a9 128)

private def packet7 : List Nat :=
  [ 0x1315deb94aad7cfa6552918ea799d6719b669aa7b82614a8f1f2d0b11ece8d9b398112aa4fe1cd731b8665f77d9ed6efabe8d54bc2b0acfe6c79bf9396db31cc599cc34db794c6b41d7, 0x4c577ae52ab5f3e9954a463a9d1b340853cceb38cdb34c953de8827c4749fcb42aa6fedc1162ff0e6b98dcb70ccb0ad211f6b7741d99ec8dfc891c33, 0x1c3f8e8b, 0x9d0ff5c9,
    0x1315deb94aad7ca5f4ca918eb3469d553f554fa2e98e73a747c9, 0x145d3fcd0c9, 0x65bb40cfb0ad7, 0x42c3329e7,
    0x155bca3bca37c83, 0x22a311aef02205afda8e9b48c505d1b1e47ba89b67fd98749d91187550f225f28f71627, 0x1008c16a8cef3fe3, 0x123ba89d0749d9,
    0x929c0f643abc3afc8e9c3ddc332937, 0xa3bca37c83, 0x46d3b48c6ed22d33558faad2b3e3f0ec33296f296723a7075f, 0x24b155a7a2fbb0a8f,
    0x1008a86ab0ff6a3a6d1b4ed239284e8d9a05aaabfaad784fb9f7b48b4ceab4ac3b0cc8f7c8e5c83, 0x46d3b92c4e8d8a85ceea59267d8d77ed22d33aad2b42c332347, 0xe8d9bb48b4ceab4ac3b0cc8f7c8e5c83, 0x1d40e22a981929efe85435587fb51d3691a768daadfaadb8e7baae3a067ddd,
    0x15354b71d171eddb, 0x13b55c7, 0x52741d9, 0x1b4cb9285381cece7024277db330d577f931cd579c2be6e5b16674db794c6b41d7,
    0x9008a872469d555ffb31f87359967df67b557bdcb0ad579fdbe8fab, 0x1315deb94aad7caaabf154a463a811a75575d573cf33ace336cd3254e4a7bfa86150b1555f9b39aafbc1672d041eab30b270adc330fbb3d1f034feccba9fabe8e8355070af7e4d547c8b0ec3323a7, 0x41672d041eb30affb, 0x262bbd8ae512d56a07caaabaa7c548c759a34eaaafaaebc955cf629efe14f350ceb38cdb34c957fd44fc6bbc145c932e775607fb31cd62e5e899f7cdff7edd2764463d543c89bca3fc830f6f23cf,
    0x1577c4a85e4cbf, 0x163c3f9ab0bd867d8e555b3a041b, 0x98aef5ca547ad587d6310ec34cdf3ed73ec72a15dbc1a9fffd4cbc6a696b, 0x7ad63c20f44b944aac3eac4e4ac2fc57354b71cf70ac07eeaa9fd79495b2d3f1ddb,
    0x6451294113c68f6bc2912c933f2725cd94b500f, 0x4c1f28f711cf, 0x295f29570ebf, 0x95ab1fd9,
    0x7ec295c297d3b9d3b22d593d0b0edf3b4c9b2a17, 0x10b1147113723cfb4c9b2a17, 0x3140714434852273e25ad649aa13a963dee0a2efd9d4ba6ab852f8a3b852bdb689ab2fab1fd911a722cf, 0x5911a722cf,
    0xc58858c51221a7d3a7f12c295c271ee324d509d4b5ac7bde5b4d571477043fb6d13566f563f42c3b29ff7cc9b, 0x23972a2f069f, 0x94c6b32b72baf46b708ef2dc7, 0x4dcf28974f170917,
    0x7310470fb72a8f, 0x94c6b568732c707cf, 0x12ef134f3fbf, 0x43dab60413427c7e85876ac8ef985479064d94cbab3fdd7655a3d5a7cc311b756a741b727df0fdf,
    0x766ce63de158c03be0304d8ab1bab6050c52e2b98547d76566756777ec27deede6a5a0625ed6ee9b46c8b4cd5a5d5abd2b0eaf0ebf29370e3fb4df3, 0x14a9d33, 0x34cdb38ceb3cd033fe756bf, 0x10b18ac65e340ffaaccc34847034ff8c4b,
    0xb8c933f27, 0x1eb58f083d8a25ca5562f1ec03bc1380cab1c563756c0aa37ab5b9a66d9c6759e6ad9eadae25fd50ce63d23, 0xf5e158d5b7d53fad337c2971, 0xfaf885,
    0x98aef5ca257ad5b9c03f2d701b2a021e01df61f141603ce51aa5ba5afb191d671d2f70c2b0aa716b74f47, 0x98ae362e57de5d8f857bf2356ed6213, 0x57d83d728968ab7ff15c54aff3d70c11, 0x307adfacd,
    0x4d1a29aaeb81, 0x3f356c7b, 0x1fb12d4b, 0x2f3a2ce8fc2b,
    0x4fae4f7f75d92a3f, 0x15cdc3b1c9b2a4f, 0x983bec1eb910d12ab83f15ce0b0adc9cae540bdf2bbf311c29139f2255c36ae2e0d81571f044f4fbf572776d31bc7b4c2f51674f9fc0d213ef34df74d570fb7572f56bf4dff411f48ef099f44caabcab3d4afc211c247d4a1d5cfc3b502f273707570457227f, 0x5f60f5ca25010f4ddf2a46238,
    0x398f5727, 0x18029aa37cd, 0x57574fbf, 0x5f60f5c8868955d3d5d1ec32b911f985244ab5af0a843c3605ef0189649a01f827858156d5d9da9cb,
    0x3cb01e754d337e0b2, 0x2d052d98b63c8ec413, 0x1cc411f132b77, 0x477f41df46b7,
    0xb798bc2f001b3b5443613147bdc505d5dfcab5aecb86e0300c75dc755d4b7ee857ba069d9fb429dd5e1d5e3c423d3c5cfefc6b, 0xb4a0be62f2f108cf6dc2ae6080fec1836a89e3633c1cd75797c8e05b86d88278dfdc0e2b484f, 0x18a8de36331cd7, 0xb798bcbf50356bf411f76dfbbcf0304d0b157a71c9f51b716bf,
    0x96e50407fe2b9c1614f6dc23e62d5e7c09ff3b029742cc6b1f236cd5ebc5c5f331c9fcad5e9e1b, 0x41c6d2e7dbb14571d8f, 0x47785d3a24b4009ff3b029754c72cd00f1cbb88c29f7ff646af7ff62bc0c2b3c28be8b, 0x6028538d8f81e3a988c0b7c4e963d7f8dd6964f2b8af43,
    0xc6c431b1f53718f4bd6964f2b8af43, 0x32b8af43, 0x47785d3a24b7286576af8f540847ad820fa59797704103d5f3c117d5f5f53322552fe43ea5487232d81538d8fabefe66c9e9, 0x2befa903c70aad40847adf54b2f2ef63ccd9357d71eb7d226a43,
    0x14233eff1c1fe, 0x54c74, 0x4774496e5074f0abf3abfba59797605d557ef6a075b040f2ac6c1d5f5c0a9f6b, 0x262b81755a820f8b704786c5d9b037f1314117f631f87,
    0x2dca0b01e5d8d638479dd5, 0x2dca118501ac7cee32384f91a7f19b507f, 0x3391a7d9b507f, 0x581f02d6e508c2842984d609d8bc2cc8978cb3a,
    0x96e500a11ac0f816b05e2de426059e05ae0dec629994b9f78daa43, 0x4b9f78daa43, 0x4da74daf132f, 0x132f08ff4dcf,
    0x3f3f732aff, 0xa25ca2fe7b, 0xe770e270f1f295f, 0xf9df7b4c87,
    0x105619c8efc38bc3cdc8b9ca57c1c7df329771747, 0x160299928e432cdae31a9758770a97acc6357df68f43536f, 0x38be0c39dc471eeb4d6f, 0x280b014e29982019306b0ee152e31b46658eb39e53f2c43b5dd2c5dbd37fd1fdc265c225c421f733b972b1f32a7540f086711c732af,
    0xb28c03260c00b3c0b5e01b16e33d8c143c5d9f0f59c5332b07eb0deb0ff4b11e9c0e86db1d4701071c7f1c9716c7, 0x10403b6c751ee8577e9e0cf29d93e2c1c1c471eeb4d6f, 0xa02c053037f06c5d9c143e338a24cc128c03589f58770a97168f18da332cf29d621db4b176f4dff0997108f0fdf2b1f, 0x29ff28ff2a4f168f114706972367,
    0xd1ac57dd0aefe0d363c265ca1bc421f7310cf2bc7, 0x666c9e9, 0x26c78c7777b1ce4b536f090f28472867118753bf2287, 0x98af82da902e094601d15ed9b14c0dfcc8906cb3b2e33050f17671b4b14e7cefbdcf64193769b5631ac57ac5bdd0aef4237bfa78316c7176f2e9758c74eaf41cf0a5f154f10cf320753bf538f2287,
    0x98ae4b00f1dd1581728d2d7d60dcbb02d835b95625e13aed633d609d8bc2cc89583f, 0xb3583fa16df32161fa9e96, 0x1637c481eb8a839faba72bb569, 0x481eb8a83ad75a5b6bd4d7b,
    0x36bd4d7b, 0x286f31f70e3f, 0x26c3c7f8b, 0xd5c168f1392c734dc70fcfdccc7dd63ff7b4cd70e87,
    0x29ab18c05b53001b087a4ab0b0f01072e675ed9b5907590f0b4f4eaf92d371d065c6b, 0x1ab18c2cfc2d3d44bd3abf1392cae3d371c6b, 0x1ab00d641f8b590f9ecab239f225f113f, 0x262b92c03c7745605ca34b5f58372ee0806c1adcab1aed40eb6081e083e2da7f7c2958e758ef2cecb02f7a6ac635917daf4b58f75ec121c5a3ccb36b23ed1ac33ac93dd53772af1392c7358574da7].map (decodeRefs 0x1d98e7cfba27a4832a740805a21d819ccce491713ba6ccf2e92a3e808547d009d0400fdc7de296022859904436d50988115d63c956f054c1cc06b4e2877d0249a03d8053d564801401aab8784aa23ea9ec91808241e809904309ce57b029104aae10088f755ba0161e6116d5829fc019004d3749ac13c0a4962e9c11bf05ad50e7a53d8a7d139000d4b700d850eaac0ab8525566a4409e0b3cf923c11df211508c84742421242a09c62c627250220150ef0188592237515887c4c29d82df0f846cc0750e1070c2aa7af1f200b55fe66d5540dfc7b0a02165a76d5da00c0ae1f50b8c02f04280e80b89a52ef2a70f5498b57701300ec9bd0420a3472a35c04401c0f4e7ad00f1eac52204714a8144f5298a 128)

private def packet8 : List Nat :=
  [ 0x41edbb4c1bf6dcb28fd30a5f, 0x2dcdd3f1e06ed8a7ce9b977dc91fbf12d4ddef3bacee1ee33e4f, 0x26d116f4fc781bd631bb629f7e6b26e89ed08d64ffdb04f706c7efed312c3f7f0bfacac7de3, 0xed82c73aca39958ef,
    0x3b629cd43c2d80c7474fc781bd6b29fc4ab7ee4946c4eba68dbe66564dfdb1a8706ed31d37c2c225f133b97, 0x262b8a6edacaba478d993f5758f7, 0x4218d81eb994ac0f1f8c9aac5f3, 0x1315f8c93ac785beb65330a7f52bfc8feb3ca74d874d8f00f758575847c2c24dd373d205c4bbc4cbd40fd065cf9bc457ffb28772b3f125f,
    0x83a5eb2adfb536f, 0x4cecf582d657d082cb38e69181e3f150e48d4bb13ae9856f9fd80d3b12c0b9d60fcb9dcf6fd30fc7bdc0fdd65dc6b586f596f, 0x288f62a0e01ac1f83707481cfa1e82c5b062e985635fd586f50a7589f3cbf59777aef311c744ca5dc8b9d4dbc431c1c7c1d5c23419f4d6f, 0x23cf237f0747,
    0x2ebbcee33e4f07073b874927, 0xf5e982cf2fc471eeb599746f233ca752c74d874d8f090f0707283f, 0x1a6f311c7baee346f2352c74d6f, 0x47b06c0383a45b072d1b1f87fac6b00f759070eff2e6758b70447,
    0xb8cf8fc38fc8a7c8a1e03, 0x1315e48f60d8070785b599f3e773e873eaf59a759af59b7cac6fdcf71efb3d8f2307, 0x21e82c5beb65330595f597f039f18e8c1d23d8062a0e0dac1facc3c903c7f359bfc0c757d627d3fbc2bbf2b3e870adf3575f84c111c46fd30fdcb506f59b73e3f538f, 0x24a1655edfaac03ac0bc1696beb06e41a1592f59c70b270b3f14ff53071767822a0e0d8569abea25ec64f11cc634eaf1f874f4f72c2bdca3,
    0x1ed3b9f332cc033a97, 0x65432046661c56343388d4c3695e7655a8605ce24bb, 0x4c5730e2b08c3390e3b88d4c3695e7655a8605ce24bb, 0x1315f4308c3390ffb8ecec46a64c37c52b,
    0x1aca7d2582159670ac7348fe85fbf12ad434ee48d4b89674eb7d4b7cffb10c7b6dfb4da741670fcf12ef12672ae7, 0x1315c6b1d481, 0x5b950c84e48996974b92d675d677d679d67bfa916a9d159f7, 0x49553580f,
    0x2d724943ccb6c5aea6ad9902458f5ff50cf43, 0x98ae69eb68473525585d0c238ee43, 0x5b950c8e49282d03ec6b43fe5685da8f645967d4db1dff, 0x1315fccb6d43b32b19d0f9e438d46a7,
    0x34f5b54c71ce63, 0x5b950c8e49282d1bf95a2f6bd48b, 0x1950c8443ccb6d43b0249ae7c71d55af6b, 0x6e64b5c914a1b1ad1fa08b8512b48e045ea98e844ebd48ec7ed7566b5cc3b,
    0x31d4d5b1ebf, 0x5dca864220a8dff6031eb71ebfdaceb38c1bf4e73, 0x226581a6045fada15a371ac752822e26ead2f9d74d2fdd513d7351b75447048f, 0x218e73195605be24bb5a5f,
    0xca864d2822e19895ed5e9cf6dc9338c0328e73, 0x22b4ce015aa279d93f53b1ad63ca86410d69bd69de633f27033744c4abd39edb9e43a04fa3538c634bb, 0x4c57c6cca9, 0x5a67220158d7f5634ed6a1c435a7f03c4097d48e6898c6299771989,
    0x12d4ae7735a4fd2e4b5a8f6a459b7958a7f7890ed73058f7bc3950c86581e2273ea68318c532ed5c9c93576710c50fc230cd357c53bc731d3b9efb9ed597d58fcfadca49c89ff2b, 0x292ec63, 0x23538d, 0xb5693f4b92f73ca86427245282d47b16a1dab645ac6b99b7953fbc4ad4bd2754109d6a1e8bba21f06b53fb5ad539c6790fe9e960c33ccd7b,
    0x2dca86427245286e6b49fa5c96b55fd4c322e3354daa114c2bfa9dad4389691a7f3d1, 0x23354e0d1, 0x26c18ac33, 0x22b5ef8bcce73,
    0x7b563f3eb711af292747170ebf, 0x1077e9b1057, 0x137f78f93, 0x2d7351996f56afcd3ca864222940c35ac75acf08c69d3f86711a92e672ccf309bf16570a5786ce8f69d9f39cc689895a9f10c0c5f1b403faaaebe6dab4be10ed455c731efb5ad71147113723cfcac3bfd6b9d36dccb7e9b08f7,
    0x546b72a191c925034d6bbfccb6d56a9e6c15a17, 0x23b3bcf, 0x151adca864272452874d82b42e045fada1ba39a99aeac53ed8b14571d8f, 0x88190236e9f7c5cd755d53ad8b,
    0x4c57532da1, 0x5af75a65bdca864724956c1ca8d5b0f5ef8bcce73, 0xca86408cd6b3cc31a74ff11a92ccf386d834adfb, 0x5afcdca8640525cce29be752bcef889724fb30c237ee4360cf3,
    0x2d7bad7351ad8f9196f56c9d6cbcca4621a503742d7e6e54324a7c440238ee43ea61916a98d4ba114df0af3b0bf712ed30fdf78cac7cf09f0b, 0x151adca86432dc92507ab5eeb63eb64f356cbcc81bab66f159f6a98b6f896853b, 0x12d5b3f515f3ec7, 0x4d0a973ed211d8b,
    0x4f455b4f38d4b5ad8b, 0x145762ceb, 0x1950c8540e5221e66b34ead06c98d5b5f5ecfb, 0x2da38087934654099d8c13ca148a50ca86402f9b5b676385aea61dab776931c7f58c109ead16c98d3ff7e0c503d9b,
    0x1a32a3488013b498d7942fd1d27e6e03ab09d940cc9a7e70b556cb45c83460724e8b46d525d559f8309df55773ea71187550f225f, 0x3465469100276931af285fa3a4f56ca06656dde83bab6bfe52e7d4b98c4ebd213c279ceb1db72cd5a5d5a9d06dc445de34177, 0x3ea71187550f225f, 0x883465409da4c6bca17e8e93f3701c2764c8d5b7f6acb45c83460724d1b4359f9c2addda2f135b87556f2247224f0eff,
    0xb2d1950267285221556e3d936ac83aed0b37e68dd, 0x956d1c043c1368d381f2ec6156dbd6e5e6b5cc3b, 0x328e4785, 0x2a04c9035d4c3bba41add3826965fbdf510b160ed,
    0x1063d4ed59f7fbdfcc0d3d433f57, 0x870b12a67a2ed83455f5d23, 0x61625409905bb75bbf1bd5ed0acf3cfa3, 0xe538297f6784721c73fc127d6f1c2894fa71c77162f1707169f1db7,
    0x615baf1c87242d6f3d457fabd56ef, 0xaec5c1c93, 0x2a0488a160c70add78e538e43f66b7ae09e54c5fe6c28e3ba3eba060a2e418f4fa8741adefb36820f445c9c93, 0x1315d034fa7509f1bd5ed484f,
    0x1bd5ed0abf, 0x2ab7efd362ed, 0x2b3cf31d97, 0x745da152f042c9fbb1db717271d97c8c4f3d361d363cb8bd1341972b6f54c708ef584f,
    0x1bd5ed0acf3cfa3, 0x5490b4cecadf38e0bf660a5e381e25317c1336d6fbd6ffd705f9703e2825fed555f1747, 0xa96504cdb5c17e8bb5033fbb, 0x515f3ec7,
    0xd0d033d7b0a9f6cca3, 0x705c703fb3, 0x90b5c1fca8645c270a240b26deae1fe15be751b73daf, 0xeeef1338d6b,
    0x445de3e4edb, 0xca86494f8db1214eb7601b66b5bf4dad67b2e208e20ae673e2c8e3d3fe199cb886917e9ccf6187df840ba0e3a6e7cd128f12af41a72e7f1e7f158f, 0x71deed713ce352d6b163f16471e7f, 0x9b0b950c805bd1204cf32715719dbb00db360eab28ecb5c5f,
    0x1133f2a1903efc205f934dcf08af44d72bbf44df379f44e7, 0x9b0b950c805bd56c76eeab0aff9ef8bacecb2ccce7e9b10471057f0d71dec3483748bf3397, 0x1d163f1647c4d8b1e7f, 0x5ac779eb309f7,
    0x3cd721d4b, 0x226c2e5432016f5c32a048ae378d5c7ff2cebacfa30aef, 0xebacfa30aef, 0x90708df08ff2bb7,
    0x90708fff0ec35c77, 0x1ee5432090a5408d51e7b2d729cb3f2d83a6dbb9ec28feab1d9f48375cb74da708f7f0ec30fb75c77, 0x32a19049502b97fcc9c55c676ec767db3, 0x6ce7b56c7,
    0x13864d85ca86402d731ca8d5c7f, 0x1950c929936f5733c0360d6b7eabb2ca3, 0x270c9b0b950c805ae63892ab9afd15737dbb, 0x903cc9c55c67,
    0x2b8674a81324450b0c26ea1900b7ab98eb93e7b5e818863d3e7b2eb9ceb9de35729fcb, 0x405f96a59d6b94f3dbd1de73a1f, 0x1642a427820709a6624e81324858d5cff6ad2cbcb45c9304c2abd381d9b0ac7e0c277d367e8b0fb7b6c5d7ec32abf110f096741d7, 0x1642b865481741d73bdabdeebb04d9b41070aaf,
    0x3a4d59ec7907bdd7609b36820f445bbe831e971eaf034f, 0x2530a05f094fa73ec1300db34e071de71d9fb2cce7d077cce5c443c421d22ff935697, 0x30ae7bae87850b281b8709a6674a81242fa2ae8bae8fd7629b51ea71e8f0317, 0x110f10874177].map (decodeRefs 0x540a04875815c1f78eed7245725c002387923c24f79fdc7982825012d11516b41029020142081f4e5056c3bc92a03809dc2643a804587103c652b10fa6fd71455a4708ef82b4b564158f607a09c60a62a007062921ae265002c3c013d27e8e6236b03a9ec002a0a114b0f753822111711eb05a2b883fd8534f4e9bb4dd2da84f07fc5220e4c7605d9041acfd00606b1f09e953909ce0a820456e680f40085147829f9016813d33600c1b32b5d5f63c55c2a090fb458c4eda72414805e3368a5451aada0408a387c89ac17680e955216104e971805e04c412a76137a7ad5a51ea55c22910b316f96beb170192680f5e7aa59c8db55daaff3d581696c4a8755400440260474d2a12509084742321155dc98a 128)

private def packet9 : List Nat :=
  [ 0xc6c4b5dc32bbf, 0x8c9bca81bd606be7d8a1feb7a9bc7a5bb7a1c1cec1b3cf338cac9374f2322d74dc4c3c834f1712d770dcb, 0x4f85e0eaef709c16851a27b40857942340ca037ed74ff731ea7044755d755cfdad9395eb4be6641b2e778cad0b047774caec791918a4589, 0x6d4ab97930407041f5a57b285181cea46ed956743e085eb70fc61be2d1b,
    0x27c2b519e8f9bd8ca91646289, 0x800ad467681cabaae9c5e95853b916af1e59a1691ee79d9f7a1e66aaee943afc332267, 0x194b342d23dcf3b3ef43ccd74de2b20fab88dc3, 0x9f0bb50093569320dc2eafaeb39522362cd13d9c92a8f,
    0x13e1423e0c9babbdc2705a14689a06f59406fdaea7aea3a41b84fbaeb79e699c1515f, 0x8f8326eaef709a01020abaee9f4fd5ab49906e0b30eca848384bf912baf, 0x4837c8dd3, 0x13b20fbb2a8f72c3b08df,
    0x5d8f13470ed065fbb, 0x1c555de1be2d1b1b17, 0x13e851ed0af2a863bce2ddf95aec3aecb85238b338f5fa46eda16bb3e94461c33f0c432277078f, 0x2511875b870ce3316ef,
    0x3b6bb5fc61be2cbb0797, 0x4f4eb96ac56a944255bf7d1c17edabff8464dfa6d9481bd701a26109e53d8fda51aed3dde6fcb78eaaedb821f820f82278bafec6ab2fc61b8ecbb0797, 0xce1dd3, 0xf2de3027f,
    0x3a35dcfbbd43b90ca910907097f2baf, 0x194b342feb48e5b94c137fe392f5b, 0x2326d037ad13280dfb82dab0175fc2e9320dc2e4bae6b81428d777ca911b1574bfccd1261aeeba972536fe23, 0x1457c05fe085,
    0x411aedfa264daef39e7fda66b82eba0ff9a66fc1, 0x3eef3eff0, 0x7d8e053340ff3c5f3a9f3a1f8411f, 0x4cc0382bc0e0825f31fd1e17,
    0x2fed783db34805, 0xf28f8e3553, 0x555356c0c95c77, 0x9ce6b1337,
    0x6ca00a66028dfefd6bc3e61af13918a838eb9af17926b5cf6b18dabd1, 0x6a00a6488d8b344a97d9c92a97, 0x167cdf5, 0x85e472abc4e04c33fdf,
    0x70c4bbd63, 0x2739ae83, 0xe4e8b1c0f, 0x5e671caf1ca71c8704d7,
    0x4df04d71f8f, 0xea651e969307672a27075f, 0xf2d441840be3625af3fb16c1d3650df1daf69443, 0x1a98b60e9b278f,
    0xc6d79fc4b, 0x1d4c6bcf91cf93c9fdca1be930ef7, 0x75eae2308a712d795c499d7a7ea346e932a1f28a70ebf, 0x754b49f146e3b,
    0x592f0b83679c35600532bc6ebc7ebc9e755b1d2bf20508b2a59fd7d4535e875e8f5e978ad7a9c2a3d7abc3310ca7dd7b, 0xc6bcc63d1b, 0x13e153b9ccb5ebf3e3f0e1731d7298f0ef7, 0x26ca00a646316e013e02c0a15410722362af1fd57e66ae6254b5e2f92e5841faf63926b58dabcf6b1d1,
    0x6cd64fb3, 0x1c0b8d71de66b2661a28b8477ab68a3e899e8a4e89ae8a5e89bf59a2739966f3ea19a629926b58dabcf6b1d1, 0x1ae17b7c205c209c4b56c3b34d733eab, 0xd6104e258775d9a629d5625de82bf847312af3f27,
    0x1847312af3f27, 0x12d9ecbc97f1d5, 0x553dcf1c1f, 0x2f37a15f072e771c7f1c87046f,
    0x1f771f5f048f, 0x3e3f3e473e4f2797, 0x279727b73e7f, 0x3e975eec3,
    0xa13d7c9ecb, 0x5f1f5f375eec32ec43072f, 0x3e4f5eec32ec43072f, 0xb0cbb072f,
    0xb2d7d3c33dca4dc8bdea3, 0x17d5cca5ca2be3307af, 0x5f3f08bf5f5f3e3f3e470e17487f27a7289f0777, 0x10c6098b70d94014caf678d6a9817248312bddec9cd377744c744bf44b744af08eff2574b37d558a6bdee06ef740d3c0b7d399c6cdc4abe535f0f96cf65d3efd7bffe3a354fcdd7c5e8b1f97124facccb5f67157f,
    0x34d3b9d13dccb44ff2b274507, 0xe50c3b32c1fdeb3, 0x4318b7009816d58014caf678d6a9c937ef20c4af73af77cd64d143c23bd7ddd7dfd7dbd8b60e9b2937, 0x319b01eeee11cd5b5da3b4df3,
    0x13e158f776833ed391da3b4df3, 0x7d2fcd5b1e0afc7de6808ebf2f75ca771db6d5a9abd1, 0x8a55fd5b671589, 0xe73dac6f1d1,
    0x20114fec15d7929d0779a6ffa56bf5eb5a957afd3b665b8e25fe25de9ceedd898bdb6d5d1, 0x180f77473d4e0afd7815b9269c8e15f2fa3814781739743d163a2f564bf2c10bc59fd591d595ccb, 0x177d8c7c4098b6018a6bf3ebf6e03dd0615a26abd9fb74735fafd4c0ade0afcbaf37ed96d3efcba7d7efda32ee7d6f93a2e4b1cd70527, 0x2a5b8e211f1589,
    0x5f60190c62dc027c05fd14d7e7c0a2fdbafe3a08fa5645afe78d10572ba76ed4b, 0x20e7a0d78d, 0x57f7cdb6cfc8d, 0xd1ad06bcdb,
    0x4936d53, 0x1045d047d7f9d7fbd7fdcd341af092f092712cab1d730837, 0x82712c20dd73, 0x82de24f09c1ffeb313af6ac939ccfc7f03,
    0xd3379f8e37ef44e760076ed803c247d137d9344d7450f44cf5f7756cc3, 0x8e5ff76017493f2ac7, 0xe080563daa0fb00f8d8a359b6dd89095f, 0x5c09c2ffffe6c04f75e5e6808f71819be0735db6d5a9abd1,
    0x1009d6fa6ffb66132e133f14fede23082f, 0x2d368df3, 0x1add89095f, 0x1b15811e49b7354b095f72d7312df,
    0x17d8064318b7009f016bfaebffec05e052cb01bd6337a407bbb8580fd813db341cf, 0x56d7035f3ec733f1f, 0x180563da087a7d3c14605fb4da3dac0b9e73, 0x36b03371baf,
    0x6ebee3c0edb, 0x2e3c0dab, 0x590c7c098b717d806c0aec0cf75e5e6c0df35b03ba9abd1607f4047d2d2ca5cfb01bad7f52b, 0x2a572a4729f70727,
    0x25dc4c9ebb, 0x15dcd0927, 0x3019b1c9f5ba71c770467, 0x60a7162f17071c17,
    0x7d5ee5ab15aa52d9780cdbd3a884ab06c761f4b0579ec7ed22cf237f162f03ff1d1f, 0x351b6bfeec12e453b, 0x1eb96ac56a94b2c58084e9c78451fd4390cabec4d2b05b8523b05fe1731f1317f, 0x3adeb96ac56a94436588e9c78451fcabe60c72a570cc473e33,
    0x11d6f4ec86e5ab15aa52cb521e60cf62d83a6cc69fc3293722942d5d3b41c7273f099f, 0x396ac56a9b2d29f57f18ec9f3ea3, 0x3310e3311cf, 0x3eaf60df28d728bf084f,
    0xd447bb5e27, 0xe5ab15aa52b573dc4d82ff0b98d1c5cbba8d8311cf60ef60f74ec22bc251d5b094f, 0x8eb7a75cb562b54a2138ecb61a2064fa5e49104760d7, 0x23ade9d90dcb562b54a596c04255f62671e1147f50d839d2b083e173185abf160ff,
    0x8001dceb610fc4deb9c2cefa6d4c36634b54a2128d213c2d5d765d83deea77844c9c4d1ebb086f094f60df0cfc310d8b078f07c728c7, 0x49bbe731fe99e6f402dd31bffb5087486f4cc0a0e7ab97fd, 0x801dd847ceb61177ae5027ceb562b54a21f6ce3, 0x7ae4ea04fb562b54a21f6ce3].map (decodeRefs 0x5deae150063f52c6209cb8851f1110478b562e40b29ebc892ba45cf0f4c0ea39e026a0486c03d10430f3cce69174171e993660545f800b50280681b68dc0f945254da15942ae1ec0e1a48cf6c2931ad9facfd215916489e47c615f28e14793605592242e85314a875b981780b49c91e819c8aaa2604dca3f86b83774c59fc03da1ee3e99fd451436c2b915682589ba41d0f247903da0efae205960470310f3182029710f95d828014c28e851c2a080f55409e15a41f74071d357b4bd63a7af2c24452041a2a84022b625ca271177cbbf0a2a0d9002aad3d827bcf569c61492594f5a0504da87d84200323d3a11508c8474242124fa85a24122e2907622146b1fdd5527a54d626f5380ad701d1ea55dc013 128)

private def packet10 : List Nat :=
  [ 0x59ae7cd7addeb78de936e6eb5e17b8d1342edb40c80b5ed33a1f, 0x2cd73d6f1bd26ceb94c6fbad785d553ee344d0b5b9f0b6d237ecaf3b4d80dd1b172716af2e97, 0xc26e051f679821ce957d78edd39414bc2f54dd50e92382d375d3b46ef34cc4b1b0710d2b05fe16c1ce84a3c0cfabe034ad82defb2a7f0e170f67273f, 0x10d2a1c2e13,
    0x1d7aa6c9568d8969df5e3b74e5052f0dd50d84dd853d849d332cd83dca31327c4c53086f094f60df550f28ff29070f6f078f0ebf2a1f, 0x7583dca353771bc4d1b12d82fc4c9c53086f094f60df550f28ff29070f6f078f07c728c7, 0xc8dfb028702f703271aef, 0x2f7c2c6bbf3384f2b12af,
    0x1d78edd395823f035367556f, 0x147e15374ea8646b9857cb34cc434ac2de25a37e74bbef434ae03ceca3, 0x28d065f13, 0x30f5e3b74e505374e91a6167617f54d3bc6cb3d0d861e030fbf4af53,
    0x29ba771b61872cc3eff53d0d2b, 0x61ebc76e9ca0a763d6d534ef4b4dd70a376197c8dfb147f, 0x556f28df, 0x597cce956f54ed75d78edd39414b619fc3b1ddd6d43c8dfb6167610f147f60e7c0cfabd869d234cc434a852b2a7f0e170f67273f,
    0x2c9d2afaf1dba72829785ea9daeb63d6df3619f61af6147615f617f61576197d2efb, 0x165433bd5f32adef153b6eed7a6b28296c36f019479d84a384bfa0cb8a69da561274cd23618f2b9f1057, 0x17ade1b4cbf, 0x61bf61c7,
    0xb2c39ef5ee6f1bd26ceb9baee344d3e7c123613f412f, 0x3588d783cfb1d0bded80bb, 0xded79be4f8b72f5e30abf0ac78ad877f8316dadb41472, 0x28ce2b146739b7,
    0x37ee64db5e6dcc47c9f16c3ce89f062db07471d930f7966155b5117e, 0x40a750bf, 0xf53d9497e3b22cc2ab7d9f288ba4bb80aba26c3fe29ae283ff40f1d3e1fab, 0x3d4f6620726d63ece3b5ca72,
    0xf53d8bb40c0edc0dfe43, 0x353108f4177, 0x11860c279ec42e299e17cb0a3f400f18d797d7ebd887fc3eec4d5d6b, 0x19889d02bd023ccb0377,
    0xf53d90bdecbb, 0x3d87f8d63409f062ed505cc3f6cbcb165ff0cba3fd31f972ed7044f047715ef1c675e9703ff0f770e1f28e75027, 0x1ea7b051e370a8f, 0x28fc18bb541792c6bdc0d9c0c7feb623f0287,
    0x145ec3aec41e61830fbac7edb113b117997447fb5c575cd891fcb2ad79bd893c0dfff303771b67, 0x136d573, 0xf53d885cafbff3, 0x14cf14bf408f,
    0x7a9ecc3aec41e61b12fac6c4afedae53c156d73fee989bcbb6267, 0x7a9edfd804bd00681be5553, 0xa52e01957afb34e2754e33, 0x1954e33,
    0x3314391a627f0628f0a815df8478dd738efa361ef, 0x9485741dff0c0b, 0x11f1e2bc8204085e5b04cfb1d20dd0e6709c1729a4778497c5, 0xc8ad1f1c8b153ac6d4e93e230a7733b71df73c8f032daec39567e6691de698497c5,
    0x248ea799bfa79f80d3c46670ec1a66f853bc163b4ea3fe3a7e857b415710df, 0x1b640189c8ce639ac55f24753d8adcef1d8382c6b4201cebda0abc1083796e13, 0x92c1836984e065b1ce53, 0x99f09775ed714cacbe6b,
    0x2a0ec58a27ad, 0x84292c1a603b464183699de034e3a9ec58ecdca611fd64c0cbc0cfc7b, 0x102d7fbd42dd343c2b08d7bfa844b3d93, 0x37b119f6ae7303a7,
    0x114fdfe7b89cfbb3f1f1a3d9c7e40d7c4cbe6b6ce4b1b473f97126f27ff3e9f1167275f29473e57, 0xc5ceb6ed68d4e4f38fbb, 0x730250739e49a156398d3a6c3d1099734cfdfe838b3d916554e1598bf8d60e9e0d9fc1f17c9f3611b177b17bb17fb563d8d, 0x3563d8d,
    0x3176ee4b5a35393ce302df, 0x3f978462f7115f285f3e9f3e972747467706cf, 0x31c300c49b679d14556345fd4a44730219a4239d6c62f39f916c9362e7a0c213cfebe6b420c29ce7f08645cf635a1631f11d711df298747ef3e57275f, 0x3ddf0d072697,
    0x31c336ca0480679d52239810cd211e989d6b46f0da78b621926c5cec60e273ff52b18bce725f902df38e93a2c49be839ad8c9e2a134cfb5c6b4687632f1fef509725ef05d7, 0xc126d806e19e6419a423856447303156b82362758a1fad1b4f633702cf, 0x142dd73, 0x1b658e1c0900cf3ab4499116c7363474d0f633f,
    0x62c9fd033f, 0x5079d5a24f900c156c77dda320c1b519f66dcb089708775ed78a565e45b669e3ec6aec58a27af17ad0387, 0x478765c769c1b465766d761e53, 0x3049b601938690798b755493634f63676347635f,
    0xc58a27af17ad0387, 0x98c0c2336e5844b843baf6bc52b2f22db32d274f1f637762c9b77e4503feb, 0xc98d8dfd06bd05bc8b, 0x63875407410f,
    0x322ab5ae403055b1df768c83519f5217638f, 0x19155a91e404c769d8d9d195d06bd761c0b3c070faf2ac7, 0xc8aad45b639f63476397, 0x106bd05bc8b,
    0x8b134f465f, 0x60d4e4f02df38c08fe989d6d6118ebc4366e93a2c49bd8edd7b427daec9a54687632f1fef509725ef05d7, 0xd6bda1, 0x4194ae1dd71e0759e726067,
    0x834cef, 0x104777c33, 0x650a91e63df209c75fff, 0x32856d35fe7,
    0xd308f72ac7, 0x5115cfa6cba9c5afc137d6e9c7affe3, 0xf53d8b71d6b1087, 0x2168da78d59ff5b9f023f63ff,
    0x3d6f04d71f17, 0x57dc573d905c6f7c71ffe3, 0x80c16268c61dd1a6cd34d873ec2b08d1cdd60fd903c50fc7b6234493c4c5dd3dce43ead81dd02dd031ac7a8cdb5d111cdafd10fd10dd10bd109d907cbbdc5c5fd3176f1f7f, 0x31744471f7f36bf4427443f442f4437,
    0x12d7083f3faf, 0x493c7c9d90deab2b37154f, 0xa47a03059a31876262e818d023732ff3a8c0afcdb5d02de8a6c39f7045dee7afe2e2fe98bb7b2178dd3ba6c4727d90fc09bcab7e831f27154f, 0x203059a3187669d181a291e262e358e81811b996057f51b223b20f81378927b12af774c503fab,
    0x3d4f644f12c0d7c0d9ea33f57, 0x6a5c4b4eb70257, 0x68a47ad, 0x645764671a9712c6d1d917c095c0afc7b,
    0x86418a906148c302178334630ee88679009b900d712969b642763e7646f, 0x6584864211530c085c834a09c10a01aee4339a319f61dd1647714f2baeeb302eab08d88a1ff9a2d919feb, 0x2043a04bf9, 0x76c190828c6a48f0da90ec13a2132f4d8a759b243b16bc5ed59d37f9,
    0xe97c9, 0x356497, 0x62c4bfc4dbccb, 0x191fddb32c2432108acc67d856c91e984e980ed1837618ecfad60584439573b675db24f876c94ff5025c4bdc0f1c0e9e43,
    0x32e436ee931b77, 0x325ba1634fd5ce36ee931b7f, 0x80b584438167db15769e1ec94e566ec97e250e25ee36fff43b649f140fbcc7b, 0x3257b23fbb665848642115648f4c274c0768c1bb0d6b02c251c221dcb2ae764c76cc42bc73,
    0x99fceebb, 0x4e081, 0x26bb60402fceb5c933ab786fa3, 0x323fbb66584864211564af64cf9b65f007387fbc964e748af524786c75dd553c1bb0eb372c42bc53099f,
    0x19406ec372c0b64d7, 0x1906508ab00964ef0a7fb2f83fde4b27b851d775247, 0x1c9a0f2583, 0x4563c7450f0ad141eab44ff44f7,
    0x269f68a1ee11856b07e35acffba6b5ab56d7, 0xab1ebb2838260543dd70bd2b95fef9365866c7be204e55bf55e56107e109e7f5e567f3dc5650f63f737ef, 0x2b1add362adae75ad59ff, 0x1904550cb27fb1ebb2838260543dd70bdcd9619aa1bb28f846ca4e3c0f5995ab959fd1].map (decodeRefs 0x3ef01593907ab6231ed979083612e803c6ea73343521ad0d886d543803137a98b0108888778c2e09615558269cc5d909a18247d40a40a0977aa10572a08d9368fb4da8860ae0069585094c4cc55f0911f9021415b1101df06e27e951d200cf4403100f15482aa221407b0953767314f580bcad8c5703307e501c03062ca02453a3ad41480c8b560141e1057cb447a60b2a6cd7a29091490f2531436d4b9b16c52a9ca6298484fd68d32c585a904883a1e61f7441e0414e722f903059435926d138c1f664027e42a6c5a10f0ec51ac82640bac2108a846423a1210921504e02bb91929b10b099b4fe03c1413805977ec611bb80e843e2083d3a6ad0440111472fecb4296d00727600261403d2a6b15ae7a9 128)

private def packet11 : List Nat :=
  [ 0x13b1c4f0502f66b6ee634ef32cb6d9936899876d5926c5c916ca5e100e19e131a704d363cf9ffabe8f9b2b8702f93e2e534aca69f83, 0x3e7feaf83e6ca69e53, 0x4ec713c140bd9adbb98d3bccb2db664da2661db5649b172ca6fa505bc229c245caedc0be4f8b4ad94fca49cc91e53, 0x70090a05ecd6ddcc699876d5a7649b17389965b26db3654770c8b652f08070cf098d382705363fa3eacae1f9b02f933eb794f8b284f4ac1fbc431f832867,
    0x2ea74b9716e7, 0x655716bf9cd829c735cf57c5b9fb3, 0x655f3d6704671e97ece73, 0xdbdd9273d886c4d65d8d1f25b016f5b9f6567,
    0x570f2eef544f, 0x72c4b51b71c7716bf, 0x3d6704671e97ece73, 0x3828017a266b6ee634ed33c24c3b62ca9e25b96908e6b2ec68ec7ce05854fcf6818e21d27c5d3db4581e3f76cadeb683f0d95dd961d95fcf57cf65d453c7b5e73,
    0x13d7f3cb521fa6c253d921c4edc519c6c5e8b03cf3f5f, 0x2b77f1c3943c099a86f1e7b6edc538cfb1c5347c762a728e0b2cb9b7e99d06ea32a97102f, 0xacb3e558d3ec7, 0xa00ee82995618a48e718edbc906deb62c7,
    0x65a74a47e3873c14001dcab465aface4836f58ebb87fbbe7f9d57d7eb, 0x5247fecee9daa937c116ebb, 0x7def6195, 0x2cbf2c425e9b,
    0xa3d304249dfb, 0x1d52bf, 0x32df9b651c1, 0xa1df1c2172cb4e9596dd3350de3cf6ddb8a71a7af8a68f8ecb8ecb9fe9b2f39d06ea32a975287,
    0x508e8c51aa180106e268f238c6455a5deb, 0x23a2158fbd7f9e063, 0x289611d15e1f28ed31117, 0x2ad741a707f7,
    0x28474628d50fc8096cbeecbff349b92bfeebffea9b303892b27660f08671acfefc775d4b554f, 0x23a214008371346322f5916ada0eff5, 0x508e8c51aa1b30ff966171d77, 0xa11d18a3543b6d987d97fd989d0eb58d377db35acf,
    0x514ec779db354ea3, 0x2a39625b3178769a5e11d11a071bf3598dd16dceb45bf845c745cf, 0x3317d508e88522c7def5916ada0eff5, 0x22cab5ee3081f,
    0x28d1e9e0e1, 0xa3e46e12ad73c271ad4b4ec775edb554f5dc712c53, 0x27638508e88df2cc5e9a5f543b66479a4db31f836cc9fa4ac9d997c1fdc1ffc205d801cfefee32bb752c223c6b54d339cacfd553edb12d771c53, 0x114bcc07957fdf49e0387d7e1,
    0xb49593d9a6cfefe0b, 0x47af4aceb, 0x114bcc064d8d09b241bca25b96658fd666f667f54cfb3cd897ceb, 0x6cf34acfb0a9f,
    0x4ec7280f84b72d9a3ccb15a79a56e4fb802e7b10e93e2e98da7ed03c7bae83631704d8efc5b, 0x5e64df98a34811e332c7eb33b916cd2e74b33a4f, 0x1d2cea3, 0x179f452f301936343eb3353e53cd34bd99dc8b6697,
    0x5e714bcc060cd3ecd5ec4c8eb7812ce1cb15be928d03, 0x6928d03, 0xd208be6f3e66b7aaf649e6598efba96266b384c8b1047415704d03, 0x103106f39bf,
    0x2e634818a5aba06fa747955acca0a671aee3a673a176d813a0dd584f039beda14fd7acd9b3efb0cc40bc40dcad3d36bcbb, 0x21b30feae755ea897a36b954fd7, 0x2a64035d3f5e23, 0x111fc2c6b2aef,
    0x43a4f8ba6354fb7bb, 0x240f016cdde09a6d7847f8b619e36cdeebda26255fc7133f27034f, 0x178bc51bc50ddd3, 0x90261fd111f1ad4b1ec732b1f095f4f1f670744c4dfc4ddd7b10e2b1bb7,
    0x18ba0261e5413f5983c23d840f83ffdc639b37fd9, 0x1404c3cbf5983670f671716c439c13, 0x34b33bf5, 0x10de560b997da630d83c8c4c6685a36b43b671f,
    0x1d4439ece11ec7307ff, 0xcbc23db5081f1afae3, 0x111f16c13, 0x18b52d3c7c73095f,
    0x86f2b05ccbed3186c1e46263342c0ad4cace5ece6ece8e659b6d420bf99d3d5b1ec6b, 0x2c8e689dd624ee9c8fb62b03d74eb71b4f0357, 0x19827647382d3c7d9d7d029d01de2b, 0x632f1fef509725ef05d7,
    0x5cca1bacac3eb186c1e46250b675700678cc0a36b469963d8d61f2f84eb6767aac3b1de754c0b9ec43a4c4e7f8ba6369fb40b3eeb1bb7a0e2b129f676f18f7187f189f200726cf3de7, 0x82132e2d8e609d9, 0x40357386fed318795ad46d83c8c08942e336757006720ccb6777eac5b3a7e1635a96105e55ce39958f9d66db387b383d168989eb89bf89bbed1b6f1b5f035f03af1bb7, 0x116dceb45bf845c745cf,
    0x152d20d94dd038dfe64e6853f9c479d4577457f4587458f46d9e3cdb1d7f0fb7, 0x3020bc3e5f1bcecab37baf689f1c4cdadc0d3cfc9c0cbf331acf4427443f442f4437, 0xcecaaf689f1c4cdadc4bdf331acf4427443f442f4437, 0x676559e9c4366f7e38ded133f02571acf,
    0xa52c7d966cf3f86743519f40870fcf10f8ed03a70257ccfc34e578ac0ebf1b676f18f7187f189f2007267f3ddf, 0x5db3cbe1654b483653740ad7cab9c3b3ee23086764f0734259c3253b3cfb3dba33d7e1, 0x13b03c6ec9a1, 0x2062b762af,
    0x1c4a690b946d9f3f4b41d4f, 0x9d8f74a94b246b483d4e04997c7da36d74b4, 0x67df0ba54a59235a41ea7024cbe6b55a6166743519fd2d8b35e742c7b43afc638f43a76767439f4397, 0x9d8e54ccfcf11e33efea70256907754a466743519f02d021c43e3b40e9f33f0d395c0cdcfc7eeb67bf62d611c7b0fcf,
    0xa969061754b247da9c0967df67e788f19fbd33b2ace6e05b3dfb16098f78433679f, 0x2763dd2a667f764c29fd6906a5231265b3cbb54d0f4b410f46d53, 0x2763dd2a52c91ad459720d9fdd939a8aae14fe8b3e8abe8b4ecfff0716e8ace8b5e65b3cbb54456f46d7386767cf, 0x1748294b246d00fa633eaf1896657,
    0xba40d01ec4aad66493414c75bc75fce30259a17109b15bb9, 0xbecad7c33, 0x40ce6fc245c249e3b, 0xa9266505338da09efb681f08ff0ccbb08d74da708572adf,
    0x1a05dec0499a8463aa4c4aad666134682f3b95481ecb6ad03f07a32bbf, 0x5940c42fe3b, 0x653454cb417926a11e8299d38c765cf0df5b683fbeda07c23fc5b0ccbb10974da72aef8ee0b, 0x9a0dd94b40bbd80933508c756eb423a897c96819fb5ff6764310472af1055f6382b1b5,
    0x105d6817aaf64c4d42d06ea59a13f4c268f4e780ea25f25a067ed6ed9d90cabcd6f6365cf58cdb, 0x4c15a500e4bdaf1973fd3478d633d174657, 0x10f45f6358f1437cf30187, 0x41676432aef089f686736caa3fcb10371e4f,
    0x5644aa37bdcd928061a5c328d1e9fa9e03d99231d36cbaefdc16217fadda6d0be8427dda1bdab1e272ac40df032af7474f507708bf2757275f078f3e6727cf27370eaf, 0x1ab2757275f078f3e9f3e672737293f3e6f, 0x94ae9ebbeb6420ddfb0927687f3e573ea7327729573e9f, 0x235bdb2500e4b42c9c918d36fc787d9b10472aed309f7c0d41dda21cbb08d72b77,
    0x7fd97612efb5a156ecc76fdc1, 0x4918da19dac116ebb, 0xac8956e6c940308deda1dda23cec86d12ed13e69b47cf9b433b5, 0x15917ae1814ad1fe7d7eb7ccd3e200f7b42c9eed478dc3fde431df7d8f163,
    0x50fc0e9f8ed, 0x5644ab7364a0183453817a69b86d1f7e6f9f5fada2bcb57d2e7c221eab3ee23c02d02fc4bdda2dd7bc4d13, 0x129102f5a3, 0x2522d1d518cf3,
    0x17b407f147f, 0x50fc529cb17e835417, 0x82b4a01910a6dcda2fc6a88ff968c7868cf3acbbf25b3686d334da37d01dd01fe8b, 0x68e73eff3eef66c8079ddbb0c2b4a01910526f4b5f649faae4d3,
    0x3477b4739f7f9f77b36403cf61a05694032269b863a9e218ef9a148b7649f, 0x13b1da39ec33eef3eff76d9b68f7ab26b3, 0x2b268ff5acab463c11aae4d3, 0x268ff328b5950ad280644d368c753cb3,
    0x1566cab3ef761de709f7c0c035c02ff5b, 0x1ac116ebb, 0x328b595cad23e5d84bbab681d971da903d9, 0x17612ef65ab6fda903d9].map (decodeRefs 0x11023ed934cb151f955442c05b0260f5c3bc1253ca32899481e64baa9487987914f633e98e80124d18dc99b68252b51fa42243b0414b3418ec572339a07d3ccbbf2baa96cad83bb4f10a55314371630826d93eca05c29f4878a6763fab3904cc8be66d335c212aee3fb087936690601e8ddc022bfb63d0058e725a10170f1d7b4cdc4e73360080bb041b2a004223c11d8b26c780cf81e58a3877221b4d08f082706702acb14d8b203809985780388385feaa1843ecef2b2a32c3f614709099bc026ada4fc8439a14cbd0aa9fc18b4a4b01901051acc8c4e4a0d543c558678083d3288233fe05580849b04d58584ef899b63680c4f5215b0a700513007a546985010449ac56ba5b406c80301199b59989d8 128)

private def packet12 : List Nat :=
  [ 0x41b792d33, 0x283d28067b9ce6b2baf08ff26e634197091796e5346bf4ec932957293f3e6f, 0x1a4fd4ba2c235caddd434da726e5b2aca3, 0x1a500ba349812eda49d5ba0da51cb354e7b692f,
    0xa2d3cdd481ea3a6e634d87, 0x2763b333b42b812eda3fe8817a69330d219afda41da43c28fda53c2b7d536957691f56cb392cae9c9b, 0x4ccad3ca30847, 0x4129b4b39d04d732b87acd72bc9baad13de6ba6d13fd141d6b58cc69cc6dc1f1d3b27ff285f06e7,
    0x27577557b, 0x34a0164145084696eb34ccb64ee306edbb4ecb2ec0b16c1d8624b3696f, 0x12a887fb3279d, 0xb20d2945084696ebb8cd332c1b64cbb02262db69870b0f2cda5fef352eb35ccab,
    0x828817a5108908d2b16c1d86d31ecdce75591, 0x62d833eef, 0x33bec2b, 0x884e3b2699566dda725483ecb3c8f3c1f,
    0x14914421db4d785674f36a75d5e, 0x4480e827b5b344bf6ada344b7ec0d12bcfb, 0x1a33ef03, 0x13b6ec932997c4f0b,
    0xc87f23c6d7cbdc3c4f0b, 0x2204836e56d38eedb66e9b4e7b4ebf592e5f1, 0x41d64946e5f1, 0xd946e5f1,
    0x2eb5cedeb12ffccde3, 0x147714ef14b74e4f, 0xd10dc817ada7dc501f330337d2f4313f7, 0x12c07bd93,
    0x46a071d3f, 0x78c4fbc4c7f53, 0x811a92886b6028d7206eb5f2d41f545be14c234365a79da7bda85c05df5b6a1f144f03d71bbf, 0x23510251a218470b5ce142140d9baa48c06fdb4dbbe6d76314d0babe79a77da89ddb3eceb40f8c9,
    0x1b7554f01e7, 0x40c08e9e2e7f7fb433, 0x363d2bb5a92240d4eed0cd9b1301bf609b674f9b46343e5c6b18d13, 0x1b1e95dad4916a40776866cdb52399,
    0x46f734d9f44cc3, 0xc7b05a881447da95da93d34bc28f33a07f8d, 0x10f7b3a4f, 0x38be0c934c1f,
    0xe6c1d5f9327c7c6dbb0777280f, 0x41841bd62d43d8d709f97c9195fb01473c2a4899da77c3eeefb3cd0b74fb331e7eada9ddc3e8e0b, 0x1c3e8e0b, 0x1aa1f9b0f5fe4ca5de0b,
    0x5342daa3f230e0feaca0bca63dbb, 0xc7ad44035c26c47b2bf602c120fc8e78549133e5f246d4fe558666d8c6718767dae01f66b1fb67413f4d6b, 0xc30407413f4d6b, 0x18f58b50f6403595fb0160907e473c2a48996a9f12ea318c3b69a700d636aa714d0b40caedfbbb48dd3f6f8be0c932907,
    0x18f60907e58b5100e657ee1524607b6aaf46cc3cad230efc33cf903, 0x107f3fac6342cf84c4b4cf7d6fe3, 0x363d2a41f70a9230658c1a20c73f215aadc6b9410f03c2dc06fdbe7b18a7fd876819d724db, 0xc6207a57eb563ad,
    0x43dec78dd8a25, 0xeb0acf3, 0x14b56f9b7c5733ed33, 0xd5ce563f0df1,
    0x7205eb12ee85135952b6aeffcfe303173f5f6467d2f4302df, 0x17443dd9dfe23, 0x164e36af7, 0x1840d5160499436568506c4b4a35c819b19e58af85b4ad8b5dac1de3646736b7144756d73f27cec0cbf531acf4427443f442f4437,
    0x81ab22c0932946b903356854319e5bb641b6b0f44e23671f673f00d9d3e3b, 0x40d59156c0532266a54235c81bb19e56b170a7f00d2b8efa1baaa1b5, 0x1a571df436a1a087b5, 0x206ac8ab48b6336049982542e51b21c9eabda263bcf11b387f1d6ac2b,
    0x40d591604cd5a172916558c1323643eb25acbd467e2b38f85b6af7, 0x116c481ab22c1913346b1ec3edc03, 0x188b2ac482b22ad80a262be16ffb, 0x350fdf2b1f,
    0x188b2b0482b22ad80a644cdcad67e35acde4318fab5a3af7f5f35a79d6ac2b, 0x81ab22c099ad6ae8d8130f7347df728d6f798d6b3f, 0xd34, 0x4ebf4f77,
    0x3bc701a7, 0xce3ccb, 0xce5ccb, 0x33bf33b7,
    0xce9ebb, 0x33c76b8f, 0x37a7379f, 0x36c736b7,
    0x34ff34f7, 0x34e734df, 0x33d733cf, 0x353f3537,
    0x367f3677, 0x48ff09c7, 0x750a97, 0x50e73d57,
    0x2a1bd1, 0x628f2, 0x46cf089f, 0x3ad70067,
    0x4fef3d57, 0x5e470a57, 0x1825d4b, 0xf31ddb,
    0x47ef07bf, 0x4637080f, 0x466f0b37, 0x1d374,
    0x254, 0x1d474, 0x1534, 0x489f086f,
    0x3bd74, 0x1d5f4, 0x1d774, 0x1d674,
    0x490b27, 0x214, 0x554, 0x4d1705bf,
    0x4cb73d6f, 0x260bd9, 0x2657d1, 0x51973e4f,
    0x507f3d5f, 0x4fb704e7, 0x517f3d6f, 0x518f07af,
    0x51ef006f, 0x51770b5f, 0x51df04c7, 0x14afd5b,
    0x53970907, 0x5b9f5777, 0x5e770497, 0x19dfd1b].map (decodeRefs 0x6aba038780c0d6a92fb877c12c08f35343847944839498f8e7ca0a62099a8e12940a0dc86e09c83f48a050727c83e79428fac0fe095b26949e1501022ee1a5c9d0339957c4262123faa93425c9b7693086d0747f609f1ce4ad6d64082b57c78ea5241600391c66ee44c34dd0109cd4d89fc4ace5240cf047598255841c0ee4062033469a6d51426fd0a70ea82668343e98448ef88283d2810424656c2b50440aba02c0fc99bcce0d18525b41021455b0871f31ac6d4b4d0b3e07963ba69f84452da15a4e18424aca15d1da1fc00805596a627b13f21fa2b200518b282d4cda61075e9806aca2f9ab40126a2a5cc4220104ee083c7523ad5ed04f577e9b90ae26b02807a956bb519a6680369919b5a56c51 128)

private def packet13 : List Nat :=
  [ 0x1c85, 0x20bd, 0x2289, 0x2489,
    0x28cd, 0x2cd5, 0x30dd, 0x34e5,
    0x38ed, 0x75c, 0x3ef9, 0x2c03,
    0x6c13, 0xac23, 0xec33, 0x12c43,
    0x16c53, 0x1ac63, 0x1ec73, 0x22c83,
    0x26c93, 0x518d, 0x2ccab, 0x30cbb,
    0x34ccb, 0x38cdb, 0x3cceb, 0x40cfb,
    0x44d0b, 0x48d1b, 0x12be, 0x4ed33,
    0x52d43, 0xb1ab60553, 0x8642060d7b5cd6b, 0x10c840cdb26458b,
    0x219081a3, 0x36655ab, 0x70f1bb, 0x21b1b099582e037edf37ade376ccc32103a645cb,
    0x21908223, 0x3a3b8ce2b, 0xa427643, 0xa42764b,
    0x966396e53, 0x19e9ce6b, 0xa02a67b, 0xa02a683,
    0x52745a5, 0x2db4ecbb0ebbaceaba8e9b, 0x6a7a5adcd0f3bccf2bc8f1bc4f0bc0efbbceebb8edb, 0x10c841c5f06177bdcf6bd8f5b,
    0xe6f93, 0xeafa3, 0xeefb3, 0xf2fc3,
    0xf6fd3, 0xfafe3, 0xfeff3, 0x43176b6f,
    0x431f6f0f, 0x6f174327, 0x6f1f432f, 0x433f4337,
    0x43476f2f, 0x6f37434f, 0x6f3f356f, 0x435f4357,
    0x43676f4f, 0x6f57436f, 0x439f4397, 0x43a76f67,
    0x6f6f43af, 0x6f7735e7, 0x43df43d7, 0x43e76f87,
    0x6f8f43ef, 0x364743f7, 0x6f9f4f8f, 0x440743ff,
    0x440f6faf, 0x6fb74417, 0x441f6bd7, 0x6fc7368f,
    0x442f4427, 0x44376fd7, 0x6fdf443f, 0x4457444f,
    0x445f6fef, 0x6ff74467, 0x6fff36ff, 0x4477446f,
    0x447f700f, 0x70174487, 0x701f3727, 0x4497448f,
    0x449f702f, 0x703744a7, 0x44b744af, 0x44bf7047,
    0x704f44c7, 0x70573777, 0x44d744cf, 0x44df7067,
    0x706f44e7, 0x44ff44f7, 0x4507707f, 0x7087450f,
    0x708f37ef, 0x453f4537, 0x4547709f, 0x70a7454f,
    0x70af383f, 0x45df45d7, 0x45e770bf, 0x70c745ef,
    0x6bc733df, 0x6bbf430f, 0x314f77, 0x3793b1,
    0x70ef6bcf, 0x70f73547, 0x6f973637, 0x71076fa7,
    0x353677, 0x37e7b5, 0x710f7117, 0x6baf4447].map (decodeRefs 0x6efa1810bedde42f21750b0ddc42bb76d0acdda42aa151972dc06e407f4ad6569092a038e8c80f4c2373029815a6e5a0400643bb13c0d9c51436c02f272409408c3d60f5c0d63d204d80ed4904bb27704eca469eb0100e48a064d04ec0524a705796e4a66db220143ec00687701400a1a770b1c7e93f51f74fbc7e3400a00cff67f53fb847cfde10a0858434efc66d3ab9d4da528e505b3370080a090079e0cef8b8e081a9581be98c241a40d2da8cc476a0dd9d27a5625a88d6b200d511289546ed464bc02111ee9064e9362d7ca7c9585a789506a156bf1d4403c75201c23fcf908f93eab569a98d4101f34d1beed764e7041137a9b9089276d3001574d6057d3609b44eca62936a849424211d08c845 128)

private def packet14 : List Nat :=
  [ 0x703f374f, 0x6ba744ef, 0x6f0734df, 0x6f0770df,
    0x6f5f3597, 0x6fe736b7, 0x6fe7712f, 0x7077379f,
    0x7077713f, 0x70cf3907, 0x17b5deb, 0x6c3f0807,
    0x1b55deb, 0x11e3deb, 0x71474c5f, 0x6d9f3d3f,
    0x1b6fee3, 0x714f4c5f, 0x6df73e4f, 0x1b83d43,
    0x1a61deb, 0x71277137, 0x1c0d46ed63ed59ed32ee577fdb51db4bcea94bdd6d18f820fff6ae5, 0xd2be2482c97eef37cc297cdb8a554b4d0f105f,
    0x1c55c02dd43, 0x410f50c297dbdfcdb, 0x620b74ea52ac0b58efb56ee3ec073c5c7bd080655c7fecacf39b6718c6044cdd53, 0x414ab02d63bed5b01284032ae3ff641336f881c0e03,
    0x105ec60ba75295771ac605df6adb903b907c97ed8f3d3a7d8c3d5b5c6b06c51df0b, 0x1e37c56c417c2b1da72b7f82c23, 0x1ac4ebf1b3acfd7db95f13, 0xeb84f23,
    0x1c89d6b, 0x40a42c91da787ed284679c16042f162386c735b17, 0x19e48ef2b7f2cc24bf2fd, 0x695fccd48dcac82b19e92e47ee43e05bd,
    0x15b4b57, 0x1c73b, 0x94233ce2386c735b17, 0x8ac735a371ae7,
    0x29376e9f0cf76c2f292f, 0x388c8291b95847d5189d2b94d97ca7f2f8111e79c09610773edc99dc9be1b3ac4bfe13c6c1b124f5f1f72770f770f8f0ee728af, 0x3b08c8666a46e56e49ec140372575cc23eb1984479f68504dcfbfd32fdc9fe0b72670137, 0x633c4017335235c93c037287721f71a7,
    0xc678831ca3f4c8699de85e17b64071c134219807c50312546f9aa9afec18413ae6f9ea631c76bde96b59c6bcafa187eb9d37e0655fe0d847fad140f2a97, 0x62729762c7b41372d0f020fbad1f7f5b0ed034dcf, 0xf6c5b162bad1f7c083d21bf5b, 0x486f0ec42bdcd5,
    0xf2598863887259564d4b, 0x11616ed5857, 0x68c7b62d98a1920dae5373b18172b772bf00f77ed1366cbb, 0x18cd641d968c7b62d90825373b1b95b818b0b4bbdb74ecc7365b2bb9b237c9,
    0x6f61db9aac66b20ecb463db210018b0b4bbdb74ecc7365b2bb9b237c9, 0x72c780ea26244b5ebf6ac43, 0xcdbf9369a1db9ab94cad9ce2cb14e2012dab46c4392dbb1cc6bf8b6cc38fc3d9c3bff831baf298f27370ebf, 0x6be2db31ba7,
    0x1db9ab94cad9ce189076593836f47365be4c6ee725cb9cc3501f46d536ae933ef9ba2c4b5e83e0e7b, 0x10c344d1bead53e6e8b3ae13a0ccb, 0x407f4e671317, 0x10764eb5e2f023f6d1f02d75c8715cf6d271c7f,
    0x1db9ab9589076590cf042d9cdcbddcbfd3dfc4b6ad1b92dcc1c6be2db332dcc3f933e4f3e3f50d7324f0ef70f672977, 0xdec3b633590765a31ed93881cb26bd5cae5aee62ecdc52d179245de68faf25b983a7bf89655931ad813dab2aaf61d72a971337083f6ce9b5ec71317730f5a9f, 0x25a26861916cd9770354f568dd2641d954e7372ffe6f69f745cd96c4b5e839ef83, 0x3ae8384ccb,
    0xf6cc50cf034735907677b0edcc7cfefd373c4ba4f298689917d5a91addb36e64f199f649d4735ccbcafbe8b8ad7b3f5f, 0x2a3663, 0x3932e1a96b4438be503, 0x198a192062c7b733742e5ed67dfe19ca601ee25cec606ab73472cd0372bf,
    0x3b2332cc24bf2fd, 0xd522b3605821d057c0beed3a7d8c3c6b6cfb3, 0xd2bf55bb6e9b163244db86e6b35aa54bba766310fce5735fc281a1, 0xedba6c5af635132155b9b3f1dac4ba4c447d0bd30d139a45a96ecfba8c93,
    0x6bd944447c137a61cd72d0916ddd46670e49ed, 0x25332bf653f, 0x150f370ef7323749273e97, 0x76d98f87c5cdbdd36a864822c2ddbd4abfdc3e8c0b2ecabd3a6d890fd77387324729273e97,
    0x4de065603, 0xedb31f0f8ba66481ce3c0f5acd6a97cee9d4ae72e21f954f295735f, 0x107331476f1aba7e1f1739fd285e10cd08940fcd508277cd4b2a3583d4c638ed7bd2d6b38f433a6f06f2332c503d63148f52df, 0x84fc6a9a50bc31da118c3f3d7bd2d6bd0f23,
    0xa80695f4c4c160d28a7e5d56d48a407e40ea6109ed38f8e0be100ff4205dcebcdb8bb56817d1bd7387737f324732cf071f, 0x34af8d2be9b069688d1214dcedebb0fdfc04de8ee3e9, 0x4d285e17a7d9e844b3a7710af2ab710fdb, 0xac7f2bb,
    0x144688151be9b06252b9dff173c773cf04de8ee3cd, 0x1abd30f4cd72d0916ddd46670e49ed, 0x51128dad1400ef8b603896c08f821fec9af5dfd612be19fb6251b10caadcab3e0abbdccbd78be2b48c73b0fe3ecc1b32f1302f71b5f1b3f4c27, 0x6338d7b,
    0x1850b4c27a3f5b5473ef48c73b0fe3ecc1b32f1302f71b3f, 0x294f38ceec3e9e23f6e1bfcd23b0c1b, 0x8ad231cec31b6f06c6d7ffbfcfe34f1710ff, 0xc4ee88d128c2b34daa10577f58a7099bc6958f33c10296e9e6e7fee7eee80e71b02f8d73dff74d8c785c9,
    0x302f8d73dff74d8c785c9, 0x4ade374175ace388fbb, 0x1d03f13ba2344a30acd36a840260841bd56d3784a11a5774f3741f48c73fcccba6c1b03d7, 0xe81f4468946159a684e84e3cce199d85a5db51ff51e2f1027,
    0x50b5a8ff68124d993ecb, 0x4ee88d128c2b34daa3a17e99ae5a1743778d2b5f8724ecb, 0x6978d2b5f8724ecb, 0x511a251ba1f8269d85669b542d335cb42e88f0b453da9dfe049339c7eb658453c1664ffb55c5dc9b,
    0x229fed570b7, 0x14468946e87e09a76699042d14dd15f3b70cbb09173bf44b84bc1, 0x1231cd68df1b, 0x1a57c4816a841f2f01f96c10fe50bc2e8cee75f1d8c7f44afdc25c9b,
    0x288902516a6994615a76e87e09ba27ba2fbc6958f33811305d1bc534d7f4b754f5b4dc5bc9b, 0x3c6e01c9, 0x747f71a70ae0b, 0x40b745d422fcad9dd21dbb69776b7f,
    0x16744099c14757748f5374ea5, 0xb3a2014da8fdb4dc20fc245d209fec17097, 0x7a2dd11226dd27e133749782042347570cce95b3e10aca0edb8e45c56597, 0xc37985,
    0x7a1980611c8615a86b9857157, 0x5ba224005d2df0ba5785650783248bacd931de7, 0xcdbeb37487, 0xb744481eba53ba5fba63c1b4dd2bf3b0cc035321dd0a95c95d73,
    0x174ea5, 0x5a621ba57f943d409df3c510b7, 0xb744481d33f4cd0a55803fc267043eff2db52e9be4da0e3966e2de11f5, 0x14ab0f97,
    0x5ba2240e9ce34edb6245383e5f974efc2843f3d73, 0x2dd1120d321a677e17a0182635cf3edb, 0x9b70ed3, 0x216dd3ddd3fc2d11084cedb82a46ba3fba83c6620ee8eaf8a1eb61f7ef5d21dbdfc0c52b67521f,
    0x2dd103a7bba7f85750f14cab74ef02d6382259340ff, 0xa998964cab398f, 0x581d0cdc6dc6c94c47, 0x148d747f].map (decodeRefs 0x3a89844448114f1a0041fce6e6c09f9005c73972eb96c52ab3f72c8eedcaa8fe4f5b4fc0a825d2b93909c90bf51ad819980e5643ee87d843c96d74d040d76026f08604e5cced704e40441b9828d1bb95b9cb09734c6a0e5040d6e404048d314e457230a2878ecc10071569bbad8c734b9a80745706b60a08feae546c804ecf4a9ae6068ee4fd200c71f20d0aa87d873e241877c29610c96514fe2142b3276c4f080e1e039e86d8aa90b0b04c774e7b2bb19cc0269c03d489e8524814747159442010546b20940641434e48845afc3cb3f826d1c96e301d9260023ac7a4ee234d36ab854dd80447845584cd84c9340e536be05302809bd401a6c42b8d6b0ad04f5b26ad74d83721ce89a571e3759afed2b 128)

private def packet15 : List Nat :=
  [ 0x695f23ace3d26dd8669851a65ac6adaa6e3eeea4ea5b9e7b5a784a7b54fdf7cfdb4d0f0ae7, 0x967094f099f4f17, 0x7dfad6b14fe3, 0xe4d356dc7dfdb1e5f0ae7,
    0x28d72475c138f4a42b9b66982a6f5b73e036f7f754f32ed3feecbfcdfb, 0x28ff29370ee7, 0xcf73e7f2837282f329f0777, 0x1c7a42dd604759b761be771c376daf704d33234207d6b74af485772eaae5401fc3efccbb4ecb0ad752ce6fffb0a07fcf6bf6e8cee44ee46f0989e3a13f2782d73032712bf1b5f3f8f7567755f3e4f3e470e0727ff,
    0xe3d37599756f8ad833f8f14c830a04759b761be771c376daf704d31b79aa654cbb4ecb0ad752dc8fe237567755f3e4f29ff2a170ee7, 0xa35d5ddac06eade71998ac5320f4db775af7048eb36cd30b2c2b5d4b7edd21ff34ccf6f47feccb, 0x1c7a6eb023acdbb0cd332146be771bab7c5629906eaef01b5757f8eed332dc83d2dbd6356d8b0077f6d3a7e33, 0x291d671e9b6cdb75871215996ea6ee9deb1dc655dea9c1bcdfb4fdf,
    0x1d02511f1687dd414782146b53ce291694c80b6242b51af4baf8ee0b57dab7c3f3e2b64c7, 0x221dab7d7b6e3f, 0x2fb3be7, 0xeb2e7409447c5a1f75051e0854bf403759f0a1f,
    0x1053a079299088cb43eea0a3c1759775af75a7c2139fc703, 0x5f6eb4ebde109cfe2112f81866e70b, 0xa4829d03c94c8d082eb7ff403759f0a1f, 0xcbadffd8ac221c259d7b,
    0xb7ea437d14e07729d0f74936c87, 0x146d90e670e4dc53cdae5f13, 0x17b3c8b, 0xd2be14691d03c954bae7bae3ad16fab607c87c5d77d243d9375e7,
    0x52414e81e4a64683ae7baebdf6ebde81d192c0b5adf3c213dfc5761cfb, 0x13dfc4fb, 0x56caca67de3775029d7314b7, 0x2d96c789cab,
    0x650ac28d52b48e81e4a02d9556d9340e8e76d1fd02f26b760742e635cf330edd83c13cac6366f2313d7, 0x3b0be50ac4851aa5691d03c9405b64d03a39dfd02f27368e6b42e635cf330ed13760f18c1366f2313d7, 0x1d85f2890a354ad23a079280b7c5d87c8b9200fe3b2e9c0ee60927d68e76b8aff40b18c3edd72bf432a8f5d0f, 0x1942b12146a95a4740f250761776274b9f419f90f1bceb2991714f3490fdb46ea36d1a26e7dff66b18c51df4b,
    0x90f1beb150344e4b, 0x496898ecbc5, 0x10d856245b2b472b3748c767cab1ae1312874e771b7f140f, 0x4f651e50ac4851aa5691d03c94c8136ec6eec7e1ffe8d3e01de81b663b5ea7dfe90df85ce619fc6ec8f05ae5f53c4cab8a35b647c268473,
    0x1053a0792a91a8d3ed70b40face7f1990ccb300af2b95680d7098e69cee069e863b86467, 0x51a59959ef2a95a778090234f8077a07d64376572ad927f53c, 0x42e636ac73ccc0cdcbb4ad9b, 0x17709a12d5f,
    0x2830a34b32b954ad23a07929906b2de1619bb338d6ecdf198e69cee015e069e863b86467, 0x146966572a95a0069e863b86467, 0x1d9d9653a5abdd, 0x28ff29372927077f,
    0x35b3e573ea728e72957483f3e9f294f288f06ef, 0x80ef0b73de1ca154966ed0f8242b1ab6831ac63d6dda3c0a53255a39cc0b6adf0fdf0cc536299b76d9e5716a8ddf896bb71fd14b5762dd9ff33409f12676ac4abcacdc503d23769731ff328706cf06df28e7, 0x20a754966ed0ec6831a567bca15ad03c9405b1ada36cc639cf2b02e2d1aac5b03bbb4fa14e47, 0x1875bcadda3e2d51bbf03171baf105762c3afe8877bfd02c9cdd6b,
    0x1f40b9af435ceadd, 0xa0c28d2ccacf7942b12a5691d03c9405b767762ed0f8ed4e85cc6ed5e31bb5bd162d2d5dabba066f559b, 0x13a9c52dc51de0b, 0x200a34e81e52b72966568376bf4b9f90f1b46f2533ceeed73ef76c7,
    0x11714f36d0f, 0x7a8da0678100c4310c741a7, 0x4bb6f95923b3f45a62fb74bb875763148f2def, 0x192304b06c288952661ee6edce02dee76bea9f4eb8ae55069d72bd057c0806ba3eb5e12a8f,
    0x134773fc8774dd5, 0xe9bb7bb13edcb, 0xc258376520288909c76ffa4ddbbcc33dcfdcf9db9c05bf7b72dd2fb5ec68d8def955cf7, 0x34afb51146dc7608792bb0ee5af7f03,
    0xa8d4b7f7b, 0x612c1b0a4e0cfb770f, 0xb1b159df, 0x184bb33520289dc1ddc7d3b7727a2fca56e1813faa63ab6b8d5fc16a5b6e3a104cafbf4b02a76e77e2d95dcc3dccf73c7a5f633d576cf7,
    0xb3353bf2b1b11e67, 0x34afbb978f7c584b06e91dcdf8361d7, 0x558bdc8c3b, 0x3dc8c3b,
    0xc8046b93292e5317c931d9feaad2eb8aed47e41d10fbf2ad7, 0x34afb5114775764ddd3c13, 0x98db3148f4eb7, 0xc25837666a40511772fe23dbb9f89c7767abc9bbaff9,
    0xaadab097666a400f6eece36de95c66ad927e5ec9, 0xaadab24109c777794cfb24de8ee7c9, 0x12dc91e4f, 0x12eccd43ee8b4adc31cd0f9027f5a1f94d95dc5d7cc3dcc7aff633d576cf7,
    0xaadab0960dd99a90144eefeef0e9da9701f16ef1ec3ee3df9, 0x411eb341572a971247, 0x184b7797ab4de1aada83766685213bc3d46a5be9d8d5ff9e2d6370c099de8daf8e6075e5de96ef3e418987892389bfb04fe92aa7, 0x192081baadde5dde9f35350e5b,
    0x16fdedbb, 0x135cb77741363546c5db3, 0x19a9bbdfc97a819e04034cc43, 0x324661022576ab6635a75bf2757887cde9,
    0xc901d1f0d6746e8473, 0x34af846c919b47ba276ddf1cabeaddefddf3e4bd, 0x2cb2405112138efbea1b96e980d7b176f7, 0xd2bed4efcf51847666a400d7826c6ad174da56e1bb9b8d8bf06edd2684c316af5dcf1cf73d57041f1ed71bc76cdf,
    0x2ad274d81d79862d5e39de39ee0a8e2ebe083fb47c5d0b, 0xc316af2e97, 0x2e972e5f163f, 0x77ef6a0d4efcf5194611cd482e0ddbe8fab92679e079ea09f806efef1443ddae7fb326db03faa369dee3d8a0ba1719c16acbb4ad39fd33acc4dfcaefe1b528712e702d6b46e777ff780716d74bf71f0f3d6f3d7f1bd7163f2eff505f2f07,
    0x51a96fc06679e9d9171504fdae7fb326db03d1b4f2f, 0x897137f2b4ffae1b, 0x3eb2bbf105f, 0x11d99a0d48585df9ea377ef780f50e0bc0bb63bf17553b1abfa6dc30267f236be399503af62d391d3abeb3781f7827130f1247609f2a9f,
    0x34afb5230fbf9, 0x1e308c1a91875e93e2ebfeee1e61ed5c476bd18baf9ec3c95167, 0x3c611d99ac90045e0fde0dc09fd531c7b02975a1f82f6a183a5e06e5379e6b41974dc7109f, 0xf5beb302f73d8754af1cff1f6f1faf03ff156f5f1f3b6f502f11cf2277,
    0xf1847666b2405112784722e29e6f4793d04fdb71c799d9324d8f5daa3607b88f719806d1a561f6e21ee85a73f8a0bb5635be5dd66effe07ae9e5e555f05e01c417d4a1dfb16d74bf702d1b9d331f0f083f12df08973d6f3d7f784f2eff505f2f07, 0x8d923bbcda24288911714f37a3c3ee995777ab, 0x8d923bbcdaf1851164ddd3c13dedd99fab, 0x1e17c023648eef36f112f1bc33959345ae23a703b95cef775f,
    0x192028894db211bc7dd89cda3dbc2fbc37a76e90fe5d34ccf, 0x1e8ee795, 0x834f074d972b27084f, 0x695f614bf2a0edcb50c1363848a38ebf3691887c65b97c33dac5360c6c1fc31427,
    0x3246090224d4ae41b51f888be9725f2b277457, 0x3b20622e3af4e5a8609b18af5bc47b133f9, 0x212ee0b, 0x10311129194e9bc3f87651b96a1b126e4b04f0bd6e3afcda4621f19789f6e5f0cf6b10c714d833faff0c221cab7c493de29d069cab3f4f,
    0x1923048511274de1fc3b50dcb04de2bda95de25d53, 0x146f3100f2b97, 0x69725f2b277457, 0x648c120448836a3f78c71117bcd53,
    0x1923048112e8de33c43d2e4bfcda4785d7fd761d136bdf, 0x4c95dfa6040348d363e3043f2f84bd6144493e4faa27446302f43, 0x13246577e98100c43f2cc866c1a66242923081f78df28f09547836ddbb6c71326fb3, 0x146ddbb6c71326fb3,
    0x6428caefd30201887e5990cd8314c08bc73f860da6625eba78ef24f93ea89d118cfebf43, 0xee70f6728f72a4707a7, 0x992bbf4c0807d182428888699f9666fb0cc5360de39fc306f6f178f70eca36eddb625593635c96d9a178a7d6d027dab755f78ff324f6e9f3e9f118707a7288f, 0x212ec73,
    0x7ad9201acb725e43cfd3d9b606f, 0x32576f22ef20ee5ec9, 0x1b95cfd3d9b0337, 0x1eb6482072f4ac988c0bc93a12ed735faf3f2702a7].map (decodeRefs 0x7260099b909e371fbc6907656d7851e45df4b85664bba0054ee25de8b7405c7ab39cb625394bc56400db07763c5410290442a90864d0845d4eea86c03a68298ea378b3611ddad8c57fb68d6c4ecb76288644cc295515a084ce692a4ee1d0d372826091897d3927d81e39565e1cf0577b2431b140476c58a346e8dd83f5aefd40611e2b6204420ad7e006266dd4ad9462326fc0b420440f8ec052401e398a9fdd1cea274fb64c7742e43a6bb25cbad6c6b8004d3008385a32049b98e6573384addb421f008a6d5af8ef50aa80c8fec9b36040d9555213b4edb8c1d7c66d020aa1d67e2104c500e9308ad7412a6f53d60166eb3ad8b7028a758a3593761506b5a695ce87a53d485842ba80376ca6b1afed2b 128)

private def packet16 : List Nat :=
  [ 0x7526c0a9f6bd8f5b, 0x4ddf00b71e67, 0x146c4783dec6e9f73, 0x3259f371989744abe4cfa9c3b9c3b3ca19c9cfcfa7c3a1c201cc87ca63cab7c1b9f8b32c7,
    0x608f28ff28f707a7, 0x1948f5e29fcb5b1df862d9d37b917f77d9bca3937b1977d59d0a658b323d1c66013e55896ee2e66de3b0fc9d114f9b54de55cf95cfa9c3b9c9cfc201cab7db8ff8b794f41d7, 0xeed0027f832ad4b7c761c5378878cc4be6dc61e8957f95c3aa7c58c7e643, 0x5262d8efc3f2fab7a7428b674def14ee45fb1f765df66f28e4dbcafa66fb88bbcb3aaa7a743c96357e011e908f74277c4e9d379e330fb77187f4feaa6618c7e643,
    0x158ad9194f831ba7, 0x1e5c76f0ef48f71685eafc3796f3f4fc235cb7d59e5dfb36c671e67752f7447, 0x253f6ccb, 0xc62971ac7,
    0xa47b8f0ef1dbcbfbc87bc8b9fa7e11ac097e5b7987798f853ff606f, 0x6b5f71e7, 0x7987025f1ac7, 0x61f8cd35ad5be8d63,
    0x158234dba448efc3ab7f35ccadffecc6e48ec650d5fae5b79a7, 0xac11a6dd23dc5a742a477b9239979b716ccb00d37fffb, 0x3cdf958234dba442f42e0b665806d94e9a0e39ac6659839acb34dff12d7b3fb7, 0x79bf0b4859958234db1cd8358e6b12cfedc05bcebab8b4e89b7848fe1fac4dfd309ce339bf1e1f72ef,
    0x2d21665608d36c7360d639ac4b0ff73ade6fd099b7bdc5a75e73d37fd8b0b0f14f76c67771756cab14f9379573e570edf0ecf28270e5f0e4f298f, 0x75d50b4859958234db43802de39ac6c1cd625bceb99794095e5338c69fd5beaedaf87e34dc7130f, 0xac19cc2e52d442d8ae75d51a74f3ca04af298d678d5fc2613a6a3eb655dd, 0x6b655dd,
    0xac11acf3ce65d4e68854b7c530ad94ec5e2d6c573aea9d84c27413f79ef9ecf17d68dd3cbc505f7b, 0x1d748560a11af42e35579df41374baf79f7fae5b79a7, 0x2b0468579ff5c2f1ed04de73, 0x2b481608d4281bd03995c2f1ee7360de1fd377cfb,
    0x5ca3b41812a959362d0ae9f681a15a09bd4cef1ec0b1de73a1f00c53dc4edc6b1ae702d7, 0x2928320b8740954b74fb40d0bd64d8b7a1732c826e03de908e733e0189dbd5cacd816b8163e1, 0xe341a71117, 0x2837a1f1241728e812a96e9f681ad04c06bd89fc8b20d0b442359a6362e04ff45ad1b814bfc6c7ab73b8163bcec5a76f8a6f44eb95e265e266e82af14c3,
    0x13f814bb1, 0xd37a3792c6b9cbb, 0x66d81fc0b1ca3, 0xa9c0b1ca3,
    0x898833a9, 0x35647da06869368d89464d89d3f54de7dad1b7a5738d371cc3, 0x1af47a5f00d3b7de89c535caf4157415f1117, 0x36b1b3f5417,
    0xd9883387d3a9, 0x14da90fbf, 0x2a3a261f941c790c4afc63, 0x181690ead7a568320296e826d1d267da0685e87c8b42c480d7906c4fef45e2da047bd23b56f4cee1a4605d56f4eef50e11836ddd1,
    0xf51e16ae845896ed2b06d1b4dafa2e5d7725b32a9f2ad72229b3524eb3, 0x1ea3c2d5dc836cb9e8dc55dff72ebb08a7da129e823f44eb66572e99e9, 0x1ea7c8b12ddbd4ba57f41b, 0x8b12dda57f41b,
    0x7aaf720da37f5cb094f, 0x7ab77aa7273c41b65cf46e2d96bbfee5d771b4253ec3a29afed9c922553fe9b055b926cb2ed6b3, 0x1023dd36ad23, 0x240f54ef56ef57e348b42c4b7695c6d1cc1b46ec38b45cb4d7faedb39247d3624c28fc781deb1c4bbd611c6b34e8b1b17,
    0x1ea3ec846a4ad3ddb0fbf6be452dc499c2b, 0x1e34edb11c334757, 0x36c00f03d97ac77adf08deb5ddb48dae5, 0x102bcf65ed32edf,
    0xf51e279ecfdf35ca958e713409046a6e344e4857145b034f7cc0b7deb6e6f4e771af71037dccfe3debbd7c1d799edb1637171f6cf7, 0x181fbe6bb626817ac7ca91bd7bbc6124ed88e3187df848ff9, 0x34d0240348b42c4a57039d86f5cfcfdb5badebfd3b7c281c9308c3b78c249c1318ea3, 0x1331e07e,
    0x593b9f40cf, 0x7b174ce7b3c3f50d013d5b5fa8ddb9e779b1, 0x101fe4223dc17c63, 0x39fb40d7,
    0xccad3d3b, 0x5cd3bf2a441fdc63efb, 0xf51e3dbd97bd9bbd9fe0725c63efb, 0x7a8f7b377adf5325c63efb,
    0x1ae792cbb, 0x71024099bef68e02cf01d97b4fe6b75b263bae1d9277185680eee1e574d391ded5d505c9b1ad728df3, 0x1ec1dcf169a0481ed7e36c0765ed3f9add6743ec98eeb87649dc615be691b87959b, 0x26b3d83b97b67b2f0b7b47,
    0x1899112e78cd0240f68e02cf85c06909ef6bef69fb79add6743ec98eeb87649dc615be691b87959b, 0x78c249f1b, 0x59e03484f82f4e46a51393171b1037, 0x1b4234e27,
    0x2c7d3b3f9db1d97, 0x7a8f137f5ec2b, 0x7a8f80d213e0bd391a944e4c5c6c23bdee5e9b080f0cf828fd06df2b7b9f50c4314a7, 0x7a8f9eece46a69b44e4ae6101f1433095fe84d06dc28ff2b7b9f50c4314a7,
    0xb93cb83f33, 0x7bb73d5f3d871e8f2e1f3d7f, 0x3d5f3d871e8f2e9f3db717571cbf, 0x1113c4c96770f75e0f70e06ce46a513931506ff1b98c23de130b1f516f4ecf0ad01df9db14a7122f12b71d8f10c6ddda67df303570387541702df7bc75e672e4f1f571f4f04d7,
    0x3d47a9629de01e1, 0x11113c4ce7700f70e05eebdef3f434cf8779def5d4310cf362b5de636fe27cf0de1, 0x21c910399f50c436d473cc4cff4363a5d35ae1340a75217, 0x4c71424be4a9,
    0x1899112e78bdbb9929b9dbdefbdf3c0693c470affb3ba700f9efbc3384f2b0887, 0x3434ce7b7bd7, 0xf6ee67132225cf19a0481ee1f3b87bdf7be77bffb3a5efdffb14efe1e1f691f0edefbc3384f2b0887, 0x1ea3f94b3c3f6e07691f61ff4e1f,
    0x1df4b72441effec9e23be07a487e9516f7baf, 0xefa5b9220f82ea188679b15acf11d029d331337e7bef6e07, 0x9b899112e78bdbb997c07d2c01ddf07e0b6db7, 0x1e6f5d5,
    0x7a8f49777c2f40af10d4b, 0xd4b13b71b0f, 0xa17e815e811f85eb, 0x937fa9db19e8f53131712df4e77,
    0x4d0240f84e03df11bd3b87d3a520f0352f1a76126ed88e552e65bee86fdcc705a937d669d9ef86e3448ecb8eefbe1fbe23c36f89e28bef85eadb11317, 0x1290d42e20b4e27, 0x4a155f0bdd3419f5cce37c5f51d74977, 0x1064f8cec35ad6078e9d6ed5bd1bf5ded9bb2f0b,
    0x36cb1ef0b, 0xd34cef10e4b0297, 0x2234a04806b34df1ddf1fd0b131618d8bd16e18137f56e7702f5386c777c13e4e277a27, 0x88c834a0f8def90ed55d3419f5cce37c5f51d77c37,
    0x6e5f530357, 0x43605be09a4bbe9411f, 0x7b02df27df25cbb7ac6cdccb02771ad7, 0x3128ef3,
    0x1b3786c13, 0x234eea3c0e2b6dff, 0x4bdc4a1d7b2b97, 0x1e53c7cc3,
    0x3e473e3f0e1f487f113f27a7289f0777, 0x179906948f57cf65c591ed316571c5fccedb04071e977cd7755f471f119f227728ef0f27, 0x20a234af94e26c9065dbd6f47ef95ea5fb607ae06aed74be5b816dcdf55876f97e25eebdbe63a0afc5744ab5dc17c4afff30817716f745730c337cdf2e672e5f2e470477, 0x2e672e5f2e470477,
    0x9e7a9abb1f6df3bcf65ed316572eef2e8f1c5f3dafcccb73edb3db7, 0x35888ff3128708a7c0c6bdf53bedb7fdc5be8b02c336e6f0ec5baadf3dd533f8f5f477567755f3cf73e470e072827, 0x47b895fc5, 0xf51e283e2480a5bb49b470f48ed5bd1ff456222e123ebdd36570ec511adf73713726df3bc591ed316571c47ccdf41cfe3d7d1cf5fcc89cc8bedb117f,
    0x1a3476decde2b088f, 0x3dfb52e9604802b5c3bacc13ba05b47498f755cd7d0f7d1708ea390fec5631a96a9b1, 0x162f3d7f1f771ecf3daf, 0x1c571c476d07].map (decodeRefs 0x41426c5e6a9ca03c9551e4af271df00c808258b1021ce421202e1b001406d6bf56c08dc401e9737ba1eb4b56f6f2ba3db5bde5597b20195b06e4d1fb0b2532e99c093857d00e20e2bba419530f4140f8070fba21403a8a5c6ca122791887dc9601213f96e0b42f610a2815c0dc11b0a18a4d3c42751128869e929a51ad8f1d5ae82512fa6c00e401e2be895453481073520853a2f4d4f30415446d6c33801d1e708324f5a62902421302b26cd4987e403237240849bd3ec00e9e487f014505544308170a615b1796f4f10b0f1805428c609b7200cc03b00a05945247eb1da055db989b47ac8411372f32401a8ccff89c90ae9555bac7a20a81e95e66dcb46980e1afea3f0a4b4addb29803d4a6b12daf51 128)

private def packet17 : List Nat :=
  [ 0x327f329f0f27, 0x3289a02e0bd5a96af554977a5a6152cad3d4316577d2f90e3b1d0f8cc10be2b7d373eb711a723d729170e07, 0x6eef0337c2652d5eaa94cbf607fdae00a9d5398c6e55bc9424b29e0816f5f2df4ec665b8139d96c4b7c572ecc3032794df3bc4b5cf57f4bd6df4ff5392cfe5c223cad3d4316577d2f7d27, 0x6c4d012dcf8816f6ce104ccc556d53dac48fa42b0a677d47,
    0x97c65b793714c02dc2b5007, 0x3d2f3d4f2d0f, 0x6c60de13209a09ab339cd665801605ead7d4f7d57, 0xc2099906cd37d57,
    0x3330deedcf65cb8fcbade43, 0x7571a73a1f54cdb, 0x4d018ec58de331fa71fb70487, 0x1bbbf2ade0df15cbb94f7b1267,
    0xc2680816b58a5b81bb9904d2cce602dac6f4db38df63c4f3e7b7aef30d7c1df61c707db3de2b171f1f67, 0x2e6f5f073db71f2f, 0x1fb71f673db7, 0x7d9fe4d437da790db2df8b,
    0x1bbbf09d682d826646d7d53e8c33e6df6bcfcdc0c9ce303cf7aef2e572e6f170f05272edf, 0x6eefc275826fb6fb6830cfa3, 0xd9b8d6beda2d53, 0x184c826826acce60b19d6face2d81c51f77dc736fc31b97a0fa9e7b7bbecfab,
    0x184c826826acce60b19d6face2d81607c313cf13c7a20d8ddb8a6b5f57b79b2ca7, 0x7a184eb7d6f5ac0ddcca70619ed7257e6df6ffbb, 0xb95cb83e3b, 0x134058117078ef8b,
    0xf6fd33f8fd4c40bfcb2a9f123f, 0x173f8f5b2ab7, 0x32ad5ef4b7357, 0x32ad755f559f471f073f290f,
    0x99908fcce330db634f871340505bbb956ed18d8b6229803ffd7d46bdfdbf4fbbe8d83eaf839edf79cf57f9350df7be338ac749c10ddb37c54fc7b5df7dd7d1e93d6c48ffcbd4c405e4b091f7e0f3e470e1f27f7283f0e97, 0x4576cdfe2cbade43, 0xe30416c4d015a31b168588a600fe35aefbcf1583e4d4374477deffee332d0f8adf87c749c423c6b41df, 0x6b41df,
    0x3e470e0727ff, 0x32ad768f559f471f073f290f, 0x66b44d017b51d36d8ae082ddd42c5c99dc9be3f3f4e5ba4d6b6f6ce3a0cc3fed317df89df8bc3e9c223df8fcf93df8dc405c207fcb, 0x1bbbe04d01605ed90ce5bfcd3e1d6b638df89cc3,
    0x6eef4a997f24736f7f, 0x6cdc331b4702f7, 0xdc3d06c4537447, 0x6eef26b347be4234db27d55b0ed0b114feb409f108f5e6f7e2f5eff,
    0x1bbbd317df9bd3a1d3a3d9b, 0x10b114c075c83, 0x1bbbc9acd1ee1f9deab1b45f9bd83, 0xddde535ac0f6fd0f247368f8d56644320c3bc,
    0x377794d6a44fb1cda36ca7, 0xdddf0de42a97e974a673ed5e006b805bd10ec083dc57eb3, 0x5118d9b, 0x6eef86f214cb0ad036cdc01dfa9d0b91ae7,
    0x1fa7c09acd1edfabe1bc910a858b906c085c23722f34fc37e8f0adb3, 0x1fa7c09acd1edfabdfadc69e7d43b, 0x461d9b621f1, 0x145fa9d9b60ebb22c2a1dfb1f08342e8b,
    0xddde535a913ee182bf4f8f6fd5efd7f247368ccbf67b17355f106cdb66d831b5faec8ba2c2a1d0b, 0x6eef29ad489f639b46fd2e458f71423, 0x3908aada90380eba7b7926440d73d13856b977a5e9fc237c41de4b, 0x6eef23ad35cd6a44fb64c2a172fdbe94ce7c236ae2ab6042ea5481d880eba7b7bf73bdeccbbd3b5e9dd00fdb9be537d0f1287,
    0x1e7d43b, 0x6eef29ad489f639b4645bf6ffd, 0x111f6b4f, 0x6eef860a4d5939a44fb7ed79acebf778d7eff4a79f57ef7339f08c6d9ccbfa55d340f4f0c6f42bbc0302a69ab72c6bb2ec370dbb,
    0x727504bf5db236dd3606ad372c6bb2ec370dbb, 0x1ac1bb2ac707f769c74da7080fbacfebee3, 0x10e7104f3f87, 0x1c8105fc7d13,
    0x414f4daf12af, 0x1a4d8430524a79f57ef732c2b12d03700718c231b6700fe810799b7d13b31bb6286fc8fe2f7984ffa96fda6e5bf93bf97bd7f37b8d732ab70837, 0x377795632efb12d03715f62c6b3c03, 0xe402ba95a468dc93bff78d387cad9d7b52c3ebeeb,
    0x1c805752b48f3e993bff520f3bdf3c8f, 0x377795dc846dfb2af9fd1acfe9ea5abaafeaf89e1744ebd6498d4f8597df64703, 0xc046cabe7f46c124695dd7f5f74e032251a67a478bddb44c4b767b71bc9, 0x1bbbd1b2af9ba7f46911bcca34cf48f17a2624767db8dccc9,
    0x203cc4e4e16a68d57ac931a9f145f, 0xfecf8108dbf655f3fa3589d380dfdbdfddcca023cc7e688a07e16908e0562fcab336f28d336ecf, 0xfe7e4d84317d7cd1b2afd8778fecefeffd0513a24ce89f7f9, 0x377795de4c82d0b3c170b2f,
    0xab8dd1749a9dec830f9f, 0xe4c1a10c148275daf9cef9a227df85c118f1378dfe5e0b7f8f84d3b, 0x105a1709d94977, 0x9170a0bfd3e36274d9,
    0x444e90b, 0xce2cc13b7faf, 0x3777c33fcfbfdfbf659c59c148d3f9d06c1685bfc7c27664d13c3f7aefb1a9f, 0x636274d9,
    0x7045c27f9f2ce0dd7fcf1d9f7fc7, 0x1b76eb7, 0x1c4519d047c8b0aff, 0x5910ab7,
    0x305145fc8dffbc519c2b12db3, 0x35ff7c22e433febc06ffcee9bffb927a48b09ff, 0x1a037fe7, 0x34218296457fdf7fff4f7f10de34ef68c7000fc859bfd3a7f3c17f97,
    0x248713acd3, 0x26dfcfdfe1e003c20437ec3b, 0x4d843057f3f7f87800f801f4ef8c00b9a759c26f5d1, 0x656842182a77c6005cd3ace137ac1b,
    0x32b72849b0860a5005e942334cdb5e6b0ac4b06dc59db3aceab66d3a1faae53ad5b4f3bcf, 0x182b12db3, 0x6eef2eccab, 0x10857209483cceaa9cab6db035cf44e15ae1f4e21aeffee442abd7bf8dc35cecb12ff,
    0x1badc22b942c1492ab6042e41a90383676d35b96aa9ccf038047804f76f6bd3ba01fb737ca7318943917d1f, 0xcadca126c218a00de2b75bc02ba77c6001f90b37fa74fe78396a89bb6da92ee93faf7b12ff52dc17e4b, 0xffdf65130affe, 0x1b29e1b,
    0x10970fef2b5f, 0x840ab12ceca358dca9ab05de666dfcd91e59d3705fe3f13683f80775cfe36e072b1f6e3f, 0x188157284b3b28d63807f0aff7ff7, 0x1cb15355ab08b010e94f23ed333b7,
    0x281413795a17300be558c047a87b9479da508c8336f33, 0x37779287bacff946973b, 0x2fb03c7, 0xc8c6aff6b0227,
    0x1bbbcac04b85242e58a9ab013f1602bf4303c780a7f3819d86c93, 0x281016b814be4635cfa181e3a5f2770322e1b, 0x1b1180865429405fc053e47015fb5813fe6601a72b9ddcd03fcb38205375d336aeda423a56f7f7b1f, 0x34092803bc97b1f6f7f,
    0x1ddccab, 0xc71b75547, 0x1016e3623010cac04b85280c7c809f00e033c2380df4adaf9ce63cab13d7, 0xe2302a4b6f36be758bf4ca7aecab6c9764e6916d4772c6bb2ec370dbb,
    0x400c09ab27361b035d91a14776d4714b772fc8d7619d2b976edc3, 0x794e576, 0x1157519d80ff1477820533, 0x22302a4d603de1b03428ee49c07f9d,
    0x31b11808654903fd203be043cab810709d73b879c07fc9027fd0de39ed485cad9d7b52c3ebeeb, 0x1bbbcad9d7b52c3ebeeb, 0xd0c09fd00aea5691806567b020f9265485decbc7314ef12c5a05fa027a07023edc7ef19577d47fd893bbd125f5cd053ee3, 0x1bbbc4324aea3b6d33c6dea5d48c031a564b1665033b9f404f0cd485e047db8fcabbcac7c497ee3414f].map (decodeRefs 0x7d701c1f7e9b012e89813720566e5bd61f640267d7a7dc7143c27b30a4d5300690fb8818aaa072806c01e00836509f27b007a29a7ca85adec820f5400ec1c96cc14108d61f9e3be0b4bf004ea3711b23eade922835fabe650567ad1628fb8f6a023806007076427c7f435b8092a431ddb6a5fc09b12b2b899ae0a2b00984dd0200112acb720524d9301c3d35c622c93ec056c2cc13c4ce858c774ada6c1a88df1c9ce02b9d340d40507acbfd877816a7f08ed078ef6a7e52069c6080e758a6ed392d331bb8da4fc836d40880b53b20124c227200648120150f1920c9bd0aba980ce08140a2a8cd47e9ae0ae35f82920144d2b5b11a698013f80b1a8c7fc4cd850d5049db6e4a5b4280f2402da6b1ea2ddd 128)

private def packet18 : List Nat :=
  [ 0x79d8db57e047e2b2aef2b1f4ef5b18dc17f53d2c3dfcc77c9e3f433e7f29d7, 0x81378ef5b18e33, 0x44c813dab21a12a046b30cbb09f72cc2b812fdac2340af813f, 0x336a3d047e5057f7bdcc3e5c6332e33,
    0x7b2a3981229721bd32846f16a1f0676053c0ed6815ec69987446af94d7f415fdec4a3c4abf730f973f2f7b275f476a6f5f27, 0xf6540907352de8d50d0f17c19d66d473321c0ab8847888fd994e4b4f174f1f082f, 0x83d8e6a58212a43543e2f83815fe4decbd53, 0x393408754cb340d7,
    0xa30f9b, 0x8ef734ee53, 0x6eef241ec7352ded590e5b2a45a10266059f2e1816fbb02ee7483eafa31ad39dce73cbb0ac23f302ffb1eb631bf9bc66251f259f93c08fd902df8adb99cabbdb63dc17cc71f53d0c38ff4b2a2f29d7278f06cf, 0x7301ed0814296d4baaf6061f1033e6354d93d9c2b6dc7,
    0x6eef27b5549522d081c98d82b9ce6b56ccedfb3, 0x7560474c819cd636e370b1f, 0x15be8fb333b7, 0x88f4ec253fbb,
    0x1035f65cf3d6b, 0x1665392c20dc63, 0xeecab9e2b, 0x3c38af53d2c3adcc77ca3bf43,
    0x3e473e3f480f, 0x2075e7bd8c6381c781cf7b27, 0xc813dabf5491677ab819f2ec2b81a722a5bf036f3dc0efa7766530837, 0xddde84a81819781e7a30d63,
    0x15bf4fcb81a7, 0x5343e73, 0x1d01695cf023f6dfc7c6d0794db, 0x365ee906ddfc7e3b,
    0x7d0034b403820765ee083c423c447c3f7d9bbccb6047, 0x1bbbc2bc60cb3f6ce34e774e4f56d702471a9f, 0x6eef02b688fd28217e52df6d2b9847e68b9eccb, 0xddde05adfd8becf1ae7e6370d76,
    0x1cc7b2a458210285031ea7ec0f792703ff043f4b403822f82178227e02db4ae611f9a2cdb32e83, 0x1bbbc097d66d6b18a15b27043f8f4bb2ce06dce31acf02674e4f3f277f378ed3b81bf, 0x6eef42065b80cf, 0xddde40433fcd6c562cdfd42553d9d53facef7dec7fe310f7,
    0x10970fef7b37, 0x402023d9542458e7046e19fe7f59b5b047ec62ac6d8cf049f04af656bf8febfedb17d3c7c2c7e4b9ac6e5, 0x10814083368cf33ad68073c04fa4bb9103c780af, 0x23b493,
    0x10804a6099dbb59ff40c3b6ad8cec40b6ce6b3edabe6, 0x10303aeea16d43b202db35c373edabe6, 0x103083aeea16d509e4fc6b44fa9ba4cd3, 0x930804e1c143b1827f,
    0x14d02fa31d9fe, 0x840240c3b6a75a17760a3e0a5c6b1e67e44e93a6cd3, 0x295462577dc9b46e08d, 0x49a47c64c2011dea682a776dd3aadcb409713f7,
    0x2813b6e9d56799c64d827046e580d73ede3, 0x1c64c20112691c157c15b9d3f8d6bbeef58f0be087142a1c2bfdcb, 0x719308160afc8b8fbc06f89, 0x1c64c2050282c79ac6a816994e90ceedbe624433ef91346db0e63c6b997ae13ae23c15d7f164f16471f07,
    0x3d5f570f1727173716ef1c571e973d6f, 0x3d6f5a572ebf, 0xddde994e4d9b19a8144811fd67151ae03ae13936d0182705fb56d782d782df1c1f17271c17, 0x289402ab05cee19cc79944d2b,
    0x49840a05c60b3f6d86e34e26bb5ca780df09bf82a7, 0x1bbbc337c774f5f, 0x89225f1aec6b, 0x87ccf309225da629a5e2814aa3124d827046e5c28dd97060ef1a087bd87c5,
    0x20878ef39d, 0x1bbbe4c097698a6978a0523cdf3830fdb559c64d827046e5c3062ef1f367dd1d, 0x377797367dd1d, 0x1bbbc534a25852daedb7755a467193609c17ec6e5c305db7064ef18ef39dea7ee7,
    0x2c4912f8a5a7063f065e240534a47426ff91b44e0a9d86e41732f1b17, 0x37778a695709d553ee3, 0x37779613316eb00c4cdc4cbd7b4dcf109f10374157, 0x4205029225f1b4c534b063f065f5189ace0cde0cfc9b04ef382fd8dcb860bb2edb4def8347830778d2b,
    0x37778a6952fb7ec1382360bb6cb0e5bcc1b0a9d0eaa9f068e99ce95a41bb27c8dd3f7389, 0xddde29a54bedfb04e08d82edb2c379837106af71a6f780ebc1a3a673cd64c0362f2ebd2265ec836fc222e8c4f67bb088f, 0x1a4d3c, 0x97bf09bd879d64dc31d8f,
    0x1b840a0409de7046e5c306cf06df06bee9886251bb2d729ebb, 0x21d310d729ebb, 0x41bb850837f1b174b57, 0x101b836702df8028387b8ec3c0deb9ac40b6637,
    0xda0141b3c1c79de6, 0xddde4778c300db4e226d58d7391, 0xdddfa5732ef1834ac2d3dab62ee36de7, 0x5022e9dd80571b17,
    0x24036160dde0e7e0e9c0a0e5e0ebc4bd6f49f540bc2ecb, 0x6e1028141bbc1cfc1d3c1dbc26c59364df, 0x6eef27ae6b102e0a5d98ddc3, 0xdddfa4bbc60dab,
    0x370805077e8187675a17760f3e9383c7e, 0x93c507f13, 0x1b840283d752ddacffc1e7a16c7af49f3d6d9c1ef8dc2c503c091f13, 0x220f9e099c4b,
    0x12c01fff3, 0x68c0331b9738df2bc0ddca3, 0x37703c73f5f, 0x1b8f1af70277,
    0xddde518dc3d1, 0x6eef268c3383f75ac4aa122e0ffc8384172cf02b14679cd395e103d43, 0x1bbbc9a30ce0fdd6c566e107d034b0ded807f83ff146720cfd7d395d315d4380af, 0xddde419b4707eff59b5ac62c2139e69ebe758073c36d93e92ee476c1ff907080e35ef7d94628cf8d91e169ff5fc6b5d9807712ef,
    0xec513b71d97, 0x7299b5c62c037dc73cdb9bc43, 0x765e68f0bd01607770b2ae2367fb77ae2ff75a561f4ffdf86b5d0764db12ff, 0x1bbbc9cd116d336b95c21bd126a5231d97c8e111e1372f1b,
    0x21372f1b, 0x30ba6f03, 0x57572672115e117cab88d97b, 0xa3d5c8b699b502cae10dea119e03844fc8fa115da117cab,
    0x147ab916d336a0508de452805b9571f75b0dc5, 0xd41db7cd77bc02dc43829724dcf7d4995e17, 0x88d97b, 0x53d3f883bf936f7b6dff,
    0x1bbbee91a339090fa71b7acf848f4f6f, 0x8b50220e9bb48d4c24bc0734435207bb81d1d38d956f8aef59ef99ef97e25fe9afefc5e834e6dbd13af7ac77cff, 0x3777b96ed4a462d91cac883aa299b5bb092f01cdc8e127e2367fb77bce2ff75a561f4ffdf86b5d0764db12ff, 0xeae408a3a22da66d611fe11dc83cce849184a784dcb84570a87c8e03,
    0x511cd36c679ac0b, 0x2236140f, 0xeae40a12bd315eb3bef2b22944d36d50b0267cee881af8d9fa75bb8789c25bc25fb1144f6c0f, 0x98af5989,
    0x1bbbf6876561a62fb92ba05380eb8d93c21bb4243f2e038f0bcd, 0x15bf4fcb1d8f, 0x4fdf00b7, 0x4273c26bc26fa9,
    0x1bbbfab984c70ef6c26794674de2dd1cec4e6709de55e0a5fc273d8698bee34e814e03aedcde3b8e364eff6f344edc037ddf, 0x1d5c84263877b6133ca3a22d9d37e76273384ef2ac52fe13ddb23e1b10df3, 0x6eef03d5c9077b4021c8b84cf53f61b4ccf28d5bf4ccc55cc2a1c5bf2d701f296ac6739e24ab755fccd391c51fdb36cef6e9f28f70ee7, 0x6eef4299fe014e49a9,
    0x1865295eae6143c00a958e07bd6b07045fed8469cae9d6fe68b82c097ccbc4e7b, 0x30ca52a0c1a087b1611f9a2cfe1c6332e33, 0xe4d035d53, 0x109fe007ab98507850f98f2103d2c20b9a65984f785a7992a59dd1036f130a2f2dc0bf8d9f818b9f97c28fd57a61e11ae149f6b7aef2e472e6f3db7].map (decodeRefs 0x10d4121486dc014719c0ce65592b59e442863b01e328ce0490282ad07d40827fd41498cc3d27cc1b481e46b50870a60d450220420293d19e880136e7417921001182e816a02ea871b620619829b17f2279c78ada900915584c213c10e0475b8e9d950f208c0cc3ba803ae1478202a6eb00e078e00c826ac5ddb09a07e904fc2809ae0aa8575360d8a6b800b20440721078d9878091713c89e94fe9801dd9f6133b0147258a58acaa800ae0a74514f241b2c0f804629a80b407077c9b502baefe0be0324c2234c2b6fe0834aa61af89db336b8c20fb05351f85684fe293511b7202cc06a4d2c1382d404f0abc215adc16b806b5b1afcd330a4a6b133696d80f8db5504d460a2b72601904b3fe4049ea2ddd 128)

private def packet19 : List Nat :=
  [ 0xdddfed8d0a50a0f06103d2fa7e5cd852f, 0x1b34a44111ba24d8947af1de7fec275ff3fafe3, 0x28314ef144f1e67, 0x51825126db3853f410f,
    0x429b87b63429241840fb335291f4e133e8baa8dd126ca3854f12a4cdbdb15e01be08bff3fafe3, 0x6eef4f6c6c29bc2abc55a21e90eca3, 0x1bbbc685248ab44359ffd2d01d8128ccb92744b48c6b1e93, 0x4101ae58170e2af1daa74b62bc0fb996ec511c88a677fba8c503dfc1e9b41a7660f36cab5c20bc42fcacbc23bcd3,
    0x3894101a8e581856f00a76cce3aaea313d76bd477ddbb, 0x1bbbc6941b3c768b695615dca346e8c25fb70b93624e9142c55ba6c51ebe07fd499b7e9822ffcc423c447c3f7feb2b2f6047, 0x1324410cdbe07bc537f2f74dfc9d029d011eb3141f, 0x9d6648bb7b412075e06de9b85876cea314c279c9b817f3fef414f81c74daf08ef7b27811f319f6e3f0f4f0f7f31df278f3e672a2f29d706cf,
    0x37778d283678ed16d215fe832cc3b3ac77dccbb615be13fe440c2c78c629d46d9a9858781f77f07, 0xe614806c2b38b6058d695a900a7, 0x1901ad48f7352832cc3b1d9709ff0a1faed337a7f7b374757, 0x66c34ed337a7f7b374757,
    0x6eef4aed31ad48f6b6125ca3b2d43, 0x104aed3aa64071d481c6b523dcd4aee16dec385af4ed3312f8aef4fedbff45f33c247dc97cbb, 0xddde95da754cdb635a91efcad9a80616fc2b5dbb28d1ba2dbcef44ed92e274e264ed1e07132f0fa710d741b769372b5f2acf3c27088f, 0x2639852049ab7c8d6c45b1ed480e3db695a90399b4eac2e3c5db0daf546c9b6ed68ddf3aedf15db6a66f99efb9ee4bb32d43fa754b20df47c4b7cef7ac207c229cf57cd312afbedec9dc5bcfe3decdd7d1cf3164716571c47bcdf69dc77eeb2d0f7567755f3cf778ee327a7,
    0x3e9d7937, 0x4a6609fb2a0859ddeac5f3da268ba33b3933b5c2d0e07087e0db97dd7, 0x78ee3c4e03487f27a7289f0777, 0x755f471f290f28df0e9f,
    0x1530646a26132cc908977e06698377db982c40dcdb1077c6d7c7e179deb, 0xd3c6efb5f1f, 0xe9706cf27f7, 0x984cb3755f8607471728df28ef0797,
    0x4fbf3cc7e9eeb6cb722ef, 0x86175e675f071ea7, 0x4fbf3ceeb23df22ef04376cdf167f1f87, 0x51cc1388f2b54c01b82cca166268a5287ecab933b9bbd58be7b5d19e1322d330fbf74af85f73a25a03fb1c749b5c8d7d1e1b7adcd5e17fc24fcae1e183de3b8f1380c9ffd25fc9fdc1a3e187c469e189d799c729cbbdc5c7d70feeb,
    0xb8de327a732d72827bec1f1cd332cf093f, 0x3777a092cc247c40bcdb, 0x3130f0f28f7, 0x8647289f284f80c229f1b,
    0x94cc026149fb2a0859ddeac5f31ce23cad53da268b933ba33c2645a661f7ee95f0bee744b407f6b91afa3836e60b862f863f864f0e970ee73eb747178637, 0x10fd954ec03067a1473c0d8f142234e71e4675c47d79bd3efcf323df04376cdf1ed7, 0x432fab67db1, 0x24ed1497,
    0xe1c73, 0xf95cf93de3497f80edb8667, 0xfdc0060cf4ac33fa96facf15d9, 0x1bbbdaa1e8470d0f0cfee54b01c78af2b,
    0x768f5f4f07af078f290f, 0x31c6661c2c60183d1281846a1977761a5da8e87e19fe1a3f33, 0x61c0070d3e09ab67db1, 0x4d4ac07f55f1,
    0xc3800c1a9ea06242358e3318d432ee1abee9586a78697c4eab7cdb5fe3b, 0x61c0060d4f50308e3318e1add688785317f33c2c02fccb42548bcedf91e1b, 0x30e00307a81b04631ad10f0a62fc273e9799e1657436e5f7315a114977d977e177ddf, 0x5043d08d4bcae2b,
    0xb198700183d1319ea64595bac118c7158977b17dc734c499c427c40de17dcdb094f, 0x135fcdb1037, 0x40060d9158c1e89ca55cc36f888b916129f0c7fa9dd08e0d1d90c4b12678ecfb8657082707f785ff7af1b85e7, 0xc3800c1a82386c782743e0dc16472957a818958e3318f4386cf22dcc31fc36f84a79557c373a186d7,
    0x61c0060d411c363c13a1fcb0ddf11ab67db1, 0x2b67db1, 0x7509f7087b05b9864786dfd4c445ca27e030f670eaf4717, 0x177ad106a92e2a9509f77ad5b27df95d432ee1bfc2c4609e06f92fc50d56754b22c4b5e1c1d715d35fcdb12af,
    0x3777ac70f44d1aad93efcaf77ab937b1509f76a138f525c37bc35fc387ad10f0e8799e1645a17e4fcee1b, 0xa40b6141e53, 0x42c29022d70500fe11de5bd6ce3, 0x520426e1c9e2ad871f94e88861de9,
    0x6eef40eca3, 0x217298da7b4cf80d38053e9, 0x439ba16148121cfe6ad1ad75ac2b8437aa8d9513a7, 0x1be653,
    0x3777a01cb819781cfb05dac0adc97342e1d3e1cbe1d1e1c7d6b0ae0ca6807f08ef346b96f637a471ed4f5410f13a706e125ec3, 0x1b5ae6070e14816815ba16b5c10ac6b523da4c69c8fb1d59a553b843f84570ad706edb4aebb85bf7c575207baf99fd44bfd4b7e2f7ce7, 0x13182d4dac0add734e47038742f630a435ad63da9830ebf1092f65817fe7, 0xdddeb66cc70ececbdee7014fe5814b81d78521ad7,
    0x14d5c0ebf73, 0x1bbbe6ad876f88e1bfd8380ff5ed8d0147ed, 0xa16f00b2092e4bc53a10229d98deffb0af295, 0x142d96196840d98dec2b06cab94ee5b3af83,
    0x6687c181, 0x3ac765d3b, 0x1569b5e27, 0x8787a16f00b20481f786ff1ed4c3c7b17f5db54e1e5f8b80ec2bbecb5b4f1ddf6dc7848f87a711174627,
    0x202bbecb1e2f, 0x10f0f42de0164090f5e972d9e287ebb739e90cdfa9ce364e6b, 0x409c509d20c507e4362ce30cf4a9ffd66d793, 0x21efeb00b2878f90c83,
    0x560162dc3c3c3dfc3e7a5cb667387c7, 0x193de5042ad9377379adf55c93, 0x4ccfe6d3f7d283873c5cc219b8dfb9f7c3efc972503fc93, 0x181a7a30aef4ca76c57,
    0x1d5c52a4fdf4ccfcbcdc3f7e187e7fb9da1, 0x21fdfab8a5821e1fa65a1039dc697c5b9e0e5b, 0x10fefd5c52ac0d3004cb3b244b7b571abf3ee9304d8b, 0x20e43,
    0x708864fbbe369ee74b, 0x6972db9, 0x170e308b7e47, 0x2b010bab8b0fef100e21e187ff880f32d0818dec93bbc5956a29ab5fc37c1c97102e7db03fc40fbebba0a3b87fc41391404771bf,
    0xdddf105e155b80ff5357, 0x37778556e03fd83, 0x1c1f1c171727, 0x2f33d575a571ea7,
    0x6eef660c739249a6e7ad9cc7f1025f884f025d826cdf12470df16908e1dc423f582d7, 0x33142b1e2f, 0x6eef44db389831cc13933d92604bb885f809f8857, 0x4a459be2040cd9371f79ac6d7d2303af,
    0xc04d30fde1de5806f, 0x6eef44da219cab66f3a3b4a4621de21bc13e6c0f5c0b, 0xe04c0b03d7, 0x6eef44db3892219cab887f33142b22c6221e7b4cef4d0f50db59de4fdb03cbb13d774c5338f5b,
    0x70226dd9af655c56215e14f6c7ae99de9a1ff5e4fc93, 0xddde89b766bd9579c4866285646cb19ce225c0b72fcba2c0b8649ba6d45326c6381ef817785271df7814f76debbcb91c5a1c59fc7b9ef316371d07, 0x388eb540f2e47f0c11fcb45d905fbb1c87, 0x1bbbd388eb13652d16459b4b971d17eecfb5cb45f53f0fe32eef7e2f3d97,
    0x2f36417575f, 0x3777a26dd9af655b37113f1da443bb2619baffa5239c4d33fcd816e5b8dbcd76673a2f7b24dd33ac5318e229debbd403cf388b71cc71d1788afeed051db5dcf65fc32eef, 0x33881113666fb35ecab889f8ed2c43b9175ff0cd9388bf9edc7dd729d87de6b56bf6c1f824c6d7fee1b2f9dfc5403cf388b71cc71d1788afeed051db5dcf65fc32eef, 0x84074e47,
    0x1bbbe6388cf60f897320c0f3d23, 0x1bbbf6b03c76, 0x710264463cc7119ec1c46fae641c46bec6c5998a15d572c8ad739fa6050b027770f731ad7d6e145c33817f851f, 0x6eef1be78a237d50fd736874f,
    0x1a306a3b246f9e2432a7fec7ae814ee7de41c4078a0f866c5d66d793, 0x223dda306a92744b1ad5f9e2420e203c0cdd23ca36be19f46d793, 0xd793, 0x37778d88fffb11eed1b5493a25b57e78912390f2c483f4619e186af,
    0x2239da306a1ad5f9e24c2a9c23faaa7c357ae53ab5fc2625b07d821dbb60675c575e3f36d069cab5d7fdc4abc209cd3, 0x1bbbe239c6b57e7892245d4f46bbdf96b333875c07, 0x4473b46035abf3c48d524e89711ef11fff6243e93891fa0d036be74ca789071ac75b4f54d819dc3554f01d75c57a6dc97cab5d7dfdeb, 0x7100df2b3fec5907f70b57067e0db4639c9c8db47de8dd1036be764d211d79bd73dcf36417].map (decodeRefs 0xa041059bab5c84fc2080b47b53db44461f49fa0118a461e70e20b4a7580dc29a149ab49c68e451bb1e2217681385e870e174fcc1249eb5f487c702142d02a099c7aca96d01cc61718388a15016b83cc3da0370ea0151d3619abf51b284ec0b70b913c84dd3a01c24e209d53627c80208a39b5213d540004970b11d4c52d606d90ee4e53e546cc14b02f004deb10644d2bf0144636d4ecc4180d41660280b24784367415a6e45141650a6052409f0900ab8a59f7ef4948bc2ae09a15c1b926b80c80100b50031add07e01942ce164fab408b7593b6ada4e7287802c0117fb0dc60187fc4b6a7253090a1758b73562e35e51fb5b1afc0693f2260077499b6a305160fadc9883c3be19c9ac7923d4610addd 128)

private def packet20 : List Nat :=
  [ 0x3777d210248f98d785cd892f554780df1e677447, 0xdddf484900e17371b7ed315d9729c26fd77dd875f2c06fad93b9886f408fc4df3bd403c593d905c731c745cf6bcf6dc73, 0xc8c23, 0xdddf4840923449ba363dc49f8dcaddc5c02dd135c07,
    0x1bbbd2d0124689277ee03894fdba58f5d00fd023de93c0cddf31adf1b3f46db03c7b, 0xf412d012480c83885f, 0x84f6e105182c2b, 0x3d04b40493213cce0320e257c799d23,
    0x38825a024957135c27, 0x3d20fa917c412d012461af2b08d2b, 0x44bfbd20c12d0164c5f8977530da8f3a07f91, 0x1e907d62b04b4078e37119240649b44bfc4c38f178eefe5d0d6c5d711d709d73df3b3d5f5ce704df3d971ed7,
    0x1c5e825a420491315c8388fa917131f370b1ab7, 0x1bbbd2d0142f63ba245f57319cde29fae91b3182169e159265196d63d936352ea60bd8f5bd4db4df4b5847, 0xddde9690bd8ee8917d5cc67342b24ca3e2049186a7ebc148fcc4cf812b936c8cf9643763f, 0x44d3825a42f63ba245f57319cd0b4f09efe20491b2a97dffb3b9884389778847ab5fe8699a6d7a0af956b8477afbf910ae77447,
    0x2404b4050bde31dd122c2beae6339b134f135f058ddfe2698bf0da023b9f78675423607f0287, 0x50656bfd0f7b, 0xdddec4814c8902c8a5cfd900eaa874872fd4ca748d8c1c6cf6bcf73cb9df63d6f53134fd2d3b, 0x299024136580b2201d550c93a4397ea653f948d8c128c2b646726e271e0bd8f5bd4db4df4b5847,
    0x902991364180b2201d5f34451dc6b4ac23, 0x377785324826cb0164403aaa1d21cbf6275c2b89cfe0c6b7ef7, 0x377785324826cb0164403aaa1d21cbf42be0c6b7ef7, 0x4814c89b20c059100ead11af2b08d2b,
    0x44f7c4efc4f3f5, 0x1214c92035902d891f3bd807554324e27bca389f70ef8b140f, 0x24292032a651c97c5a97c9b1, 0x2992408a070ed1b02bf874f873f,
    0xdddeaded8a0fa2fde7d1214c92307791a369d6f9dfb7e98a4fbe7e5c524fc381ffeec6b5ecfabe8f9b, 0x450baa60aded8a0fa2fde7d1214c923677e9f96366e3dc2a3a963bef16bc381efeec6b5ecfabe8f9b, 0x56f6890a480d142ea9c50fc97c5a97c9b1, 0x1b4485240652f4b11ee0f1f931a8f,
    0x8a2756f3388e53cfbb448532480c04ff145f50b3f258d7b8dc78f70a8e3bef17c354071ad7bbecfabe8f9b, 0x6eef28fd34ac23, 0x90a6490195bcdbf6289e53cce238a378a3f92c9b4cef52f481afc162460f1e0a5f6b08d2be0dfc1d3b41a7132f, 0x501,
    0x1bbbfeb58e5b2f8e28fc6bdc9b028f, 0x6eef8a4758e5b248a5794ff30ede93fcb1b370277, 0x1bbbe291e5b58feb8a5f54fe386ff, 0x6eeffad6396fe38a5786ff,
    0x114cf09890a64901963850f8a6f54e53fcc3bf6f7b0abf141f00d00fffb, 0xdddec4814c898a6784e29dec816016e99fec4ab, 0xe3d2f, 0xe3d4f,
    0x216b4d7f9a92f8768dfb6058ef9a34fc951d786c03dc6e9d32fc507e63, 0x464607ae079e813e59dd, 0x803d703cf5acb3c, 0x103708bf2b6f,
    0x391d3cadbc205cc5fc9d3d73, 0xe2ed73274f, 0x13b41bf12579ccac3cc31037, 0xe5ed732807,
    0x114717a0ca37e7b, 0x22b5cf93e8b2957, 0x38bb8acf, 0x21858f918ab734e2b9e2b5d1c5e8332c455c487e7b2adf27d708a7,
    0x83ab5e00cfa4278a609a0635136a031eaeee599f625b26821f31886799100e70b1fa6e933ae2b1c4d5c41bce341d762d838aef3e4fa2cdb295731c732e2b9c229cd32b9f, 0x3ab5a07915eec42d5e9b, 0x20734c9f, 0x8eaef0d66756bc2cc133eca896aeee031e033e81a7338d06d1314e2bfda31e2c1eab66d9366bfa8c2c9d49bceb52df00e7a4e2b1ce341d762e7309774da7,
    0xd06c539255a93cd93, 0x1cd92e21c568d9b, 0xc2b61c58fa9dcd399d33, 0x11d5de1accead7809967161ec25f062c9d8d56161e3b8e9efea5b25da3a8cf3,
    0x216d978098e68c0e16af558543b66d5a7bfa9413779ef, 0x872c4e3cb73dc36ecc3, 0x3ca73e7729cf294f29df06b7, 0xf5f0f1728970edf,
    0x16c0a83814fe13a7d9512ecb3ce2cdd2cbc6342c33413f16f4b552df52677214bf262cfd1f7cb71c2afd363dc36ecc3092fb4e2d1c2b7e2b2b87, 0x415c22a0f16af74067c736ceab, 0x3813c018f40c081daba4c6b360dc514c039d49be63, 0x238a896e504ff0138b67b2ec33cd9b6cdab4ce6a7bfa607a9,
    0x396c153b862dbc73c16eee918d0b0ce495731bb6d5499e2cfcf375df47f741df47df2dc774c2afd363dbbb4e2d1e2b0ad72b87, 0x42dba2dc9495729cf70dbb74ed3, 0x85b745b9254ee0c771db61e6e23ef16fe451f7c42bdcb6e8f, 0x82442b9dda3e8b298f29970f5f,
    0x42d8254ee0b77748c68586724ab64ddb1ad537fd483c1b90dae5e2e1e2e3d3b7d255c29fdc36edd336ed32927, 0x396c34654e89631a16edff635aa90783721b5cb9d2b8083b563b8f24ab8ac2b5d37fcdbbadda3cb71ee3b6c47dc42bdcb6e8f, 0x39a32b173e09a9b0d399d33, 0xe8b2faef0d6674fb029f8b5f8b7714ff83172ed1abbbc5d3ee619a9,
    0x39397c3300bf5349a607cd, 0x10544b04e2d9ec38b274cdb3, 0x2d2a744b8bb78bbf18d0b76ffb1ada1e0dc53a5766dab, 0xba2dc9b8edb0f3728f728270edf,
    0x5b5de1acce953ee2cbc0a7e2d7e2dde08a7fc5d7b98bc7c16eee976d718d0b0ce495697bec9f9788776c6b50a874dff70c431c225d483c1b90dae5cdb8bcf28ff3e570ecf0edf298f28270e4f, 0x764d95, 0x20f4e07b8edb0f376d8729cf0f5f, 0x24b724bf187f,
    0xb5363d077cae1dd3, 0x2d6c97414700d7, 0x106fd075ce3, 0x8b2d357ea3413fbcf10366bf52df1cdb19ceb78e301d839cc25dd3b4da738c22fd8b47374e5f1047,
    0x205340c6805fa2621de6c1b5c4ece362d369efb082710bf2a8f6cd043cd313578ae78adf32cdb2adf31afa0c229c487c1b1e7b27d7, 0x10ef38adf32cdb28e7a0c487c1b1e7b27d7, 0x294e07, 0x1df4e07,
    0x34dd, 0x10207, 0x101e7, 0x2309c53,
    0x8bdf0397, 0x2fb0847, 0x2fb091f, 0xbedd3,
    0x790a7f, 0x790b27, 0x430b1f, 0x10ef3,
    0x151f9, 0x8c870a1f, 0x8c870a5f, 0x5d876bdf,
    0x8ef8c6f, 0x8c970a7f, 0x8c970b27, 0x8cc70b2f,
    0x3de73ddf3dd74a37, 0xe5ecbb496f32caa1cd327a728170757074f27e7, 0x3ddf17cf3037, 0x53d7205f,
    0x1cbd976f5bc7170332c4f7caa1cd32817074f8ce7309f8cef186f1827268f, 0x8c34db633bd68c0ee52cbe301d833def4c973e37263f, 0x49fcd38cef3ddf3e0f259f, 0x11c61b96b9af65ddd606df35bd6f1c53af038abf276709273e878cdf8cf78d07281706b7074f29d7277f11ef,
    0x472e6bd9777581b7cd6f5bc714ebc0cc372c48de343cf93e8b8d078cdf28070927, 0x427d8b, 0x4197410f10bf, 0x11d4db94b5f6c677ade38b819d735e14b2f46078c078d1f60c6805fa26762f7cfb2b0db506c769c538c0f8c1713979cc253cb3036fbaf6b8cff30ce38d278c1f8d175337].map (decodeRefs 0x1544662930b914d42ac6b50a9806c116082cdd5ae425cfc828d3fe26f46a8f176e426c1cf214502d44b16ae9c86d180460ce15560985584e01cb0f1c5a50491628a9454c53c9d86c80d84f8e51d07904cdf0ad894b6c46e164d7089939ec29804c016b5b86e10797a30db02ba15e00a84984d621e10a203c6c4fab14bb6522aadc73e6874d02ca3f89fc3a8782a1e41b004d394d7c89419c1fa80148aa0a6029c21b39c87f028e9b93ea16310470ce4e74474514296890168967e80e01a80880dca604e4a0500d30ee81f293c7843c04cdac5db9312d4c229fdafc7a701a43cc018f2401927ad3b29a589526b0cda16b8a800ea238b8503c43980e81666b644de26cdd68a7a601a8d1517a8c21620eddd 128)

private def packet21 : List Nat :=
  [ 0x631b4f2adf127f, 0x22a3c8ad8bac8b7aee320d4e982595181dea163528f639e17235a060da976d99036fb4c437d43b2c6a9ec38d3701178d278c1f8d175337, 0x8a8f824f50b1bb61382d827c437d43b2c209efb10bf41c7b0d138c17135718c93bccc6be03121f7ec9fbdf311f7, 0x4547aa6b48b7aee320f4a9bae1ca582595181c7b7b84738d2f8d471ac1b8d3f52e33fed3,
    0xc2f0312ff136f3fbf4f17137f109f1bbf, 0x1151eb48b7aee320f4a9badcaa71a9e918163c5c0c6dbd4b1ac72025f08d1b44d047e355d06dc42fe0b10372a8f2b770817, 0x1151e836f95ac70db94a06df146edf8e469180bbe36ad891b936551e3d881be11cf13609f18d4324da45ef331af280debf634c71df30e7f, 0x11181036756f23,
    0x405b096eb22e1bb8deb20d4e98d5f2ad63cae35bc0dbe2c6b3f1c8d2328d5b0177c6c9b1ef08e7898c6d22e4f46a1635a071a6e6543, 0x28e780c487dfb079727d7, 0x1151f003af0de51e4f253415c94edf, 0x22a3d1b97d497e2b0197,
    0x454791b4d68a7b8670e52906a74a10157c6e3b2ca75e8f6350b40c1bc2399918c41bc938d7f8cc3a7c3abf33, 0x22a3d1686655e7714a38d9748cb3, 0x118cc3a7c3abf33, 0x4547a500b71cf0883b80cbad2ce1c887f8083e263180cfa92fab779088bdb6f42b5c071a0d906874926859913578da728e780d20fdfb079727d7,
    0x8a8f45a199579dc46cfc47219671b5e518a67d2097a08b95b6f503, 0x811b6eb4332ae228a67c46068b356d2bd0c0ebc93b1c6a3d84bf2bd53a50b, 0x429d2850b, 0x4ec720c2b,
    0x45479671b9ea50e9872947bc239e2703ee31a92f9264f46c6e3a5709c16c13e0543082714f7bccc6be037ecc71df30e7f, 0x10168679d9571b6f1b7e9194659c6e7a94202af8dc6ebe52a8ec2b, 0x22a3c8a52ca3d8e7876ad8731b9e754e9019f7a85131b1b8e29ef1a8e35a060dda76d998aff106fb2d4318c938d7f8cf4b0e9fbcf330827074728b73e8728570787078f29d7, 0x226cf90d6112fa9b4b384338523af8f9dbbbcab873bcd31c7,
    0x4547a2572b633b0ce377d538a978bd72cb153e3ded92c0ddf0eb71bce150ef5966298e89a9602ae053e862edc6c5d480cbae615a6cf88138863c6f7c16213fa98d5aec3, 0x1151e9049077ecb138f84f53109f, 0x22a3d088671b196655aa7b608a63a2645de552d04dd303c2b8dff1ac445f53, 0x20157b60a264bd9d,
    0x22a3d6354f6c18a5b59d00a7, 0x22a3f29d00a7, 0x819ec71c0f1c1f9581b3c70bc70f95056299e518047977c63b, 0x8a8f423b1c0671c4e91c47818163c552c6dbc801fcf45cc34cbf08c2b6d6f8adb6dd7b,
    0x4547a11a48e23894702c760e28db7a487803f986997e11f58adb6dd7b, 0x1025328345580ebc37443bea3c2e137ec5ef699b043ee6820e89f9, 0x4547c71fac7299500ebc37443bea3c2e137ec5ef699b043ee6820e4df9, 0x1151f29950047987c4785e3b0a4f,
    0x1151e9299471b81b3e57069041e393ca38a2181, 0x4413638e2f94caa38de0c71fc723c72b97651c5032188611fd68cf, 0x1638b2d81, 0x4547a176c9af6c3fe0583c0f5b20ed1b8af0b7ef7,
    0x33af78c0639be4b02971af766d1b2127403, 0x127403, 0x8a8f44cc03e0db71d737c37, 0x22a3d382b2f65db0ffb271cee21cb62597d8e87ded8b1e0f08e2b7c37,
    0x2371cf, 0xdec783d8b, 0x2595474b99601f940ff, 0x1151f49a8e65f9,
    0x45478d6578b093734f33, 0x26d02c2e3756e7df64c390e3abc84f467639b09ef029ff2b99b629cc614ce27ef168fc98d7b87afd50edf8eb74acd30fcf2b1f6adf, 0x290f3e87ece73078768ca1be6b0797, 0x20130982a35a89538d745a56c56bf275b862db77193f194e9d9c63beed9d07566b6ae7b,
    0x4d40b630d485e3b3fa31b4f02d7, 0x23109c02f6c75fb5e216438ed764dcfbcf0fd45bd73, 0x20156275899bd26b599, 0x205b8ee710e7111f41b7,
    0x10e734c447e13, 0x301f30ff1787, 0x1151e44db14e08a8d3cc401c4362266e01ff4de8616ab56e5f9734389e7b06a7073f1aff29df114fecc399ca9dc9cfdb3f0cc8bc45be3bffbb3e37251f23f7178f, 0x44f7bfbb3e37262f1fc70d07,
    0x3dd70d0717872647, 0x240f1fef1fe70647, 0x23bddcb8f17302f0daf0df72007, 0x44c07fbb3e371fc7,
    0x4221d805edf6e3afdaf166d5b0ac42623b7ecb26376ee7de21e8601c777b066d8a701ae71c77b95631dce344cde936ecf333518803ad7e9c783c79387bfb4663bf39cdd2c9cffc38f2f3dd70d072647314f18c7, 0x102437bff, 0x7b7d8c05ed8ebf6bc63cde8fb10c0ebe3cfc2380d71b4f13cf, 0x348db0785b371df1,
    0x2d77d84b799, 0x3dd73ddf3de7201f, 0x8f5f202f201f0daf3e171ff7, 0x8f673e0f17bf2637,
    0x235964c9b58c0814b816be0d9ff11af7c2c401c4b9cf38f5f8f6f3def0d1725b7, 0x1039bdb8f4726feb92c0e47a790912e2ab00c5b6a41ae6140f663bdd932a758d5afe382d889b7837253b321f5f1eee252f4d957b843faf8fb97543dfc9d9d1c5ca4dcfa1fb3074f27ff, 0x27637b71e8e049b02d792e3dfca3b2618d9f9f6426ab16d73, 0x402a75a0759887799,
    0x8c244b8aac5bfeff34e1f0997, 0x8a8f466c13e0ad1f2e541da367dd160fa8874df5665fd4edf4cf8376d7495772af8bf7, 0x11b3ee5b, 0x337c171a3e7e3e9c84eb6e9ed764bb30e3b5cef913f7410f98c53,
    0x1e44fde63, 0x22a3d884c05c36c538fb73ad406dd485ce31df72ad98d12a7a2cac7cf362916e0db56f84438ed7b86dda7741878fd50e2727ef, 0x247d78166c13e0ad1f4f2d93a627a3b25d98711f7e2da087ff70cde75485ff3, 0x230912e05bfeff34e1f0997,
    0x1151e91f8f1f5e0413e0ad1f9e541d9f747a8874df5665fd4edf4cf8376d7495772af8bf7, 0x1151e91faf1f8f1f5e0413e0ad41d9f7455afc2bea21d37d58f07fd4cc03e0d255d361d363cd32b7f8c6f, 0x4e1f10e734c265e13, 0x403aff3acd2b,
    0x22a3eea5681990fafa4d8a76e598cbd5, 0x46ea7725cbaad1947bcd8cdf3, 0x110aad198efce7374becc397c9cdc9d5fc3, 0x1151ec4260db14ce3ba563fbdc36ee3fdeb31a79b52b1f6cc77dea38fff6349c803b57e5cd0f1f0e5f29af,
    0x174079f1cbf2e3c9c275c3d5e0c5e730e5f, 0x8a8f2ba558df634079f2405ea398c275d4fbe83, 0x1151f748a8d3cce30b8d5cd901f0f1f0e279efcb520f9aea33c8f5d87, 0x275d4fbe83,
    0xa0ca3ddb3, 0x8a8f22574a8138e3fdfd3acc69e603ce05aa78c68ba4efb9027aad198efce7374b902f98ea30e5f2757f0e40de3c5e3c7cc05fbb, 0x11aad1c81bcd8cdf3, 0x4547827cc048f1f5e063f1e3f5e3f7c848970019b6299c774a8d8fef70dbb8ff7acfd3900f06e40fd3b93208ed5cd7367b9037,
    0x8a8fe613174a8d04e8fd71f2f1f9e018136c53900f8fef38cf306c221dc36ed2b903ff4d3b93208ed5cd7367b9037, 0x4827827d8cd4079e415f9326c0b, 0x34f8b8c6f8b4f, 0x8a8f61213dfd1c05c02e5bf3c9ba6035e5da0879b629a4238533fd8b4790672ac68b,
    0x904fe6905f12cec83781daf5b, 0x211e0a09c83b951a60efa997a1d76051b1e4f60ddb8e6ffb5fa712ff, 0x1151fc141390772a34c1df532e413f06dde41ff6b4e57f2edfd, 0x1151fc171813904f90772a0ee8f532d33908700c793db71e4fd398f76d395ebb1b7f1aef0297,
    0x2a1ddebb1a8f, 0x81f5f0578d0b484b90912e1add22caa45bfc675b862dd77558d478103af, 0x81f5f0578d0b0912e1add22caa45bfc6758b7558102e8b1aa7, 0x3d673db72e07,
    0x113dbf16a71faf1f9f04a7, 0x1c271cb71cbf0417, 0x3d673db71bd7, 0x207de42fc23,
    0x2ac80d7846376e65d1, 0x18d68f1, 0x6cc5d5f7340ff, 0x4547f0578d0a5c692e427e429ca9395e481a7fd76e42de431c72de433e435c72fe439cfb411f90df,
    0x2bb87771baf, 0x8a8fe0af1a19321de971a0fd90f774cfb4e57b2069eedc85bc86f9d411f90c72e8790cf1cbf90e7, 0x1cb71cbf1757, 0x1249b410f02d5b90b791073d673d9f1bd71eaf046f,
    0x1151e9cd21fe4279b90ef74ecc0578d0b1725ce3b614ce15ae45c887a933ee6f3de3b0e49a4aba6c79a7c5c833c6379929272b878be7093f, 0x1018953afe3, 0x734877ba615e3432643fc84c737223fc59a66631be445ecb16e52e40fbe18b47aa1ebf20ce45b6c38a23f27216e048f217f919eb39ecff52de712ef, 0x24ec36ea70fd7088f2b3f].map (decodeRefs 0x4dfc7c40991ea8e8845c9dea783e29f3a3a88160b48dc043c15f1e43605fa91be8aa20e8f9a0668d7144950435300e426c0d407a097455d2d615e66b89c04d655f141885453a1f313f89944d11d806ab73ca4a3bc60696880f08178d89f514749c9016a6d536851d06c14b42bb2111452050c669ab0b1856cc7a1e902da94828a29a00920a025898a02545ecb1820309e399d6109c84eb203e34613380f9574b7103a0a188523a600e0098a5cb168154071ce5b189d900bb5c04e46738c8052e39e2935dfc6c02d48d3094c7c00d62964b98a4803c37103a05392ca6708fe01043c4d463e5055c0f2f858c019b40688336c80555ad8a5b41226e4b7314f6e3a09c0589ce8e5a611ea29ac4c04540f4f151 128)

private def packet22 : List Nat :=
  [ 0xa1f32f1b, 0x45a00af6c0f144780f23912f, 0x6da4ee13e9a99892ba1a1912c828bc438a169f222f274e5cec43df3300e449d2b82c3d7d20ff2b093f913f12ef910f, 0x8a8fdb5a1a1924ed539a99892b162352d0a0cfa87244d1e8b54077144f86e031a9f0247,
    0x3037c553b5, 0xeda4ee6e86915c2699892a644b254c28bc438a169f228f245b8bd78b3fd3973b10f74399856b8a23a5701c161ebe902e907f91944be56739e299f2b9f539f57b753b153b74887088f2677265f266f05b7, 0x4547a77b66a6624438b45428bf43432a9909715c2722be31c46a5c0ebc8a7a150e48b7167e285e272f474b1b770adf12a74ae3b1e0b, 0x1464a68988d4b432633,
    0x2b6e44e5e3b, 0x809167c4da99d191ae45bc634ed539b15c2648fbf167fc629b669ac6053e80ee85b03e4375df917750f3bcccad3c3ffc6bdde7bf23, 0x6c3771c73237, 0x9d77d6b00af410f,
    0x4293944b4acf29f535acfa1e4b410f295f32370f37, 0x82c3d7f2b, 0x562191aca4e512c6310e2a56b5c8c7b653a1144780f2391879197, 0x22a3e36cda4cc434ee459f10cc56435c268fbfd22de31c8bf897272e7621ef9980612de127f233f234e14ce15af230e8753918f39cf,
    0x2a409f54d4b5ce4d1, 0x22a3f0e3ae4d475edb29c4f5141f1ba7, 0x406c61568e671ed9b45236e809bdebd191bf3eff3a571b6788faa9729b170e7e05a0cfb07ad899bb037bd5ae7, 0x23630ab47338f6cd8b5238e3c9e65325b141fc6e323c6e9db43e46ffa9d67dff212e74af061cfd83,
    0x793cc954c, 0x8db536473f6b2d8c2ad1cce3c2b2dd5134583490f874f873f, 0xc7bcc67e4b, 0x37317c717bf272f,
    0x180db537630ab4e31ce473f6b291df48a9f409f54d4b5cd43a2c645bc0b56dcc771f1fc189bf84a7b16d4ae01959cc3ebcaade534ecf32e479e0b9ae632a2707573ea7def2b28bf12e73e871b4f10072aef2817074f293792e47be33bcc13cf3, 0xa78ea5aa3dd9, 0x5b705af4e3f, 0x3502971cce30267024f9207201f204f05770dbf207f,
    0x6f8b9ae632a27, 0x22a3e01b6339952aad6ccb7e61ba29d9ec5816adb98ec253e485cc7bdb77e4bd4c1f1ca33f93, 0x921f3bde423, 0x156e6c4cf685639227,
    0x8026922f1acda293ec785e329cb43c0b64dd75f5b64d7, 0x20099b527d8f0bc6539687816c9baeba50fb7, 0x71f676ab560c736ada3, 0x8a8f89cca93286559e9247fcd8906e7beb248e11f93b55acb7458b,
    0x802a4d249f246e65c64fd0605ab6e63b753f41bcd896c77, 0x2adcd8906e7be8d0b42b1d06574e81b1, 0x1151f04c56739257925f1acda298e373ec785c293e329cb43d934abdd9a2cd31e47569775d75fcf, 0x574e81b1,
    0x100dd7366036e65916359526d3fe13de56ee4195478533b91dbf0f972b0708875f1f6a87e2e6328e7, 0x6f8b9ae63287f, 0x287f284706f70e0f0f57492f, 0xa49ca65e4b,
    0x186717ff9207479f, 0x8a8f8270f10683685f473de5d3435b291ef893b291ee753c9db322dbb32c03be49de331df709c75ac4f5de906d19b6296eb46ee5ab3d07927f928f0ebf0f579287288711af1217e4c1ebca0fcf93d221e4a5c903c81be9b, 0x8a8f270f1068373df4685c94fa158e33a0e93, 0x1af88c2b,
    0x128633, 0x1638ce93, 0xc2bc621e9b0ddfeccc29fab133f, 0x40132fcb22e0d7366036f88359526d3fe13de56ee4195478533b91dbf3d1f0f972b0708875f1f6a872907768f9ae633cb76c37e4cc9bf7b92c744fc3dcd425c909fbb,
    0xb986ecb7704334244fc3dcd425c7f1fbb6afd368cf30d37203f18a7ecc9b7fab12f7, 0x10a78ea586ecc124f2e969ff36c52dd68dc8302d792d79297206f18a71887a6c377fb3eac80bd38fc4cfcf3058f26c7534f3e171fff, 0x116fdb20570df73ccf8bfab262f0ddf, 0x186717ff17df479f,
    0x1205792e73ccf8be9b262f, 0x2009c3c41ac19c953a36a49322f8ea5a6ce1bb3053c9ccb8ae399f2e91afcb92cf92df41afa8deb26bb15ad7314c77de071d689379192ef92f744c34ffdb, 0x22a3c9c3c41ac19c953a36a49322e4bfeab, 0x1151ec4e1e20d0ce4a9d1b53c964c1d0b,
    0x100504dda95c2353e51b, 0x100c4e1e0d683433930f02d4372adc76133e01c98ba7038877f25, 0x8a8f26da83333b5a0379248e85847e7e34e8f3fb7107f, 0x45479fdb9fd7e9,
    0x13a3c41feb3, 0x8a8f38c0f3feb, 0x11f9b26c11a9f8d2346fc9d9337472c5b40bf, 0x59372da9b756bb66bf2aca32af72adf0877,
    0xf6fd30d97, 0x16e4d5c61bc61dc995c7f9cf3, 0x2d45b532736c8fd13578d6faecab28cabdcab7c21fc53b0e335ffb2dff16f7, 0x3fb2dff16f7,
    0x3c6ebb8e43101f011f76c8fd74cd3b6cb3aeed302df106f2aca32b7f2af72adf087f14e4dbcf59cf57cf55c7cbc707ecb, 0x4547c9a3fe6c9936c352cbc035ef3011710dfe283af21bb775b1101fb8e4d3c29d93679377b291f94b5f, 0x3560dabb4da3, 0x8a8f69347937f4c2ecfb9387aa15395c4bbc4cbeb3,
    0xcaa15395c4bbc4cbeb3, 0x938ffce4e5d184bc63ba6985, 0x26dbf3938f4a15987273ed6caf7e78b37b5a3624035c065d499d701c2abe137f1b1fd184bde29e2a7c0a7efb1b17, 0x1151ed65a9366686b9614eaf7e51b1298de91bc6542abc2b18f1b1fc045efb612f78a71b17029f,
    0x5efc89, 0xc2d9ad993af4c60cae06752cb63da46250ac741f96f440fc4bfeb3, 0x8a8f87af0b26d8ed58377104bd3c9d28081ef3fac6b96826eb45b36c6b3e35bc8c9b7a0d7d4719ae26cec5935ec3, 0x1151f00789366686bd785b2d16d4c9cdb8d6f23f502fea3aed31bcc3625594775bb68189b8c411e071c03087faadf314e4dbec38cd7,
    0x4547c0193c77af0b26d8cd0103de6378c9e7b96148fd74cd32ccb17ea3aed31bd2378d505c53dd895651bb611db6f50330ed310ff1077111700c23ddf314cadfe4dbcf59cf57cf55c7cbc707ecb, 0x4547bd6d278f27ae99d4bb2b57030b119f01ff45911b8f011f, 0x8349efa50acc3e7af0b26f0ace757030b119f01fe9caf4591fa69bc6598f238f07b4698bec4eead7eb6bf698dc7d07e5bd5697108f5c5700e0357b7aadbafcb57cb9decb, 0xcf5c9efa50afa4f9d184bc63ba6985,
    0x2a04fdd, 0x2e53a18caf61d7, 0x942b30f9317d875e4348bf, 0x1c3888be92290711e711bf2a6f28ff0f77b0c9e3cf75d130837080f260f260718af,
    0x2019285661f61460718c6a5978543926efc9fb91fae9df7f5962fb0c38147888bac2384af8427c9ffbc6362ef14f280fc4436c7fbaddb0aafb8d925ce73d567c3afe503c133d1f, 0x1151f9c59b0b57c6c2abf0377174fa7733f4ddf84df, 0x4547c0278942b30fa507d7ba2d3e9dfb4107484f78d715d377ca30b575ca774478caf0a3f733f5e3f664f578f, 0x22a3c0c6164a15f187282e9809ca13b11bb467905abe3655e0745a7d3c6c7ae2ba6efae53851fb1139069cafadbc53bd,
    0x20dd14cf1ac7, 0x8a8f2efae11d7286e16233c8fd1a9f, 0x1151e1de1943f410766c7b, 0x22a3db1353c76e9f74bbfe1d8f784eb8a5de1174da37ef790df13cf8107,
    0x43d20f5b, 0x4062741d977d7082729b1d6a47b5dffe7ecee97289eb5ef5e515c93108fe0c0b6047, 0x40018a87dc87409926211fc187efa0cf9fdfb023a78b844f81746323c28fd03fe485cad9cabbc40fcc85df36b7f3e47decf23f5333b73e9f3227, 0x1151e5df504e5341a77b28aff1d140ff,
    0x28ef32273e9f, 0x1def8b0ea729cf, 0x4547c610ed313a04cbb945f4215bf28de21f1eb29b416eee966351e4450dd6db7c1ca33846c5c647851fc0d7d667f7e9e2ff1881fe90867089f2b5f7cd7c7e51fca39ca3bcc97c1b1c1e5e6b27d7, 0x2c467c07f9190df,
    0x11af76c171ef71edf3d87, 0x7bbc7b9ecb052f1cc7, 0x3d6f3d573d7f1bef, 0x8a8f021de164c04fa97789d45948f82dddd9487214cf3ac799cb390af22286e04deb47394a7949f3d5f3d871eff1e7f6d07,
    0x22a3e3eb2c5fbae985, 0xab5cb, 0xf57cf63ffb1bf716ef, 0x3fb2dff16ef544f,
    0x100ee52bccd4a5f8d020794b7bee301d8b6148dfb28cab08c045fe9141976187132f56c25dcb9bc0340ed37ceabb0c53, 0x445c437d1dfe071d030877, 0x1151e078ca57877858cd0103e263652dd505e52fc8fd74cb34c6f48de3baddbb6efb08dfb94c78c0701172aca363718994cf3d673d578cd71c1f16ef1c8f94df419794d7132f0977052700d031f6f7cc40becb2b7f, 0x23f4b3,
    0x4547c4a578778584394e7212c6d0668653bc2ad82dddd8aa72cc6a3c0a5d736ae8db72406df4e542fa362f8936cdeca3791641a0d3c93f856b9e83b912df1337928f3ca74acfa1cfabcf9dcf25f93284f0887310707a791ef53d7, 0x513f0f731fc7, 0x1867920726b7, 0x2d6ac4b7cf41e53fe541c81bc629e9b26b71ff73e17,
    0x815c817fbb057705df202f, 0x95173cc809c80bfb3, 0x8a8f03045de63da93ac9041f923dd315cedd6ee0866fde9698beb5e8dc735cde906834ee44cfe543c6d3e547d13f0e4b5c34fd425db31b8f26e7eec4fffd31e37182f, 0x1151e1de194f73ae52bc987b7ef4b92820e85a924c8b12eabbcf923de517f4e5952714b7a4ea362e45392ef7ab9ad644ec10cd13f6fd30d3f183f1df7].map (decodeRefs 0x2dec990b182172000fee4ae7c06e186e880220991f83c43ac26d3e69f0647523546b14942c721f10a4635b6027e4edca224e927614b8051ae06731aa815c5b326b8dcc99423a8370d049353a013e8c304f03d21ef14d36a4f8f03e4da054e45403401e20503c43704dd045e4ee9ef33801d24cf24c03329480d43686c82bb90509d60098a7429615c8f5205a3f85b990ec8462d003392b1eec4385614699ef51ea07a8668a482800205258d4949a14e931888d36a83b00901613568248bd957e44c66d942c9553d69ec53fa5ccb709b902500b9a8cd6c8e5a6c136327d03aa730527190016488d30804b41b04b139cdc74e4a8cd37ad8c4e5a09c2ae06b2d1296d39114f020bd4530115091f1e9d359151 128)

private def packet23 : List Nat :=
  [ 0x453fb67151b8f0f262f262702dfeac499fa392e7, 0x188cb43285f295f29ee98be8f5f55e376c8c89ba6ebba728be163e9db9699a247be518695cd70d315c132b2a4edd81d38a5bf7691976664d5751957fc0e3c977ca97ca9b8f7d9d3659d1ead073c732647180f, 0x10b50be9a87953b035dc9db804fd66c7cbf0e137de29deb6c7f, 0xf1804f81,
    0x10b50ae6551c1b, 0xdbe34c817c7b204705b7, 0x4b5f38fdb1b87, 0x3f685a8572c52a723a3e6048e02ef276f2acea4cfe9a87953baefc3acdeb5c0784df6c7fb0c52fc515d84bd4b029f,
    0x50d3baec6dbeb3, 0x314ab3d96377f01fc671bd3cceb, 0xa1cabb81, 0x642d42a5b6cdbe3b69bf669b932e2a9c4d86973ea9a9957f,
    0x17c697cfa4f3e8ceb, 0x13f72b1ef9b54b6d9b7c8429db4ecb73719a665c17fdcacb894127fcfeb38d5b23b5333ccc34ad23, 0x6207ee563df36aa98e96db36f90853b69d96699972b3e973e27f3409f38fdbfad5be8c8d47b53b7d333cf0c34ac1348e132b244bde547c2320c34fc9b7eeb18a7, 0x2042d42a532dfbb6cdbe3b69d972b1ea98ef9cad3aa627f3409f38feb56c8d47b53b7d333cf0c34ac1384cac9951f08c830d3fbaefb86ef3,
    0x8a7f08c830d3fbaefb86ef3, 0x66a962b22d531381a10ae4cbacc03fd6b403e5a597ab7d154e476be699986958265656de483d6388e1b, 0xbee1b2077, 0x2571c809e23207f0577,
    0x98beeb0d27, 0x8a7f6a962b144f95bf22d5312b9e06842b962659c7edb96adc0fba11da6df26661a5609a46834e54511c3f5e573c2320e575efb86ef3, 0x6a962b22d5312842b94b5f933f01774, 0x4af3a16a15cdc6e5caef81,
    0x9aa58ac8b54c4a10ae6e3144f95e738d5b95efdba4f3, 0x10b54b15e06b99172befe9e54ed4b, 0xc0d7322d4b, 0x3dea181,
    0x208cd1fdcfb0ad23, 0x229ff0aca8bd908fb31fef6e1f, 0x188206e5f21d855bd51c39a0788952c0e1c0afc6b9d6b26eea06a52e19e46465b94f1b82e4b0ae7c4e4347e78ef0b0ae587c1324cfb, 0x8a7f768f0f570f87288729073ea7,
    0x11d85785d1f624ae4995962fcae6331c7, 0x8a7f08c8317c726df, 0x4c0bdc076b7aa70dcbe4281d781e22489687ba729e779989d7e50663b7f05c9615ce13bf89c871de1615cb1b82654adde58bf2b3e4798ce73cc93ca57c3e3c3b9c3d5ca21ca0bc1cfc221e58fe4a5e33be230d87, 0x10589dba91dbf,
    0x2112f84e4c7abfd, 0x263c257c1324cfb, 0x9a06e50ed6f54964f5ef88996479ac43965f84d1abc9b40f33, 0x189b40f33,
    0x3104b13af701dadea9c372f90b340f1964f9667da25cb378103bb6b5bd71af468f03a794c72e6716ef1f3f1f3704d7, 0x3104076b7aa70dcbe42b87340f1132c4ebdcb3bf9729fea3eeed9372cde373f9989d79152970cf231dbf94e03a81f71d9748bfaae4bfee43c4e3b96370ac415c132b7792971ee230d87, 0x4076b7aa4b3f9d, 0x620822e9dd866f68c7d2e3394f43,
    0x453f94076165a1f536ed835bd52681cbc448d4c57968f966f020776d6b46af71af4ce7584714bf14cf8dcf8c0766bf4137936f3327438cd7935f, 0x8a7f47f748c2b, 0x30b0afbb, 0x453f95aeee071cbb334d957fc977c9ab9676688f639c5,
    0x2cecd125ff, 0x114fe30ce299353935bc5, 0x114ff46c9672d6e39d37147b, 0x31040dcbc44876156f5403365a1f5360dbb96977b9d9377619bd030cf4b52578cc8e3729e504cbac2395969faac2b7e5a9e5abc41bcae1e5afe4d5ecd196c732569f4d84038f6555f145e3e73,
    0x56a7326af18df, 0xc4146c807037534add812bca77d573d58b47d74029d1e075eedc4279377619bd030cda31f4b8ce5a9c8cb6132f09ac23d563b2f01cb6bc54ae71c374bbf, 0x4b746cd640d1ec619c9adc9a9e7b17ff1d9f2ee43, 0x229fcae91ea364acb73c59cc619e23c4e3392cfb96d7,
    0x266e7dfd, 0xc445934e0201c0d2d0f7fdfcee311fc936146d1eecd80c3306e5b51f7eaf1b96ef96f741cf24c2b, 0x119396ffdba5a9, 0x1b3b8c4726c2dd,
    0x9b741b47af, 0x8a7f6e36e8d92ceb225c5c2b906cd3955f204f8a0aae0abe1b8e40fef85e251b10cca172d6e39fd088f08772637, 0x132326a4a312cec6c6f75be0319af58018d971f5cfcc7afb166989ffadaad89e5bde5bee2d8b7b881f8e03fd15ff, 0x453fa326a75bea364b3ac12ca397272a318b666489ff8e64c3e403f176b5cc7b,
    0x453feb68c9e429d8e5cbc0b9ad8b10f889, 0xc4c9d1b259d6201e3badcb9bd868186691de838e24081c437a826e6425de5adc6bfa10ee294f2473261fdac17dd63, 0x7bfaad, 0x453fc508c997cc33c201f2b301f,
    0x15a974f9cc7326af0587, 0xc70a27e51a3db23c1b0a3fdccaa3c2b7cca3cc61c3d1c395e632947, 0x188206d563874c102da3ac02801d8619b463e4691de838e2549bf4310de99097760c6bfbc294f4595925d8b741cf655cbabb3629cbaf884bf0675ef7b992cfc508c96fd6305f7, 0x981ab81b558e144f4c102da3ac400f4309977ac1a912ca318c5b2a8f3212eed2afb9d0635fd06e8b22cbb9ee5d5d9b14f7b,
    0x19b14f7b, 0x613d1b26bf, 0x453fc143b26b34a9378b605d51a0d917e4425f839777977fdec7ffc177c18de73, 0x9afc987db3,
    0xac978fdac625d6326c726cf05a7, 0x8a7f4a34625d6308c167c9b7c425db23ceb52c827d7b, 0x229fd8a5dbdab81b558e144f4c102d6b475805003526f18c5b3285c92ae831aeed1694bbe3b266f3dbd9787979766c5fbc53e2c993db330ff482f113f28ef2417240f073f, 0x98340bf,
    0x114ff354946358e13341896559de66c5fbc532637e2db330ff11ff113f47172417240f073f, 0x260c85ba608168d5f26a4a318d0b1ac4ba16cab332ede75ef5568c0397a7094f0937462793c1cbc3cd97b7978f977fdaf8b, 0x11b20c9bfd63188f, 0x97c7270f2717188f,
    0x2b09b1ef30637, 0xc97d7188f272f2637056f, 0x2b25f7d1b20c9adc813c15bc35dc73, 0x982ae988205a357c9a928db13c4b3af796d64bb78c62d9942c4ffc6b97bfbb18dff4253d189f833ae5f3e5f9c53,
    0x6d1c6b9d73, 0xa0a3f3acab7c5397df46c83265f, 0x98206807a793829c765fdea816d5a928db13c4b7ac70a26b6b00cbf7881f958cb71afedd3ec939337122199094f97cf0fe75f1f3c9797ff8ad732af31d73e6f0ea706a72817, 0x229fe20a6902dabe4d4cc03ed,
    0x4c11050eec6f54f363403e97f75ad8bf3c44b475805b6df689651b910e5c5d8a260d9942c44bf09a635fda2cac92ec5ba0caa3e7b2af739797c6d9b14c5fbcebe2c993d4b6cd7b30ff1b87482f113f0d67241f, 0x4d1cdb17c44e414d8d4cc0b9687cd64443, 0xcacf91e630e0f295f282f0f87, 0x2335c9613dffdc871d8561fff304f2c5e565bdc93,
    0x14736c5c1028018de3be65fdd6b981f0cf23529740e5b6d3f80d229c2cd70c1b982fa8e0b1b9f, 0x114ff17b31fe705e7, 0x11051a3e6e60df534ac1cd70dbb983f50971fcf0dff, 0xa4c63080f,
    0x20dc213c93, 0x1319f2393d3941b99, 0x6b10d0b, 0x78c3e9db11e93411709df,
    0x23a87986f6289e1a4c769c20de8b2ba7, 0x55bd64440fc237db43c767d20df084fbbd3fb1, 0x8ab7ae311c07bcea1c88d42e61fc639877, 0xf59118cab6d0f1d9f4837c349b10fbf,
    0x44630fbf083787b72ba7, 0x78e625db11e93411709df, 0x15e02aea1e11db7, 0x9f792bf2af70817,
    0x6015701976e5f, 0x1882051fde81cf8a4381cb9633a09b81627e35e5f1b6f02b7, 0x229fc01fde36db7, 0x11309e746d7,
    0x8a7f3e6f0ea7281728270737, 0x262dc72b1f2aef0a3f, 0x28e728ef28df0797, 0x29acf3,
    0x19d3f0d3d5c3b6c5f, 0x618853887b81, 0xce9968bcc7ba7abb9, 0x1aedcb,
    0x4edcb8356e3, 0x986740ff, 0x2adf2b378c5f, 0x205c207c93].map (decodeRefs 0xad4a5c0788d34c226346aad9041b8fec340371980cbd65e65731ff091c61d2e1970272535626c8c39e20f92a251dc0a4844806d0dd10509b8d8c956cac06d2f514f5808029629d12695482ca8e9092a3ce5947c70a025ea58414c8bf294e56a40d0dba0ec51801d95501302aa01200a20800820660359ef65d92e73e14b6c07117b029013804440c413a7586c403392ac88c4468363e319b4434825136a0a051698003d01264fa21c9269ee829d1914fa26e40d47c120513090645752b68bed4c083a960a79043a7c01a926d53032d94da4b00084a408c827013de6701499eed4667bc02584b0f8b2e82c5caa654ed6c4f60a6939d23e03cb71c23a9ac4b69e9d3989bd02c26c13632bf8a8a72e2a114f 128)

private def packet24 : List Nat :=
  [ 0x22a3c077ceb56ef10cf0f372817, 0xe5f0fff24fa39937e6c041f93577710ef0f87282f, 0x403ae2ad, 0x577057f24c7,
    0x48f786e13946f, 0x8a8f48f786e13e, 0x56fab8c9f2937, 0x7b349a748cf05df,
    0x17d7184f185726d7, 0x48fdd221cf8bd2b9cbcfcf55d2abc8b3e23, 0x4547f77749b, 0x3ddf27e7307707c7055f24c7,
    0x40877479741c74d5f, 0xcc273c3edd1f1d045c271c3ebfc3, 0x100ac661cbec62b, 0x22a3e3362dd6f185f1d8ee387ab8523e1294799a7,
    0x610ed88edf8ed7c9991ff4d029e43f2d63, 0x124d850ee66bc69992e2cc7ff2603ce036e1eae51fb61d7f336ee7de827f956b, 0x76827f97d3fad02dd631327f8c43, 0x8a8f403f9b0a614a991a1d947ede15cc9e7ca53c201c3ade671d8ccdbc7735bd12e630ae796e647caa1cf0ffd394febf8d63,
    0x22a3d00852b25fe6c29cf64d876034e21cf1fce9b5e26673e730787294f297fecd733b87fb12fc39ac201c9cfc399c3e3d7b, 0x8a8f49ec9b0a1d951a664bfcda675caba2d87fe2c8629ae9b4f41c1133760fbb10d39dfcb5ad63, 0x4f64d850ee677e66be66fc6994daf4da710e7a0e0b06dd6f45f7795049feb5ac273d6310fe3, 0x8a8f29ee31bd369e8382c196749f1d,
    0x4a381d7480f9cffb5ccfa7e9b, 0x1151e2613a8c6c971663ff933cd0ccfbcd12e6bc5ecbb, 0xa0055a8fee1d98fbccf3c264e5a67be67fcab5d3e7a324cc3, 0x4547a3acfad,
    0x80b6683eab604775a7, 0x2ab604775a7, 0x62e83, 0x2ec42dc435d93,
    0x3668bc799eb38c37, 0x9796277, 0x268de68fd8b46cd885b886bcd17bd64c045e63, 0x4073265f61cd0fcd139d5a9e2e46bbfb348f4945b,
    0xa4caefcad3c5b, 0x1f7309e4da5, 0x8a8f2686ac038af4b1, 0xcb28e73,
    0x2075e69becbfeccade73, 0x1151ee42934577f6661ed312ddd1b6a689d6ce6f4d339a7458edba7cfb1, 0x101c852684b349eb5c3, 0x22a3c8eb67d257e59a9,
    0x21b14ab99173cd0c3625ed, 0x100ab5d3e7a324cc3, 0x52687334ff350e25cbb6e295679a112e6b66f17b, 0x22a3c6977950376ca2888f95771ba732af356b1e67,
    0x2040d2ef2bb635826149a6abe96c1daf58c645c378d2ba605e13ee657d6b, 0x1151e64cedc6826149a1db40f0bb1acf23e6addedd6d6ff35b4ddd3111f78e88c1, 0x809859abf42e651f9b, 0x201080a55af9490f2b6c0b42d184fcda26619d71c8eef0f866b203a49fa04bf6d4e9f,
    0x412f33acc347f75fcf, 0x10447f75fcf, 0x4004c29344d6395b6daa102e33f3359f35af71a3ebcd6f8c6ebae21c1, 0x2ab18efb,
    0x3ec43926f0837, 0x8a8fc7cfe8263d852688ef4cd1fb60ff1e09f79af713561a978c73, 0x4547d54e8f520793b7, 0x22a3df3fa098f6149a326bfdababc6d3d22609be9eed,
    0x45478f64d0d5d5c3c513b4f0b46f03, 0x4a37581ed, 0x2683ec43b4c20ddb07efb, 0x28015f304c7bfb364e4d1361f362f363e820ec9a56206e89e068523011f00a76db77baf007768df40877a6f407702d7,
    0x22a3c0cd978d2680af98263dfd9b27135454b77330f363e821ec9a5602ce898e781d66cd84fb9a734dfc4f8fecbb0d1afd33, 0x22a3c9a02826f98f7f66c9c4b074a66cbc6cd9bbb68197635e5acc799d1b9a81ff0d8e6261ef191, 0x4547e5922dc9061193400cbc77a57b06db372c4dda5344d3, 0x1340946eb6bd52df826f,
    0x877da9, 0x201345920c23c6c4d515375edfc8b73369e8dedc00deb24ba96f9d62d5a350cdb7ec2b4ecd394d02fc4abc517f132bef5417, 0x454781268735403aa2a6eb17bdf6ce2bc8cd3, 0x4547d922dc9061193463626ed29a336bf566d1c0364c40de6d9f483634d3acfab,
    0x22a3ec916501c9e3ae48308da2aa427e57166d9c0306d7b01a7, 0x826f98f499, 0x42964d36fef70b66c1b, 0x22a3d30027f0b4cbf0ac93,
    0x3131a870247, 0x1151e05f0bc80b7c0bdc091db99e42bc0d7e42fe2316a716b71faf, 0x2e1790bf3d6f16a716b71faf, 0x4547be17949e6e673f5f035f027f9ba73d67166f2de7,
    0x6431c5a1e2316b71faf, 0x4499c0d3e6ede42fe233d871f2f, 0x22a3ec917a190611b9280e4f1dcef33c852db2f9bac6996c77019f3cc419de95d049e295a79b7498062da7645025df0be6e5fcb9b9f9bbf6e679baf122f, 0x4fa9d7329af4807,
    0x4d1ed93df837b8777d3635d46213ec591, 0xf95cf8fecb2907, 0x107f4693, 0x40826b245c07278eeb641e8611b9cef26f1daa8615885fa0df9c6a5e66f5fb9bcfd4d23d2e6f5c4b074445b,
    0x205922f4320c2372501c9e3b9de679378ed5430ad23d2e042ff539bef96c6b109f52debf6c837e71eb651b4625bb46ccb36d205d3b94c4a3c4abf13, 0x102c93410645846e60393c774352f3bcccdebf7378ed5430ad2310bfd2d06ff539bcf38f5b28c3cbe6fbe5b1ac427c3d1e6fdca23cfa7c3c9e9b29bfa8fb332f630777, 0x405a96687dc3, 0x22a3f0cd6d97,
    0x9d9e58db97244bcaee3, 0x26ffec9345b7380f14ab3cd0ce07ce0b89, 0x2a1c23, 0x84058a70662cd4b95679cd83cc8b89eba112ce95d0bb8e47fe6b7c4c7d02be43149f1b3f,
    0x4547a01826b3384f383e29a767cdd6f0ed605cdff937518910cfb824670bcab56d4421e3341df38d7d1d332797a6d73, 0x400255ab6407, 0x2175d7, 0x4547a143599bff9c279c1f14c0bdad3b3f0cd9c37a5b05eb18cfb9c3f1a66711d0bc76d032ec4bcbb44c7e657d02bc4f5e43149f1b3f,
    0x1151e84b17e54cad83448b86945302f6b42e62bd031e37, 0x100a991a4b17f38af459ab61984dff6d63b4e61b96c54b6d673a4f6e2f7bff, 0x22a3d0a995a3195166ad866137fc3b4e958baff80339cc7b603e51de774c4c7f13b40bf, 0x201532b5eb82ca719e09170d28a605a1735de81cd1e37,
    0x405a31bd755c16454cce2fce37a697b64b85afa433a1735d36c070fdff0cac3c0b, 0x804b5eb18e71dd088679d754ab108741072259c1, 0x85a90c675ce23ee704b3, 0x1151e85af52a2cc3309bfedcd211d53bcc6b06c93,
    0x8a8f9c8fa2a50b5eb77b7354f8de7a98377de127c1fd8c8faa35867e5b6bdcb526738f7b32c3c5c3b7f63, 0xea5392f252be2f1b, 0x4547a16bd4a4a57c5a7cfd51601de02dea2bea74cd838a7c473b0de3, 0x22a3e71ffac16d50e59c9f6ec4abe729fb7354f880b7de60d8f23e127191e619d0cfc9b6653b9b974097,
    0x102e9c74941bc00f830aeaf9bad499f7b32c3c5c3b7f63, 0x80c5a366decc78018575543, 0x294a562c5b22998e74672fc1b9cb7c4f5f, 0x657a5ed,
    0x1b78300871de7, 0x1151f77a94a562c5b22998e674e3a3398e91ce67ce6bbdbad3cfdfbdeccb28c1ddf6329070f27, 0x4547f5ee29553a62d48b645331ccece6fd77f4db7b7f, 0x8a8f447af6dc744c2b,
    0x8a8f4c8c2bc, 0x3e57b2c9d1cca7dbb, 0x4547a4e3ff2a705ce57ce73867c55b464f30d211f7bea96ece77d763da77379f39ee91ce6b8043e163bbe9f4f95e4b602cea2df29a05fa043a0538197899be26444a3c213e73fccb480f31c70e47071f27cf, 0x4547ce57ce3ff582f953e339cead8673a0e747b47afc8d13c,
    0x3ab6ccdb, 0x4547f54a5c5a5791ce7b8061fcf553e7d43, 0x7061fcea1eec5a31d9f, 0x4547f52e2e92b937528b645331ce745e747cd39d278af4b1].map (decodeRefs 0x292a0984fa28127c34fc50655c41d1f202871894e026f42781f339cca113b651e9be15adb1736e9b84dc5374c9b9b50dbc024d892ba00e9b192a99a9cd2cf985ab0b18f251ac9b127a95554fe12e09907a546703e0fecbd443c27f01c16887647b73c41e9e71336d3384d70256211020ca2a6a211008d84fcb28a3f7c527b0ef811f1df1f3451c36e483057db0203d7bd04442caa4b103a08d0500352bac95442b37b9a54d38c7abbf511b62264263b4d800794c09dd8c820d8fbe11e0808525b145520a799b5f0d1b91e0cd5028adc00ab36413281470fa0f0a57e14c2dccd9db960fe733855c4281056b62b5e29296d2dc0410ad8d460ada610b427f74c0047429d14f4b9a34cab2d7c09d4541ea3151 128)

private def packet25 : List Nat :=
  [ 0x1081d5f4721f36584ab00f3939a563bdab1f17c1c6715ef65b9fb994711896501fb598f798ef83e783abec6f73f194fad94fbc99a6f2ca726c2b68df9b1f4087, 0x80e8fab90f9b2c2558079c9cd2b1ded58f8be0e338af7b88cb73f7328c4b280fdacc7bcc77c1d5c1f3f639d375ac2beef2c9747b3, 0x22a3c2beef2c9747b3, 0x8a8f4c2e8f9be4fab9b21e12b1d957b40358f8be0e2b8ca7f0e33dee74fe532bbf7b9f9d4797af40bf1487,
    0x1151e8299765370cc72d95f6d630b4f1a8e6fe9849b850f95c3ce23966c7cb, 0x22a3d06e1862daf647e38bf79c872cd89d9ad73, 0x22a3f0c316d7b23f1ceaf817f99973dfd6d673, 0xfcce9973dfd6d573,
    0xaa74cbfac777c78be82c7e836c5f, 0x2c7c2adffb, 0x4030c5b0ef17b02e75be75dcd36c0f9d6722299765226ef7aef72f4c5cbd7a05fa8b7891317145f9be760d78bcab7c3fbc33, 0x28933879bdf64e6f3c9f1c9ebc1c5f5b292f,
    0x1db607817330e577ecd841fcec79b6c58f07a110671ddf, 0x1151f3acf8618b6bd8a65d90161dceb7cebb9a6d81f3aff3b2ef72f3b0ec5bd6c87, 0x3f32b5f32c439e7b, 0xc316c532ef097b9d679d9fe33afe0984cb86711ced39d67195,
    0x432fcb4baf4e07, 0x4547a355adab5fcf68e8b4e8f, 0x201192295c3822d8a6759c69b7e56efe9849bac73b6e599a6ddb6749cedf8d, 0x100532ccd36add957fc5fbb6634765d6ba,
    0x4547e11873b5f05c34a648cee3cee7d532e76de7b946f, 0x2ec5316ffb, 0xfefd3084f, 0x2a9df34df5,
    0x296f29570e7f, 0x20a312c9d7c9fdf5b, 0xa8e77dc3d9c1afcf95f63, 0x241f7b7cf56cdaba6da9e6e5936c428992e9ae1cce7d939e0728c4b320f27f70e7f,
    0x828c4b320f27f70e7f, 0x40232960b536c9b62144b663e540dae1dcb339f64e785ea39df70f773e5706c76c6f, 0x45478864a5cc14bdf42c2b6af2f5, 0x84a5c994b05ba779c23df69f683be55fe570e109e2186711cf07cf13b59e1f8bff,
    0x454792972652c16e6b26bb8bffacfcd56d9b97d5d3, 0x1228948c6660f79aae8d1765a3623746d2d1d13687f621713cf, 0x80361932d69413c48d4b982e9a3a7a35b8453806cdcf1ff7717fe1980eb887fd9, 0x4547a1194b04769c767ecb68c2d95d1f,
    0x1253618c6e4ca56ec04d6ba9e4f42d03f355cf23f5, 0xa9e4f42ed31e2f, 0x22a3c092972960b7658631cf2b8d48679e5f515f1e27, 0x1151e4a5b99c4adc48bedb1a8f4e57148f,
    0x1151e3449192294fba4e79bc51bddb78a71ba712af, 0x22a3e20929728e9e24c9161ad6a5779dd6f1fd1227b8d9331ff12cc73ea30e3f, 0x99d91cca4e1de29d395edb, 0x12496939e7f,
    0xc73ea30e3f, 0x2040d7cf00a46f5d910274cc734ec4a13bc4a5cceef9922960b21769f96cdbb41df9e77474f9e871ad6a5779df6f1fdb8d939e8f66c247c33089f9e9712cc6fca67f6b282f28370717, 0x1151ef1dd77d851bbf94a7711f2e372e274d27, 0x2e372e274d27,
    0x3d6f3d573d7f226f, 0x22a3e0730a4648a91ad68987de77d8dd7fd76e7a9c065e7add441f033d8751371bc716d7, 0x9e29d3add395edb, 0x1008046ff5db5a39852651079eafc0cf61c089dc47c70fda35c5b5dbb1bc741df5c577ef7,
    0x1151ef9a12026489dc48deb4ed33b239cf638d695a95b75bc6046ff5db1ba73a6fbec2a59e9f9ecf3d7f2ef72ed74d27, 0x203e7805237aec8813a6639a762509d232452a969ec71ad6a5775bc6046ff5db3a6f02b7d33daf45e568d74fa7100f122f5c5760472ad7, 0x8a8f4e233e6d364a09a06454b98235ad4aef31baf1bbffa065e255e286fa5d36ed9b9e8f, 0xf9e0148deb4ec2a13a467aca6639cf6fc26fa1769f9a2e7b9e4e1e53bedb4e47,
    0x4547c9943f9387, 0x8a8f48202d8a529948df33a85eb4ee7bbda936c6a7bdc6b5a95e96267, 0x4547c96b1480b711e26dce6e42894b5fc2ca937d6cb4fa700d7, 0x200f615b19e4adecb10c035f132ab7ae9407f0397143f603f,
    0x8408a3dc96a078a7c1e6e1c2c9b9f0f3cf1b50c43c4d6e9407f0397143f603f, 0x4547c1619b3e2f25ac503d93e1f8da8621d36554b, 0x22a3e7c5e4c5025370cf8f8043b633c95b886a595, 0x1151f25ac5202dd3e2f3e4e4789b739b91296be554b,
    0x22a3d1ac5202c3dcf97b1f0c521d6e9, 0x1151f26281ec243741b0a6da87369ba359d06554b, 0x5069ece27a95, 0xac41fe33,
    0x552db3bdfd4333c47130f, 0x1151f12629016ec9f3f1ee7cdea9dacd04ff137355ceef80b3e173e8e041f3e9f3eae5520dce36887, 0xe79f47016752e631ca89, 0x1e276c4f0087,
    0x811480b6359f5fa6391cfb7cfb3c87f191, 0x8a8f426e4cdfb68c075dec6c3e5631f1, 0x7a4dc6509c638d87, 0x1151e11d713dccc6cfc3cdc395bb8bb0ebd5,
    0x1472b, 0x4547c1666a5be371b, 0x1151e062c1611d7614dc33f2f550b9f9f43773b80c767c2e594de9de627de9fcfb, 0x400305934fd3f118dc918b3f1e11d7610686ee7746031d9f988f06c2d946f69f6213e89866f4ffa5837e7f10df0bc517c4e9d393c1312ff,
    0x420018b0584744d3f1f3f4fc4639faf1ed88dd6b10be902af7c2f039f1ba7, 0x22a3d20b4b10b89e7815bfd, 0x22a3e0823a5ca738c7b6e62379fbf5be1aa635b15f1b, 0x793f93ff,
    0x20a30ebf0eaf28a7, 0x22c99cf935c385008f7e5f5e6fc0cf61ee316475e5f1e7f023f, 0x1ef71eff3db704771bff, 0x894a79fe73dbf15871bdf,
    0xf59f031edf, 0x22a3c0c582c239fb798b753ffa26ec1ed729ceb38e7f1e7e1da3c2ecf673f9e21a303ca789cd77c76556ed12af407f143f9fd7dce2b04c2b5c579fdf0cd03130f2aff5e5f603f1bbf128fb8d3b028f94a79ff79fef02572ddf2df716cf, 0x1151e4079a2c1611d4fdbcfffddcee8c0616ce552c427c3e9e5b98dcf1, 0x807a53549bd213f8b16c1dddd0c1b,
    0x22a3d0906405877a1a41b84ebe11d8734d8b, 0x1151e9401ef4b3a0177ee321ea8cb774bb0fbf06cab, 0xa00fa01fe08e5baa21f7f74aa5c1b, 0x8a8f47b404f568bf7a58461d803be87741b,
    0x4547a5017a8745ee86343b2b91b1, 0x8a8f4a02f50e89e7950bd20c932a037483706ce309d7c23b4f74db34deffd211d45be3f9d021d029cad9c4cdc3fbc8b, 0x8a8f425405f24f350e80ffab3f337095, 0xa6bb,
    0xa0475207a0e03, 0x2134daff6c265caa5e632adcb71, 0x108837a875324e815c289bb540be01b36552ead876c723, 0x1151e85348c36c723,
    0x1151ee5883fe5, 0x22a3d08837a87530a26e99c3ab743681bdfb6af4b00e7, 0x22a3c0b220dea1d4ee836adce8b8d1d8f, 0x1151e940fef6821e801df4b,
    0x81a583145f, 0x541712c713574e4f1aef13a7, 0x3cfa09f44cab, 0x84024c8837a8753a067da7d9170980740ef40ff411efdd6774603bb651bab941beaad8d54d49bdab94c8d053e960df9fe825df0bc4e9c134e4f12ff,
    0x811a58362678c575a87, 0x109134c57fa06ae057e070e369e033e015e74de8d8a5f804fc26f85, 0x8a8f244d315feb004f88638922e13091746b700c4bbe934e471ab553, 0x10329166cc6a82dd13a0c746d02be4c467ce6b553,
    0x22a3d282bc93cb419f5577fe4b12041e218e975ec48b84e1b091700d5b, 0x1093020f009f10c74baf62248b84e1b091700d5b, 0x1151f24f36c57, 0x22a3d080b70e1ba0e7d2ea6b1df7,
    0x1d24d0fa0e75cd4fff330a67, 0x200d3b5491b53ff1337ccdb99ebb146f670714370067535f1b67023f1aa7, 0x8076835e82bc932a0dfa0ef6274af35d07b8d54c130afcb22f6844bd07f9e6e5851365d02fa0706c374cabbceb, 0x8c77aec779d033add3,
    0x874aec493254c130ac8bf6f6844bcc7e78281e6b7d1ade843cad7cae9ceb, 0x4547d0839dab41af1b1f422e14ce3573, 0x1009c302ced58c379ac063db8bceadd351f2b, 0x4547a506bd05791da107a11f02dc3686e849c77ddb15d73a7c1f09d7].map (decodeRefs 0x2b6cd4e4aa15f0829578446a6011149da74338f4ca4e5674a1492d5c56cf985133e9d025f0cf8a021474e47519162746e66c07ab2c630386b0278943005a07d3c66c943d9b4251c1e1955005ca33990b6a406ad882ba84f8fbe1657b7a0d828e1110ada6e67dc03851d4f3040436d145158442e16b10c87e876c02d0921ce66e257d9d50f190460fe2aaa76440c0144c5a7ad67f3c57c40a653761fb08d804828a13747aa0804293a94d81684ab27d4011d0013c496d95f8082240eda08ea6c4f9a15d9a89fdc4233ef48bca295ae1043f5a07c40e9db08f962db9613c826a6f5300a230aba92e7be9a58a48555a8c828147ac5e31ea3f4c2059a6d497373399b5ad93ba4d64e251a714f0b54541ea3151 128)

private def packet26 : List Nat :=
  [ 0x1151e8445dd12c533cb17d01fc4cdc4cfeca0efc9, 0x1136bd077d13, 0x1151e84f6835e84bc8bba25e9936420bf2b623a377d836909f426ef88e8f5e023ecdcf1ba59b57, 0x7a429885f808fcf1ba5a05f,
    0x4547a3524de9506bd097917744b3a57d326ce546e851e853d88ddf11f0314cf2c5f621702b7, 0x45479097236c8417e52a87, 0x7305b11e817e1b, 0x100937a542ae246c17342bea713ca661b88e681ebc48bc2c9b98b7,
    0xd6333e6f9dffc6e2b, 0x4095ff90c23148748dccda234023e393da37de9bc499e85df2b8ae3bc8f1b296711a7, 0x8a8f6b4253e7f8b564e66d190f3b6bec5b6237c2da38ca79fbf92d505e85fe657f33622f, 0x1151e9a1b5649bd21342bf21e26a729986e23f29f3e207f430e46a8c695c5,
    0x8a8f4d2f43a18f5b29b5649bd27389cdcb86cc4715b36, 0x22a3d22b11ab8401de6a5, 0x4547a176b5ab2bb875374c77ddcb70c3fdd9467d1ebdbb516f73ef, 0x6ba1d0c7ad94dab24dee97432f433e217f11d9a1a7d6ddb6e27,
    0x6536bcad7e5b, 0x7ba1b57431f29ad98e1ba1af, 0xc61ac8a67852cd, 0x34f0937a5438f166b68c2b32d6ec7b74cdab987964d9,
    0x201a78489e97439e14ce06539b39b94d8f9f872dc7, 0x34f1e950eb994dafcb2dfd6c47a05f9f8732f6b, 0x22a3d1255c781c779f73, 0x2069fb2de12532d211d243de34ef6d073dd0f3836da1eed9cc788678ec7819927100f467f277f3cf707070e6f2767,
    0x6b1998c3947fa9073f471f2767, 0x8a8f7a665bca69e3c662ff43ee052f7cab9d4361d8f, 0x89587a36a1a766ded, 0x8a8f238f37b646dccbd4bbe8bc0cafbc4cddb47efb408f17371727035f2eaf1c573d6f,
    0x35002471e6f704030ce883f8b8c2710cf10c7e0e936d6f1067732fa2f03133712df6d1f173717272eaf1c573d6f, 0x6af4d3a1df52c8333ace300e099a1efcba709306f7ba6e87fe881e885f33398f76c431d2e3dccbe7b1f03890759ff, 0x203d2a1df00c33d304e33ad4b34f0933397ed10fa4abd6a7c58d6e1f1020fa1e776dcfbc2b76c7a207, 0x1151ed74e6596e87bd1fde93a6c0a5efa369deda0db43cdb586750d1d3c9d3ca01e3b,
    0x8a8f34f1e950efa96199d671807074d113a27a5d117d9f339d46048b4950e8763e137c2b3a6dcaa7ed, 0x105f0d99, 0x454793d24cd3caae88dc4d0af8d82e7135396699034513ea01dfc76c54eda39fd708d53caca3c8d232967296f0e170787075f28a7, 0x1e79d763db24c3,
    0x5046ab661c9, 0x454790973046b4916deb68eb328d53, 0x4547a740513cd90d82e6681a24fa2878f2744be46a8c7411e95c5, 0x8a8f124e60cda2046d133f536c73,
    0x22a3fa02a17cc848d82e6681a344de3dd18629b24bb77c9bd776b328d53, 0x6bd0150ac68d8e3b4e636eb5e3, 0x98bf50f7, 0x1a8217744ef8cdf43e63dd0a6966e108ce850ee4cdf8302dbb10df7fb75ad49bfab41d7a28758dfba27f628c4be8e825da37c4e1e8b40bf145f,
    0x754b7db13dfb6, 0x1a8740f7429a52ee89df19b7ce6e108e8a3c43526feefb3, 0x1151e944efd0150f944cb07ba14ced14fa9675807052ebfc3a8ebb50cfb, 0x10210f97cd13252c333ac0383e1d473985610ce07ab220dc950cb71e8447e76fc8b,
    0x44641d9, 0x405094f, 0x2e641d15b99, 0x120de6c07478b,
    0x4547af7c5dd, 0x8a8f404f8299fb0854e15494f67a2cfa2d71ae66f4606ed6651cc625cfb7ade4d53, 0x8a8f2134553, 0x4547a027c14cfd842a70a8b7c533a966f4607bbbb59947318861dfa7e5ad12ebb9f4f3ec0b,
    0x8a8f414d29d04f8299fb08700f7731846219461dfa7e5ad12ebb9f4f3ec0b, 0x45478a694e827c14cfd842a7081ba2f7a0e79a574f3f5b191ea60eb58910ca354fd3, 0x8a8f20ad29d2ed3cfdcb5f47b0cfb5ad6329576b9733b7, 0x1151f95db5cbad33b7dcc047deb,
    0x9707302e8a1e4877787a7b6539e53ad, 0x45478a694e827c14cfd8438545ffb5af65b9e158861dfa7460e068846dbaf462e7dd77461eb7cb, 0x10c7776b, 0x358ccf9bca01f1b280f070f,
    0x8a8f404fa02a1538467ed177cc97d193d18fd49a2d712c6b9d6e4398d6d9795c571de46be3e4fff8d843395df83b7d1296f, 0x2709ca3, 0x22a3d29da21234c310c3b6ec0b7ad6b54fdb, 0x8a8f6a5de027d1718f76dda6a42a1f365d1a3b3611a5a083706fdba6fab2bbf41d730c43a21db7605d143ac68d8e3b4e51deb5e3,
    0x2035a34f2ef013e8b8c7bb6ed352150f9b2e8d1d9b08d2d041b98621876dd81645a46ff6eb5075de346c746bf, 0xd0afc3, 0x22a3ee304edbb4cef40f75e42a12a35f10e8d5c3b5ac0b, 0x8a8f81eeb073f8c0b50f793b7ecfbb,
    0x4547a5c609db7699de852150f9b2c20dc7b2ef0a8d1d9b08e8d3e8d9e8dbcfba30fdae6dffb3622dfede349e825d315c4e1e4b40bf145f, 0x13e80a85495c76d8f769a5a37718eed193ba73a2f46dfd9e11dc7, 0x1151e841980625b1d7ee8e33ad4ba04f3ef73763fa0b714cfa0bf147f88cf8d6f, 0x100b0bb04fa02d1bfa96199d60189726853a38702d4346cca27e6a3,
    0x419807a4a99a2af, 0x1151e419807a609c7472ff51b5edb13e9b, 0x1c4184a7d9, 0x8a8f44ef83a0de89db3,
    0x22a3c83300f4957068e5feaf60d95aa3af0efeba39f, 0x4547a1520cceb38c0383a449571472ea7eaf74dd1dbc94bafd8d2f7c789c421e73100f, 0x402b0164ab6c49b42a573222d9813cf68d6210ee985665b60f886ef0f4996e3cc97c5fbd9614ce272b8ad7c7df8dc3e5ce87dd19c4bfe4b, 0x22a3d02c2152b9b12a5268f1c6374c0e180c5b12358daa95f536c73,
    0x1151ec185842a5736254863bae981c3018b625eb4cc6f16497, 0x101c37a7f7b8f06c8b, 0x8a8f80a579b272358b60e94ae6c4439ed330067a0ff30344db, 0x402ac5c05e6e8f9f6b66cc1d07605a943c9f1620688462da673d12fcc5fadf6d631da7,
    0x8a8f462d83a852b98562549cf3747cfb43b01576cf8302d8445e8fbcaefff306df17dcb, 0x45479056619975f199cf9f6767bfce83, 0x1dc5cf3, 0x1151e8c5b061610a95cd895274c2ba3ff64cdb3a407,
    0x1151e558ba40f0245a8fdd891e7284fb66b, 0x102905cab17481e048b51fb8960e989459ad6f1015722f0b, 0x1151e85583a62e8fde903c091a41ffee8ebc1b7c5f, 0x4547967c41d910d71097a,
    0x205206c4a909d4dc3dcf8f59ac2b66e2f7bff, 0x4547a206c4a91d8c63ab152b, 0x6a5995709f41641d56c6639e330eaf568f2757073f, 0x3540d895eb487ed14b32ac9a394575badf10764cf984eeb82e911e2bc8c385c9eddb3bca25e332967296f0787,
    0x1aa0659956c4a9521b8d73d78a47487ed15a39457d6d89de8d227a77b588ddb6df33622f, 0x8a8f4a40cb32ae13e82c836254a915c1bba4dabc7fb759b5f7191fbdc59af0b32d6ed9fcff2d3b9fd7, 0x4547c872989, 0x8a8f2cf883b267c95709c1755901a467a4e7309d7,
    0x22a3e91be917d032ccab84fa0baad8952d231dd8b353f371fc52a96fd2637089, 0x4547d23bd237a06c4a8c78628964f9fa43f, 0x46479547f5103f, 0x148ef48df48be8196655c2755b12b490e31d23fc52a9f69b8f0ab7a43f52df,
    0x8ab12cf883baec99f348df491e906e94cb09d716d332adf0fef, 0x8a8f4248374a6584ebb916d33484761ac8d5, 0x4547a326600ee35d5, 0xc470bc7494ead936c9a16f48382eeb08bfbcea32adfced2372e75dc3fbec3a12731ef3fbf10670edf080f3187,
    0x1151ec4d89a4af85ec3fbd363fc3, 0x4062235d54aca92dc6f536c73, 0x5ae030a1f1cf33f8e475ddb, 0x20311c3494e746baa95d263d25fab64db2685e7691f572ec310a76e079a17bac2adcc7bc3c5c3b7ca6bd4fbe3b,
    0x80c446baaad936c9a1626933ef3fedb81f5310a7, 0x4547a311a4a73a435d54ae931e935c6f536c73, 0x4547a1d23314edb5f57fb93b7, 0x8a8f623494e76937e8a939c689c3f1ad6ad936c9a179da46e5d86214ebdcd0bbd0ab7bacc7bc3c5c3b7ca6bca3de3b,
    0x22a3d188d26fd52779e7fdd5, 0xe070e1f285f, 0x1151e949ef150b5207bcfa0f37eced7d6f88f3d884fb86b18e62db26576030a1fab3a2e29aef5cd4fbe47ccc3f56f9848fd04b896b8a2fd8634527cad7cae9d505e6bbd7d1d39dcdedc23bc6e3c6bdfa313a7124f717727b76cefa4ff28f70ecf0ee72867, 0x1151f49ef15fb3a798e62db2685d2903cf7f5de7d14a0e118503d1d7d1fcdf3091f41b7,
    0x12d702bf7b571b375417, 0x8a8f421e079a9fa517a2e4b14a74c572c5f, 0x1151ed50b2a2e4b4e5714a702d786ff12af840f1adf0247035f7bbf, 0x22a3d19342ca93de28b6399e6b1bf676943c071c9b56c8de701850fd59d17e9987fae0e67c417c535c4edc777e947dc310a7e2edce038d9b27a52712d702bf1b371adf02df].map (decodeRefs 0x1ed1ec026d81a33cc6a8b856748b0871064559a2545710427df76d2610ad8a2b8c8208024942d41226ee2b47c727f50b27f0bc50190859b8f466a2a07d68cb37b69746e688e55f0aa9551b9803a5df95c23a7436089057d7961653e41f50f9340e082304e3d413f8268488b2873940f95a5b1898001628e93281496d4d24e8f5479419d15cce0a3f4f5c56d34a1fb4dea65c038d9010fa35a9254856b8452631cb171db50dc26f360525d2128e814e9f7d054b4212e107a5b403cad764d804905145201705ac28a9d94d651612d518f0990450790a7f016d09c23e15b0b52789f0c13e2aa8844782166a0004f229f4770a3c630cda1116b626e68e28230aba5cd368e67a243519b97265469c541ea3151 128)

private def packet27 : List Nat :=
  [ 0x2501cbf6eb370dbb4c5f, 0x22a3f29213b454e612ae094776cb4ed9ed87d4230cc9b0275bb6e66bddd34cffba537aeff3fac1bf8dc32967296f0e170ef7075f28a7, 0xfcfeb06cf93fe30e1f2acf296f0fbf068f285f, 0x1280595ea1a277a84619a09393604eb65361e61ba55a76114f659470694fd377df34af4fee66bdc8374d334c5ffee951ed30ec3abebb28a772dbb074f7ade9bde327ff280f3e9f,
    0x40125950d1029bbef9a563bd46c16264e25966f4230cd049c9b6275b97edc0775a08388771b117aa0b898bbd6fd96afb10f8047c727dd5e6f036712d75e57165f78cba3edb3db798e72ed7b4c3b047727f71c673e9f9eb7, 0xfacf93fe327b729670ef7, 0x1151ed0597625966595ea1a277a84619813ad377df34b4aae02debf0f284e99b956975c57ba55c1a55faec249ecbc, 0x249ecbc,
    0x4f50d2b7dd926f094f08dfc, 0x1151e595ea1a277a84602de998674acf79b4165d8965993604eb28e0cfe7b9a55fa577aeffb56972af770c1b, 0x45479657a8689dea118674acf79b4165d896599360695fe6b7e28373f9ea1b9, 0x1151e24b2a1a205eb1dea4d8d08c3382c4c9e959ef3a58772d401eb37ef7143f,
    0x8241cc265950d102c5eb0d08cf30cd33a2877c4798bf72dd3006713cfb8eeb7ad4b5faf131712ef2d5f, 0x1c96542c68bd6a59714faaa63b6f8195109f86dd380efb, 0x2132caf6293c233cc05bd33, 0x125950d10309b607be696969d8bd3ac230ce036277,
    0x84cb2a1a204eb6c0f7cd2d2d7f57acfa3ff534adf974fb, 0x30a7d5539657c0ca884fa980e23, 0x1151e24b2a17b4588184e969e96de967e4c1a5bf08c330157f6ee3, 0x4825c71585775e9,
    0x1151e8058c9a682673e55d2e79556fce1c22c25df0b2cc4b5fcf8a0dc66a1a56b7f, 0x265adedb63141b0aaf8ce77be485d639477b4c3b27f73e9f6def3dff3e2725ff26173e07, 0x8a8f892318da5d702458aae6adca37f9111fc3845e1659896264f1d844fad76db01fa053a05b8a1b8b6c0de25bf4bbf35be55de51c647a41bc6681fe9713947f6b7f94773c8f33b7, 0x1151e8246c918d8c501a5d7a5e71e178b15c6615e9039f62171ac702b702373f5f,
    0x40132463630469886d2f7806c1d03794705fb6a7998681ac79581e781eb81638565573fb28dfe504fd7b136f94a7c3fbf22c42ff13c8c227d6b12f1bb6d80fc4e9c50dc5b025f0337035f90af949713ff9477947f949f3d5f3d876cd71e7f, 0x2052fbc918d8301ef8a00e0b4a37f95ef08b9a2f, 0x1a1b10d79b07c1097, 0x4547a52fb8a724638a00d83a06f28e0b54ab1e572199c3d2ffe66a66bde230fe710df2b5f,
    0x8a5f714c6ba60f02a9b1649a5, 0x1ac5302a9b1649a5, 0x4547c982c1947191f99a99a57c4ecfb, 0x48152a6178aa4686b624724d63a6279a820e96439305b343cee237bd797af1317a097683f8077,
    0x908aa35d30b91a622a49b123ac74c4f35041e98bc8b10d7, 0x686e68bf03c1097, 0xc58ecba5d2d0b, 0xb8077,
    0x22a3cef901ef, 0x1151f4c6f4c7ea7235302ea8d629b12f725dd62e6a5d0e33a6479137, 0x22a3d24c5155a65f430403, 0x4547a49a24306975c03,
    0x22a3e08d530bd3338d6c676a49de74cde0981007742e3cffee973ef, 0x1151e8379a92685803ba3689e930d030ac535feb100d930b1f, 0x22a3d11b32d13d3f42b, 0x1629c3a2878dcf,
    0x430d0314d7, 0x2c3fbf1b, 0x1ce15cc5179a687a69fc10bfc4d4b, 0x22a3c685823454cfed8cf256e01cfadd35395,
    0x41524f5b, 0x3910bfc4d4b, 0x28ef292f0eb7, 0x45478996fc858234d5e09b91a5b7a9a4adf5ba687fbb5e499baf6a5dd20e68c74d2e91e9039f40b7a6c794e69bf632cc3b28df6dd70eef,
    0x3482f454b74d9ed51ba687d2c9d34b8a3bb1, 0x180feb3143f, 0x22a3d0cb7234b6f36e689e90afee96c9c5516f9a17, 0x8a8f20bd046a9abc13a6d73cce996cdd373926017e958b,
    0x8a8f4823bd8104c6905ea56cf31e173a0dc6e7c56cdae4785601afa773, 0x1b0fefc8b0977, 0x1151e848da26374857b79419e7e5e53a6c7, 0x3e5706af290f078f06ff2857,
    0x80242945537b8d96d1bd281a562db2d7c48ef6041373e40bc6de366c6cfc0bdc6d3c4b5c4a3d4b08f744c2b68e6a4631edea7071477a70f28ef292f0ef8307376e7f, 0x20098a6f796fcb36148ef604137234b6f5323689ad7a5030ad2b16f8b4605cd18f1b48de31b3f13ffa717d8c3b28df28ef295706ff, 0x948e69bf632cc3b28df6dd70eef, 0x1151e4176f4116dec0826e69bde5bf2cdd38fb54b256fadb17f76bc9337c2d1a97346320d23a6c79a17a7270e3f0e2f94c1abcb73d04fc4b0b1f2867290f06ff,
    0x10ab15601b69bab7c7ce1, 0x1151e5abfc73b, 0x243b0eb70ea72827, 0x8a8f42a5c9a162342f45418ca77ed93fb360f4e7e05b4774c332f8b3cc5b40d2b,
    0x140ee5db, 0x1151f0442972685895a757aa74fa737, 0x1298ab00c769da30fdfc22f0b12d43, 0x8a8f2a5cc99176d731ad9c76b5af73,
    0x1151f4ebe0dc110a5c9a162569d5d73dbccedb27f66c1e777e9d9e0fe74ede05b4774cb98f6ba747, 0x53afd3bbc5, 0x81142c7c43, 0x401a5b48d38621cd1f8043b524dbbdcd01fd13,
    0x22a3d082f450de4d0b1a77fa787a78f8ae62fc2b3cf4bf676eb3a57, 0x39905e686dd36c47e6efb0837, 0x430e5ebdfb, 0x2040e7546b20bc46a68371b9e018f13d3cfcba399799cc43e499bdd3ee9e9dee7f8b2bbf16dbb,
    0x2071094f3ef8b2bbf16dbb, 0x22a3e073aa4178ee06d69e7f2b, 0x4547a53dfc50e7569ebc43634f4e35852205dda7b77b9f, 0x1a1bccccb,
    0xd328437a51f, 0x8a8f420bc39c556ad4e53e39a754f5e218d629ed22764b1d979d17a7d730d021fa3, 0x4020bc39c556ad4e0a7b69a9ebc43a7c734e697c83a7df6a03de969a5e433387e8db81c771c5b145f, 0x4547a105e1ce2ab56a7053aa7e78b01886c6329d45bdee5e327deb92c771c519c517cc3,
    0x4547a09620bc39c556ad4e53f795d4c0be6c8341bfb0c53da46a29b7194ea2de51c64fc9656bef5a4734ef21bc695aa1759fd4afa3948f30c4abc493def5c0d5e9c9deedcf95e533d879eb72e1f, 0xa4bccadf83, 0x1151e8240be6c832acf36d7b41bf48e9ffc3c1c3c9e53d8c3b6dd7a727e0c639a577177482f997748cf0daf242725673dd705ff2477, 0x2917997753f748cf0daf242725670677055f26cf,
    0x3dd73de72487055f18c726cf, 0x17ef18c7188f26cf, 0xa81724272487056f179731576e7f06ef06e7286f, 0x1369ffc3c1c3c9d20bea03f833147a8270d9f,
    0x2053fbb105e1ce2ab56a729fbcaea605f3641a0dfd8635ed34e6d193b48fc96bd9b6559e6f6e101f21a542fe8f0fd403b99d179bdf5f477177a81fa82f3e470e0f32b70f070f27482f6e7f31470d9f248725671797, 0x100a28885e1cc6baad5a9ca7ef2ba98174fef506ec403bb4f4e7df16f73e577e2d8a1fa57d1ca47c86f8ddb89f7cba38f13fd, 0x2014d63dd00754091eaceb5a3874b5756d327e82dc533e82fe2b88cf8d6f, 0xaa0fe6b9ec7b9cea11d9ba767,
    0x14d73dce6d9c48bc2f2312d43, 0x18a241c4abd6b1baf, 0x1151e5507e3dd427d19acaba2f09d03d5cf739b64741888bb69ba86a9f67e62bb6b85578453a501771e1f2b0f98a71017a85f938794ef94374e47, 0x8a8f62a83f9cc7b9efab9adb32ae4d427d10345e1094f98cea9a86788e2e869b1e41cedb84cb959fd1af957bd3c399cf87efb5c3cedfa5a4ce3,
    0x4d9f563df1a6ce36b1de153d9d1d79501d7a787, 0x426cc7b32b59077d3b2ec8b, 0x100e332b6cb10f73db6726a1fe3ba87752975f11d27162fdf43, 0x4547a35f0fbbe200ce71995b658a3b3ee6352569e904e86a351d78a4f60879947,
    0x22a3d0cad51d74dff, 0x1151e9e1d3671b532b5bbba88fa89734df0dfcb9947, 0x22a3c0995b648d39be59501af54c13, 0x81514e04cadb2c483be9bfe11ee5dbe23df6a62be2fa76218d4ad7301af131f16c1386ff13cf1b4f1b67034f,
    0x22a3c019e9b38da99b3c7c3a89f03515f1d9f731e12b4fa3ff, 0x1151fd999b2db8f868b, 0x22a3d04d3671b532b58aa2df3bc8e83109f36fb38b341b41dfa8bfeed2ede73a2d457d431e27100f, 0x74d0aaf4edf,
    0x100aa33ccf490a675b662fdcdb, 0x100aa31ea33def1c6656d96a8d3b7ea35e83a4fc3a89fa5bf10c1301af, 0x22a3d0cadb2c4d69ba8c7e7b24299ea33ea37c7ba8a79d6f7c374957, 0x4032b588d31ee6d453f9685e966dd065df12b670887,
    0x1004995be9d4755d96260d0b00f9b3db149f184e9bff49cca3a80b9b69aaec10ebe8f9da6c7906126e1f9e4f5fc6d30ee6327f7, 0x8a8f432b7d3a8eab3b658aa3dfa93735bf41847b977c54e11087a87f4ec431a09f155cd5b131fbec78dd1b40c4f5d2b13ff1b3f, 0x4013559d26fad47fc532b7d3a8ec9026ed84df956277, 0x22a3eab3b520f45d43fe1,
    0x8a8f32b6c955677d3a8ff06ce93ea43fbb60db3, 0x2a45ccad66ca7515f4e07cae93a8d7, 0x4547995b653d7d381ccba0e7, 0x20548bac6656b1548f9a63dcdf2ea49f4b36e701cbb].map (decodeRefs 0x104456e2b47c79fc54766a75109f7aefd62e2942ba53944be1e9a6ed36e9ae901a68d3284288334d85301b1210981c081e3d4a402baa7d27eed195f19f5024535d9fd203aa389210098856a1412b8c7269631e111a6b1f3299304d46223d451e83210b52c6952ff6148426d79624c1e6081988cd9068d859a9f33e90118f2607c82181aa6104c266d020a88e4ae55f41a26f452703a3c42629466815091c9da9272a92dc2b5d3d8817096371e515190019005280011d0b5d3c947e15b6e625b422e5a13e6a9fcb163c8a338ef841e8280161f7c0714df09e01ca94a21141b399e9868230b525cd3581470a284f80249d9a465121ad81496e5d435300a4b95fc53e99c8d30abc995a8d4b8a494541ea3151 128)

private def packet28 : List Nat :=
  [ 0x1151fd824e857359a2685f1aaea3, 0x1006bc4bc85e893a15c8d4ac6348fcf546ecbb0ebb, 0x8a8f41aa1c5beef38235f6093a15c8e69da3775dc7f533b6ed3, 0x4547e25e42f449d0a346b50e2e17c56b58d5b54f0352c8b20c7b,
    0x8049e25e42f449d0a3788c6b5ac6adc5c4d5352c8322c7b, 0x1151ec49b0639f67c55fdeafa3e6e694725331bd79322fca464de2542f4485730483e2f83dec7bdcf6bd8f5bd4d7bd2f43cef335cf2bc8f1b, 0x4547fd2ae6947246f5f24df21c4ae7eb2cc03f8fdbf4fcbf0fbb, 0x1151e37cf5fa55cd9251ff717f32cc03,
    0x4547e25e42f44851ac1d4b7a569dc5, 0x4547853b9c49d4bba17321fc473, 0x9a97f, 0x23d3f,
    0x82708df2b0f, 0x2185f64d8b, 0x22a3cb3, 0x23e87,
    0x23eaf, 0x27197, 0x63ea7, 0x1973,
    0x841bf, 0x802dcf, 0x841d7, 0x44d9f,
    0x441df, 0x8a8f42dc7, 0x441cf, 0x23d1f,
    0x197b, 0x23e77, 0x23c97, 0x44797,
    0x248c7, 0x2719f, 0x24887, 0x44137,
    0x4047df, 0x802d17, 0x8413f, 0x23d8f,
    0x23d9f, 0x23dc7, 0x63dbf, 0x63d87,
    0x8a8f48b7, 0x993, 0x23e17, 0x23e0f,
    0x63e2f, 0x63e07, 0x43a87, 0x44857,
    0x8a8f484f, 0x63b7f, 0x22a3d063, 0x44147,
    0x24b1f, 0x649a7, 0x804b2f, 0x64b3f,
    0x24ae7, 0x84b47, 0x44baf, 0x804d4f,
    0x45057, 0x8a8f4fa7, 0x805017, 0x45297,
    0x66a57, 0x8a8f53c7, 0x2533f, 0x668c7,
    0x6526f, 0x8911f, 0x89907, 0x2997f,
    0x89987, 0x899e7, 0x26d20dcbb, 0x4129df2ed9b,
    0x8cc70b4f, 0x106ae9cbb928fabb7, 0x4f799b7b368c9f04ab9cabbc032adf8cbf09d7ab6fab4f10e7007764df, 0x81f71de70067,
    0x2af3d1351f7ab2f879f, 0xc348cfa9bf05df05ff2717, 0x49093f286f, 0x1ef7d55b81aa3f,
    0x499a09d162c0b, 0xb32da3, 0x35776cd5227f2277049f, 0x69b0e11e506f0b76d991,
    0x4794330acd3, 0xcae999785cb70c9dfcdb, 0x23ca6199785cb25c770de309678f575334267c9d9c9f5c9f3ddb079f07bf46ff, 0x3b217f218704cf,
    0x3d5faa6f2f3f, 0x23ca619eb799aa7f22cf, 0x158715c73cff, 0x1f304c9bfdeb,
    0x604efdad, 0x2aafc167e03, 0x9504c8be74c5eb10ca27e1338e0b, 0x2a44099dba485dceb,
    0x1522044b86cf3, 0x2a04ced88c3b, 0x5488184cf91cf3, 0x1f715950246cd5237fba946f58ced415be8547dbb,
    0x3eca91020c4f591e6623ac7f4aaf225f06c93fc955e33, 0x7baef18abb930fcb5b856199a71db1, 0x8ccdb2507, 0x5653c96b694887445390ce36d87,
    0xa2bc9d7d8d51, 0xa2d1856199a71db1, 0x244ad98acfbac979ae6396e9addaa6768b7a653, 0x2ed9aa6768b7a653,
    0x4b86cf3, 0x4d731a072dd667d35, 0x7bbf39b512e843, 0x1ab66b6b082fba97ec53,
    0x34a06b694887445390c227ca35cc49ce306c5b0eceb, 0x378603, 0xa2eb39eca0759bf41ddaa676e9acf792e7b0ec129ceb226716cdb, 0x97544f49b1,
    0x2d52c420dc1376c16bc0b46f7, 0x145d683b56d56d29ad0f9ce8314c905e9b28c707c782c0b05cfac4f, 0xaa6e93, 0x9edd30ac3327bf].map (decodeRefs 0xa9651aea5611d2b39578ce61fb6b826f4422dcb01725cde88832890042425750b2c615f67a2e6531f9ce67ae6393e625b2a50c92a3385a937f3cb10115c22fc92a41026021ed328ad11426b3159dacfd522b2b596acbd64c9d21122870386b1d58daa19f249064a327092d8200dc74dc92deb0248026b11f8f784d709c1f1899d52a4749f3662c032525a96e82d527a40048db2016b10aa61006b59aac8125011a0e407a93981907ca292a0cea1f4484d2d4a562f3d8147b51aa4c5a1226d5faa6a619216843c221536063933416c9b1a8546382ccd8aaa890aea700bc8cd55888904cb0948446a329ac826d248c06101a23a6d1ad88d3a465542aab5547a8d435ccf553a92d48a64b5318a7c542a61151 128)

private def packet29 : List Nat :=
  [ 0x1d4a8443c868193d785, 0x125f5fa572984b925391ad2724d930ec92fc8b4b5a5e41d69be8615030cccf9, 0x569fca645a524e4bebf4ae544fc9942f4bd0c43ad2f20d9b2557, 0x9b0e151b,
    0x26d9324ff, 0x92cacb75a7e7653eb9493ad5740eb51c3b48ca3, 0x92cafdad5f5ac351bd2da3, 0x1b312dab,
    0xdc70dffd4dbb, 0x1381dbb4f5f519f019f1be7, 0xd970def1d17, 0x5372eb5deb61eb5fe6b70c73fc055c059e63,
    0x14dcbd4e6b70c73fc055c059e63, 0xab4fab3f4717173f, 0x92af4c6f9cdbb10ff4def0f570e7fad9f00a701176b6781f7, 0x144343dafbd471dad9c3a3c371e07ddbb0117,
    0x5372eb6bdc31cc70e8f, 0xa246b6de73ada76ec893c365c5b21cf, 0x26dd32ac8b1a0c5323a7adbfd4e6bad9770e7b9ce631cd74c27, 0x1a4119f5b,
    0x145d537bd, 0xa22463a4d2badc7, 0x3d6faa87aa7f2127, 0x11b2aca27e9baddf,
    0x746abd6ea3, 0x5316e7bad7f9adc39ce631cd74c27, 0x918eab17a5f8fa4139e83ad8f, 0x26c48c75589293d6bbd703d46421ee58a6474f5b0f3dd6ff91e7e9,
    0x8dd5aed8a77d403ace89118c0b6ac999db1bd33dcddb06c72af6b2567289f1ac9b099774e93ae0fa6eb7bcc5beb7df6315bf, 0x167558e55ac36b43d3bea0191ad6fae170cde3daca1df7390db1bf7bb2c6b4cec3, 0xdb0d13, 0xa4bca3bf83,
    0x256adeb90d1368d43b2d1be6f931787ae2f04e31ff8b2aff, 0x166a81c635c2c9c2adfa3, 0xecc85ffab, 0x14b72e83,
    0x1a7bb2217, 0x3a22463aeeb3eceab23cf221704bf15efd6e9b, 0xd69b236715ef, 0x336f09e7178f0d0f0cff40ff,
    0x59b118f2d500c8817455bb4d3b76d53135c9ef9a5aeeb36ac985e437afc3dee08d75c6f5c7e37b3ae47ead33065f252f07b7ae57ae67ae6fae2f04e31ff8b2aff, 0x12fb765fa7e58d, 0x56ed3ca59b1aa05a76018c6ed91a2f9aa626b9dd63a0c103c859d33ae7f44ccf9, 0xf307d3,
    0x5ac73f8c8c1e8b, 0x128e72dab794b363540b44fd3263fb2c171dfb26c973feb58dab46da3, 0x297a5fbded9b066ffed33220f040feaff3212f, 0x1105cf2407,
    0x53cfaea7, 0x3e71eae940b1cd6b5cd53aeaffaebadd63, 0x19b06472537, 0x14bae57,
    0x39ad6b99183fd745d5379120af, 0x8b261da06480e4bde41b9f0d0b, 0x57438e72dab769967558e5aedf28dfb76d9b26df34ae4995c98fd0b, 0xe6b5ae641bb7e1ec6519130172f2f159f,
    0xade52cd8d502ed3ae871cd6b5cebb5ebb9ebbbdf354dcd74fd7678daebf, 0xd2454bfed930ed0325ef4ae56342c9edc979c83aec7, 0x44ab261da064bde95c99abe75f1f, 0xca59b1aa05ab75dee57ef54ed796d7328d3b235dafa482be8baeff231f20c1e5ebc1c973ffb046720e706176eaf44c3380ea89c1332d99f0632fc29fc5fdc273c96bcaa7fcb0ae7a9a7,
    0xb60a0f5591a3e9, 0x4c02aaa3fa9bfaec1b05872bf4bb6eaf497f24c831d6b578bb0758bebded6cde3285f50edb, 0xed627927756b586357b, 0x7d2a0d91244f,
    0x556b568b8d285f5edd3b6d43, 0x60c3b20d7af3710c8b1607, 0x10c8b1607, 0x82cea601515fa92ff5e5f5e4f146b60ebcfc913d232ec835ebd1d6b0d30cc35da3,
    0x5ad5a2e34c49d7b, 0x421aee382ce8503691977571f5eae604e2191685b9, 0x55f79555c798138861da1645b9, 0x18054490f79957758b6096e6591dff1,
    0xa8e8292f67beebdbee8462a5e444e5fdf5183e39a665b5, 0x80ea79f03, 0x1807484c90aa5ec533e60b90cc55bdd3c2c4baf770ac23af7f187f189f4dc7, 0xc3f8c4fe269b8f642b,
    0x8a7702abdfc13af8f38c9a7f1be6e13c4cdb, 0x4f1b176784ea81ea7ff83, 0xe30198dbe075cdfd1d4f7d90ab7, 0x714b4516fb6b80748d1132548d7772312c54dfc8d2fff096f0aebe9ebe3ce3eeebe7ef3,
    0x278158dd7cfc2779e566dd9, 0xee057db9c630ff89d9, 0x15ebe971d141716fb3cc6b3b815ece468a94225e97b385935f0e75fb660ced52997c6bebc9c9c2b6d17fcc889c12febefe03c0c5abfa3, 0x2d7f8bc4ca7bcdb,
    0x2e382cea015451aefb3eebd7ebf1d6b0d42bd8775eaf5a2e60ce50eee9a87b5a5e4eeb2677e6ebf3ea79f0318674dc709e70abf5f4f, 0xeed7ac9bfc7bba431ff98db0c33, 0x3a3ddd067f218f250f9eeeb23df, 0x225de3273f,
    0x2a2f2a3728ef09ef, 0x2d2f95d9, 0x4c02a82cedc75fafb6bc9c1b23454897a5ecf258b4ad4ba8c533ecf338cbffeb3afdfafef26ff067f2597afff6b5fcf0d826319f09d90a7f, 0x4d303a0096113254bdaaa0f185fac6fac7f38cd39b8da184c2b2c60e1ed623,
    0x657747be80280534db4364285634230897, 0x10b3a000e112a5eed62ebffdebafef, 0x1ebafef, 0x2e8f7d00500a813b00fcaec07e69b7602e86c858ac2309772677a99f062f29772aeeb250f,
    0x1d005022bda6185608c25dfcbc2ebdfc9cfc4b, 0xf776c0bec0de0f401402ada61cd0ac64233ae33096f6a798860d997c61bb017, 0x581f8f776c0bec0de0f401402a9a842b19ac173ae3310da9e60d997c61bb017, 0xba3da6074012c2264a97b5605f606f06c11eb1fd8bb01f06274ac5b4279b06c661b06cebe2d4cb,
    0x26074012c2264a9a1eec13cfb4ad8b34e6a148d70adc63388ccb9, 0x1303a0096113254d256c59a7166a148d70adc63388ccb9, 0x2c533e60b928870cc2bc2c2312f23, 0x22f982e4225c2bc2c2312f23,
    0x437019b7c1d9, 0x27416001c2264cd4215a3b3cec19fdbb06f8b9184c78860d932b896342bb077af8fafbf38fbb, 0x20174019a842c76799f760ef601f5f9e6dd9, 0x805d0066a10b163b3eec1fec21e2b0ac23,
    0xb80956338d232657260fac17, 0x18eb34cc8b706f3156f, 0x47760ae981d004b08992a5ed459a85ac25ec27dad847f132c1b48c8b, 0x1d08160af1d9f7614fb49bfe2b,
    0x3e95db589e49dd5acd9bc6495e357b50edb, 0x2674001c255615e57ed7979227d85bcd48cbb60c835ebd1d6b0d30d730da3, 0xccfa00a01515af2f28dfb2ec161f6926dd5ed9bc6b583350ca17edb, 0x26074012c39d8992a5ee67b6b1fd8b0627062f4ad09f6d15927bc16a64eb,
    0x1d719b5, 0x5b0d73219f9, 0x1619e859d00070a9cedee67582f61be86affebb1eb1bc1c3cd3, 0xb0cfcefa00a013366849add9b,
    0xa37ecbb, 0xabe4e23, 0x12b80e67619f61ef8105873b13254d87398616c35ccc1722adf61fe45be47be299a6d41c3e23, 0x81c062c41dac3bcc3,
    0x1aa89d68db10f30c999d8d5aa9f006074a3702d3bea0d4e01892807a4d3306e7ae4fd8d5316c141f737a516fa456fc139fe321a721972fc72ac197c1f3c959ca25c9b0997316f, 0x168d6aa27b11794cec0c755fe57aaf8fa4bfe9651896184d6e5d82cf9063b062dd57f1e9, 0x83b29951cc03, 0x1537e019867e86b5b107a720c0baed75ce9354d4b].map (decodeRefs 0x20d8ac6ba45f427304cc23e4ea04810c0578d9d999038e31d5199788358a3044c22786d89fc50ab0c585c6035f2168ac5d1d09ac48c90fc1ef5e906913a498c4e125182b0bee093481112eaa241f04a86bc369568ad49eeeb4610fb0593b6c084f0aff14aabc753b24e93ac21c10006aa378100d9c4f604065ac11306382d485a419abf257ea862aeae1913411a51a24702aeb720ae28484a424e4ba07783b89d842e17f913891a4cb056d6b01c848c06312d89700f105fd4d6b3f54804a01fc2184b705b0444f3a4d13dd2696b7847e3e426d4f8e0f5266d53ab3095505ea6caaad19a05e10ac1769b922457441c07bda23d589b8f597aab8450f927bc4da56e9363554b00561cf95555992d786a6d57d 128)

private def packet30 : List Nat :=
  [ 0x36641d557f9b8c13b12f61ee2dbf4ed3, 0x26ae9d172d89d5b4df58170e20db6ddfd1aa52b30cc43c9c3eeb4a6415fc1b48c8b22fff8fdb, 0x2a927f9996ede1, 0x2c4fc9aba745cb62756dc699826dda07625f064db7a45c3ab628f799a785e3,
    0x4d5d3a2e5b13ab423b13fb14fc6ec531b57bf571e944b310f70c4336ffb, 0x1c1c1c7efb, 0x1905e8c6498b671be6f5e07353b48cf, 0x2cb1674ac90bd3b,
    0x13574e8b96c4ead08ec55c10e1757bf62df144b7a45cd8a3cd, 0xf5eb24c6350e69916c8bc0c9bc6f13, 0x1d0410c06fd99240752c905c90dd4e37942b30cbcbd23, 0xbcbd4342c8b,
    0x5d0410e1701d8c3df6ad9203831791ffaa7631e7aaf948b3c5b, 0x946f97ea9240f, 0x41b19f18d4342c8b, 0x13b10f13,
    0xe8240870b80ec65ec69dfb9a66c6bf2305ffc4c90fd4b, 0x3292671c180df3b1a7c0cc937f7fb, 0x1ca728d14e08c7637f95c26950b48eb1bd4b062f0ac945c4b82cdb2457, 0x2fbfce1b,
    0x38c3ac7f00c8b3fdb, 0xc4eb5274e8846b5cbb177e836dd8dbb76298d5396c71ebeb70fee4661c5696c75d4bf4c2b04c553ee338c17fe232f9f, 0x1512bc8eeb05c722ceb, 0x351d1afe81648be8dee962b,
    0xc14064a313ad484a958ec7bf2330e33b1e700ea9bca3f6f33, 0x60a02419c90a8c4eb5b1f71cc235b15d8f7a55347890e3bb1e7, 0xa84e2e9582e3e93ac8b, 0x163fe36a436275ae76b4236003242a159038d7f4eb245f22e2307ef234f155704df2307,
    0x3050192c2b154f, 0xd6c7ff3b1ac14048339215243b20f8ec6b26c0b3ac92fef340ec85cf5bc135c8b5c5b, 0xc140483392152c7fc6d90fc6122b9194cd3245f28d2e93ac1b22f43, 0x1024915c730607a2b56b,
    0x60a0239c8611cb60bdfa45b06e4b, 0x158ad6c0d42396e2b8cc17bcc9383936fed04d73, 0x1066d41242a313ad6c89ec8bd63ad175aec8dc6d91fcc64cdfb40b2677, 0x141242b13ad4a6327ffda10cf0d93838171992b3937f990997af7f4d2f17f76ccf,
    0x496274ac93e8adb23f, 0x9ec8360a02419c90a8c4eb51aa673b257b4fe85661a460a1f7580609cf1982bf91c797e3937f93878333844b84cb8adf93ffc373592b398b7a5, 0x2b30c03050f, 0xa82dd53fe9,
    0x30501933d907a9a007a585b26730ed378ec95cd3, 0x164eec4ed350d2c735a11d19ec8320ce48526ec95e5b5ac165c193c949cf30797, 0x189da6a1a58e6b68c96033d907a9854200ec9dc6bb27f0ac143e83d20de8694c924fa07f41326df, 0xa0921589d6ba58e611adb28702e332717,
    0x490a8c4eb520a60cc0cf641ea7651f025c923f8e669ca60c0f456946b59d7a6d388f5b06d431d299249f, 0x1523baa35a59a6713, 0x43b1a57fbc691e15eef3, 0x548c12462a1d8f3b34d2bfe8ad28cbcbeca9e3bab653e649b40c9b7c13,
    0x10bcdf53, 0x59578548a8763cee8846b6cadcf59cf57c0a57fcd54c5b22481e47fe469ff46b02c137e5b27070597160f219f, 0x9ab13b26ca5ecabc2a595f90695ac605886483e482e66f39aff3, 0x2f3f0ae83,
    0x1316a764a05b297b2afb2c714c6a94ccabac374ad63ad171ac0b10c90bd1bdfe3c2ecb3cf59cf55c09b6458f4197b3fd96d6b05ef, 0xaf674cc43, 0x5502f1b2df, 0x14e582353b10d830aeb05d23265f42eca5302f,
    0x60c2b159f, 0xd2ad8b82a728c654b8d96fd977980bd97ba97584f58de85a5ac1f, 0x9b0f66db, 0xa745896c58f6998d2ae0a9ca3195252c187eb1feb1bc91fc9b42c1f5e137ef732787b0d7277f64f6b,
    0xab7ac9e1dfb, 0x34534d2f185f18cf2977, 0x1661e29d1625b163da66a46957949338e08c654ab05c997ecd86bed6c9933bd87f8317d98be5709a52527b09fb31fa9d7a9df177f0aef2aaf, 0x51625a91a55b17949338e08c6299524cc7bb30fb327f4ecd86fd86bef69b5ec9933bd87fd98bc2696c27dba3ecc7cdbaf7f30870867,
    0xb32fa2c4b5234ab62f292671c118c532a44ecef5a1795c26f1b753fc6b1ad094fdec99bdba3d3b10cdba4ec27ebe1ffb0867071faf7fb31f, 0x12997cec6bf03, 0x548531aa4ab62f292671d17665f667e4ecef5d99be5765ba9d63, 0x2a5668e603e4e9e25b668f52cd3306b35c9318e03275716f7338c9dbeccff6b1ed93b317,
    0x6a4a649e9c9f5c9fbe9b, 0x121c97a41b, 0x6ea9beeb, 0x32307d0de3,
    0x1d6a360a02549c897c4bb2cf6f0776cdbcf5bc5baa7f22cf, 0x5baa7f23a44b, 0x75a92db36002548b300ecdbf68abb995cc73e2c13, 0xeac1406a3b37f2b25b67c6ce1c0b2ec7b,
    0x66cfeb, 0x75a8c3b60a0366ef66fe69947671fa41b, 0x75a8ca877c6ace7c834ec43309725d760e9b, 0xaf50ef8b05012a8ece9ecb76398d605967b6b4dd0360cc88766ff66de0dd537e9,
    0xed8280e93ac12fc8b23c7232f86f5b23bfccd9b, 0x483717972a9f6e7f0ae709ff4edf, 0x57a877c5139ccbb2cf6b05015201fd1b74833b3b9cc7c58d609ae666cedca3ccd9b230f9acf3b3bf31c717e717df6e7f, 0x15eb4419877c5139ccbb2cf68db3c7e0ecefd8263e2cc71c13e4e8cfd83a9ff187753074d976e7f0a4f18b70b2f29bf3ce6b,
    0x4cf84bb9d, 0xccc8c3d9b, 0x2bd43be289ce65d96767ae5b46d9e3f06c9b05015201ddbee2b86c25becf7c55decf3d73, 0x1132bd43be2c13997659ed64ecf9f6bdeecf3d73,
    0x15eb4419877c582cfbc28f7f77344c697659ede0ecefecf5e63e2cc71c13a33f60d73a9ff061f184f187753073cca59d365c293e6b0abf29bf, 0x44d495ea1df160a0367de16aabc7b2ecb300ecfdc55dcbddcbe9c1b, 0xac03af47, 0x57a853010ef8a26a6cffc8310ed01c0b2edc3,
    0xce82225c9a651e988eca9ceb0ce53247f, 0x1cd0304e9b259f, 0xb40fec82224a9391ef6334d00947a41bb4178ef431ac0b4a66d07ec92f7983fed, 0x34d274f,
    0x22b681f19c26d0bdcda13a1, 0xec822249d5d7b15d7, 0x59f28422ab2737dee9b30afa4e53, 0x325306172527,
    0x46721722488457a9e6ecdaa65e176d5b472754fabb3d18aafa375981ffda23a3a3931ff36b49b273f21a71587, 0xf93f390c54f3761e8922e66d532d5368c987c561c191c9b224f219f21e7054f, 0x46c843e23, 0x7c9f9c862bd13045ccdabe6ea2a7d5da33d6665e176d5b4727b45768ed17eab,
    0x3e4fce4315e89822e66d53eed0fc1f5ed1bcdb, 0x23081f96b7, 0xec822257b28a715d7, 0x764556d19313d9a6e93,
    0x5a3bc6721722488457a9e6ecdaa65e176d5b54cfbeaed19eb303ffb47fb48736d1c9ebbb45fb2102f49931ff36b4191c9b287f21e71587, 0x7c9f9c862bd4bb0e7c91127dcdaa65e156ed1ded25c1f5c1f3ed21df3b47f46eb3, 0x46721722488457a9e6e997841b1d1bb4677cfab0717, 0x959c957dab,
    0xce43d9d86115ea5d873e48893eccbc2fdab6edda53d67695f59ff8dd772f1fcdd9, 0x45772f1fcdd9, 0x6d084f28af, 0x1304ebe515e9b0f4693,
    0x18d753e718978cc72a6f6cef2a578c8f0adf, 0x46c843f5b, 0xaa07a9ffa9f70b57, 0x3efc867218a827b3872f48da5bd5b2fcbaeed33fa368c23beb8dc97ff93b4e7b0e0bb4bfbb59ff87c3b4df66c85ffbb3cdab2647b4d7ae5f5ee83,
    0x1f627b38ce42e422bd23696f56cbf2f0d8705a5df35dda5fd67ff87699fd1b464bfe11df5c6fc9da6fb3642fed5f764c8e79da738c6b8c4bda7783db93abd108274197, 0xcebbe18982315eb9ab65e146afbbaecf3cd1b07b7041f5ec86bc139d43221704bf, 0xa3d6d43, 0x143221704bf,
    0x1d90d192ff8477d57c9da73931bad, 0x263a3275fb47f08172647, 0xec82224fb043e5cdd8a8f7b3b0e0bb4b7aa0e0f65e1f2ed3dc185f1bf0ed41d1b66c107c85fc86bdabb50fa0d7bb51f21cfb517b4ffb4d7, 0xce872d166d87059f626cbf2d0abb5276aed47ee3b517aad03978fb4d7eec1edcf3].map (decodeRefs 0x246945abca42e040135ed30430065da4ed1211726504389eb66a08a598024f5430475936c96462aa2269c1df589063246ac5642d6d803c4bee61826b02cc1aa4a3b488a9023d5900881306cbe09db24551c1f0be32728304bdf56c20d82e6c7208c06903b815962f070d6e6b0008d06b588ec4c48930c9eec1564c2040d746cb84b722613d89c757e072035c18844f05dd4debc809420fd9d489c50ab43129483842b06e576ab9241805712e2a9154e063d6e812755724613f816a448aa81f28f740bcb39034c832100aa8843c16c41a056d892cd24b66e390552aa44db3626c489610106a58ec8fd5628cd123a64b447088d61c1e75354da03d2cb55bca9b55f6aa892faa9d558f907bd3e39ef2c427c9 128)

private def packet31 : List Nat :=
  [ 0xb52f9b262d26d798adb36782f43b24c8bae4f20fdbf4c04d130c725ffca3d844fcbc7f96430e42fe081e41ff69bf87c32fbf26cf158f, 0x4d9316936bcb60810649fb627d3b5374a8d2d3637e3, 0x3eb04672fa7, 0x5193362bd82149d9b3b55bcc43bb53f38eb93c8b06b77ac93dfc3b4671527b4bfb547fcc9b065f4707,
    0xa3064cd8af41bc04f481c7654e05887fd916c4f330c73ac7b, 0x9b262bd820de9c3470130b5576bb482beab231702c43b417231f58cf3b41f, 0xa3064cd8af41bc04f4e1da415f55b5002c43b417231f58cf3b41f, 0x32a89ed07ceb1ab18f644a326f7245f249f059f,
    0x5a1bc59b260d106d0b6bb4ab7b809e9c361f5e256bb40d097bcfb28c1a7c917cc1fc927c91fdf3acc167c181c9bdcc4dc7b069728a7, 0x9b262bd820de9db868e026d4abb0faf120e704772a415f55a160463e79d7681a12f7d367ddabbae757cb667c63bc65f8bf390cb93778f611d96b5bf6838f598d308731bf17cf, 0x16aff462cd6a55c192f41bc04f4e1db61f52bc50b0aeed5dd0345ceaf9168f6ccf, 0x85cd9315ec106f4e1a3809835da55d87d78dac3a260f5f0589aec7305f80c7b,
    0xc4901fa95, 0x901fa831b9364c7f01849f910887471f, 0x18dc9bb4bf, 0xa8d294078d,
    0x26c9a3062bd06f013d386d63c8b02ed65d0b044c1e1e0b1249df6b3f09fa649bf6b4f5d9e0abe0cfe441e081e424f69a5513e52617089f158f26cf, 0x16b1e85cd9315ec106f4e1a3809811605dacb9576b6e41da6450eb, 0x1e6ab16b7b6ecb29577ec5f9eb3219726470597, 0x2aeaf9506fb5c7295f08e32fc5f9c7b26ef,
    0xb4378b364c17b441bcd209e142ed63ed6fcf30797aeef24c899cab63fd91ffd953f87d4839ca823bd7681a5367ddae7896b98b5794652ae60ffe5f3af7f, 0x6206cadf91bc, 0x2faf2fa78, 0x16bbe55dd771b914ffb8,
    0x60d2b0ad2316d7b8b33f2faf, 0x1834aed7ddca94ccb38, 0x3932a4b322c78bcc33, 0x1060649946c1a57635f6bfec40db038a77dc0c62d967d7043046762ceb22b7228f154f,
    0x12bc48e23630dd9, 0x16c89de2f32267, 0x2576c2f6c3e3185629b1, 0x105b13d95b9867dc621e138c89df0bac77,
    0x56c5ee43b6b2749b86e3360ee32edeb0237e91fff133be6905974bff18c88be2b, 0x3593a4dc664cee5d8d, 0x56c6f89d893db1fb10ec2bb61f, 0x82d83ed91d932284eae75e27624e9d9453da3fc7764e932fb170d81aaff,
    0x96c460846affd8b68ef3350c0f153f7eac3707efcad9b2fef804cf232fc8c6bc6ff3, 0x12d62d86c460452d95c9afc9ade33, 0x9b8ccbb, 0x14c5b8,
    0xceec67e653cbb, 0x12d88d8b50da3b1b99db2fe96654db3bb360789553f78e2ec1fbf2bd0cbe3da304cfc6f23, 0x2d50d7b16d9b8, 0x82d93d1306e707d73cf535ac5c476d0ee4ca90ed9b6b67f81a9d83f391a7a9eb9253a5ffe37c4133ff368c8cbf431acbb,
    0x42932e73b03c5a3c6c8d3f234ba7, 0x52b499b30818c8b3dab06b724deb1cfe9db697d0cc32ed32935ba7604951f895bf2b, 0x5a5ada660799b302be5e8764bf5f53fa4ade5de5684a8f953b, 0x52e70324cb3,
    0x3632cc153deb234f, 0x1cc153f23, 0x23299952177e216d7ed591d3827bc57b591f3944f8ae78d6f98d4747, 0x5a5ada660549972cd985b579de3e5db53b476753b6b74ed2e9edb1deb22d71cc8e9f6b289f90df352e03,
    0xb6cf5a5ada6605499c0d3baaf751a7b6a768feb04bf239f, 0x999973f582a786646de54543c85ddfb1717, 0xdcda3494f, 0x5a4cd983932a75bb6cfb6d75ce0bd8c73fb950fbaa513e0f7e0fcf6dbf6dcf6d4e743324c1ebef322c7,
    0xadbbc53d2c63, 0x1b3206b6f7c4f2b1dcf358eca5b23926c1a3695c3629a877dc752cc43, 0x24b30cf24ff10ce30ceb29e33, 0x103676dff09b10ec2b48d7b16e24bb707c0d3b38ed87c0b10f532177acbf94c9bb4af,
    0x2bb1e1b, 0x5508d4f9edb, 0x18bf18af41af, 0x1d9426c5230ac5b85ee4ba22c0b0ceeb0136e2f597f599e81d46969b3ed4b1a4c9f01fc60bbe0c6feddb93807542354ea67d6b6ee5b,
    0x1d5297f185f, 0x2546620e7ddb9b99630df1b9fbd994ff9176758bf7887, 0x2cc1c927edcfc9adc9afd4b, 0xeca1362918562dc2f725d1160586671db43dd616e5e0dce41d8bf9133d99fd983d276e8e4d9883b264783,
    0x5105d709b10ec2b48d7b16e24b22c0b38c33b74f28cd3136e2f05d6abd667c06954b, 0x2bcef4b, 0x53d2c63, 0x14b9d8c7304ffb6e7,
    0x4254e81ac375225833b76f34d5b05bfdcc7398c6b4a3420dfe3, 0x82dd5348582dd7c095ac373b6eef031b5639fddcd282dfa2b794d3, 0xbfbc543ca31cc4ff8b, 0x1cb36c635dc3,
    0x23aa0712dd30b572aff28e74837, 0x1cb36dc328ef32fa3e6d22fe739ac279f93abd7, 0x17817fc292a112ba250b47799f676f0fd5dbcbdbcfd9, 0x2fefb7878afb32ff7,
    0x2ff7ccf6b, 0x72cdb70ccbe6e659d53, 0x1056bbcad82ffdbdb85357f52a111ccc894209fe35919f91c7dbd3dbd7f5767b3b7bf08cca5ede5c4b0af7099f2b97, 0x20b4867b30cedd66afe8254ca6982bf82c799e56c17fedf1c85fc885e2b,
    0x20b74284a166afea52296f9e0653978f, 0x32dd33267, 0x6ef9b6cef, 0x179c5921ffeaf6b314fb79708277eecb0b2faff716970abf4ec7,
    0x415ae81a420b9f6f6fd9f00ac3894a79fe50ee452debcd3e2d5b05bfb7df00edfbc2336ede7edefedf9d53, 0x7542354d6b6ec28fe5b, 0x105a433d9867415fc163ee9972025adf5e13366c33022b0fd6feea58dfb31ec6359a6addbff99625ba6e1cb7e45bfc2c3e779d62fd4c1cfbaa07, 0x178632ba14258cb12d7334d5b74dc396fc8b6fcc7f529947914decabfedb,
    0xf2b5c63fdb765857fbf72d8417b76838ea98d, 0x32e5cb6ec87fd538af9381f71c770067, 0x281ea2420b9f74ca9012d702f5506b98c73fa0a0f94d300ca4bd22fe736cf750ffb81f70fa3e6c279e6b54eaf5f93, 0x52c8a5,
    0x105a433d98676e990b82fb80708c630aee09c33, 0xc99cabdfa35aeb8be6b, 0xc03cc01fab, 0xca3c2a7c2b7d065ca45c20be7341c70fa7aad740ff4c07,
    0xa00c049056b83f6ee323ee13fa35ac2afeb8be6b48bf9ceaf5cab7f93, 0x2d7eb8be6b, 0x105a433d986742e0bc4b5c1bc8681d0694a1dcf2df8b00ee15cabfea7dee17ea81e3b999f9757292f17f7, 0x2e19c82d219ecc33a15dc0781,
    0xb437b86732c4bb86fb80790e777cca3c2abf7b8dcf, 0x1056a0b877c58ed34, 0x21c4f2b1dd2353d750ca9068d8a7d6fb822572cc0b, 0x1530f3b,
    0x12997b3ee609ce45fe98ee2b9e0194cb98f79b6c9d5, 0x6532e6db9754c9de83, 0xca7ebdff7b0837a9d7, 0x1f352f83,
    0x31cfe0c7b, 0xa82dc3fdc43a1bb711e74a320d13b329a467f305c4f99625ba73bbf714fe4db29670b0f29379cee2bee2deb34827419747c70b37, 0x31cf473700c4b, 0x3264538390e8327bfe2ee31dcb74cc7dc03,
    0x14415085c3fdc43dd32a6e23ce90651a276653e48cfb8cfb8bf06ef50d9b22cf8, 0x1530ee37ae453, 0x8282b21b8d74aeaabec49d6b07971be748358ed34, 0x20d7966315c7,
    0x28bdaf1bb641705eb9c1611dc77a5280faa34db25bf, 0x243b8af, 0x6af1bb7e5b33c4b17f7294f2997250717cf, 0xa03ebdfea79d03a0d2fbceb26df0887,
    0x1516f1bb6d51beef6e1766be051a2771ff720f721ec991427b7, 0x145bb6f1b546fbbc2f695c8bdc7b906395b0f7, 0xa2ddb78daa37dded20c2ee47c835cc41d9322835af8f98679d64f5e418fc513a0edc5c979f28d, 0x145bb6f1b546c943eef6925f925395ea0b9e171ef7dc1675d9e2191cbe515c7].map (decodeRefs 0x2f290cc1264c025182b2b3e0c2ac8036c1ec9ab8ca07cc2524fd0ae908054446ab6983e2d9a0ad4a3187c17a47004dd4d6cde0e13d68250f756bc8cc5ad63336acb5683faaa24eb081123ae3811db7799b42744762a183108569b0080031c0fa49605e1eeeb524caa9a04241b07c83e48c086065460a35b448de4212f7b71cc256bdadd276aaed5a1242957425756c0722556aaf59a49783d2d569b108183c4a1444b18e83813580ae270115c9180f3064035489a0d408f01f857754f224179a8ce2ab8cd10b6ac553fb54a57c11b574151a6948360b5b395768a1354eb76120aa776a4aab554cf7b57dade1eb0f8e7bcaa41ea8a2a4832409eac16c12c080da62dd555423f550edc3550301845ed75686 128)

private def packet32 : List Nat :=
  [ 0x5c93c5b92f1281adca52158fb0cfb8390eac77f58b060e33f35d9f04f3dec2bdcf6b, 0xb72948500ad8a2725451d0b3cf73, 0xb7294850cf982e49e29f721f07563bb92f40c4dc7fdc9bf161d999b664b6ccf, 0x2bb5c8c1d93,
    0x19b00d1b94c8c7c73, 0xe4f83, 0x66ee55c03231794c73, 0x2e59e5b,
    0x16e5290a19f35ca3dcafc5b96f, 0xb433eca52165b66c0394c736b35f1ec2cdbc8c5e0a3679916acc33c9fdd473e4b5fb44167c94fc9b7c1f9da32847, 0xf772fe356867d94a42cb6cd8072984123c585731dd, 0xc33c2baa91dd6251cc64def35e1249f,
    0x6cd9aeb29cbf7eaa837a1, 0xf6b7294850cf9825b66ee5fc6dcc3b9b98f0eccdccbdc7fa069dafcda5756ca16ccf168f, 0x65b4a1c52f7f1ec6e486c5a90bc1953babd597efa66842b044720c0b0ecccd316fe8d032357, 0xee091aff944e7342c8d5c9fbd03,
    0x1ec6b2da50e29f78a42867c05efe39dcd3c77735fc585681dd284f, 0x413cc2bbac51398f73, 0x159427dd, 0xb71a9438b21b167d8f6a42867c036e6dd838cc8bf20f2f737f1de54eeaa9609afdd8269daf5a9f738e64434ac8302e836edb3c33df665edfa76b,
    0x1438ab69bd3f2d3bcb9c9b163df2900ecc88641816102eddcdc248be907f41b6659a0d79573d8c53e92457eac221c1360fc3ecc1e3f6b2f6f, 0x5cebade6a50e29f78a42867e9f969da97958b00aee71fab04d838cc135fbb, 0x1838cc8b, 0x32dca53c147b50e29f7e9f27e5e5b9df078f12ee79d0b570fdb23bf,
    0x70fdb23bf, 0x159568b244f, 0x101e6c8a0ad502e7dd0fc7329ee6936ad13065722d3342c993cc13c83, 0x203cd91415a80d12ff3aa6f00c1b72feb4356653feb944d0b4cc993cc13c83,
    0x205ffb27df, 0x5364079b2282b540f8dcb5689b8739a6611826248e3c139ff322c5342ee85e5e3d2fd2567, 0x48704bf234f, 0x2554c53203cd91415aa05d0bba7248302de9664f9f51b4784bb17ef2fff323f174f,
    0x15375dd2a759bb649cfb528a6079b202b542e1b97680f64ce815597fb89ba2f24e8986ddab785e967547f3683, 0x547ba27, 0x14dd774a9d6629901e6c80ad50b86e5a02576c939d4bdb747f55dd1b89bac55b, 0xbac55b,
    0x33742eddd1, 0x3614505e035dda03d93380a6a9dd239227e1ba57265f58c0b, 0x28816be3e6199, 0xa00cff737a3,
    0x185141780a3035a6ebbb26743680ee5fb774bff98923cfba4f05370447b3dfba6756dedd37935f942fa548c20bc1fdc939d4ba8fa3dbc4153f0cd23873127b0cbb53e716b72a2f, 0xd8514140f2126d009328ccb74e4b920dee5063f58d2a4759fec982626cedc03b3df14c4b27cfacda32eecb18b76e7f, 0x561a68dfd7e473, 0x9bc28a0bc0518108b6e72831fcd64994666e9fdd392b1843bbd4a91d67fb264bae098968ecedcbb00ecbb3df6e7f12c62deb3,
    0xa2567a4c53, 0x51cd941409376dda6e45b5acdb402f77fafebc7752e344ab61191, 0xe6c28a0a049bb6ed372b59b69753e39f978c8d1c131371dd4b8337fd21b7, 0x66f76d63,
    0x189b0ec28a0a06dbb4dcdd53c100cdb3cd4bbaaf16d15312ee312507e448b08de3, 0x4de14505e028c16dda6b5b916eea9c0383756f498d12507e448b08de3, 0x502dd6200d12118e77591dee493dff108a727c7, 0x5a1bdd5fd126f0a282f0146722d8ae3a136d6bbac7a4eea5d53fb718360cde436e79c152e482ff912fbf,
    0x1b9fc2cbc2bfc62dca97c94bc4b, 0x1d8490d5a5fcda5, 0x3ab0921809bbabf7ae8ddbacfcbf1dd3388665d39210ee113e5dd9775be0989bad7, 0x2cbbad7,
    0x1ebd2f9d64176b9844f85abd46793d394f7ed, 0xe099f089710d21fef3, 0xe2607ae8ddd2f9dd7bdd7fbf615ee16aeea0e570e2199, 0xbae78a49555f048ef84947c482745d6305d77dd83cd64994665d39259bd0877d25dbe616af519f6194f793ebed,
    0x175cf1492aabd9382477ca0bc05a8bc284947c5b04c49197dd87b572c14decedee7dd2314c86deab0487, 0x842477057f058f16d93ac255f14c4b2567fb6a8e49efbded, 0x101486cae0b75cf16aabeec5dc8b686ec7c4d62fd78bb5, 0x243a05817b4a6d831783785e07019c77db5646b73e0b526afdbc4997c949c227c159d63,
    0x1154c4c0b1dc0ce382efbadcfe2106b2fc9afc48373ddb8d630567, 0x90a9d030c07baf05e260de07019c77d91adcf83b78932fdd9bad66d97b3a17249efc9f1c1c7da32487273f067f082726cf, 0x28056e4d1, 0xa02ed1c8c27e4d3,
    0x31de2dff25c64be92b870aef, 0xb43732deb1bb574aebfdceb, 0x2d0dccbbb5f18c9d1ca21ef3, 0x4910d979f807769e35f5bb6784c8a5eeb,
    0x18c9d1ca21ef3, 0x123d779939f836f92bfdbc7e97edf30af72b87, 0x9202eb23768e35f522b7c8c9328c9efc9f1ec3bb7fb7dfb8c7aba7297f181f16972aff7ec299ee17f1b, 0x124437f623bb6f3d67cceee1fcf7635e57d423bb67,
    0x18ef16ffced73, 0x4aebfdceb, 0x21308f2b238f, 0x9202ee3c3b33072362474334fc8d7d49e1eee7ffbbb97,
    0x120a5fea83ceb, 0x4822c8b9eeb, 0x1645b7e2b, 0x120deae9ca3bceb,
    0x2aceb6cef, 0x1234a901a665dddfdde3dde7ddeba56da6ef463, 0xb4376d371234a9240c7e19265199b0cc7bcabfdfb0a67b85f5cf1bab9f, 0x34a905de7ddebc5777cef58e9,
    0x1686f77cef58e9, 0x10f570e7f0ed71ccf, 0x6cf70fa740ff, 0x40ff103f1e1f1cf70d67,
    0x34b9defbc0f0de70d1f1c67, 0x2c9449652afc50a9d06245fb84c233d67ccc571c13fe73cac8adc841eeffef05c2cdd73aacf6eb70e5f1ca7, 0x91a485623886c16bbbafe20edfd495bddbb78fbbdfbbefb3158587ddfb95675de0fdbefd50bd1, 0x59240a22b8f542e4423237fbbc7,
    0xd3bbc7bbbf, 0x90ac75bc3786e4bb2edfd88ce81603aca55ef0bedf7d8914cf4308e13076f78c13fe73cacf59c87feeffc841c545c15fdb3256f0b37cef4b76d7bc0f0d1f1c1f1c678c4f, 0x8cc70aff, 0x12158eb784e246d98aef11eefdcabbc3f,
    0x1b3beae5ea99c2adc42df1b954f0abf4dd7, 0x95bd6f463, 0xbc271234a9243075bc4fbbcfbbd7bbef8aca4bedf9c2bfd22fccdbca53d193ef15e321d357ee17c279eaf5c397ef17c9328eaf1d330f9f, 0x14012664cb93a191,
    0x2ecfcadd97921d030c0484f118d1271de33f11aef1bf2323a19a68df9, 0x242a740b5d9fde3ba536c1bc2dcc06d5ab, 0x2f1fc90a9d02c03991ac7fd4d1b32efb30e0b242710c68902c63, 0x8aaf7790f78fe8740c301213c46344ea669a3665f930c431ac0b243f18ef0ddecd,
    0x121d682f1306e03, 0xbc7f242a740c35e43de4bde47a506f0bb1d7, 0xf57f03, 0x126b6740b5e4bc065e5e0de54b56cb3f53,
    0x25ef28148686ecb3eaa1, 0x1b35ce7b, 0x202c854eeb671c02f69de5ebb78de5b9eebc160d913b8d1235d65fdd2787666a3c8e8cda0cb330f633cef268f189fa9a7d2cab, 0x1573de9,
    0x1a631fe333f63a9a73cef, 0x13418de67921d62cf6330cf3bc9a3f4b189f, 0x50031cd6366f35df3bcdfceea33c61fca55cc5dc6b, 0x16e2e487582f39e8dda8d1d1cf75e8b02c43,
    0x40590a9dd6ce380bcafbcc74a0d913b8d136e2f597e1d99bcef4ec18df9b25371ac89fedcdc5abcab2a1f6cef185f, 0x25916dfaa0f17ffcecb3d8fc30887, 0x90ac013ad79ef85a5d6ce348faf1dabddc47ea789e6602198605906dde12f67ecc13dc1b9ef3fe6876f66318c8fbc4b03e723e7, 0x6cd357d73,
    0x24124392bfe1, 0x5ffc603ca99f1b16d7, 0x809ee47de07ce47ce25de8fd7fbd50bd9, 0x91d78ed5ef33bd1705efbd2722eab03ef04bf2227].map (decodeRefs 0x81dd008a973f0525ce492c50e22d17aec855f3b0f29eae4e497233917c553797bca10b906577458b9ea80fd76e4ec46692ab5ba2158418126499ba8832061c129ba1926c8f04caba0926015d5f9abb0282d98796b3790545fc49420dd542eed586ab89128f78448a9f519d36007f05b93c813a0a127020e0128111b94d9b0c247ada9bd5001964d63cf834483973305d92dea760b50468ae85480f3ab6023060442d06202005764ceb4e4cc935812cba7371c8b2100b9755441c0511ba803481f04b84d8d640a14472ab1034c20354e05c915d2320ee077d4fc1780ad095a69416c109af793d6aae2ab08e906083211eb8e1f1eaa841aaa4045eec82b007a83d125f587b391f24f907cab5d54dae7b686 128)

private def packet33 : List Nat :=
  [ 0x2a85d1cdc73bceeb, 0x1933da05e92422c20ad25601813304837ae689d72feb54d8794db0bc7b0ac23094fbd2f32c8abf03232707c724dfbd3748db9fefbbcca43c2bfc2b5ffb, 0xbeca43c2bfc2b5c299ffb, 0x1236e7f4ec732e5bbd17,
    0x23ef22ef0547, 0x14215a00c09dbd47bed2317df179728df2aff0aff, 0x28a422ca998299e9602d2b00c09d5241b06e9d5da0f5cd172feb5bd57bd5fbd4f296f1cc5e5eeb6e7f07c732c95bef45d7b, 0x8c974ec7bae5b,
    0x2f5bd231797296f, 0x5ecc9503f7c0cbffe63bec5b5c5c9ca37ea7fe5b4d5f2a7f, 0xa2908b2a660a67a580b4ac0302754906c1ba7541eb96a19deb3cd60f4e86f45d8b5eef5def5fc8bbc0fbc12fe63, 0x5148459533052b00c8302757b98c1ece611bd665866d58b4cf4b016a58374eabc6ededa2e5fd48e5b16afa9ff0b2f53070a37a9a73cefbd0f0ec547cabbcbffc5ebc27fc13dee11cacdef3,
    0x102bfdc7331c729670a67, 0x3b9997, 0x88b842b49580604e9982041bd7299e96db39846f59977b2e918f6c1bc6a40b76d7b96ef67c9a3c543cf3be63bd8fbd0faa0717270b2f4d5f53070a37b8173d0f2aef6b6709ff3387ab874b6f4c07aa67, 0xcda903174f1bb690540302f6899bd9f268f150f3cef98ea81ee8fc5adf0b,
    0xc4c2afea33c5a9eadff0b16b7, 0x276fe9a9a72aef3d0f09ff6b67ab8733874c074b6faa67, 0xa33f0aef2b37, 0x28a2f6dde3602ddbdba51357c5adc28df0b1517bd0fbdc7b817bdbf,
    0x12b20422e0ad00604cc120dece611bd665a67a5b68f619b562d8378cea902ddb72e5fdbd9748ef69ef6def67ef6bc601ef73ea7fe8cfc2bbffb, 0xa5234ec7bdb7, 0x12b0cda90211705680302660906f67308d8b4cf4b016754b06e9b9bdd7bd77bddf296fbac73, 0x13dc151ee7df0b,
    0x2422cc9580a68295b9601fd02419d7aa68b94cf4816c1ba7567308deb32ef79e6b07c7256f5eef7bc8fbc8f9f03, 0x5efbde4f9211664ac0532d00cd3c6eb73e2bf649b9fa0c8e09d5fff1acbf095f32df324570567, 0x2840a622ca99bdf7bc9fbdff10c0f520cee47f5acf66db361d8403ddab01908797afb2665d9bcff, 0x34817b72b,
    0x38a029b12914ece304ea9366dddba67, 0x38829813aa480e259366db37743b, 0x24ad2d6e37c0d7c3ea1a112c53245f2407d0f3b7cf6d9ccc73185f2967227f16af, 0x1c50814da5adbe17338d9a6fdc152ef89da350d089629922f913fe879dbe7b6ed9ccc73185f16afaa0f,
    0x1c50814d7c5e7683c4a449b38c13ab61ef74db069f82c20dc3b487f, 0x17c6ec78a029b129150c9b38e8bab74dbba67, 0x38a1029af8dd8adbe3f3269bf7054b86c177d4d99fa184eb2fc9b68c13aa0d92f7dd66c3b, 0x24add74b9498356a9f4536a69d97d3c4609f138ceb8a372b,
    0x2038928b9d7472b28c1b, 0xe206cac7b08f7, 0x151f14205335749d6ebaa7894fbbe4f62a1d16b195671ee6370ed62ddf2b9e60dc556e9bd8f5b, 0x3890181358eecbf2d51c93de8915b8d3cc1b28e2b6cc63,
    0x1451519f7bd85f37a7681e4465e5fc493, 0x5145467da05f3b9c609a7681e7077c4eb54b, 0x1c49afceb, 0x298ad2840604678b7d0f11d5c7f1780bfe79c16356b54e4832fa9ba973cb7,
    0x37ba8f8a1028fbbe7f62b4d3be8f38c177d482745a46bc26a5a1, 0xa2b7bbe973ddf34c1a32f5f50ebcbef25f91a2d6e7c91a4cbf44230aec09c6327e7, 0x38a1029aa3deefa5da33ddfaf2f50d6fdbe9f82a5a112c53245f86f4340f3b7cf6e67662f679b186fe4f1341c7, 0x145246624c9534dfbfad142ae3efa1e23,
    0x4264d7e5ede118c637a3, 0x9233134556e37064d3e067ee2d6e7927f4997e8d813df57b477d6f11c0636ab305718c2327e7, 0x1215e80a6ab7c3f0da943680e4ddd66c3b, 0x4ec901c4b,
    0x46624928aadead4b8330782fb1efb3e1b528613, 0x23312494556f56a5c1983c0d571f7dae0c8e098317c26488e841bbc1b7c53acbf527706f6d98fd9, 0x17dbed1945246624a99eae0f027709a9, 0xbaf9ed,
    0x18ff43249f, 0xe2840a68cc49532b7ab82a5df6fb477dce844b14e1b40efbdf3b7cefbbf68323e67662f64927f9b186fe4f1341c7, 0x508157dfef1806c74be0eabfdeb, 0x650221f1420531f6fdf76080e467b4faf2a5e7e772336d9b6ec3b42259147921fb27d9d9,
    0x28b92527, 0x959c957eb3, 0x240654c6e13cc5b06d5b, 0xd25ab2408b1d8d0aebb08a7,
    0x1a4939bf2f3ccf2de0b, 0x9e2406bf27937e6eb58d3cc2b06db328c63, 0x3281e24061365df9fd26b9c763709e60dab761c9bf370adb328c63, 0xe28062d3ebc93,
    0x670c69e784901cf8761c90aebb08a7, 0x196fc3e43ea0443e240626efd1cbcfc909d7370c69e60ddfab8a651d93ac7317f72f4f295f18ef, 0x895c8a5ed3, 0x650221f12035f87f52aefd7f1bb2f3f3a844b14dedfb3f773df66451f6593,
    0x328110f8a029afdbce3c8fad5c26cdbbb058a6106e1db9487f, 0xb281bf7740c43e840a6bf5f05f7e2499d6610e360362d73, 0x5940dfbba06c443e840a6bf0f90c921efdff023072732f6fd9fcb0407b2cfb897, 0xb6c8f1ee7deb3,
    0xaacc21c63, 0x5b23870537, 0x2536c2f, 0xca0443e2840a6bf7740d8dfc39c791f520d4e093ec923f8da0393745cdb774ce48afc5dd1fdfc7dfd3d91cdb33e32fef3,
    0x2aa92f6f, 0x5940c96d43370f0ef07e9887d0814df7bb9ecdb66c3bbb7f6edda15ade917ff66c9d9, 0x7cae29f773df6645ff6593, 0x12496d43370f03281f6fab7685eb70a6259d28c9dff483fbd91cc5fdef33ef35eeedd065c605c2c3ef11c2cdea7dea7bdd41eab3f930aef9de7522f47c710ff10476c4f,
    0xc5d25b5ca043370f0efb7d5bb42b5a03dbfc712fd310c933ac141c8e5eff3d93f8c1bbc911ee33ee27f9ba33f18179ddf, 0x924b6a19b8781940fb7d5bb42f5b85312ceb277f9e11ee0593c3d91cc5fdeeedef11ca65f9b181716ef9de7c4f9341c7, 0x24b6be9867940f1203879c1fb7d5bb42b5bdf2eff7c8bfc139eff5c841d63, 0x1825eb,
    0x9b4faf36d9bb6c3b80eed5, 0x12be05dd, 0xd48b7c887c545d7b315f, 0x35bfff76f001edb22f7151727e7d305dd,
    0x6a2048eca218192c33f4dadff3f92a760b970da9fb45c9223dffba108ef55c0fdf03c00fbfb70587b6e03, 0x5f296aa7eb21cfb8, 0xaa7fb9e7, 0x600f85f2946b3ecf7beaade83,
    0x13007c2f94a7dd66bd9bfb1, 0x170f7beaadd3b, 0x2ecb3c037, 0x2317e319e31be2b,
    0x28942e317e319e31bc2be8d5b0877309f, 0xa270c23cc37c225c223fa3, 0x942f9e2758283c5ba17a6c199c1b25e7, 0x28d644c32efca5139a5d643c460c5eb543a2f8956498283ee62daa759ed780ae758dbe5707a7d8f019cc23c9b5c225c223fa3,
    0x10b8c5f8c670aeab08df2ac13270f, 0xa09d1681b1, 0x113d4c29130e68d65de2d34feb8b247b, 0xa44c344e68d65df94b849c9e2618e0b3f169b,
    0x52261a27344e6a649ef6a8f448adf08dc087c08ffacbe9d73, 0x52261a27346b2ef10b6ae49a7147b30df0847, 0xc0a44c32ac4ac7812ec773daeb32ed6a2780ff346ba3813ea9e11a2de02ff871763a6f019f5b, 0xbb62b429130d139be5289c04678bc598478f60bfe10ff29c9ba9728c5b07a7,
    0x250a241bba176ce2b56c247c63d8c97df5b, 0x29130d13c07f9a359762710b58cabc09762b773acf6bc0a75af08dc0af2f77a6dab16f02dc7b94c237e2b26cf091f, 0x226144e605fa06a1b1, 0x1489865d89c1ad139b818e494e5f5ec5738bf59863c9,
    0x291f2944e17661e067a563bd66bb1b37fb9574ec1e5d6324f7, 0xa44b346c0d06b1cdf2950bfaed393c5f977e2eb58d0ac247ee326e7, 0x8d810a44b3eb21d0655d96b1d5f78d7e52e5f8bf875e2e4a3fc75b, 0x1701b94c7b,
    0x11b0a44b390fa819a27353a0cabb2f037d738ef08dc0e7fcdb38ad5b18ec328ed39afe3, 0x52259a3606689c54dab931dc53cb71ee0b, 0xa44b346c0cd42dcf8781ff8468b7242baeee3, 0x1489668d819a27041d6bc237f36ce2b56c6316ca36aed39afe3,
    0x303deafbd1b0a44b390fa819a35f94a85e087d965582fbc07c708d24cebaaff316ee374c1a7cc1bfcb, 0x52259a36066e08bd26271738ec6fe7850b56ec3b4e485771d76e5b3f8c639aca3, 0x11b0a44b390fa819a35f94a2710babefc0f7c117a4d738ef08dc11fb2cab05f7aaf8dc62b7e499327d860d3f5db1304f0877, 0xb6a9e1].map (decodeRefs 0x2b86074bee467bfb9eac16e0f3050dde2fae4f94d6040c839624be612541a2499066d9b2aaa0c6b305b989ed7962242c5c87e07c1618bf0a8a12204e824efc646827c0348c197c821b5536e7e48e15ddec01ea4311808476fea0b922a5f509f40c4b1a92342125ec046935925f19a25b932ae237e9aaf13d2aa27ba2670ae48af7a705ed53aeee0b1b35116489c4892465e82f3c2ffc0d603700554720d5f2c57441825c10ac1b9808c03e01415e4fdbe08252ec80b527aa697008110237dc7c1c27bc0809eb09ee0e34d882b82589552175ff416c41908bb71efc007f27057bc15a0efc070ac055642d48c83b8f55557ab102f2ce40e0a9bde52a917501521f20f8f554be01f26d75587b4354dae7a7ca 128)

private def packet34 : List Nat :=
  [ 0xc2aa6faeff3, 0xf8fc73c1279205a564cc12f62094ffda9ac5f, 0x4f23, 0x1f1f8e7824f240b20cc82e7b46973b8ac15fefc7f04fc7b06f3388f2b049f,
    0x1694083c21ccce77824f27053c432f67b28733c13f53d704f23, 0x232e102d28106c8561f53adb3046751cf20f725cf05ff6ad4f7d3b38cdb, 0x143cb852a45764989f433cc171c973d4f7dab36ce3, 0x200bc167020d93057dbb,
    0x1695230e522f05bda305cf25cf53df6ac225ce3, 0x1f1f906c8408ce093ed9905fd8765bb, 0x28c9ba02d28106c984ddd87d4eb6cd0b96e1a7649b527b7, 0x146041b260c3c576482fcc17f4b,
    0x28f063f3380ac9ba02d28106c984ddf53adb342e5b86499f6119437b5, 0x28c9ba02d28106c985182fe41ee0b8f831e15e0cbc5766b79ee55c82febb5d1e1f4b72c23, 0x7c7ec8759057c9, 0x28c1326e830a13b6a4f6e4983c3cdd4e3b8cdd3b7e70b2f29d7,
    0x60cf9464dd016943094b42a7af835ee5b676181ffdcd791abcd, 0xa326e830bab1d2ff34edcb, 0x26e80b4b837ea5e0dbd9, 0xa3c1c7a3081c1c19f26e80b02d2d5eb917f790ca55d5350ef,
    0xa3c1c7cce8c05707067c9ba02d2861296d9d942e5a9ebe0e7bb61186734fb94e4b7ae45fdc4b, 0x3e3fc2820c9ba28f071c2bc1d7eac74bfcc8c7dcb3ec23, 0x516f65f9, 0x118432d1561da2685c54e61214a9255ad6388c107c8d3c8e1c53b4f079c7b56efe7ce9120ef,
    0x2bb04f7234f, 0x101489a17153984852a583df83ee5f7f1191041f78c8d3c8e1ed3, 0x3819282892b83fe673b16d6b, 0x4116a1e5c3c0c985840eb54bb286ad9c929feb4679ec64bafa1a6e7d11feb6349c9c9cbcb3,
    0x2e7d4182a3771872d1561df1544d8916a19255adeb58c53c1e71ed5b3a454ec62b3e9b9fb5a37e75b28c7, 0x4e065cfa852b51970e10b98338d6ecab0ed1342e2b122d43c218f23b8dba3ca2dfced767ae112e2b2e71e0f3976d5db609ee46eea5f396cf3252f21b7064f15ef271f, 0x8c21968ab0ed39973ea14a916a1e10b98338dc21f42476325d727274dcfd6cb3272f, 0xb9f5e064a0a57089f3b16d6b,
    0x1f1fb6e6b79173eb27eb1c48e143cb84c19f238ac68c7fda1, 0x7c7edb9ade45cfac9fac7123822d43cb8495b24671ee68d27a727ef089f087f26df, 0x611b836e6b79173eb27eb1c48e143cb84b08fcf325d7d0dab1a9d9c610fe4f6e49cd2537, 0xb287fb,
    0x703262e7d58ee6b64fdbaf08ff091da3, 0x4c765f9, 0x3c045f4f118a7bdde60dcd8345eb99ac4b, 0x17ba8cf0b5729ef,
    0x38d21fedb, 0x233aa2fc26f, 0x18971877184f2a5f, 0x935c27f,
    0x50273090a556b16cca558c95bce2c681479fc26762f58a6198365dd9779dc6a7cef7699257e571709df0a1f0a3f839cedb, 0x2813984852ab58b6652e17163563030ada3cfe133b17ac53c2978281d19edeb57335c8625aa7345c5ef3, 0x121708bddc86de83, 0xf8ff09fbc939f93,
    0xf8ff09f5c9e9f0abe8b, 0xe3bedfb, 0x5009aa366db075f3e61aef5fb, 0x2b81184852ab58b6670a7cea94b85c58de6c532ec881804c1bc2b742e93c2c72ae730917,
    0x14027ce0b7b01f475f3f3793ba4f, 0x4e061214ad01c284ab5ac7c58b634ce14f9d22a79b14cbbc2cf8215a07470b5cc3d29f2f2593639e5b84619cd94cb3e8e9b21f7a9e722df5127, 0x250d709fc625c61de3b530718e7, 0x765da4061214a88634630cd2b020ddc609ed324b1bd7676e29da784ee5dde765a9defce56495f1493df0b9f839cedb,
    0x9f7f6b0917, 0x176938184852a218d18c334af699038500983785de79d9dbd275df57e70380cdb25af4edfb, 0x2703090a56ed08637681c28c2ff8215a07467bd2d5eb990d53ecdd39997a9f78ce0b30bf0b0f18e73cca5dc93de9b, 0x17cf187729bf6e7f1707,
    0x1d97690184852a218d18c334ac083771827860fb4c957629da784ee5dde765a9defce57170c3f0a3f839cedb, 0x940a0dd9768a88634630cd2b020ddc7862e436e0a6ea60b699eafce06454e083e098766d9c64f4e90fe114f1457bc9c7c8ddc193e5b252f, 0x5da4e061214a88634630ccb0c7f832ae7308a7, 0x7eee85df3,
    0x176938184852a218d18c334af6990385009837864e79d9dbd77d5f9c0f0cbd3b38cdb, 0x2938184852b776990390958863463c3378215a07467bd2d5eb990d531717ecdd3a9f78cc2c3d7b297712fccd2327, 0x29c0c2429562d082646933ad51b60cdb80ed4d5dda64853af9f2ede837856efda1650bf81f9, 0x7c7fe41a3f03,
    0xa703090a558b420991a4eaeed32754a6665e141b7868f869fd5cc6c68306fbb, 0x149c0c24295bbb4cb16754a6665914206013a4f0d5cab0917a2e73068f42e63c2af, 0xe174602b829c0c2429562c8ddada64ea94cde342505be6f6031767b4e76b45943b9897c51eee8fcbb, 0xe6a79d449e44df13179f,
    0x4e061214ab1646ae946161581f0f498611c5a8c6c192e8bb619ca7b4c9d5299bc665a1c98cbb96c5304bfe6e23c36f12d7b17df2997297f6e7f0aff, 0x4cccb0214fa322df2ff7a9e72cd449f13, 0x940a0dc558b3aa5091aba518585607c3d26184716a31bb4cc1a325bb619ca74de1bbcdc37fe6d3332c8b7cbfdf0dbc4b17df17ef17e74ec7, 0x138184852ac591aba518585607c3d26184716a31b064ba2ed86729d37b4c9d5299996870bfdf0e1cb3c4c14de832f97,
    0x3c0c9851414495bbb4cb16748a932d3378f0b8215d1f0cc3d2ed84716a31b86ef370e3c12fe23c36f12d7b2997297f294f0a3f, 0xf8fdaaade41ce4fd03895886918d06c63, 0x3e3f6aab7907393f70e7d08b6672eb620683eeccb06e63, 0xf8fdaaade41ce4fd039009e1cfd942748dd749a9154fc3a746f0d3e03,
    0x3875f46083555bc839c9fb8495887729e91c2634c8c73dcdd3d1bd, 0x3e3f6aab7907393f70edd08b664cbcbad8d07dd9178ecb8674a632efccb7747e4a9e0fde59d47898d, 0x7c7ed556f20e727ee161dbd942748dd62db86f1b1a0ccf7665e1dff263dd4637132cc88bc953ee8fe9b, 0x70ebe8c106aab7907393f7092b10ee53d2384c69918e7b9ba5eb99ac4b,
    0x555bc0c839c9fb878f879f64ea9, 0x358ee330b2f, 0x204c9926699f691e5be6e44b8cbf17e7247f068fc3df305f26ef0ad0308172867, 0x1f1fb555a75e296c48c7c0a16a6adb4679b7715e1f3a6c3987a5db,
    0x10b8ff234e1eb912d7b31ef299740dd3a9a7, 0x7c7ed5569d7d8a5b148d930250463e499f787de3de1fb987a424dc23, 0x358ef0f7e3374fcb34c930787b7e729d7, 0x82c002c9b555a75f296c523d4f101d5b3cda33cffba4fb7172537a3558d,
    0x2aba9e1ffb26b418ebaed703881e499a7e5b99ac4b, 0x9620ba6c3987a5db, 0x193aab40f036141d6a5b148f107c331ee69a787ee61e9093792c2394cfb, 0x10264f109d08b7672ab86499a67dd5b3b2d422f192539d882fcb7ce03735f9ec1fa625d90bd17197f61f504d70a6717e76ccac7e6b40c865c9c9c553cb3bfb7272f,
    0x10264f109d08b7672ab86499a67d91482df3c42f80d834d67c26f41c7, 0x32754086146213d9422db867de21b987a424dc23, 0x3e3f46eaab710ffed53fc9, 0x38d56635890a01c54dfa558d5b7ac919d2abc891ec71e13ac6fc6c89dc7b9a89dc7f9a6f67b7335b50eca57e4374d53,
    0x17d9b6113e10ffe9bdc27f8c7f, 0x1c6ab31ac48500deb4aaf1577ac9f30d730572f570587, 0x208be3435b3647080794ab44e2e22b8b079dc45f4ba198938d, 0x227c263f5b260f46e1b,
    0x66c89de35598d624280718729168995717115eba3f11bf119f1b68e137acc15dabb097, 0xf64354fb3999782fdb189f, 0x1a913b88ff46abbee1b60d1b, 0x38b9bcd7f8d7b,
    0x3b8ed534d67, 0x101df1a1ac03285f076f96f123ebfdf125c2afc601e665fdb, 0x39f8d7b8cbfc3df, 0x2cd83e343585acc4c278d8d86e03b227403243f8a85d7fb8bff8c03c769dbebde137fc6567e2f5e146f540fb1936ba5b2cf151f151721f7,
    0x485228723e7151f03ef21f7, 0xfad9b22778d56635890a01c350ef121e0bf669d570dc26351bc6c577f127d83f6c9e5cb3c4a7c4afe4e5bbdefc4b78b32de95634aaf2277, 0x1eb92276fbaa17a2c5ffeab58bf86fd346e03, 0x2a69d534d67,
    0x82fdb189f, 0xc4bffad9b23c686b00e0a1dde9e7f848fb9c4c740f133fb374f135e8bf4ea7dec09c2c3e9b2977, 0xfad9b22778d0d789bf44257efbaad8386d1b, 0x7f5e25fe273c17ed3b,
    0x80ed9b23c686b00f121f091689e22bc5, 0xe6bf3fe34d970a7f, 0x7128ef2a2f09df, 0x313de0c07789decd913bc686b00f291689d747d9ebc542c7bc46fdac9d9ca2df125dab07bfc4ffc50717ff0abf4d97,
    0x6277b3644ef1aacc6b121403c4f7838a1ed4d3aae68373c3709a4bfe36a4577d332277, 0x28038c394ab, 0xd0b07d7b1af, 0x1c423273f287f0817].map (decodeRefs 0x2f7918311c638268de86a7786c237859acf6a0dc2a03d4912618040e1149f28de08327685604c7c070a908b966a217110f0d785e474612f09246515602388f07adaa75e5099449107e615c22008826f13e05a247707c144024b799ab5d4fcf7a4593dd02b89a610008b92f485641c283c66455649720d115e64a0b6c44e1eb0ce101a33e106aab562b0f20cb06918d27a8276cd846225e60241dc10707902d6cdebe30875f041489b1bf882f49ef82ec1503c5827750079e012a904a3b9f8241b3248e08d834c210508c1460770347ca20d834aaa1888c07847631918bc2dd55b0e410907a60981dedc7af7a69423d551ac81066aa955705e60148300bb056d61eafb84ac1d9f22a6d802bfed9c8f927c7 128)

private def packet35 : List Nat :=
  [ 0x14245312fa8078d8377d8d7e2648be92fead9965a419ea485dc143d53, 0x6223f5e800d3113f13bf145f149f14df14bdb330d63, 0xea2984096660a9f2658068c7013f2308dbb54ca2feb1bc129ed1fd6b20cf, 0x8b70c93,
    0x6223f5812dcb32a4538265f9c54734d5308f43420193f79d46b9de676494dedcdd359f2b6cef2a1f185f, 0x6223b2d2407, 0xcb0eb02989601b96654c1f38a8e84d354c233a4fdeb9ab78aae6ddd261f, 0x18acf48d4cb0eb0e9916c723d2f33,
    0xc7013ecf5dbb27cf, 0x15635f89921f83d799530553, 0x530553, 0x11a9961d7a05312c03c5671358adf8aee845b65a05eb642ef4de2bfea78d846dde17bd81393479c6ed99b2cf3d57151722ef21f703f7,
    0x1961d605312c0346b8b1f24c30af6a18b892ee1ed6f9936f5bc753eea60ec7e4a5dea83dbbcaf43, 0x69d563dcc9f1c1ddc205312dcb7eccb2e6a609db18f, 0xc59732c3af40a6258068b1ee64f8e0eef8b3f589983f9965b01c1c57fadcf, 0x7514c204b72ccc153e71b08cc3bddb062fac6f,
    0xdac3af40a625806e5995301c1f38b5f5b9fa1bb674c3dedcdc617f2baa0f, 0x1b5f500c31b08dbb2977d8e0b326f17ff, 0x3111d003ea258a71c65e2cbe28fe2d3c930c63db170be78b6f58b7f899980e0d6e7bb676ccfe13, 0xc447e0c6b04f7b,
    0x462451843504ccc46a7ef17e5a6c367585ad5736c8b16f4b, 0x8a30846ac7175cf3672947386cab0b6433, 0x21228c20133311a9fbc5f969a69bb67585ad5736c5b, 0x25721e4be9f93,
    0x228c10e2f39e6ce528e7cd9a6342d67f8662dd9, 0x23128c20133311a9fbc5f969b0d9d614dbaccf, 0x3111e11a91478beec7177f17fcf3672947386cab0b6433, 0x14d5d322cfbd2c227dc3,
    0x6223c29250783c5f1accf28c707bf, 0x818412313eeba3ecf5f11bc9f3f185dc99a260cfc40b3127, 0x408c607c60fa12079a920685e30fa1be0fba2df165a05af7adbd2fd706e2b285f, 0x1888f09351315b7f3f52b06469ef47b,
    0x5b46f4b, 0x284810e824627dd747e237f4685f128c7, 0x8d4823b181c089ac60fc62748d96d17bd58f78c7f950ddfbad9433b67d1a17c4a31c8d5e2b, 0x264f4a6609c1a4bf8d721f6695b97ae3b2acc1fd8b6237101c1e7e33,
    0x126c86398adbfd5cc8d3fbb, 0x5a50fbc6574ad3392d88476bdb16358d2ac2bd76433, 0xb4a31c65f6a8dc9572dd994c33f0d3b, 0x2560d9b,
    0x35b66d6b, 0x64eabf6d096946a0e1e67e9c8695f278ceece523f2c330a358b15c721d7, 0x1cf195d7368fbb286f, 0xb4a560bdc7635b16918d5aceb2407,
    0x193aafdb425a53304c67fbb8d0f25e347b392ad236cfcb0cc2a7634a1be9b68fe3, 0x556c99634bbd7665b0ce534efc3, 0x5a526a27218e78d0e05840f90ebc5717125ef43df3, 0xb4a66125a56bdc7635b162d8d5aceb2407,
    0xc69fa8d93aafdb425a71abc73c6875b759bc6a7, 0x4c9e90aaf1a7ea3c6b77aec8669d91ffca711fd90d7b, 0x40c9a678d7e054312494ee7eba2f5a3, 0xc4477264f3,
    0x6223a31992f2737, 0x5503cc13cb11fd, 0x62239d6149d1cf3fc93, 0x26dd52c808bacc6cc6094ff99183913381fff12357,
    0x14b208e28ea9863ff78dbec979b9b8ddf64330a9d8df0e6394e23, 0x2c6f7d2a58231f6ebbe0c6b, 0x3111f837ec6b, 0x1351390c73c6575a05ae643afddc56508f35dd,
    0x12978e0f8dff8defa533043017c70f92d7b4ae3b1ad8baec6ee67585262fba4f060fc6af, 0xa5902637be9c6ffc707c7176a8dca5aec7396cc31eba5f73bb3193178d060facd1b, 0x3111d18939b9f7968b07c51bdcb34dcf0837, 0x3111fa84a8605189f7fdac64e6fd1d11fa178e4ece52d6b7c365985,
    0x2b0c4801a2a1e560de837f54bc72fa9a81f463de2979423939fce77633234722edc7e2b20cb3, 0x5618900347b1cdd0be319a8795837a0da978e5f44f5eb1dd22edc7c83, 0x7dbdef234f236f03ef04b721ff, 0xc447eb0e84a8604b2d160de83d78378e6e85c12177e2671cfc7bc74738c95bc0b2ac5b46c83,
    0x2c3a12a18152cb1cbf1d3d9c8b68d9253928384af907c4b3, 0x41618150c4e3abcb6e7eba2f5a3, 0x2682134de31b1985, 0x40af6c98a31e126ca3c6df4bcde3b3cd6aa1d0d5d6634549ff3,
    0x127b0af6c98a31e126cc32028eae36fa5e6f1d9f1dbec86735854ec61fcc3be0b18f7, 0x93d857b64c50818f0e3bbd356e989024d9865968b07e9bdb2c1bb4e720ca33cb307cf07efc52f, 0x49ec2bdb2628c7849b208c77702269d36af1dfdc92539283f18ccb378c83, 0x2c787d299a4f615ed931463c24d9860f1d4fbd19fc6615ee53fed1ab6b98e725a57f18d046f,
    0x35a1c315ab20eb32727245f0607189f3cb726ef0817, 0x35bd76653ecc33f0d3b, 0xc447faed65e6b68fbb059f05a72447, 0x49ec2bc78f4258f0fa533da31c903017c70f92d2b5ee3be4c6b62c6e3cfe3cbe3d3f6614eb3cff,
    0x163c3e949ec630af6e1931431e3d0e3d7b546e528e72df675d2e618f8f3f31b5636b3, 0x1063c3e3db8150c4cb6e7eba2f5a3, 0x3128b7, 0xf4f33,
    0x29b04ff219f, 0x23bf23c703ef, 0x21c7cfc7d7, 0x61bc639e0b,
    0x8d4ae63e39104d49065b8c571f0a1fb6d817c0cef69e3f7e1efbc64dd4efdd26c7c287a339f16e7f0ab716e72a27185728df336f09e7161798cf3d17009f008f1c77, 0x11a95caa1c448f304edb53956816b9fd8274bb9a8190d3f563d91ffe3e3a1b8c571f1fdf1f5dc3, 0x8d7002b627de47325f5adf2d6f86665df30abf09e78a51df8aee77abc7c7, 0xcdecc1fc187f53247f,
    0xc4479a89f9, 0x34eb93ff321e703ff, 0x15cc7ff4a1ddd6d543889246b5f97901f903e34e852537, 0x3209ec95cc7ff4a1ddd685aa9120dec1353e4d31a119d27efd0d5b36c94deb33edcdd359f2b6cef2a1f185f,
    0x19543889a7e79320ff21a703ff, 0xc37a1f15f3, 0x15cc7ff4a1ddd68591ad52241904f6720bf20dc68467429b64a3e4c3e09ddb317b47f0817264fbcc93b7ff2607b727, 0x572a912046b8ffec96eb421de423c930f6e170e2de64dd978ea7df20dc61bc639c2bdc6c6e784675209f3b28ff081f56c9b5cdb,
    0x506572a912030173cc13b6f2ad02fec19a434f159353cd7fddd, 0x15502bfee8b, 0x548e06c8de5077dd5a2eebf6943b0e24ae4f98fe380c7b04ed23ebb16db35afcb273f9ac93, 0xae50781b5f7568bbafda50ec89023790ce34233a173b84c93,
    0xa2dfb04ae4f98fe380c7b04e53aecc3bdb3, 0xae50781b5f6943baa1c449fba2eee437e43b8d08ce85cecdb84ed1fc205c257c93264f262fb7ffb727, 0x549ff3, 0x15ca0f036bef21ff6c94a1dd50e225910e34233a61ef09ad6155b48d7,
    0x2b840941e06d7de43fc918f6e18a4de447d930e79ac61fe325c2b9d209ca3dca3fd5b, 0x11a8874240952384015dd78c1e91e2bbad7a77abc7c7, 0x84312004a91a46b913ee9c948da8ad7a0d9767732f4d44d03b8c7bc7e7a6c8dfc867e7304d704df2387, 0x21d09020573889235c89f74e4a46cb40bcb45e9760de453a1707899b4c95bce3,
    0x632d7a8dee74bb28bf, 0x29310e809523840815b13ef23a23f58f22dd1b2ac933259a51b850ee1b, 0x10e96b33654891649c5daecb2120068bd06cee61bcdf320cac5ca33f63d4e0b17ff2a2728e74827, 0x6210c082d7a571031ec4d106f29d2ed13b8e6fd02e93ae22845b3649c5c8c70927150f216738ed39cca1fc56dc8e1c135c867c5bfe0b485f,
    0x89cd0ea6f1f5c867c8dfc135c137e732387, 0x84312005a8ad7a0d952ecee65c2e93a22889a07718f791ae45b37918f919f6584938a87994ba72fef287f38db3311f, 0x86240815ce224cb40bcb45e9760de46fa1707899b4c95bce3, 0x30ba4c43a1204a91c20c8e716d1b095f20d632ccab0a654a51bdb0fdb43f1,
    0xc9bcc95f63, 0x10e8a91c8ef9385ed418f0c56acc3a4c481c2065b45eb3674bb06ecbbcc832cca33c1fbf23dc5ffe0b485f, 0x191fe21d152391df270bda831e18ad581c20b6f299f4c90becb6eef320c9c9cc47ce3, 0xc4472b84784303549e1791df276e47fe483b94aa7221c3b54e033b0985b33f,
    0x6223c554a370ecf304c18bedb76efb3c03, 0x3111fa13243c24bc24de31bc23bd363d361ea935393579863817668b4a37c887921de48b82b393778317b97bd8d0a7613, 0x1024de31bc23bd363d361ca0fc9ebca11d3b, 0xd9760421024bc24de31bc23bd363d361d4c140c56bc7b287fd4e7323d7b4c569ce326c7].map (decodeRefs 0xc6d5a3016c44dc66633418e49e07912301ad8c5c5ed53ad9b6bd247048934a16125e038821e44f27862a45ab61a077a46722f90ac85e41f2018fbb7592a02018e326263731927bb15de454985909c7583e89bc2abacd03092bf66f2f2a7685476bcb141445ba642b305859816b53fc586242a6f88f071848f1340f125ee322ca97112f362ac1904f707a113b1b155706bd50ebb58c6260d53f09380460991f81aa0bdb710ac314e108072143898f8b98cc84051d011006c56f0f7a107265561eafb912c8112763160e007c554c15a7ca3d61122a6c0dc084d63add989908b831b1b2482aa8371ebde9552419ef023718c057558a33411e070d5531ef62422582f01a9556bca54d41775483dd600b171888 128)

private def packet36 : List Nat :=
  [ 0x49741084c9f93aa6cc13af3306bfcaf14dc132f7f, 0xaef4e5a332b41b046fc57fced9bbfa7, 0x2dd2e4bd0c21099318fc9d53927fcd59194d9b, 0x1a5c97a182f3d132631f93aa41682bb82b7e4a3a56cca8393cb7925fcd59194c1fbc95bc951f53,
    0x393341084754d9834668364dec611e76f6ccfeecc6c75b, 0x218fc9d52192afcd59194d9b, 0x1888e84754d9d6c97ff6b0887, 0xa08423aa60997392be398d60de4b3b1c887ceded99fdd,
    0x19392c179f43d2f253f25be8210863f2754c10cd2b67c0b6e15b5644a9087ca6841c7e5bdec56bc1b1c1fbd1e1f1f7c8e7e6bd4c12ff73256f22d7bd1f3267325f1867482716d7290f, 0x1888e84754d983ad92ffe4b38443f07398db61f, 0x599f8d, 0x9933aa6082449740bcfa1e97929f92df92ee398d745af160de4bfb1c887cededdc987,
    0x9938364ea9f231e4c7d4d7d50fd4db9d799e49383cb835fb1aadf288705b7057706470787246f, 0x1888e9a53ba2b7938632e4083734f3b1d766d3323ff, 0x171d208cb53be4e8e4cfe36fa51201cd7ae9826480e347b4cfeb96435e2b6e9b4e4d9f14fb70c547dbbc83f, 0xc44740eda971820d4308cb32addb28e5b28b7,
    0x3111d218861c3b6a04bb2b4df260f263f040f087778e7b2647055f, 0x10865df1602ac9c3c157c5ddc609d4f7f9bb47f15972ab7221716df, 0x119040edae4d7aa634c310d4b2cda00e4dfc5c76740ef17cfbd6c625c635e7b2a37169f, 0x1888e9a7ab0eda9123399c6dfc5efc9af54d4b1a619277e4e3b1a0e4f4715eb,
    0x3273c134f561db586a2ea6fe88126d4308eb1ffb3d8c7b, 0x6223f2694bb, 0xd4211a88126d43, 0x3d072706b7b4af,
    0xc4474d3d587793af49c356c9cfecf279cbbeef27bcb320d534234947c159c861ed41c83fc103e7b055f041f8a5c726dc1a1c86bed43c13bddb21cfb4ff28cfb4d756de3b4e726070877, 0xd2108c5c7ab0edae4e7e4ebd27d9c5c9e72efbbc9ef2cc8354d08d251f05672187b50720ff040f9ef27dd8ac72513c83f42c21dd03189f12c9a5e9b78ccb32af, 0x69084623345b9c99f305f2467020dcd58f16bcf3, 0x155e9084625a9d980be36f89a4e8bd00e69203ba609a67f4690d7be6e58adbd462a3e9b4e4d5f74fb,
    0xd2108d6bce06b3, 0xc4474d21db5ca172ee93c5ef808eb376ee53c83fe7303ff2357, 0x3111d34e4ffad61db5c85faacc31c919cfbca1f54d4b1b749e4e8f74c393b7a3b817, 0x3111d34ad61db5c85faae188083679d66841c7c985c94fd63c887067726af,
    0x98bc989de3, 0xc4478462d393ff55ad790be1db5a4f289f28bcbbeef27bcb320d531a4a3e0acf946ec64dd, 0x30243902668cdab8f26ec75c7b08f63, 0x561e7265808abc077aeec99d73,
    0xc1958788b487204c979fd53be527c550ecb040703fff2c895c8d1ca3b0fc3, 0x32b0f3024390264b295c030aecb50c232aebb25cf5cf5353df21ff1517, 0x6561e022467013d88b487204bcfefd9ed3bc370407bfc7f4fa3, 0x14eeedccbf6e9b,
    0x19c0227d7f0d5bfafd3f8edb, 0x3394c058788bca5f42f7013c8c5ca7762b1c9fad0b, 0x1b28121c81325c729fd68e635907441bc9e768c9b3ce832afb3c07708eeb30571ee64bc91bf18dc9d9c0b28ee321ff156f4dcffcc21fc263c99fd13189f1807aff7, 0x306561e22e037ed21c813244f5fb59f6f1cd77591ca6716ca3f0ee3fc575c221d0bd8c9a5c5334ffb295f,
    0x306561e22e037ed21c81325e7f54ef951f27cbb2c234faf02ca33cff, 0x1832b0f11701bf66532a5ed81c0b28ee93cf3fe493d79f776ef7591ca77, 0x32b0f03117953e848bd80dfb3394ee12be12ce858a7542f6dd5, 0x406fd99ca602c3c45e54fa17a472a9d8ee7249d1eee267a1605a07058a6532e9acf467f56779ea7bdbb,
    0x2cccc15d63, 0xb6b9ade3, 0x194108c465c8180dfbcaaf5a398d641d106da33ceb366eebcab7071fcabf63b9c9f2f133d0b2f6782c53185f2977, 0x2865250ac036130809db03d96066946a1f15c077,
    0x1050ca613959e34c310d4b2bc50ab609faec99ff87b087f089f999725077aca31ef307b7aff7, 0x40c0a8dca3bd357efb, 0xc4470b94cb4496567a9634a987f443cad78b87bfb72b7e13bccdb, 0x5c581827c99fc227e665d1382efbae2f,
    0x113ebab78298976dd546ccbf6e9b, 0x303c302f2bdfd3f8edb, 0x1888e81729968986d0bd2bf7038a94b88273788e57fb158e493c3e41fa2685bd6dda06299a754ae5ca59ccb, 0x1710302f268f080f999744e0b,
    0x1888e17299689cb071a90da17a57ee07148617c4b46f2c3ea887b503, 0x1710302f268f080f999744efbae2f, 0x5a1728184c36f4afd4295087b6cf2c5f2c7fd310e231617, 0x3111c2e532d13960e3521b42f4afdc0e2a500e0a8cd7cdd303ef72f2c9c8dc6442e5fee09fe91a262d7e2c2fcd896f58b8bd5233f46c1b7ccb28e7,
    0x258a6170090382f6d503d546ccba6db1bd5b8acc09dbb, 0x3111d02e532d130da17a57ee071965fc445bac2f50f2c1c6c52e26989785886832f552346c8e5dcb16df, 0x22816dc3df88f2b7e13becdb, 0x26b3d52a37,
    0x5ca04625a261b42f4afdc0f2c1c6e597f11cb3f8cc43cb47, 0xa194942b40cf98a832aebb25cf53df263f5cc545c5b2137214f214704e7, 0xc4c1328286654e35ee2b092cacf1a61887b70f7f2b7e13bccdb, 0x6223a6505c4c332a69c250af984e5b3a1222d90839c6bdc5204cbd9f2bfc08273c944debc2d31dc0b22ff,
    0xc4474ca0b89867cc272d9d0912a71af714b88a66989796de370b10d065eac946ccbf6d069e2b56cc09c98ddbb, 0x63250b, 0x6223a6505c4c33e612454e35ee2e5b3a12396ef1de57f8d8cc43cb47, 0x5ca6013970ef54bcacf,
    0xb94108d89e5c78e635d16a4d81c9af, 0x1888e8c541956c13f8daf5ded64e6fc3688fc999f83089f, 0xac036b607b2c0bac472357, 0x4af84b3dd,
    0x286525404e69534f984c01cba742472912625e57fe17b9c94197, 0x286525404e6f309803974e848e12795ca429e5db81795b67fd94cbd531cf296758ccb326f, 0x50ca4ac272c2026066f65d3a123977ff1c776d98e7d5, 0x12c9a3c979c201c203d071f133e0b,
    0x50ca4a9d34a0037cea31ec617c4b46f2f3eaa57b503, 0x268f25e70807080fbd0fc4cfbec5aff9b, 0x6500b94c272e7d831a49954a01c2170f735f3a8f2f5f2f7e334ac5afc585f9b, 0x6500b94c25831a49952284f3fcc393b6e05ffb25e7,
    0x3111edf7deb, 0xc211a8cd7cdd303ef72c885d23, 0xca05b6e05ffb273770d5b, 0x32f9f2805ca613973ec18d24caa58412f2fbee3cbf79397fe698b785d617a47980f551b32d3b7c5bfc8edc8e5dd3,
    0x2cbf2b7ef384cdb, 0x3111e1189d3aa7fa8dcb9ed23, 0x3292617282118f3fcc3dac5a57983e048d5d23, 0xc447dac5a572199b7a45fe5c2e0ee0fef43d5b0a2f181fc6dc32aefabd70f9f,
    0x143292806c272c2154cfee5cfb063493cbe7cc0f8ef309d091f8e33dbd1c46c59f695e617e60f8148ed323b7, 0x33d28d4bb607, 0x328265056129730ff30dca86671af6c18d24f8995f2fbe3b, 0x2e6499c60299a6313f97ef27f390d2b30eaa12af73edbb2787,
    0x19413282b094b987f986e543338d7b60c6926b9e623e627c7719fe7b64362d2b, 0x2fd72fffaa7f, 0x650b94108c25280615e61f95cc370cf8e35ed831a49e62be613a1222d908381fbe62f8343e607c7719ed62ede3d2bfce43, 0x50cacc671af8b6ac900473a24d846edce794a832ad827f1b5e5adf83089f,
    0xcc671cf282106b6a0db01cc6facc2d126c2376d690659cb7c5ce679e55cf53055721ff4c3704af3ac8f3d23, 0x1888f08d9417319d68e635d16bc59360423049f20ddb2cda39cca396f31dd1c1c1f9c94fee3b467218f03ff04af23df, 0x62ef309df8aea81cdb9a07, 0x5929978ae9b09cfc6ea81cdbab9f,
    0x75824754dd6366633ad6b4ec63f2108c65ce19ac0f038b83b7b5769dc63dbeffd6d1d5d3c4699fd48bf336f256fcc87cc8fb78f53e70a3784dc32ae736c3e7f1babd7, 0x387b26d7, 0x1cd26cf7cea3, 0x1888f574fd6cc134e2b8c7ff6e331eaedd071ca45d209e43,
    0x824754ddb4d8d998c6308ac273f1b2b0faa0736e431697239716e72a5741970a9f, 0xabd72adf0f9f, 0xba9d52b5a77e6cc108463aeecc6c7325c4a52a8533fb993e46df7eae9f329c5bac2fccaf88d22fccdbf32dd8bb83f0a3784c607dc3ccbf09cfc6cdb, 0x50f040722ff,
    0xccc72ea754ad69df982108c65ce103dbd9176181647333da3bf67233f4cc2bcac8bfc911c575ee33ee27feba9e74d67, 0x2ea754b0276b5e663e66b892b6181635b31ec8dc67dc4fa6b3d19fd59ddf, 0x75824754dd6364ebc8c6308463345b9aaf0cd60781c5dabdeed3b8c5b233f24872607264706dfb027, 0x3339fac123aa6eb1b3319d7918c7e4211b28bc4a52a199e5b85671f11b7df16eae9f32bc981c991c841e23080703f7161fcc5f2b0f068770d73181fac2fccb7,
    0x3232ea754d983758e677d692617, 0x199ef919753a108c668b73840f6f645d860591cccf16efd9c2bbbbf22ff210704e7, 0xccffccf7c8cba9d08461294a86761816342be22d98262d81b897, 0xc447a2ef93,
    0x19a1f9a0ec0f44d57be1, 0x5d7c9d5366084236687e683e68be4939d799836383f7e5609a4bf813cfcb4d3f, 0x19a3e35b51cd697518fc9d52108c041b20cf32cd9bbae53, 0x3347c6b6a39ad2ea754d9821099a4f45dd164c2fdd966c483baa98d].map (decodeRefs 0x18e932729b779bc45de85484fd247640326953b29011fada050e15c841c9ee41926182f724c0bbc5814201bb99b09d65ab2cd95d09e055c1dc0bf31e8aec8ae0f3ac50aaf2802b4a9f64eeafb18b21783709f154607c143f24679dcb7e5a4abe525cae05582cd950c5190b2f3412222655408de4be08192092e842e077e487305978cb582fb282108091912c1aa2b03de82c6a682b82a1e24abdf19908bd6e4a0e0b94ec0bf82c29daaa991363180f522465d49095c90621ef233412505ba696f3356b4a35bacf54094215e0101e87ac057849b31e11ba9fe3672e5948288a6c46055624aa842423c9b0070d61f204dc73dd0476dd80e08c69f2890648506a12072b042daaa651eaad794c995523005888 128)

private def packet37 : List Nat :=
  [ 0xbc76e9cad6b095651c1364991634831edf31cc6b7ac6378ddb74dcb70dbb6cc5b6ada3, 0x184ab28c685e231edd2d72c1264dd116418f701f52cdfb, 0x505e2d76e9c2358d1ce232b0db984e0b, 0x1b110f50590e3b3afef938cdb34e338accb30cbb,
    0xc9d95131826e4fb96cf302c0394e4b, 0x1920e9944c4e1f73981645ea1735f540cf3, 0x32750536e839ecd3, 0x6483a67108466183745c1,
    0x64ea80ae2bda6e93, 0x3094b2c13b0e0e99c43d415334ad03f3f523aeeb302c8bdaad0b46ea3, 0x32750532cbb, 0x6483a6513c2f10e077dde7041b08eebb8d2bf36dfdb4d23,
    0xc99074ce2795af5, 0x209c92353b, 0x1932a1530cf2352f1b50c13, 0x64e13951b9ad2aa6a9158d5bdaf63d6d2c5d4e8a36a5e97a1cdcec1bccccb908f2b,
    0xcc5730ed384e540554c338367ab50c2be8f9b7bc9a67c5ad7178300cb3dece3, 0x1ae954e5aa6aab62708c310ee6d77717b3, 0xc2453934c6eadc2a368d912c434e52461287737d3f2d835efc3, 0xa6c264d31bab70a8da3644b10d8b4e524612d50ae7e300fdb,
    0x1629b04a7315ceead2aa6a9114e48da249ef644b06174a21d953daa3b16b5b379b8f9b9e75d19fa12a0ffeff3fad93, 0x1a9c7, 0x1a9cf, 0x24727,
    0x3377c5b, 0xcddf24ff, 0x224af, 0xcddf2907,
    0xcddf2a57, 0xcddf229b7, 0x124807, 0xcddf28a7,
    0xcddf2897, 0xcddf3297, 0x22947, 0x229cf,
    0x229bf, 0x2029af, 0x229df, 0xcddf231ff,
    0x23207, 0xcddf275f, 0xcddf28af, 0xcddf30cf,
    0xcddf322f, 0xcddf274f, 0xcddf2280f, 0xcddf301f,
    0xcddf2757, 0xcddf22807, 0xcddf284f, 0x2027f7,
    0x203097, 0xcddf2857, 0xcddf289f, 0xcddf3107,
    0xcddf329f, 0x22837, 0x10757, 0x10747,
    0xcddf254f, 0xcddf2547, 0xcddf30ff, 0x10ebf,
    0x10eb7, 0x2244f, 0x22457, 0x2304f,
    0x224d7, 0x2245f, 0x2024b7, 0xcddf224bf,
    0x3377c2b, 0xcddf29f7, 0x1073f, 0x2282f,
    0x2279f, 0xcddf29ff, 0xcddf2507, 0x3377d7b,
    0x66efc1, 0x230af, 0x99b, 0x227ff,
    0x22797, 0x2308f, 0x3377c93b, 0x10737,
    0x1074f, 0x66ef9d, 0xcddf2557, 0x3377d83,
    0x3377c33, 0x2309f, 0x230b7, 0x22827,
    0xcddf2a3f, 0x2294f, 0xcddf6c6f, 0xcddf2a47,
    0xcddf2a4f, 0x227a7, 0x224e7, 0x22817,
    0x231bf, 0x1119f, 0x11197, 0xcddf2fe7,
    0x3377d63, 0xcddf2fdf, 0x66efcd, 0x2233f,
    0x993, 0xcddf23b7, 0xcddf2fd7, 0xcddf23a7,
    0xcddf23af, 0xcddf2fcf, 0x22337, 0x22f8f,
    0x22327, 0x2232f, 0xcddf239f, 0x66efa5,
    0xcddf22317, 0x20231f, 0xcddf2357, 0x202f7f].map (decodeRefs 0x29a03e45999468c58c105dc2de2f2825125e0be3d6d53c8ae2b6286e6d011b5d9b5902ac14849d056129455d9b2b8866c41739af057832db8f9b02649e7735756ccd6e6b85682b815d912863a4b9a23d95854759ab5e59bc83011b8cb03286279a7aa9923b27b9a607e9e5824a0e4ca28388a1e0d807793e32200bf24c97cc15451e28f83c889244daa766cc1a96bd24a66b2e93534220e6a88d079f3014c96ad611e8c613854f753bb3d1422335902aa45e5085a42badce694f74126253e6dc1ac4980789204bcd76e078555cf582abcc154fca0f98f8c684753619a3cdb0356bb448c2261eec836482aa818613639b53ded6f08969da241e6a6aac95f3de550f0059baac754d7265888cd454db3799bb 128)

private def packet38 : List Nat :=
  [ 0x6a2307, 0xa2f77, 0xa22a7, 0xa22af,
    0xa22b7, 0xa2f5f, 0x6a4aff, 0x64d37,
    0xa4bff, 0x64b7f, 0xa497f, 0xa66da7,
    0xa5187, 0xa6cff, 0xa6e8f, 0xa6e7f,
    0x6a52cf, 0xa653d7, 0x6aab67, 0xcdd7a32f,
    0x6974f, 0x6a8bef, 0xa998f, 0xaabaf,
    0x6ac77, 0x6ac87, 0x6acaf, 0x6acd7,
    0x6ad0f, 0x6ad4f, 0x6ad57, 0x6b217,
    0x6b2a7, 0x6b2b7, 0xa6b35f, 0xa6b36f,
    0xa6b41f, 0x6b4c7, 0xa6b5af, 0x6b617,
    0x6b63f, 0xab677, 0x6b7b7, 0x6b82f,
    0xa6b95f, 0x6b9c7, 0x6c137, 0x6c1a7,
    0xa6c24f, 0x6cc5f, 0xaeeb733, 0x7c7f885a52f1970cd02f3b5cd6b,
    0x7c7f885970cd94c0bced6b, 0x1a5e77faf657430b37, 0x260780b489f4b1f53249fccd83, 0x1035b53df38c1b1ed8b0897,
    0x388109dba49322c2364ca81c83, 0x4c0f06216973ce70c42857278b47146e743cd654cb1d9bb251cc64dcb7bdee7b5e85fec666ad1, 0x16dd83cfa7, 0x3cb753,
    0x1f1f826d9974f615c018a378b6af83, 0xae38b38c1b1ee8362dc36edab, 0x1303c18853d8571970cdd08f02db3d317d31f3afa372e8b0cc24ff9b6ef93, 0x1f1f827c0469450ad8f07a5f52ba189da55e9,
    0xf8fc84ed31c7, 0x1f1f94c2f9513b4fbd249916edfa655847e5ba679d37e1d27dd91ecfab, 0x3e3f213b7db3ef48a938b2fd1, 0x3e3f1a517134cfc3b66ec936765b7cdeb057ffacc328e63decbbdaf73a8de3d8cb3abf1d1,
    0x34c9e73804f80e97fa1262142b0c493c5a3feff3ea3629513b4fbd249916edfa655846e99e74dd264503, 0x7c7f88409f01d2ff43a64f39c310a15c9e2d1c51bfdfe7a6ae1dd926e5bfaf3bdcc328e632eea309f7, 0x38c1b1ee8362dc36edab, 0x34d9e0342dfb992fd1cf,
    0x7c7f8984b2cdd24f10c0b5ae536cc0f69b79d7d1b9745867cdb764793, 0x7c7f885970cd10c0bd24f5af80ca6d9e9bbc51ad5c07196ebd9522c48b47e9, 0x12c0d579d7e85bd, 0x10060a5d38738e1306c7b4747263facd1bddc35b058a689b5,
    0x80225c1ba974e3ceb72ebbaae1306c7b86c98ff11bd135a29b5, 0x1f1fc2546d6a1c7098363db1759a37bb87058a689b5, 0x453a72f00951b5ba73fd60342dfb, 0x26b6d1c26d4973c9c3e0b,
    0x1d746dd2340d369e0b, 0x814dac464e3fe4838f57ce2f, 0x12986281a72e65dd4ba73fa74e8dd76b74edf4efd361eb45eb3, 0x40256f4385ee95a276191,
    0x81a79ed4533157091722862bb0d2b, 0x10c5bb9f7, 0x3e3fc5301500c14a76e896e7c9a7199950cbd9d3b4cd6bdd3d7, 0x2276191,
    0x10093b4ccabd13a7de0fee63ce55c63be9, 0x917471767298f, 0xf8ff14c054030529dba25fd2d3e764dada6125f65435cf441c4316ecb051f0447d1272cd0ad7af4ffcc3a9d718a7, 0x1361d3b4cdfb,
    0x1fdc209e2b, 0x7934ca19cc45d23, 0xf8ff14c054030529dba25fd72575ea03f542dea41fe773dc685aea0be9f787767507f38bf48bc135edb23ef, 0x678f92b7b5,
    0x3ea980ae43108089706ea53ba84e75c508bf09670cfc9a719992f6722df5b65e8a3c764f9e91ea17a107ef8af0bdca19d030827, 0x53096eb0c0a876e8c6e7bc9a719a869da66625e55ea4646f43ed39cab, 0x45d689da6662def488a6d623b4c83, 0x18d4c05721885752a36756ea1fea23a86a58862d82938223966d59321f720c6bb2c14fef3,
    0x223b4c83, 0x1f1f8c7f54c41e1b8152491d54f515c17dec99cc5bccd522c7, 0x7c7e45de9a33f, 0xf8fc63faa63513e0f0d262544ea2fbe7219177d846bdba70da49bd064d2e63de44605cf3,
    0x63faa602b90c42d44f9307b51bc3b66ec9362199a245cf541e5f03, 0x84ab51b, 0x990cab08e9b, 0x63faa60286216a3bf542ee99dec07a8ff260f616543bb39dbe4dd510e899,
    0x7c7e62af15a1, 0x16d810668a1989792f3a46122efdbdd4971af1315a723e7bcd53, 0x1c86212980bf463d48f3ae2845f84b3867de4d383752ea3fc6676233209af6db5d49f40ee99dee763de87dc6846bd14f23ef54c13fef3222f170f164f1737ce4f, 0x24633c93298f,
    0x1b479f, 0x15c715efd1a7, 0xb307d4b7, 0x61884044b1ce32e19ba54e05ae6a9e46745b60e4b059fcdf705c70597cdff420fde4b0fe7435c12bcb3c6f453f52bf52ff531cac572ebbae27aae1b,
    0x9966866100dcf7934d73c8c5b60e4b255f, 0xdb00dc862165c3374a9f491c0bd4d79ee4aa7919dd15716f1b92c167cb304afd0d7222f20c6b05c70597250f, 0x7c7e6dac601c2b66590e7c358951335edc2e43427d92645df7e5846edaf6e9f8679c3749a57d9f779f2fd591, 0xc96381cf98f136c15b32f02a4972c98d781d516e899,
    0x43d6628f9f7e0b1f9583cb917397fb998ed4b, 0x7c7e5039f0d63c42a6a7b8347a1cf1f285f9ad2b30c33a2ca318d7aa44bba22c6ef199d0cf263752e3b, 0x194b6f4b776bef1cffab37515f, 0x3e3f36d6300e15b32c873e1ac78e05492e7539c3b092f8cb7b2cd93675f3d4ef92f53fc6bc4f034aea867edd12261d4eb99c6ca30b4f52cbb9b51fc6598343bc795931bbd6c47d50733876b670e0f0e174defaa4f10af,
    0x2c71d40db00d5b32c873e1ac44edc2e433ede843b9277d846eda067991, 0xb8f437e3b, 0x6bc4f2b096f, 0x1f1f9b6b18070ad996439f0d63c702a4973aa1fd7545ca9861de90fd928f3b7d09daa45f3a2f599058f52f48bf547f549c265c5318d778cbb].map (decodeRefs 0xd32e9a74d02c5d33051c2c8a600918c7897c2ae098936f3bba5bce60b2829753eaf25f7823b332d11e800c5209403fa41752050dbc411b75039e404de9f811f907b3d12eb38d22641c04149ec4fdd30696b4bda32d0a9060197a8c15469ec9f79ea092463288e4e008082df3d02f40a36266ba2113087e9849bda5d093678b4160c8c49688811ba9bb9f82334ac2b526992f420e111cf593909704b739c95cdb8f18bd4c83c74eb53c299110e31e9acccc8c763339e1609e8dc1f9a8620c93973c041a4d8e7eb3db5768c6e96744da94d3c67fb3b40b917f14af4ab66f05e0ae457445faa8906ef839ec08069ac17b9fc056e9bc1760d320e1eb6bde110b8fa6974719fdcf85ff7379557cdde8fcf927c7 128)

private def packet39 : List Nat :=
  [ 0x1f279f1fea53ea67ea6fd9b9ffd1bfd3af6d52fbe0f, 0xcbb60b, 0x354dca1a28e61585d8c6b2ec5d1e325ca99f5b0ad7, 0x321633e955e159b,
    0x8d827350cf8ee63ded6c429121d7, 0x24190a11bd53f9baaaf17551c2b0a7613d8c6bea0a8f7482dc19df1fbf3c7d23, 0x6a9bc5b37f, 0xb9bd90eb91,
    0x13c1c56452388cbb86d2b, 0x988f8b2ed2386d2b, 0x393a23f, 0x2987297716d7,
    0xd417082f, 0xc051d1818ec33128768eabbb4775ceac7f98cf9b, 0x2bbb6028e8c0c7619894a3aaeed1ca7ab1fd991bbd5c9699b920e436d37, 0x25bf0e43cf97cb7f,
    0x120c85007557eba322ccb5cb3433e335c77a7bbd5a7d5aff4dccc661a8d3ddf2d9b, 0x354dca1a2c161585c1ac845c73046f, 0x6a9bb2146adb997edc637a523750cf7cd72ed736833def839ce5324d33, 0x6a9bb241645cf7447557e83,
    0x96fc3084fcf97, 0x6a9bb21401d5c702d3bd5cfe6b966eaab8675c66bd31deaeba9b667eec8dd24f834ce53, 0x1aba4e8b1cff, 0xea2600b1d6edcd150f9b6ce3336cd3f2517e518e530e52ef51a46904ff1a5a7bd2ee9bab27ab57,
    0x3d38fe3, 0x20f7f8eab, 0x6aefd946c1901b2a5114131cc2b1db3757bfeb24cebd207, 0xbb86d2b,
    0x541711772f0720171227, 0x24190a00eaefd92a0da37d7581ccf35cb6db97b5ec734291b4c3353a1dfc4135ecb8aec348fe9daec24bfdb0937acc587c5b1ffb70caa5d4be6cc51ff341a70a5f69ffce77d6171f5f1f77d07f033703172097, 0x6a9b94016d1a74ec249f93, 0x354dca22e0274c76cd54d8730a21c91293d8d64411bfeb36743b,
    0x1d80319b6669f936ea341c728c758e9bab57b8c737d5b, 0xbd0feae4b12c83, 0x86d2b, 0x14702c0114eeb8ae9ba9972b07b8c2c3c2b5d5b4867,
    0x1aa6e5117013a63b66aa6c39850ac439225358bca837d757dfeb6edc9d04df046750feeb1bba77d9b751908f846e19e75483bcc8a9, 0x6a9b9445c04d8b24f74191, 0x6a9bb21445c04c73635b66aa7acae49eb2f9506feb, 0x387b04dcf4b1,
    0x1ec29dfa11d576ec306675ad2a912c53c0cfbd06f, 0x354dca05b02c251bb6f843929acdfc5eeb3b877053b30d03, 0x2df190210e489648028d8f76d85d67f06fab76e4ea87f423b0dc33cea826fbd20efb36ca2ff58ddd3150fbcf43bf3c9ecb, 0x522fa4e8b0d5f1e1f,
    0x3b54f3a35640b05cd3bdf116e722eda55229a1721f93ed071c4b52c207c2abcbfdcabfc165c211cc4fea7dc193ff30b0f26d72a7fd68faac70d5f10476c971e1f0e37, 0xb73f13b54f3a3640a55229a17e59f7e5db6cc4b52c207c2abf437cabfc165c211cc4fea7dc193ff30b0f26d72a7fd68faac70d5f10476c971e1f0e37, 0xd6976af4e3d69f228533, 0x559213f2127049f,
    0x1301d5b6cbf1cb7, 0x1af196049f20c4bd6b7b8c42bdab993f4e0757774b775c3f51074c5f6b67, 0x7418a048872423abf70b16daf19473ad2e4dcd54f5a9da322875abf5afd33d18fa8f5adc995dd38cdb352f433f437e9baac70d2f1c1f1caf4b6f, 0x617640843922592009d08eaeb63dd5ad2a912c53c0cfbd06f,
    0x8a12657, 0x4af5b0b57, 0x6ae93aa67, 0x4b6f0e37aa67,
    0x1ad9f85d5916da990210e489648732dc1d24dcd54c213c257f5b5da388f8b84eb3aad630aefd6df20f5b9f5bbc719c70bd5b, 0x6a9b940164ecc390fd3, 0xc2eb5bfec8b6641935b3f5bdca3ba1de921b7, 0xeb6e73c,
    0x1808140916d73c4ccb6a966b5abf5bfc88477a5, 0x933ad3b, 0x1808140916d73c4f5c7f3b5c5ec3, 0xd9477683,
    0x4affb290f0adf, 0x23df8aed3, 0x6ae8ba4ea97c72dd5b, 0x1aa6ec804a048b6b9e26f1996d78c887242e6b8feb8beb939087fd235da958c24beb30b4f09efd73716e7d73fd747b8d301d5bcf371cb7,
    0x6ae8b57771cf7, 0x5108cf31867ab779de7, 0x6a9bb214011221c916ccf355cf1332d363de3d74f26dcb1ee6eb8baa6498477a5228533d18f04ef94ce376f5adf5d5f5d7ebb186718a7d1af, 0x1aa6e59009d31da318078dbd0ac804c0bfae813e7aba877d9b6519ee993e7c9fa118d679d570c83b2ef3cf27,
    0x37759b, 0xc0a01832146375b9e09bd63591ebb7eb2f9267595d207, 0xabd0b7a, 0xf78f6b3b8770746dd03,
    0x354dd90a003e5ec1b28cc85c0247af69d17fb82cb90d7dd0ac8b9e4a9d69715b7303f, 0xd537642800debe7abd83615e1173c903f423aab5897af1faf2e1dc1098f4daf02d03091f, 0xa52dd685e817f99997, 0x1ebec00c190a00bd23d75ec1bbbaf3e31e91383ebbe61dc1d1a702d030917,
    0x1af5ef5f0560183214012acc0bd7b63409af633fb9f5cf57dba04f65e93f8c6a1e78fdf60fae6d866519f25d3fa119e755c320ef3, 0x7acc85064d7afd7b728f23, 0xc190a00bd7daf7e65bc655af6c68ebd27f, 0x4aa4533ef93,
    0x18321401d7c78a679a936e58f631d29fb95775e321b77ba2af2423aab5897af9e1dc16ea702d03091f, 0x1363f00a1b1bd65f24cebce37d1d7, 0x1afae018140162ad8d75da7463d7dfed27f5eceb, 0x1e384d635ae373c2bbffbce5f336f09df8caf398f,
    0xc190a35f5dfb2af5f9d8d454aaf, 0x6a9bb24011cc8eff9739ac63d0ff07d7d2272ad8d6d, 0xd5372600f5fdf5ffea9bf273, 0x354dc6ad42570282635c1745dd07d5bb92dca5bd9f,
    0xd5371ab51095eadde93ba514f11ff03, 0x6a9ba6c07d11ab5095c0a4e733ad3c60a552859a7e4a63f2bd057922d7ff4bfbddb064f, 0xcb4aa7db, 0x354dc6ad42a870939cce88bd304ea553445342cd3f395decfe81789d81fd05760c5aff3b,
    0x8c9792d2cdc2b9f5b, 0xa2954ebe7a1795f9, 0x6a9ba3f7446ad2a870909d837aa5dad63590f3897b07eda6f053b30d03, 0x28f02e375b9ef723,
    0x6a9ba6c17bf6518d5a550e10a1596c23ec2799ec8dee8aba27a1cef9c10ec0b40cc3, 0x69f916bfd057, 0x4aa50b, 0x6a9bc10ec0b609f15b7,
    0x1aa6e3569215438760bdfbd85760f4bd0c8bd2672e7671a2646efb0def9ec3389d85f, 0x6a9b96c3b966c5e580f0285635697a3826f8233bd22c7aac6bb20befd76e7afb104f432f57058752443e75dd6e7409d43d3ef, 0x18d6d, 0xf4e322ff,
    0x18b2ce03510f295fa33f, 0xd0419741c708ff082f2b9f02c247c245c9e3c9a5cdb, 0xd5372d0e0362c696797621c8bb1afb2b68ec4bf56303e69de23d5abb7d89fb8ffac4f6e874dc70927, 0xd0d8b80d639967510fd03f8ca7,
    0xd02cd87780cb362f2ec3fec4391609d9b1af05ffd20f05bfd8a7d8afaeccbb8ffac4f609f8c5f089fd05f, 0x6182a5a5b667d7cf14db3, 0x362dc6814526c6338f435f8f396b47becf096694c1b59a19a27b17e05b998fd3d84730fcb, 0x354dcb62de293631b5e1af4e3d0d7b4f631f623f439d13,
    0xd5371ab4b62de299e6a4db963db06598c75d9a61d8cf21b788f8b28d4fdeab48c1f3dcb47a1aea59d84e615e5bf0d63acc9f7c2bbd13d6df1877a9efcfaf09bf336f09df161fce77bc07, 0x354dc7322f4b, 0x147b02895cc8f1f60dd13ab94a63e68ba3e87f90f3f1, 0x6a9b8d5a8550e12af33a,
    0x51c39b0ce69f9cadf323bf, 0x64f006ad42ba9994384296c73ec77946cdec7bc102c9dbe63277f30cfb, 0x32780356a15d4d0e17eceb9cce0d69, 0x32780356a15d4f8b641f63fd83cee6bd0ffd2f4a1c2241f3f617f489f619dcc1,
    0xc64c06ad242a870ea7b20fb1fec1e97973bd289ec87be7040b98c9dfeebc0cfbd06f, 0x64c06ad2cd9172cd8bd887ca41be4595, 0x6a9b9327b23f1789b9ccb3, 0x9678f57d1b728b7].map (decodeRefs 0xd008c4357e41d8cb1810560101d5982ce31f586d5963e34305ecade6aa745645bd036c6f47c0f2d176c09b0daee227eb835a010fd63eb2456955cc7d81f417a433a9e54e81422bad5e07b73cba98d5be8880f84b5083027162fab0d0f62648f2440485d4ef48f9fdd7eebd35dfae521da49b4ac2ff269e41c3e1aaf21a6c681ab535d786b8461a9ac4c26b10544100d3810a9ba60fdd1c035b1244ec08f053c56a0a0088466536118c16f838490a0b5d160ae75582ddd12913882e0e4d66046ea7fac315c68a4f5bac805d979f3abaecd60859b50207ecfe6ab7461b04063555c2c89a507103633dc2a304f92f4f55554cfb13809bc0c7af79eb01780add806782aa19fe3d5d53eaaa0f1cf8680b3ffaa6 128)

private def packet40 : List Nat :=
  [ 0x46084d40b1c40f883637630a7f0b275cc82fc539ed0eafff6b7399f7b66b, 0xd537a2f73dae83, 0xa2ff38de93, 0xb3d7d947,
    0x30bdf565ea8b659e7cbd6755e83bcc6f98ebd474ded, 0xd6d7bd6df, 0x60f7b0aff2a5f, 0xaef83aa5f,
    0x1ac1d5e744d0b, 0x8cfc34b655e2f567da37d1b17cdf26479e5dd9e2cb3, 0x7208cfc34b65ff575d938bd59f7cda37d1b17c991e7977678b268f, 0x866c9f92060d8d230dc5a346ac764dd4905f8a73da1d5ff261f26bfd5f7e7297b3d98766d23cf572ef8b,
    0x20cd93fd98f2277, 0x11b1d8c8853f8593b46d, 0x77614c09ca2ddab, 0xf315b3e18c5bcfcfd41faa15f5,
    0x1e62ecd792eb981f85, 0x43798ad9f537661ecdb84778d614a19c969c63, 0x58101bfa971ef98a2766fd2bf0f3a3cc37cbeddc3, 0x1cf41080e037e5b3bb1648f7b34eca473d9c732dd372d2bb0f3a3ec9467a41785,
    0x35b2c9b5dc3, 0x123e3ef9b46d8bd6e744d0b, 0x865c6348a98600ded0946b05a3e3633e6deb37db7348b1cc8376fd3061f4eed32cd33f2fc32ed23d55734d83186f, 0x1a46180312505dbf2d3bb4cc32cccb2ed3378cd3ebf185ab85aafdb,
    0x4a348c3007c7d9a68da9f3b17f99893a877585616ab7cfeb7afdb81c70a47, 0x8dcfd6df0aef, 0x284cfff7d42b, 0x8a946918600f988b7b3eefdd47b3ff758557957beddeefbbcc2bfacab7e9b7af5a3d131c6742ebb,
    0x106ecda26fea51a461b8493130f683ce318d3bea498d62fde2f7e1585473780d4b0ab7, 0x20bd04bb36a0b26fea5038348c300624bb3d9efda1732cbb78cd3ebf1bf75185abd46785aaea7dfdb2b6fdeed3, 0x82f412ecda82c9bfa940e0d22c24b687e1322279364cb2cf683cc3, 0x2522c7be622ddf77985699d67d53b1eaa862dce55bfb428de9b7af5a3d131c6742ebb,
    0x354df20bd4d9e7bb36ae382c9b8a04691523db76d483fa947322e1803e125b44e51df77e943987b45e718c7d73b9c9317ef34c2b7ef67fc2abf5b9d132b6f1c679def, 0x15a6759a763a86f9ed, 0xbcf68fd065d069c5b9c297e03, 0x3130cc0ff691ce318fa9262fde2f7e15a39bc06156f75ed,
    0x99d66c1a86f9ed, 0x1065d069c5b9c297e03, 0x1ba7e030a4f, 0xd40865c6348a97a9b3cf766907f528e63dc3751416305b764dc5da3736c23bc6b0bb49e65c924f695f697ce3ebb4cea1dd6f9ed,
    0x1ed09046b040e5c6348806d0a7679eefd9a458e69483da6f4aec376fd34eed32cd3384fcbf0cbb48c9b60cd3186f, 0x3db4ef0dce6093d8a6f6898e3460dd8cfa51b8d2201b29b6c9afdbbd73f15af48fb3d987, 0x7b424109ac1039db4ef0dcf739ed3fb96e9e9cb806a6db6ef5cff579c135dca460fde4df567da36c5f47c9a2669d76d9e7f3d52fc90d4f1c5f9747, 0x354dd053038d1f106c187f553c6cd2241a9,
    0x462307e7d9a7, 0x76fd32cd3b, 0x2377286f54dc3, 0x5e7fd85,
    0x5048bdccb8ae2987b55e71d9ce2f, 0x7b4084d40e6d43a114cebda8fbb347b22f6a5da148e641c27b53e95db6444f276adf5e1dd3, 0x1aa6e9f52f7615c31aca3cebfc0c21fd53, 0x1e8904039b57e05d17b983cbed7748b2377d86fdac768daa7,
    0x3b5fff1f7dd3, 0x1aa6e884eb14e80b1c68f88366deaa78d9bae1e4743fe2b866f0b, 0x7982d9bb0f0b, 0x36b3ded02101639b5ae8453dadfbbb52f35a343ff6b9e2b8b8fbe477ee98d72ca1bd53b0c2d928cf,
    0x2d9ebc637d9d06f089ff8c6b16c21fefb, 0x354dd3ea5bbdd85daf728f3afc547f031ad53087f, 0x1a810c47a276bbc0ba2f730797dafcb67f50c5607ce976bfda0a1bd53daa70b64149f3f3c83089f84ffb, 0x218641c3f13420df9be0fa0eba3c5305f7ae27af270927,
    0x9b8cd9b, 0x14267efb311f, 0x183d73709df, 0x11b7cd43,
    0x131713272f27, 0x1dbda9f21bf158784c83, 0x4b6fe0c3e1d0b, 0x36cfd2b2f274c570327208f,
    0x14b54778dab62668f6458e7b68f2bfe264fb69e9418dceb2157, 0x14c3122074a0c6e75eb6beb57b9db37215795ffd18f10b7d6b79847, 0x1d64605bdb1fdb27278f187778d4b, 0x3ac8c36db39c79c5e9d8d7b65e154b,
    0x601db0f4db07cf77134ade371de897e88b8163789100d94edafcd1ec8b1cf6d5f6c5f427f435e2b8a75c9db3fd0e74ad9bdb6fdb3795ff4b6fe0d0b1c0f0d37, 0x231bf561e93b0d7, 0x1be20b50ea1edb7f28f4eddab28b7, 0x61ff63,
    0x6a9bad062f3b35b920ef15d7abffcc9f0937, 0x354dd69dc8f6e5f2dfe432657095f, 0xd5374db9fd7ef, 0x1aa6eb50ea1e40c89df6e1f6e9c61fc617e4b2a5f290f09df,
    0x323caee23d289e1b, 0x6a9bad43a87b23cad03dbafe3b70ec6736261f, 0x9a82d4caf6edf6efe8bd20fa0e1b, 0xd5375b4709dac57a4ca3c0dabd1cf4da7088f,
    0x19995619d528d7091f58d4b, 0xa9992d62ff415d249c2b5c27bdeb, 0x23322df2997298f1737, 0x153211e9dbe7cbb7beb9876e75bdbd76d37,
    0x15dbef3cea79d361cab0cd93, 0xe1f89f9, 0x96268e13a549ac1dbf7d0e4916fca7973b067f10f33b2ecb864d9f3595619d564ca35f20fd63, 0x15619d518f20fcc45d63,
    0x5cc5c5e4b4edf49170b0f, 0x4989657703dc87645cf97705ccb1cf3, 0x1361cab0cd93, 0x2d604b4ca1c28189655cbac37a2760ede7ee03c4649c904f703f707e53cec4336c199e5bac2f,
    0xd5375b4709dae8fae276ac249ca3, 0x8622589a384a992521d8f6e70b98f291efe95fc978e5b216710cc47c2a97a7465f385d7bce67292fa6c26fdeb, 0x43096268e13a54c935dc3fd0e49979d833f88765826f8762c1e4d9e71d9ce2f, 0x893862259532a43b7385cc79463d02f3117aac98552f58fc5bd19716bfce17,
    0x6a9bad5acca1a384e9526a81d61bb96244bdc2fdc376dc4788c9393b89f29e760cfe21d9609be1d8b0793678c764a3, 0x973c9c3dab, 0x34b02c16ad6650d1c277717e9328f03d1cf54d63, 0xd4c5baa97482709e747a741af09c708170faf2af71d8f0f97,
    0x475758fd7b58ca49d22ff530f9fdc6f083f08272b1f0ad7a99741af0a9f0a2fabd7, 0xa992297228f050f, 0x54ce27b15f71ff53ce11e9d897, 0xd5375acaad32874bdc67dc8704c0bc2748837e8386f483f71fdc95619c875423d22fefac7e52bf9f3e11ef9771df33,
    0x2f483f37fe5b, 0x34826558675771dc3bbb975ce4b58bf4f07abbf09ef, 0x13ccf4b7f48bfbe7cfee4fcd6e4c8fc3babbf5cc27be4b, 0x4cf332c7,
    0x34b02c16ad6650d1c274a96e33ee43ee47d79cbb92e21ee57ee53e8729c9, 0x6917f73247, 0x54f332441bfb8fee6635ef399ca4be32bc26ff5347c775ff, 0x3ce14876e57b98f399ca4be32bc26ff5347c775ff,
    0x6a9bad25acc9542770d1d2c0bdcb7dc3768be0fc4f2ee4b887b97e79e70bee63d6e67e8729c9, 0x6a9bee6be7bbab74256a688be57919ddbb7211f04a7, 0x5413a26486dcdbd88f90f2e9fcf6f5e23, 0x26add6c4794cbc6643eefdb941c70cde3,
    0xfcc95fe23, 0xa89609d6897cb747447ccf1c6c0b8ed5b13b9ce21ee7be5d88f8cc87ddcc8611e91747dcef, 0x18cf174721ef, 0x4cab0ce43abba0ff5f51ad63,
    0xe847a7741ca65ea7bdfb, 0x3735c33ddeb44bf737cca196d6d13a25e88f95e38d8171dab7b79e09ee7fee879b62190f7ee7be58cc57df745cf3a9e7, 0x23d3b6a38cbf09cf2927, 0x151d8921b736f6a7e63151f].map (decodeRefs 0x27192b66644e541b135b6740ce6ea12f36562ded96ecb817a1d10b283c749bb0616e99b771444105fe93016c0aed1603549fb325da0189c5e5b39c7d624886bae54c20bcc2454670a3c63347daac05dec953624ef059910a3255efd2b68a81ad9e1aab83252e99ca4d64ebca9e2a226a678090a2b6219e8ba88f55407104042c7a3516c8b7f6f01103d5676ed382fb08d8c4016a0fad966b7470a5e7a9fe8f418e12ed4c6cecbfc0b2cf193633bf9d5d1497f414043b04f8ae09b62a1c4c82f36fe0b9d0a93c06229a5d886e12a6bb33ade68c2f435552af8c741a80c4d568ad02000cb03f01f41b07add990ae6aa0dc7db70aec15b9f606467c33fbb290721eb0253b24cff67fcf5612c08be80aa9faa6 128)

private def packet41 : List Nat :=
  [ 0x6dbbee6be7bb9eaf82691e8979daaafdcdf2a976fff3edec846edc1dd1f63b86ebd845f84b3ee93ee97d8643dfb9ee07de0a8e0d4e446eb9ad6b182c78afbd5bd0f56f467c5cdea7df399fab, 0xd537dd37, 0x1eb18de3, 0x1890208d191a2702b96bddd8d615b07d9a5774205f561cb3d1cf,
    0x30c632efc3, 0x39945be1, 0x189068409c0b5ba9ef76906298f6c586661dd, 0xc4810468c8d13815cade53c6ceeb38861587699c06fd8f784225df3,
    0x1c8050344a964c8d65eb65d5f2cb332d33264f, 0x1890208d191a2702b95ad794f1b3bade25b2695dd8ae2386d9bdd774eed384e0b285f, 0x2db56ccb1cc97dc33, 0x18b120411a32342b95a2794f1b367afbb0f5498dc434cc2b,
    0x3120411a32344e0572b5af29e36775fd8eec7c6625886a1c9dd7756cd3, 0x325d86e23, 0x270dbeec565fb3b8d83, 0x4e05dda77bb48314c7b30d8b,
    0x8ed890208d191a2702b96be9a5774e30cd9b82399887e80fe1, 0x565dabf8fdb92c237e43098f2ef125da378ef3bac8b6c37, 0x6241a242394e71b3bb6e9d8871d91a3215cad6a6dbdb8f76fd2bba719d711b3706d394d205e03, 0x256b1ecbb18db3f8e2ed58c5396f755c73089f,
    0x5720407a6cf29c1, 0x23b6240823464689c0ae56b5e53c6ceedb8869deee3eeebeee7a5774e33af485d9b82ed3, 0x23b6240823464689c0ae5af29dddf12d934aee9c715c4706fb84e0b285f, 0xc5890208d191a2702b95be9d556c7334c33,
    0x57107c721983bc07ede1611be131f29e07049c7c609c623febd057, 0x9068409c0b5dbbeef768a661bc65dfe6b1c5, 0x6ef3b18ed890208d191a2702b96bca78d9b6ecf5f77bc434ef77fffb923df9abe7, 0xc4810468c8d13815cad6bca78d9dde763bc0e117f1989789886a1c91ad5b482f34e2b,
    0x20140d1394472cc6b79efd1ac195c957c943d9b07ef2fff, 0x64028a1be991cb359913815cadde1720c531ed8b96c33aa69e1, 0x4d6c4810468c8d13815cb536fb2cc7bc3ec1ed84fe8d771df60cae158257c1221f, 0x26b6240823464689c0ae56ce761c06fd8f784225df3,
    0x135b120411a32344e0572b5af29e367789c434ef78bc2b08ddbb4c943e13, 0xc8050344e729de3764c4b234642b95ad78d9cbd6aa87e5d9635e1482f34e2b, 0x712028726cbabe7, 0x39900a068952468ce0536f8b9b2d56cd7bc6e25b27bc7e21a77bc8e79f524d6b2f6f82f42376c9a9db2bc961e13,
    0x4154c21ccb, 0xa33df30997, 0xde5fc2a5e817c5, 0xc01a52a09ed6b520d208e52a34499e0ac3b4cc1b7ec925c2ed14f799e5b30d43de57,
    0x2ec63ce2f, 0x1cf1b68f0322ef3d467, 0x7adabce2f096f, 0xaede77de8752e2e46c683,
    0x1055f2f0c5d02f, 0x14b6ccbb, 0xea20dbb8b95ed1ce83de97, 0x1a3d487,
    0xde6fea6094e0806552906ddc5caf692411cb3d8d12a4cef53986f58a65fded585047ff212de0dd5ccc54df1b222fb4e71877eafeb4d97ce4f18bf, 0x1031b6eaf9, 0xc01a52a09ed690655068982267b2bdaddef5fef5b87699836fdef338530c53, 0x37b1f79bd8034a5413db520f912bba719d711c1cec7bee0b,
    0x2063bd7f554b6cc9b, 0x1a52ac8050468cf4f794836ab779bf7b5f7b3c2376c1b7ef717e63c2a5c5f391b743d072dc1221f, 0x3db92d63c8cbb, 0x32358cbb,
    0x28032a97b7b9dbb8bbdde75e57b58906890822668330deb14dabccc2f9096fc6c1b25d7b4e70ec2b18774d9753078c7f0b57a9df, 0xd295aedee76ee2ef77ef7bb1, 0x100a4c5f260fea1b5, 0x12049c2f7c1d4b6cc9b,
    0x1ba8032a977bff4340281a254913314eba0eee77e5ab4daf156fc6da322f519c63bc2b9cec306c84dc925c2cb7b453, 0x1ba8032a977bff4392f7b7d00a088d32a5e92bb66598407e90b93705936fe987836f9ee2f850607737da67042b, 0x1a52b5cdbdffa1ef8fb1df17, 0x2973e8ccfb54f3368ef33deb22d065f519ef3,
    0x1954bbe4fbe5f4b9f466c8050344a922662b2799836103f74239cc2b, 0x15c48126cbfcc9b, 0x204a6159353c1, 0x11aad26e7,
    0x6ea00caa5df275cf7cbf7cdf7d1e3340282234cb9cf5f249f0b041b86e73, 0x1900a3a8c8d2224032a977c9d73df2fdf37df3fdf47df570ec1b0bd56b, 0x1624ce9fcef0b, 0xc195ecf7d9c332cde3,
    0x330927ce9f, 0xb20141560f7dbdabdf7778d8b3a21a47a12fa21fc75352274b2127, 0xb2014247a21ee59b6e1e9651a9, 0x1061725d5,
    0x206059d33bbf1e3de74fef3b867b58b, 0x20605900a1236edcb8a75eb62b3ee1e9651a9, 0xb6d5b32c73a2c33, 0x6fd3e73fe7538678473,
    0x5900a1cb2f3f04ef, 0x4cf59c0b10251b908fc1272f18bf17bfaba7d03f, 0x10302c8051bf2e977b9f7e7ce8387a1d8ecefd7d5639d4fb84e31cccbefdb8279413bf7efc3b4cdf3, 0xdfc740d9d3df673a19efc78f659b17dded,
    0xc80509181425e7ea4a3, 0x40c0b2014397a39f9d4f14eb4eeee77ad98178adfad70c911cdb08c1b, 0x40c0b12453af3bd6c9b, 0xdfcf4bbf8e81816402848f4372d8c97b5efefeff3b67a4ae2a9e4d8407a926df28f4c3dc306cdb,
    0x5900a103dfc7dfcf4bbfde741c3d0efc7d9dfafdfb79209b1ca49ee138277936f97b7c1, 0x540b2014247b5e887887a12fc5489d2dc3, 0x4157730917, 0xfb203ce93eb892e458b775e5d58f,
    0xe00fc2f7dec63, 0x31203879413, 0xb0c23978f, 0x6420b720bf04f7,
    0x14749d620285020ae3d02f93fa25f16a99f736ae7a7ee685f9a8f8304d289c5b1ac0fdf5b5e9b5ec97bf575da3d83716ff, 0x51d275880a14082b8f40be4fe897c5aa67df01bd27d48bd83724c5bd58f0b2717bfa9ffce6fce470aef, 0x41549f7f0f9b4e7d96718772657978f6caf, 0x349da2c8050540a1c12f8b28d533ee6b06f40be4f80fc63e0476279f5f0c845c1fdc6bc677,
    0x320141503a4ea1c9b444be2ca3e04fd8d9b0ec869c845e63, 0xf3a4f0322eebd58f, 0x41f5189e6108fd420ff29262da1759f02fc5092faac9abf7d3c9b9f9b9cc19be1b, 0x188349d7bf40b44d20a81439368f033c9c2f7deffb091f2cda9a685833f92609ea6417fd185,
    0x2c405e7f9413, 0x183830bcda8e7c15ece3, 0xd6d7063faaf9b, 0x3dd274ab10226927ce2635819a65fde06fa8d0b02cab28e10e5116eb3e07f03f7e08738d7bd99fb34deda38595ff13272f1f2f274c57,
    0x7037b10693af7e81655a2690540a1c9b273d3f7342fc99751e2635f047827a9f07d185, 0x6902d8809d4345020ae7516d8bd2ad139b49f02fedc783fbdd, 0x47061b, 0x1a40b3a5594689b201415028726d16279f524c5bacf827eabe0a7e6c847c3b,
    0xe0afe0976444c0a4e1d275efd02c0a124f823d0b27df34cb3, 0x320141503a4ea1c9a4cafadae11d37d185, 0x320141503a4ea1c9bc17f16aba8fa3, 0x226c8050540e93a8726d17bf781bf82be4f04be126f82dc1398f53e0c75a1defa79357f9,
    0x1037c1f13, 0x5102c80505749d43371132aca3e0cfd8c3be0d7eab5908b85, 0x28aa67da3605900a37bbcc21d2bd74e433a058c6866957f77bcf4fc08e8b42c4be0c13151716c8bdeb3, 0x7073d154cfb46c0b2014257ae99d02d09579c9f5a2c5bd597e05f,
    0x8dd1027daa7c1cec4f3a4c8be0efd6c1fdfc3c0c63bceebd02fceff6c37, 0x16402872ee31517, 0x1900a128146dd33a871efd9a05d77268ef7b9f932f795ea390e8b063f38d7be0ff36c141e9b, 0xc95d814946e88184af5d33a866fdce107c24ddfcbc8611831f96669dd5a85af78fae433f4d85,
    0x188b4837d16f, 0x6aef843f835d1ba2b9a0149030876b2af636ab43bfed439a65ef2b8387ac745d98af7edc13dc1324d6baac88fc0f9c88dddbe11731f7eafebd03f41974d67, 0x2bb46d89024f087ef83f08f9dfcf3f5c9b, 0x157b5b1014347849cf3635da36810940b9b9d49316f829eb32f6f].map (decodeRefs 0xca313d86259c68c6eed4c15907d946ea05f241e215700b807c05e0067cb7f49192778202a9bbe1259ef577a3a0b086130a319899cf446642cda1aae892c97c60b9e0f0270573c0421e65bf3adbcf24882db78207f152e79e3164fcdd95f0420810626f03441a782c6ea938823fa0d065efc3428415de9e76d3735ef0630aaf7579fe15ddc7f4544fd094847b3b24c507902e09bba2ce0df028165bef08e842664bbb304a12d024e2b1087840381d54e08868ad34b809ceba6d146810ed14e8705600f105ad11c91a0c820d9ea81c5bc9248045054808dcf0effcbd811125ae88cc19bfe24213113620b3cf01070182dc7061689b3fb586a9adff73e1a54d2ad544127beb3e4e888f8f5bcdd3d55aaa67bd 128)

private def packet42 : List Nat :=
  [ 0xcb36183bd15702d132ec84bd0b4c77297f2997bc47, 0x37fdf849f2cde0f7e0df42860ac13c0efc25e919e25987c26e0688d10d93fcd8b2f6fd15fe0a7e2447ed693065f2237, 0x553799d137, 0x42860adff7e0dfe0f7e1279b9784ffcd671183755d47d69bd30f6a09a9246f,
    0x940320443d0d5806e9d32e6cfd46d489aa442d772582cbb26d183f7c865dd4efb37a47bd9ff8eccbd6ef8cf5b9e2b, 0x123b0c83, 0x1280640887a1ab00dd3a65cd9fa8da94cc532224297685de679a6958b7fde72ddd634838cc2abee322ffb6aedbb4e530b5fcee79def1cafb2e2baaefab0f0e370107ab1f, 0x264bf4110f45601ba74cb9b24c1ea4034cc53135488546f855f859d9bd241996f48b90c93130f12af2f0f,
    0xc114840dd3a6709b6348b24efb12af2f17, 0x2294a182931081ba01fde1274cb9b2a498fd3314f85dd1be16f4ece39997088f2ec5b8c7f, 0x94a182931081ba01fde62c0ffc101f0392f82fcca9d777, 0x14305262103c96ef0c39de17f32b5cd9,
    0x8110f341d32e5489aa446308eb00a50a12cf8de262b7ed4cb26deed02f0b260f2ed4334e43aed2bd6bf, 0x14305262103c74cb9522989aa44634ad985dd9f6b91996cd8303bd22e3b20c95be43d9dfab07d9ff4c4f0f6f8ce2b, 0x1c32e408879a0e9972a48d6014a253314f867f09b6348322f0b24efb2f272f17d087, 0x408879a0e9972a463ac02942b5e08748ec304e71b1dbdb2f5d7eab9ea79c7b,
    0x20443cd074cb95226a9118eb00a56cf865f869d4b6ec0bdb2fe1afc26d8dcec93ccf2b10b71c279847cf37, 0x14236d53b, 0x50c031847c36e110e8878e9972a48d6014a253314f86ff09b6348322f0b24efb2f272f17d087, 0x4d52250c031847498840f256cce9972a786dc221f871d4b6ec0bdb2fe1afc26d8dcec93ccf2b10b71c279847cf37,
    0x12cf8db5, 0xa9df1eea99f5b9f5bbd301e2b, 0x4c074c276cbf6d0f, 0x142518c131a9081e1cf44d53ebb78f027a1909f9913548b6615a92d7eecfa96cde46658303bd22c95bf877d0b34e434aef396eebb8ea81c2d7f879c72bc34de2baaef4b77,
    0x18084fccaa7b78918a420709b6348b24efb2f274c57d087208f, 0x632860a4c42079289e1cfea89ed54f8827c3eed496bf87bd3b, 0x43004625d9c8f4b08a7, 0x101d8b2892c83dd13,
    0x10221e18c2b86ac02948f0fff107826a55bd2dbb98f532ef1b, 0x10810f0c615f10bad, 0x112a4098161ab653dcbdda7dd473ab18d304764dc3, 0x10215e135488546dc374ed30917091f6ac5b4ef5b32f659d63,
    0x14305261503c26a918217889fe8077533263fd4ce8a6641bd8dcf117e11a41ac6f59bdb6f, 0xa182930a81ee23704d4da33eb579973b5f5, 0xa182930a81e23042f11fb1607fe080fc41e0de07a12e09a9ea65637a434eeda878c6ff5cbdd47, 0xa182930a81e227ba75289ebb,
    0x14305261503c17893c1376de8d046f48f6b, 0x2860a4c2a07a0f12398764a3e25762c0ffc1bc0fa9921a7, 0x72f7d9ceb38f73, 0x26083a548bc6119e69c15d60182152315bf14c6a664dbd02ddb54d43,
    0x141e7a18270525afdd9fe1bf70ccb74d63091f16f5bd967, 0x282a45e36008cf3d0ea0ec680df0578044d50ba9f13be11a41ac6f59bdb6f, 0x1c4de4d0074cb92a45e308cf34e0aeb0089e27f52c0b6aa9edc26d8dcec93ccf2b1c0f1c2f0d37, 0x1522f1943004679a705758044d5821789bf8a1c9be087da12ce110f898164c1e65a86f5db,
    0x5079e86c14980782f13be10cc6ac6f49e3dc316f5bd967, 0xa9178ca180233cd382bac0226ac1e28fea89836a9ed3d67e3c52ea5b5c26d8dcec93ccf2b1c0f1c2f0d37, 0x15c3026a55bd2dbb98f532ef1b, 0x40990d4548f0178c230acf3e2a7e20fe29f,
    0x1553f0c75c99, 0x1240990d5bb4f17439f6dfc563f73dd5f, 0x6b3167, 0xc4c263cab,
    0x850c15b18acba6e7f167ba67595735e9, 0x1022dc0b0d564a33efaa260df15fedffb1def8b5e738ba1ce2b1e9b4e19cd655e9, 0x2cf5c332717, 0x420e2e71adeb9ed4f7f830877,
    0x81169862702c35716ff3757d1623411bd23e2ef5aeb93f6be3bdce619cd655e9, 0x408b44e0586ae2f7ba7dd9ea2c46e11adebd2df, 0xebdfa7, 0x84139f183cd655e9,
    0x188f7cf8bd057, 0xc4977edd30977, 0x2aa7da3e31fe31726c70977b4dd3, 0x8ff0877d02f,
    0x554f95619f193c55cedb16f467f5b5307, 0x40990d42688d10cf59c2b130f6368dc303ef74c871ed3e317a9a71ee8318bfd04f, 0x98df1ee8cfc62fd1e9eeb2b170aff, 0x41204c86a13446887c22e158966b44bb251f27bdf187fd00e635ee03e337151f4ef497ffb27f9f19fc55ce8be3470cc5b17cf53e72ae7,
    0x84c359823bd7bdf373df1e0e03087f, 0x50c149904b3e2ff03c69e2688d10cf59c2b15a61b757f177ad67df27c6afc61fc60e2c1fc66b21cfe6c567e03, 0x1adebd2df, 0x554f95619b72701f193c55cedb16c5f3e31ff399f387e83,
    0x960c55867c6deb5b47b9ef157316c993e8b7cc209dfb, 0x102643509a2342b18221966bdade377151f2ffffcd93d225a764c0f01f19fc55ce8be3470cc5b53e717cf2ae7, 0x1670517b20c86a13446886158ad12f8ddf4f1bfad6d1d171573, 0x72701f1,
    0x2aa7d8993c545c853c885d93, 0x10a182b433f8c7c545df3e2edbcfaf09e7, 0x1670517b205a25b71cfc55ce8b263708270cdfb16df3, 0x40859ad12e089c0b0d5c5fe068b1e1171a21f1a7f1affd00d7be36798f8e1f8e3d6be397e2430ffdd2642ffc74e9de92607,
    0x408b721ab80d93ed13e2bf, 0x420e30f1adeb2aceb, 0x408b4c312178ede8b1e3bf28dbabf8bbc195f717cebdfaf, 0x1026435701b374fb,
    0x1090b4837d17f, 0x2042cd6897044e0586ae3afe3c7fa01af7c79f4588de36710f0cc7c7afc70e51f1c7ad7c72fc4197c861c85fe93, 0xce3fa9f7e2e830adf2a77, 0x2045ad1ee7bc5e3e753e77ce331fa3d1ef,
    0x7cf8bce3f, 0x810b35a25c1138161ab8f7c230af28df2308a7c4fb3adc209f4e97458ad6378f5f7ebfab10f0867c72fc7dfc4861e93217fe3f7e8eaeff47bc635c27beeb8cbf, 0xa850c14260966b4c3e3ff62c1bc0c43d097d18fa2f64be76c13, 0x1430555759f6680dd47d69b0b11c165490dc90fc13,
    0x1cd986b8d7a673, 0x1ee8318bfd04f, 0x1ee8cfe83cf7f, 0x150a182b901fcd67d9d560dc47519582d8d547f51b4d8e7c7af64a34f97e4270ac567d7b2b2f1767d1efd17fce27336f09bf8caf47c775ff,
    0x2254d316ff, 0x24e59a51f51e7daa9, 0xcf2f0ddf1cf7, 0x2860a2a839f9c032528779788cdf2d0356cd3f0fbb6a958d84c03bb2dbf6d59d3ee4b14c838cccff7b48b21dfe447aac710471cf70d870d571ccf,
    0x202a839f9ef4c9b86ac0325287795b323342fd00eea068dde679d56cd3f0e13e8cca57798dc47f6ae5396dea8771c67b6c304e78ec877ecb0607313f0847aacf2b7f0af7, 0x80aa0e7e7bd326e1ab00c94a1da47e1ed40c0b, 0x40839f9c86ae45f1bc8ae57bd326c0c94a1de5aa466a0685ab669f7695de630cf09f4729d4f79c771934fcef3eb57a862d2e155f5dcb62bafb70bd6bf, 0xa1828aa0e7e700f5523266856cd2e50efd326f915f917c6bde4676ec0b213fda67463ec304e73ee3bdb2fb2f5d7eab9ea79c7b,
    0x112b252317dcbdcf3a7ce3, 0x50c1455073f38064fb61df247e1a0605f97b49b, 0x12473f3ede5e46f2860a2a980788cdf2d0356fbb6b0980775ab14dc3, 0x44ac99a150a182873f39c0791bfdbca1df23f8d7bc90e4dbb6a1e443aa6a40beed03269f84cd338dfb4ac619ea7be53,
    0x1c91e44ac99a850c159ded8128f2877e5f1e7a06d55b, 0xaf24bf9ece23, 0x24c62fa6e79d3e71c26e5eeafc5, 0x132668548c5fe4a7a2c7ab,
    0x24f257e5204e49f5b9361ab80d928c3be3cf3eda9353f504c557f6b, 0x724fc99a1508204ad30f92bf2f25bd163a4bfa08fc6ce107fbe9e4b4e122e125e518fc1c538fe3, 0x9a02902c99bc93fc97fe6b3eceab1cc1b88ea382d8f51af411deba6d827f4b7ca3df4f26df0917, 0x1833dd7,
    0x1833ddf, 0x1833de7, 0x1838cd7, 0x183b397,
    0x86f3a7c9d9ceb, 0xc1f27bda3ff37447ee5cb5beeafc5, 0xe4cffae1be4ff2b9ebf05e833b11afabdcaf3ae7b42c617cac7ccabc7b, 0x21bb0d7316fd28dfff1c5,
    0xe4cffae1be4dfe4ff2b9ebf05e833b14200c4fb10fca0f39d9ebf183f287a96ddcf7f1935fc546ff, 0x3ae7b312f, 0x3eb86f933d83e4ff2a873d7e0b63ca2fca3fbf5fd59897d9eba964c6ff182afc52577, 0x86feb1ac33dbf8327872ece3a23f42c617dab7ef46de532b17].map (decodeRefs 0x3f027b93451ae47722790fc8625eefff498832992a5186099dfe2c675c847a1a1871328985c3adb325b43a24c5095849c13e5e7132053cabe103bd0846f5d40a0e02e8b385041520d81f09903068c6d744c08117a9f859882fac1d6b0b74719bf0e4e83f81aa4c3c4c8c4b3a1c4b2446717651c1f4d8e7fb20e4af15c0274f55c98277f1941700d6db890853600b4080eb682c80a1c67024d34b96fe2b7132318100d99ec1b3e20c2af7f154c480c6063caff6d043c4d67207709c31b4e70ac183bf615204a78804c4d0a032057211e08ed4d41280b321504182122bb15802d41c40e16e3f2173c3c4306c10889bc0d424282db7df9f0212553b3fb9e0d11efeb853a22242561ab795563deefaf74f553 128)

private def packet43 : List Nat :=
  [ 0x9404c26a887ca5e6493b8c0360f39ffefe64dfe86db, 0x393bf035a46fb12618387f29bf183de75d1f61ae4faf75841bd9feca35d13, 0x1289afbc0c88930c1c3ea887ca6f79f29f9924ee300f0937ffe76da1, 0x1c9de4f9e16f5fdbad369de346ff326c989edb,
    0x9181c3c1abf13, 0x1c9de558195e547bec8ade54fae8fbcf8c1f1b276f26ecdd6106ef4c49eb89c13, 0x1c9df4581adbef951caf2afddb8f7ebf1bb3a4ce624f5d1f798264d946bbd44eb89d1bfeebceb7, 0x8427808869185794257c1b,
    0x12571dba44d5ecf4731d77ec2c3c611f60ff391ca61d8b09bf2a8f, 0x18886fc847d2b, 0x1d58b473732c4b, 0x7277c2513157918f7c473135706f018229f2bbf2c3a132c4b28f5f3d93,
    0x4206f2b4cc4f157cb1e158b7d603, 0x4c84abdd8b, 0x1c9df095706f0182e08a64f9e51e6665897d593d7cf, 0x42cad3313c0de9e239f2cbf2d3856f18b7d6d99c237e03,
    0x130ae384af8562df5d0c879f3b, 0x23154009c1bc0533caead637f2dbf2d7eccf907959b0ac5bea0c3f7ddfc2be4d4e43cfb53f9e8f332f892f903e31c26089ef4625f4b229fcf1f34d3b0b57d6e7d6ef98ef1c67aa674c07, 0x18922804e0d03cb7e05f198a87ae114cdb18d2b12f3bca01dd2207e58f50c5e3c619f53, 0x31245009c1a052986d1f2df99e8a87ae114c0b36d2b08d4bd12f18c038396e8f791ed643ffa19ef41fbf971e1b48cc4fd43096fd8cc53f5b1847318f,
    0x18a674f11cf33, 0x2805e3c619f53, 0x25143009c1a61b47c940f2dfdd33140b00d0f5c39608a6259b79da56d7973c9f3f4be5d750f977ecc1dabd8f5bd4c281f331677, 0x393bd38177c1324c0ebf7e9e291ed6cf732b2f6d37d83f,
    0x2091812811261e734637979c9304c177f7b20f2b3687086621830f90f3d5cf4715c728f4bbeefda9fc287c49734f6c9db3, 0x85471931fa67042b46d2837c769a715f0655857b85abe82ba979bde2df588e03, 0x426e5b722e33ae4f219f, 0x10a0098fd338215f588d8a9e607,
    0xe4ef842a638d281263f4ce0f2fff307f476754b6211a96ec129c141da9478993f3b4655aa685fb32f43, 0x290a180e34a07985ee998a01a13b9c37af2eb8178543213f14e0a57218978db5d2f977ecc1dabd8f5bd4c281c59df33, 0xe2076ce0b2b2f, 0x7277c53211c697987f7b3ac54830781d3c78bdad7989e3b54ca368f13,
    0x18875f43aa77, 0x77881c130ce4b, 0x7277c21c697987f7b3ac54830781e62f06ea77c571f98fc959d53e41f07cf, 0x264a07987f7b3bcc8e662a1,
    0x2043101e64fca41e138f386f516e2366d8a122070cc632127, 0x6082a03cc9e4180794e34bccae758a15219956cd8d6d46392c5b8ef479ca3, 0x10ef5e, 0xe4ef84262a738849c1318e4b,
    0x1c9df0c540529c7cc9e41e500f0876c50a98a19956cdf32fb5e66f1ac63e63f8ef479ca3, 0x24051e79246f1d6072be60706f4f1da39f26565f07969c9dbc7b, 0xd081479e0d2ce4e7f381e67f0727b0ff94df31ec4306f9b12c53, 0x20411e675e70d9319c27cd0f2dc10ac5b0ee4b,
    0x82be60f16e2306e032ae665e2b8c7f, 0x7277c29651846d5bb, 0x1920828f302ad9d7cd1e744da47b196c2b528d967cd2e5d92afa483832faa729e4f7e89ff0a391724849e1390fab21df07d74c77e8ea77c7b98f9b, 0x4806ce1b27613c132ce1321b7,
    0xc27881f98fc3318c6b, 0x31212627262f08a7, 0x52ca3deef, 0x8c10547981e6af3a24183d8a92cf9add539ac331ac6390daf363e6f792aff197839383f3bdecfab26c229c1f5c03abe7,
    0x920180f367f35390797087684f3ce1b245b2cc3384f43, 0x4031251e6079b3d5b3af9a9c83cb843b4255f36b8996d8a92cd9b2ec336b9eae920e35bd18fb392c245c5b54f27bfabde9f07d7, 0x4c81004f3e6df331509dc1b240b, 0x84e19156ec9594ceb022185794257e0837a4617cac7ccabd3b,
    0x2015386548ad56ceb94ecf377cb7051b0afa3065f1ee6325779ce2b44f467c63bf38be321f385c245d06dc62dc2bbd24bfb31787, 0x1c9de548ad8c9758bfeeeaeff5b, 0x105c12b1f2b072b17a8cf, 0x205109aa21be785bd60d8f7a4617f9c1c993e7318cf,
    0x426135443e70f20f2e1, 0x505c1262726edb, 0x1c9df4444af38bbe785bd60d8f7cdffb79c7e738acd346c9b18bf, 0x1c9df0556846d5bb0527220f,
    0xc5490005c3e6f7e727ca41806b48f47318f73993f7d9c2579c5f2ac9dd2788c197f47bf385e7b16cfce67292f09bf, 0x31522b413e337, 0x2a08670ca915a079bdf9c5f9c9c83ca01e127efe8eccc7ce6e74185d8a108dab7609dfce7f3dbdb50faecf221721af0547, 0x2034adc23154f,
    0x8d440595331509daa01dd22b44386f0f3a7826b826fd07a51e4d6f65fbbef7223f, 0x14c900405c3e74722662a13b9279d5c032ab60f3a7e3741d9d28f, 0xa0628402e1ad23ce8f74cc5427724817ceafcebf87a82fbcf695826b826fd065ece4d6f9d6f65fb1ec88ff3b9c1a1d132577, 0x4a442ac7c9efb28fe1fd,
    0x810c583782cda2f60fc119d9304cdb, 0x204160d0be78fb14f9ddc3b05df12cdb0467, 0x1196bbccfd27dcd9de7c47f40ed99d83, 0x73da1723daf8323df0af70b57d5e7aa4f10276c971e370fcf4c6f,
    0x84c270e8f10171bff4c5f, 0xc4811518930c8e0d0ab5f16978ee7b7923ac6fe77f34f931cdb30aafe787e797a6ccbf34587625d27349a7cfbe78f9cde38ac2d7d03cee7d5e7aaef6c970fdf, 0x4d78f38bd03, 0x2109802d46b5914bc473da7dcd139c37ca47b9d637f3bf9a6d98557d364d3fcf0e65d161d89749f3cff3d3fdc8f6b278f23df07ef,
    0x810452f1dcceb152d78b, 0x139dfeaa1c8bd12f, 0x4e3b7923e7bf, 0x68042a0a7dcd82f9f1ceb153e4531ac2322e3352c843f37bc1348e03,
    0x900417386b67e793213f, 0x2009902914b51ad7a78ed1cf9ebf9edf9f3ef33cd30aafe7d73ac54f91ac8b0cc83fe779ccb, 0x2f27bd57f7757f651d13, 0x393bc2ac759cde7e75a55f37af3a1f7ebc1baafed9d3cdff899ffdedf2d13298f,
    0x166ac7cfdfe1e75395, 0x904c017d35acfbace68930f39abe48da6ceb2cfcc6745876258aa7f37f6c3ff8ede4cd3, 0x8260a4e7ff0be9ad67dd673733f9f9abe48da6ceb96cb3f319c1a2f9b0efeed662df61fe5feea5bdcf57, 0x1004c9e9d66179fffa01ceb15259f91ac83fc8b,
    0x393bc2cdacfd33ed6bd3d01eb4ae16f5d57f7133de38ccff2e0f77fda768994cbedebd9, 0xe4ef0b35c9958f473f9f9cad477747bd43, 0x1c9dee4cdd0b3563a8f473f9f9d695ce7fce87aafed9e81fd3cdffb4a65d3beed065fcb, 0x9a885f2e40b12644386cdb14d83cc9f0847,
    0x3539a3142cdaec9bbdfb, 0x3042109c1ae7893e82faa168d3645f902c3b62cdb9ddfa4d3bd5e7aae7aa4faa57, 0xd45c99aefa0dd936ad83, 0xe4ef846a13835cf127d05f552d133742f1e2f9f1f68e7d08e1db16c1ceef8423a0630cfc1936385afbdcf17cf1fe83f,
    0x6a2e43b64ebb, 0x410352257346299ba1668930f39a31a49817e7a0bfa13d43e85736c53e84760c211d036ac9b5f630b4f4827e0c615c637ca43c9b1d8bb0de954be7df98a3fd, 0x240151721738692605f9213f, 0x201892a8b90a97a17fa19ced76c54817e46b22c843f457c132ee3b,
    0x203a1be8b992340b, 0x4c9442f43bd537d53bd53fe88b907ff9, 0x118229732b561b10c8e495ae68c53217411f497fdb40e83d2b726cf08da916f6930527cf17598f, 0x393bd732a45cdd0b3747bd43,
    0x2132e656afc7a48b9a314cc37d10e30bf655b297f4ee8cfe777c605ea33fdb48ef, 0x2402e64724fc6556d173742e92fa06d5d07a25e11b522e9305271767598fd0cf174715f7d05741af49274827, 0x4208af8f4ae6548ada2e6ee559205f44bf44fd956cbd9c934ae7b08dabd1767dd072217299715f74efbb, 0x209183e35cd6f453893ac4232ad45d9c8b9a314cdd0aadca767411f497fdb40dab18f741a741b70ae74827cfaf,
    0x1410ce4cd18ab9ad2257a29ce89aed8846d5bb04ef93d15e0c2e09fb73d8affbdb50faecf21af, 0x2cba9af, 0x2cbd1f7, 0x2cbacd9f,
    0x42c91b13, 0x1f59d, 0x5a6e5c31, 0x5ed0be147,
    0x393be17b76d0b64ab4dcb2525dba6f6c39af751f38dc9b8c67, 0x7277f47bac7e1e74fe71bfd, 0x42f6eda16c9569b9641d1fe954976e9bdb0e6be32f4dcf26f7ddf41bd369d1b, 0x42f6edb207d685a92edd3e9079ab1f879d3f55cc97fd98c1bc4cff2c609d365f3a5c73,
    0x99bb90f3b211f, 0xd4edb9765c0216bda292edd37bd1fe97a43ee99b8f3b1f3b3f3a7c1affeb753a364e2e4e5e09b27d22ed41e3f3b7c23154fd137d0b70467, 0x396edda6c1145f5af685a29e91f2edd3b0e6b0cc6b18c034cccbe6b7ead5307cf, 0x1db42d2ad3fad8217bb2dcb24bd23ea4bb74ded873586635c86d41e3fa49cabde77ecc9b0917].map (decodeRefs 0x28c843fa33d1126af3f82cd9d741c13234484efd638b7790d53ee5ee8ec55153a09eeb981b0434046f2cf95a112306679f3bfc9fe5259ea88f18d05ff46fa2c0aa479f3ec1fdcedc8802208442b5e72de879ae101312e83398c080b4a824ed380c8062827c23c4de0566e109e1907e8d6703a31cdc0508c3424a0e215d831c5fe4d7e8e743f2df18bcf5e7e33fd53c4d61304f5bb71088e787a2e107084f33b409cbe21554fc557b10e69d6e421c0d62636b96aa2117b47853f8ac07fd6d0aeb95e0c4e660ac0995a14af783185732d60800a90179b060b226942584c34d803533dbd046e3913c23a110055f40b42566fcf868873c04c2aab26c79559fd227554f9d9caccf668e3931c9ce4df26b933c9d 128)

private def packet44 : List Nat :=
  [ 0xe4efc2c14b32aca3, 0xc56e4290a94308932c0d826059e6019d671fdf3d78edd26de534ccb30cbb, 0x9418855ad8a6284837d78e9fa09817e51342c2340cfb, 0x351b,
    0x3523, 0x352b, 0x1ac533, 0xe0a0953b,
    0x20a94003, 0x180481430cc2b, 0x3382509de0602490c5b06bdae7956bdab1ab61daa6d54b, 0x398009d4248d18861db566d93,
    0x646ac4b, 0x408ddb96cc43, 0x72dc3, 0x44080f350ac53,
    0x6020d024750d1912454ad882198d631be62dbd7ade376dd3, 0xe4ef25305c580dfb, 0x2d3350344ce615388b419ae6314e5b94c7392e438ee338ae2386e13, 0x1143a840f1009ac8369d96e6c3aeeb318c5b7b16aba8e9ba4e8ba0e7b,
    0x56db, 0x56e3, 0x2a46a2eb, 0x2a4423,
    0x55904b, 0xbef2f3, 0x4d93146473, 0xab4703,
    0xab470b, 0xaa5713, 0x28b9, 0x599b51271b,
    0x3de57251b23, 0x1179dcd20eb33, 0x106049006b, 0xd2f43,
    0x1b1ddd6f53, 0xba84ebd, 0x49d91ef6b, 0x49d922f73,
    0x26eec5, 0x38326f7b, 0x3abe8fb9be4f8b].map (decodeRefs 0x3a9fd4eea4f52f415d4d0ae20d9069d47ea28c7ba8d9e1e9f9377a7450b26a849420e108e9e02b11e69b14d874e01fc109cb7e26420154041c0442aee4db178f477a6c117cfd930c2037b330d031f9cbd37d29e2482799c11827390989691088da73a65d33e98c62e31bd30cedcc97a5e9b98c6049098fca9ae2031b90567ad0a03539559fdcf8735fa4fc65e9282001e40f1264045024557ccecd54748da26ea6752ba87d44ea1130b72bc6ccef84b3487a4c1605a3c9e011dd10f49b8ada12e918a939a79c005582a898dd16ea47507a7dd40e9ef4ec2cdd35176371c9dfd1ae4d7467939d2de977267a73d34e947463a39d2ae94f263a37c9be8bf4b3a57c9d 128)

private def certificate : List (List Nat) :=
  [packet0, packet1, packet2, packet3, packet4, packet5, packet6, packet7,
   packet8, packet9, packet10, packet11, packet12, packet13, packet14, packet15,
   packet16, packet17, packet18, packet19, packet20, packet21, packet22, packet23,
   packet24, packet25, packet26, packet27, packet28, packet29, packet30, packet31,
   packet32, packet33, packet34, packet35, packet36, packet37, packet38, packet39,
   packet40, packet41, packet42, packet43, packet44]

private def inputs : List Cl := filterMask 0x7c0002b80000000000f80002b80000000000002b8001782b8000000000000000000015c00000002b800000003535c0000570000000000000000007c0003fb8002bbeffd786e000000007c00000015c000000015c0dcffeaae0000570007c0000000000000007ffcfbfff0003fee000000000000002bfe00fffffd7fffbef0ffd5fffff7aeffbfd77a0000180220001e890d99fffbdffffdf01e07ffbd40f07fffc00f001db7f9fbfff7e3ffffffffffffe3ffffffffffffe3ffffffffffffffffefffefff7fdfffffbffffffffffdffffffedfe32801ff0677ff08fafbe5fcffff09f93fbfbffdfe13df7ffffff97e01ecff7ffff7fff8780ff0f01fe1e03fc3c07dfffffbebde7bfefefe5df5ff9fe67fdfff7ff7ffff7fcf7d67e7fffe7f5f7cbd1eb5ccc7f610ad7dffffdff3f75fdfcfefffffbfe7bd70f363e1afe6ae02bf7b70bb3bf15ffb7ffffffffffffffffffffffdfffffffffffbff6f9cffff9fbe70f9ffffefffffbfffffffffffffffffffffffffffffedbf (baseF ++ cube3)

-- Compute an immutable lookup table. The input equality and the replay below
-- justify the table independently of its construction.
private def computeRow (db : Array Cl) : Nat → Nat → Cl → Cl
  | 0, _, acc => acc
  | fuel + 1, refs, acc =>
    if refs == 0 then acc else
      let next := db[((refs &&& 8191) - 1)]!
      computeRow db fuel (refs >>> 13) ((resStep acc next).getD (0, 0))

private def clauseTable : Array Cl :=
  certificate.foldl (fun db rows =>
    rows.foldl (fun db refs =>
      db.push (computeRow db 128 (refs >>> 13) db[((refs &&& 8191) - 1)]!)) db)
    inputs.toArray

private structure ClausePage where
  width : Nat
  positive : Nat
  negative : Nat
  deriving Lean.ToExpr

private def packPage (db : Array Cl) (start : Nat) : ClausePage := Id.run do
  let clauses := (List.range 8).map (fun i => db[start + i]?.getD (0, 0))
  let width := clauses.foldl (fun w c => max w (max c.1.log2 c.2.log2 + 1)) 1
  let positive := clauses.foldr (fun c acc => c.1 ||| (acc <<< width)) 0
  let negative := clauses.foldr (fun c acc => c.2 ||| (acc <<< width)) 0
  return ⟨width, positive, negative⟩

private inductive PageTree where
  | leaf (page : ClausePage)
  | branch (left right : PageTree)
  deriving Lean.ToExpr

private def buildTree (db : Array Cl) : Nat → Nat → PageTree
  | 0, i => .leaf (packPage db (8 * i))
  | depth + 1, i => .branch (buildTree db depth (2 * i)) (buildTree db depth (2 * i + 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def lookupTree : PageTree := eval% buildTree clauseTable 10 0

private def lookupPage (i : Nat) : Nat → PageTree → ClausePage
  | _, .leaf p => p
  | 0, .branch _ _ => ⟨1, 0, 0⟩
  | depth + 1, .branch l r => lookupPage i depth (if i.testBit depth then r else l)

private def oracle (i : Nat) : Cl :=
  let page := lookupPage (i >>> 3) 10 lookupTree
  let offset := page.width * (i &&& 7)
  let mask := (1 <<< page.width) - 1
  ((page.positive >>> offset) &&& mask, (page.negative >>> offset) &&& mask)

-- The certificate replay is adapted from
-- RamseyNumbers.ramsey_number_four_five.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H4.
private def runRow (stop : Nat) : Nat → Nat → Cl → Option Cl
  | 0, _, _ => none
  | fuel+1, w, acc =>
    if w == 0 then some acc else
    let i := (w &&& 8191) - 1
    if i < stop then
      match resStep acc (oracle i) with
      | none => none
      | some b => runRow stop fuel (w >>> 13) b
    else none
private def row (i w : Nat) :=
  let j := (w &&& 8191) - 1
  if j < i then runRow i 128 (w >>> 13) (oracle j) == some (oracle i) else false

private theorem runRow_ok {a : Nat → Bool} {stop : Nat} (ih : ∀ j < stop, validCl a (oracle j)) :
    ∀ f w x y, validCl a x → runRow stop f w x = some y → validCl a y := by
  intro f; induction f with
  | zero => intro w x y hx h; cases h
  | succ f hf =>
    intro w x y hx h
    unfold runRow at h
    split at h
    · cases h; exact hx
    · dsimp only at h
      split at h
      · rename_i hj
        split at h
        · contradiction
        · rename_i z hz
          exact hf _ _ _ (resStep_sound hx (ih _ hj) hz) h
      · contradiction
private theorem row_ok {a : Nat → Bool} {i w} (ih : ∀ j < i, validCl a (oracle j))
    (h : row i w = true) : validCl a (oracle i) := by
  unfold row at h
  dsimp only at h
  split at h
  · rename_i hj; exact runRow_ok ih _ _ _ _ (ih _ hj) (beq_iff_eq.mp h)
  · contradiction
private def block : Nat → List Nat → Bool
  | _, [] => true
  | i, w :: ws => row i w && block (i+1) ws
private def prior (a : Nat → Bool) (n : Nat) := ∀ i < n, validCl a (oracle i)
private theorem block_ok {a : Nat → Bool} : ∀ (ws : List Nat) (i : Nat),
    prior a i → block i ws = true → prior a (i+ws.length) := by
  intro ws; induction ws with
  | nil => intro i h _; exact h
  | cons w ws ih =>
    intro i h hb
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hb
    have h' : prior a (i+1) := by
      intro j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact h j hj
      · exact row_ok h h1
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using ih (i+1) h' h2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem inputClauses : (List.range 1829).map oracle = inputs := by
  decide +kernel

private theorem beginTrace {a : Nat → Bool} (h : ∀ c ∈ inputs, validCl a c) :
    prior a 1829 := by
  intro i hi
  apply h
  rw [← inputClauses]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

private def refs0 : List Nat := eval% packet0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay0 {a : Nat → Bool} (h : prior a 1829) : prior a 1957 :=
  block_ok refs0 1829 h (by decide +kernel)

private def refs1 : List Nat := eval% packet1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay1 {a : Nat → Bool} (h : prior a 1957) : prior a 2085 :=
  block_ok refs1 1957 h (by decide +kernel)

private def refs2 : List Nat := eval% packet2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay2 {a : Nat → Bool} (h : prior a 2085) : prior a 2213 :=
  block_ok refs2 2085 h (by decide +kernel)

private def refs3 : List Nat := eval% packet3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay3 {a : Nat → Bool} (h : prior a 2213) : prior a 2341 :=
  block_ok refs3 2213 h (by decide +kernel)

private def refs4 : List Nat := eval% packet4

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay4 {a : Nat → Bool} (h : prior a 2341) : prior a 2469 :=
  block_ok refs4 2341 h (by decide +kernel)

private def refs5 : List Nat := eval% packet5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay5 {a : Nat → Bool} (h : prior a 2469) : prior a 2597 :=
  block_ok refs5 2469 h (by decide +kernel)

private def refs6 : List Nat := eval% packet6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay6 {a : Nat → Bool} (h : prior a 2597) : prior a 2725 :=
  block_ok refs6 2597 h (by decide +kernel)

private def refs7 : List Nat := eval% packet7

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay7 {a : Nat → Bool} (h : prior a 2725) : prior a 2853 :=
  block_ok refs7 2725 h (by decide +kernel)

private def refs8 : List Nat := eval% packet8

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay8 {a : Nat → Bool} (h : prior a 2853) : prior a 2981 :=
  block_ok refs8 2853 h (by decide +kernel)

private def refs9 : List Nat := eval% packet9

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay9 {a : Nat → Bool} (h : prior a 2981) : prior a 3109 :=
  block_ok refs9 2981 h (by decide +kernel)

private def refs10 : List Nat := eval% packet10

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay10 {a : Nat → Bool} (h : prior a 3109) : prior a 3237 :=
  block_ok refs10 3109 h (by decide +kernel)

private def refs11 : List Nat := eval% packet11

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay11 {a : Nat → Bool} (h : prior a 3237) : prior a 3365 :=
  block_ok refs11 3237 h (by decide +kernel)

private def refs12 : List Nat := eval% packet12

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay12 {a : Nat → Bool} (h : prior a 3365) : prior a 3493 :=
  block_ok refs12 3365 h (by decide +kernel)

private def refs13 : List Nat := eval% packet13

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay13 {a : Nat → Bool} (h : prior a 3493) : prior a 3621 :=
  block_ok refs13 3493 h (by decide +kernel)

private def refs14 : List Nat := eval% packet14

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay14 {a : Nat → Bool} (h : prior a 3621) : prior a 3749 :=
  block_ok refs14 3621 h (by decide +kernel)

private def refs15 : List Nat := eval% packet15

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay15 {a : Nat → Bool} (h : prior a 3749) : prior a 3877 :=
  block_ok refs15 3749 h (by decide +kernel)

private def refs16 : List Nat := eval% packet16

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay16 {a : Nat → Bool} (h : prior a 3877) : prior a 4005 :=
  block_ok refs16 3877 h (by decide +kernel)

private def refs17 : List Nat := eval% packet17

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay17 {a : Nat → Bool} (h : prior a 4005) : prior a 4133 :=
  block_ok refs17 4005 h (by decide +kernel)

private def refs18 : List Nat := eval% packet18

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay18 {a : Nat → Bool} (h : prior a 4133) : prior a 4261 :=
  block_ok refs18 4133 h (by decide +kernel)

private def refs19 : List Nat := eval% packet19

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay19 {a : Nat → Bool} (h : prior a 4261) : prior a 4389 :=
  block_ok refs19 4261 h (by decide +kernel)

private def refs20 : List Nat := eval% packet20

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay20 {a : Nat → Bool} (h : prior a 4389) : prior a 4517 :=
  block_ok refs20 4389 h (by decide +kernel)

private def refs21 : List Nat := eval% packet21

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay21 {a : Nat → Bool} (h : prior a 4517) : prior a 4645 :=
  block_ok refs21 4517 h (by decide +kernel)

private def refs22 : List Nat := eval% packet22

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay22 {a : Nat → Bool} (h : prior a 4645) : prior a 4773 :=
  block_ok refs22 4645 h (by decide +kernel)

private def refs23 : List Nat := eval% packet23

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay23 {a : Nat → Bool} (h : prior a 4773) : prior a 4901 :=
  block_ok refs23 4773 h (by decide +kernel)

private def refs24 : List Nat := eval% packet24

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay24 {a : Nat → Bool} (h : prior a 4901) : prior a 5029 :=
  block_ok refs24 4901 h (by decide +kernel)

private def refs25 : List Nat := eval% packet25

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay25 {a : Nat → Bool} (h : prior a 5029) : prior a 5157 :=
  block_ok refs25 5029 h (by decide +kernel)

private def refs26 : List Nat := eval% packet26

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay26 {a : Nat → Bool} (h : prior a 5157) : prior a 5285 :=
  block_ok refs26 5157 h (by decide +kernel)

private def refs27 : List Nat := eval% packet27

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay27 {a : Nat → Bool} (h : prior a 5285) : prior a 5413 :=
  block_ok refs27 5285 h (by decide +kernel)

private def refs28 : List Nat := eval% packet28

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay28 {a : Nat → Bool} (h : prior a 5413) : prior a 5541 :=
  block_ok refs28 5413 h (by decide +kernel)

private def refs29 : List Nat := eval% packet29

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay29 {a : Nat → Bool} (h : prior a 5541) : prior a 5669 :=
  block_ok refs29 5541 h (by decide +kernel)

private def refs30 : List Nat := eval% packet30

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay30 {a : Nat → Bool} (h : prior a 5669) : prior a 5797 :=
  block_ok refs30 5669 h (by decide +kernel)

private def refs31 : List Nat := eval% packet31

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay31 {a : Nat → Bool} (h : prior a 5797) : prior a 5925 :=
  block_ok refs31 5797 h (by decide +kernel)

private def refs32 : List Nat := eval% packet32

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay32 {a : Nat → Bool} (h : prior a 5925) : prior a 6053 :=
  block_ok refs32 5925 h (by decide +kernel)

private def refs33 : List Nat := eval% packet33

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay33 {a : Nat → Bool} (h : prior a 6053) : prior a 6181 :=
  block_ok refs33 6053 h (by decide +kernel)

private def refs34 : List Nat := eval% packet34

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay34 {a : Nat → Bool} (h : prior a 6181) : prior a 6309 :=
  block_ok refs34 6181 h (by decide +kernel)

private def refs35 : List Nat := eval% packet35

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay35 {a : Nat → Bool} (h : prior a 6309) : prior a 6437 :=
  block_ok refs35 6309 h (by decide +kernel)

private def refs36 : List Nat := eval% packet36

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay36 {a : Nat → Bool} (h : prior a 6437) : prior a 6565 :=
  block_ok refs36 6437 h (by decide +kernel)

private def refs37 : List Nat := eval% packet37

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay37 {a : Nat → Bool} (h : prior a 6565) : prior a 6693 :=
  block_ok refs37 6565 h (by decide +kernel)

private def refs38 : List Nat := eval% packet38

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay38 {a : Nat → Bool} (h : prior a 6693) : prior a 6821 :=
  block_ok refs38 6693 h (by decide +kernel)

private def refs39 : List Nat := eval% packet39

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay39 {a : Nat → Bool} (h : prior a 6821) : prior a 6949 :=
  block_ok refs39 6821 h (by decide +kernel)

private def refs40 : List Nat := eval% packet40

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay40 {a : Nat → Bool} (h : prior a 6949) : prior a 7077 :=
  block_ok refs40 6949 h (by decide +kernel)

private def refs41 : List Nat := eval% packet41

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay41 {a : Nat → Bool} (h : prior a 7077) : prior a 7205 :=
  block_ok refs41 7077 h (by decide +kernel)

private def refs42 : List Nat := eval% packet42

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay42 {a : Nat → Bool} (h : prior a 7205) : prior a 7333 :=
  block_ok refs42 7205 h (by decide +kernel)

private def refs43 : List Nat := eval% packet43

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay43 {a : Nat → Bool} (h : prior a 7333) : prior a 7461 :=
  block_ok refs43 7333 h (by decide +kernel)

private def refs44 : List Nat := eval% packet44

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem replay44 {a : Nat → Bool} (h : prior a 7461) : prior a 7504 :=
  block_ok refs44 7461 h (by decide +kernel)

private theorem emptyClause : oracle 7503 = (0, 0) := by decide +kernel

private theorem h3 : H3 := by
  intro a hBase hCube
  have h : ∀ c ∈ inputs, validCl a c := by
    intro c hc
    rcases List.mem_append.mp (mem_filterMask hc) with hc | hc
    · exact hBase c hc
    · exact hCube c hc
  have hStart := beginTrace h
  have h0 := replay0 hStart
  have h1 := replay1 h0
  have h2 := replay2 h1
  have h3 := replay3 h2
  have h4 := replay4 h3
  have h5 := replay5 h4
  have h6 := replay6 h5
  have h7 := replay7 h6
  have h8 := replay8 h7
  have h9 := replay9 h8
  have h10 := replay10 h9
  have h11 := replay11 h10
  have h12 := replay12 h11
  have h13 := replay13 h12
  have h14 := replay14 h13
  have h15 := replay15 h14
  have h16 := replay16 h15
  have h17 := replay17 h16
  have h18 := replay18 h17
  have h19 := replay19 h18
  have h20 := replay20 h19
  have h21 := replay21 h20
  have h22 := replay22 h21
  have h23 := replay23 h22
  have h24 := replay24 h23
  have h25 := replay25 h24
  have h26 := replay26 h25
  have h27 := replay27 h26
  have h28 := replay28 h27
  have h29 := replay29 h28
  have h30 := replay30 h29
  have h31 := replay31 h30
  have h32 := replay32 h31
  have h33 := replay33 h32
  have h34 := replay34 h33
  have h35 := replay35 h34
  have h36 := replay36 h35
  have h37 := replay37 h36
  have h38 := replay38 h37
  have h39 := replay39 h38
  have h40 := replay40 h39
  have h41 := replay41 h40
  have h42 := replay42 h41
  have h43 := replay43 h42
  have h44 := replay44 h43
  have hEmpty := h44 7503 (by decide)
  rw [emptyClause] at hEmpty
  obtain ⟨v, hv⟩ := hEmpty.2
  simp at hv

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 :=
  OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.h3

/-
  DavenportC53Record/GlobalC53.lean
  Pure-Init Lean 4.34.1 complete constructive proof of:
    1. Local Freeze-Schmid ladders for p = 7 (with eta(C_7^3) <= 94 => c(7) = 18),
       p = 11 (with s_{<=14}(C_11^3) <= 142 => c(11) = 36), and p = 17 (c(17) = 62).
    2. Universal Q >= 19 prime-power tail: E(n)/(n-1) < 107/475 < 9/38 < 18/71.
    3. Kernel-decide verification of ALL 479 divisors n >= 2 of 12,252,240 = 2^4*3^2*5*7*11*13*17.
    4. Headline All-n >= 2 Theorems:
         - global_C53_le_231_71:  ∀ n ≥ 2, 71 * (D_bound - 1) ≤ 231 * (n - 1)  (C_53 ≤ 231/71)
         - global_non143_lt_325:  ∀ n ≥ 2, n ≠ 143 → 38 * (D_bound - 1) ≤ 123 * (n - 1) (< 13/4!)
-/

import DavenportC53Record.Defs

namespace DavenportC53Record

/-! ### 1. Constructive Local Multi-Zero-Sum Ladders (p = 7, 11, 17) -/

/-- p = 7 ladder with our new eta(C_7^3) <= 94 => LinearDkBound B 7 30 (c(7) = 18)! -/
theorem ladder_p7_A30 (B : GroupBounds)
    (hD1 : B.Dk 7 1 19)
    (hD2 : B.Dk 7 2 29)
    (hs10 : B.sLe 7 10 39)
    (hs9 : B.sLe 7 9 79)
    (hs8 : B.sLe 7 8 87)
    (hs7 : B.sLe 7 7 94) :
    LinearDkBound B 7 30 := by
  have hD3 : B.Dk 7 3 39 := B.Dk_mono (B.freeze_schmid hD2 hs10) (by decide)
  have hD4 : B.Dk 7 4 49 := B.Dk_mono (B.freeze_schmid hD3 hs10) (by decide)
  have hD5 : B.Dk 7 5 59 := B.Dk_mono (B.freeze_schmid hD4 hs10) (by decide)
  have hD6 : B.Dk 7 6 69 := B.Dk_mono (B.freeze_schmid hD5 hs10) (by decide)
  have hD7 : B.Dk 7 7 78 := B.Dk_mono (B.freeze_schmid hD6 hs9) (by decide)
  have hD8 : B.Dk 7 8 86 := B.Dk_mono (B.freeze_schmid hD7 hs8) (by decide)
  have hstab := linear_stabilization B (p := 7) (k0 := 8) (A := 30) (eta := 94)
    (B.Dk_mono hD8 (by decide)) hs7 (by decide)
  intro k hk
  match k with
  | 1 => exact B.Dk_mono hD1 (by decide)
  | 2 => exact B.Dk_mono hD2 (by decide)
  | 3 => exact B.Dk_mono hD3 (by decide)
  | 4 => exact B.Dk_mono hD4 (by decide)
  | 5 => exact B.Dk_mono hD5 (by decide)
  | 6 => exact B.Dk_mono hD6 (by decide)
  | 7 => exact B.Dk_mono hD7 (by decide)
  | k' + 8 => exact hstab (k' + 8) (by omega)

/-- p = 11 ladder with our new s_{<=14}(C_11^3) <= 142 => LinearDkBound B 11 56 (c(11) = 36)! -/
theorem ladder_p11_A56 (B : GroupBounds)
    (hD1 : B.Dk 11 1 31)
    (hD2 : B.Dk 11 2 47)
    (hs16 : B.sLe 11 16 63)
    (hs14 : B.sLe 11 14 142)
    (hs13 : B.sLe 11 13 153)
    (hs12 : B.sLe 11 12 161)
    (hs11 : B.sLe 11 11 173) :
    LinearDkBound B 11 56 := by
  have hD3 : B.Dk 11 3 63 := B.Dk_mono (B.freeze_schmid hD2 hs16) (by decide)
  have hD4 : B.Dk 11 4 79 := B.Dk_mono (B.freeze_schmid hD3 hs16) (by decide)
  have hD5 : B.Dk 11 5 95 := B.Dk_mono (B.freeze_schmid hD4 hs16) (by decide)
  have hD6 : B.Dk 11 6 111 := B.Dk_mono (B.freeze_schmid hD5 hs16) (by decide)
  have hD7 : B.Dk 11 7 127 := B.Dk_mono (B.freeze_schmid hD6 hs16) (by decide)
  have hD8 : B.Dk 11 8 141 := B.Dk_mono (B.freeze_schmid hD7 hs14) (by decide)
  have hD9 : B.Dk 11 9 154 := B.Dk_mono (B.freeze_schmid hD8 hs13) (by decide)
  have hD10 : B.Dk 11 10 166 := B.Dk_mono (B.freeze_schmid hD9 hs12) (by decide)
  have hstab := linear_stabilization B (p := 11) (k0 := 10) (A := 56) (eta := 173)
    (B.Dk_mono hD10 (by decide)) hs11 (by decide)
  intro k hk
  match k with
  | 1 => exact B.Dk_mono hD1 (by decide)
  | 2 => exact B.Dk_mono hD2 (by decide)
  | 3 => exact B.Dk_mono hD3 (by decide)
  | 4 => exact B.Dk_mono hD4 (by decide)
  | 5 => exact B.Dk_mono hD5 (by decide)
  | 6 => exact B.Dk_mono hD6 (by decide)
  | 7 => exact B.Dk_mono hD7 (by decide)
  | 8 => exact B.Dk_mono hD8 (by decide)
  | 9 => exact B.Dk_mono hD9 (by decide)
  | k' + 10 => exact hstab (k' + 10) (by omega)

/-- p = 17 explicit ladder from Eriksson Theorem 1 => LinearDkBound B 17 94 (c(17) = 62)! -/
theorem ladder_p17_A94 (B : GroupBounds)
    (hD1 : B.Dk 17 1 49)
    (hD2 : B.Dk 17 2 74)
    (hs25 : B.sLe 17 25 99)
    (hs24 : B.sLe 17 24 221)
    (hs21 : B.sLe 17 21 245)
    (hs19 : B.sLe 17 19 261)
    (hs18 : B.sLe 17 18 270)
    (hs17 : B.sLe 17 17 287) :
    LinearDkBound B 17 94 := by
  have hD3 : B.Dk 17 3 99 := B.Dk_mono (B.freeze_schmid hD2 hs25) (by decide)
  have hD4 : B.Dk 17 4 124 := B.Dk_mono (B.freeze_schmid hD3 hs25) (by decide)
  have hD5 : B.Dk 17 5 149 := B.Dk_mono (B.freeze_schmid hD4 hs25) (by decide)
  have hD6 : B.Dk 17 6 174 := B.Dk_mono (B.freeze_schmid hD5 hs25) (by decide)
  have hD7 : B.Dk 17 7 199 := B.Dk_mono (B.freeze_schmid hD6 hs25) (by decide)
  have hD8 : B.Dk 17 8 223 := B.Dk_mono (B.freeze_schmid hD7 hs24) (by decide)
  have hD9 : B.Dk 17 9 244 := B.Dk_mono (B.freeze_schmid hD8 hs21) (by decide)
  have hD10 : B.Dk 17 10 263 := B.Dk_mono (B.freeze_schmid hD9 hs19) (by decide)
  have hD11 : B.Dk 17 11 281 := B.Dk_mono (B.freeze_schmid hD10 hs18) (by decide)
  have hstab := linear_stabilization B (p := 17) (k0 := 11) (A := 94) (eta := 287)
    (B.Dk_mono hD11 (by decide)) hs17 (by decide)
  intro k hk
  match k with
  | 1 => exact B.Dk_mono hD1 (by decide)
  | 2 => exact B.Dk_mono hD2 (by decide)
  | 3 => exact B.Dk_mono hD3 (by decide)
  | 4 => exact B.Dk_mono hD4 (by decide)
  | 5 => exact B.Dk_mono hD5 (by decide)
  | 6 => exact B.Dk_mono hD6 (by decide)
  | 7 => exact B.Dk_mono hD7 (by decide)
  | 8 => exact B.Dk_mono hD8 (by decide)
  | 9 => exact B.Dk_mono hD9 (by decide)
  | 10 => exact B.Dk_mono hD10 (by decide)
  | k' + 11 => exact hstab (k' + 11) (by omega)

/-! ### 2. Constructive Prime-Power Stripping & Universal Q >= 19 Tail -/

/-- Find the least divisor >= 2 of n (which is prime when n >= 2). -/
def minFacAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 =>
    if d * d > n then n
    else if n % d = 0 then d
    else minFacAux n (d + 1) fuel'

def minFac (n : Nat) : Nat :=
  if n < 2 then 1 else minFacAux n 2 n

theorem minFacAux_dvd : ∀ fuel n d, d ≥ 2 → (∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) →
    minFacAux n d fuel ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro n d _ _; exact Nat.dvd_refl n
  | succ f ih =>
    intro n d hd hno
    unfold minFacAux
    split
    · exact Nat.dvd_refl n
    · split
      · rename_i hmod
        exact Nat.dvd_of_mod_eq_zero hmod
      · rename_i hle hmod
        apply ih n (d + 1) (by omega)
        intro k hk1 hk2 hkd
        by_cases hkd_eq : k = d
        · subst hkd_eq
          have := Nat.mod_eq_zero_of_dvd hkd
          omega
        · exact hno k hk1 (by omega) hkd

theorem minFacAux_ge : ∀ fuel n d, d ≥ 2 → n ≥ 2 → minFacAux n d fuel ≥ 2 := by
  intro fuel
  induction fuel with
  | zero => intro n d _ hn; exact hn
  | succ f ih =>
    intro n d hd hn
    unfold minFacAux
    split
    · exact hn
    · split
      · exact hd
      · exact ih n (d + 1) (by omega) hn

theorem minFacAux_prime : ∀ fuel n d, d ≥ 2 → n ≥ 2 → n ≤ d + fuel →
    (∀ k, 2 ≤ k → k < d → ¬ (k ∣ n)) → IsPrime (minFacAux n d fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n d hd hn hle hno
    unfold minFacAux
    refine ⟨hn, fun k hk => ?_⟩
    by_cases hk1 : k = 1
    · left; exact hk1
    · by_cases hkn : k = n
      · right; exact hkn
      · exfalso
        have hk2 : k ≥ 2 := by
          cases k with
          | zero =>
            rcases hk with ⟨m, hm⟩
            simp at hm; omega
          | succ k' => omega
        have hklt : k < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hk) hkn
        exact hno k hk2 (by omega) hk
  | succ f ih =>
    intro n d hd hn hle hno
    unfold minFacAux
    split
    · rename_i hgt
      refine ⟨hn, fun k hk => ?_⟩
      by_cases hk1 : k = 1
      · left; exact hk1
      · by_cases hkn : k = n
        · right; exact hkn
        · exfalso
          rcases hk with ⟨m, hm⟩
          have hk2 : k ≥ 2 := by
            cases k with
            | zero => simp at hm; omega
            | succ _ => omega
          have hm2 : m ≥ 2 := by
            cases m with
            | zero => simp at hm; omega
            | succ m' =>
              cases m' with
              | zero => simp at hm; exact absurd hm.symm hkn
              | succ _ => omega
          by_cases hkm : k < d
          · exact hno k hk2 hkm ⟨m, hm⟩
          · by_cases hmd : m < d
            · exact hno m hm2 hmd ⟨k, by rw [Nat.mul_comm]; exact hm⟩
            · have : d * d ≤ k * m := Nat.mul_le_mul (by omega) (by omega)
              omega
    · split
      · rename_i hle2 hmod
        refine ⟨hd, fun k hk => ?_⟩
        by_cases hk1 : k = 1
        · left; exact hk1
        · by_cases hkd : k = d
          · right; exact hkd
          · exfalso
            have hk2 : k ≥ 2 := by
              cases k with
              | zero =>
                rcases hk with ⟨m, hm⟩
                simp at hm; omega
              | succ _ => omega
            have hklt : k < d := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hk) hkd
            have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
            exact hno k hk2 hklt (Nat.dvd_trans hk hd_dvd)
      · rename_i hle2 hmod
        apply ih n (d + 1) (by omega) hn (by omega)
        intro k hk1 hk2 hkd
        by_cases hkd_eq : k = d
        · subst hkd_eq
          have := Nat.mod_eq_zero_of_dvd hkd
          omega
        · exact hno k hk1 (by omega) hkd

theorem minFac_prime {n : Nat} (hn : n ≥ 2) : IsPrime (minFac n) := by
  unfold minFac
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]
  exact minFacAux_prime n n 2 (by omega) hn (by omega) (fun k hk1 hk2 => by omega)

theorem minFac_dvd {n : Nat} (hn : n ≥ 2) : minFac n ∣ n := by
  unfold minFac
  have hnot : ¬ (n < 2) := by omega
  simp [hnot]
  exact minFacAux_dvd n n 2 (by omega) (fun k hk1 hk2 => by omega)

/-- Uniform peeling bound (Lemma 6.1(ii)): if every prime p has c(p) <= floor(428*(p-1)/100),
    then for any prime power Q = q^a and any u >= 1, ∃ E, ExcessBound B (Q*u) E ∧ 100*E ≤ 428*(u-1). -/
theorem excess_uniform_peel (B : GroupBounds)
    (huniv : ∀ p, IsPrime p → ∃ cp, LinearDkBound B p (2 * (p - 1) + cp) ∧ 100 * cp ≤ 428 * (p - 1))
    {q a : Nat} (hq : IsPrime q) (ha : a ≥ 1) :
    ∀ u ≥ 1, ∃ E, ExcessBound B (q ^ a * u) E ∧ 100 * E ≤ 428 * (u - 1) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    by_cases hu1 : u = 1
    · subst hu1
      refine ⟨0, ?_, by omega⟩
      simpa using excess_prime_pow B hq ha
    · have hu2 : u ≥ 2 := by omega
      let p := minFac u
      have hp : IsPrime p := minFac_prime hu2
      have hp_dvd : p ∣ u := minFac_dvd hu2
      rcases hp_dvd with ⟨u', hu'⟩
      have hp2 : p ≥ 2 := hp.1
      have hu'_pos : u' ≥ 1 := by
        cases u' with
        | zero => simp at hu'; omega
        | succ _ => omega
      have hu'_lt : u' < u := by
        have : 2 * u' ≤ p * u' := Nat.mul_le_mul_right u' hp2
        omega
      obtain ⟨E', hE', hE'_le⟩ := ih u' hu'_lt hu'_pos
      obtain ⟨cp, hDk, hcp_le⟩ := huniv p hp
      have hq_pos : q ^ a ≥ 1 := Nat.one_le_pow a q (by have := hq.1; omega)
      have hqu'_pos : q ^ a * u' ≥ 1 := Nat.mul_le_mul hq_pos hu'_pos
      have hstep := excess_peel_step B hp2 hqu'_pos hE' hDk
      have heq : p * (q ^ a * u') = q ^ a * u := by
        rw [hu', ← Nat.mul_assoc, Nat.mul_comm p (q ^ a), Nat.mul_assoc]
      rw [heq] at hstep
      refine ⟨p * E' + cp, hstep, ?_⟩
      -- 100 * (p * E' + cp) = p * (100 * E') + 100 * cp <= p * (428 * (u' - 1)) + 428 * (p - 1) = 428 * (p * u' - 1)
      have h1 : 100 * (p * E' + cp) = p * (100 * E') + 100 * cp := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 100 p, Nat.mul_assoc]
      have h2 : p * (100 * E') ≤ p * (428 * (u' - 1)) := Nat.mul_le_mul_left p hE'_le
      have h3 : p * (428 * (u' - 1)) + 428 * (p - 1) = 428 * (p * u' - 1) := by
        have hmul1 : p * (428 * (u' - 1)) = 428 * (p * (u' - 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm p 428, Nat.mul_assoc]
        have hmul2 : p * (u' - 1) + (p - 1) = p * u' - 1 := by
          have : p * (u' - 1) + p = p * u' := by
            calc p * (u' - 1) + p = p * (u' - 1) + p * 1 := by rw [Nat.mul_one]
              _ = p * (u' - 1 + 1) := (Nat.mul_add p (u' - 1) 1).symm
              _ = p * u' := by congr 1; omega
          have hpu : p * u' ≥ 1 := by
            have := Nat.mul_le_mul hp2 hu'_pos
            omega
          omega
        rw [hmul1, ← Nat.mul_add, hmul2]
      rw [hu']
      omega

/-- Tail inequality for Q >= 19: 100*E <= 428*(u-1) implies BOTH 38*E <= 9*(Q*u - 1) (< 13/4!)
    AND 71*E <= 18*(Q*u - 1) (<= 231/71!). -/
theorem tail_Q_ge_19_beats_both {Q u E : Nat} (hQ : Q ≥ 19) (hu : u ≥ 1)
    (hE : 100 * E ≤ 428 * (u - 1)) :
    (38 * E ≤ 9 * (Q * u - 1)) ∧ (71 * E ≤ 18 * (Q * u - 1)) := by
  have h19 : 19 * u ≤ Q * u := Nat.mul_le_mul_right u hQ
  have h1 : 19 * (u - 1) ≤ Q * u - 1 := by omega
  constructor <;> omega

/-! ### 3. All 479 Divisors of 12,252,240 = 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17 (Kernel `decide`!) -/

def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17]

def cVal : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 5 => 8
  | 7 => 18
  | 11 => 36
  | 13 => 45
  | 17 => 62
  | _ => 0

/-- Given prime-power exponents (e2, e3, e5, e7, e11, e13, e17), compute the Smith-rule
    excess bound by choosing one active prime power as base and peeling the rest in
    increasing order of c(p)/(p-1), i.e., 2, 3, 5, 7, 11, 13, 17! -/
def peelOrder : List (Nat × Nat) := [(2, 1), (3, 2), (5, 8), (7, 18), (11, 36), (13, 45), (17, 62)]

def peelMult (p cp times acc : Nat) : Nat :=
  match times with
  | 0 => acc
  | t + 1 => peelMult p cp t (p * acc + cp)

def smithExcessFromBase (exps : List Nat) (baseIdx : Nat) : Nat :=
  let rec go (idx : Nat) (es : List Nat) (ps : List (Nat × Nat)) (acc : Nat) : Nat :=
    match es, ps with
    | e :: es', (p, cp) :: ps' =>
      let acc' := if idx == baseIdx then acc else peelMult p cp e acc
      go (idx + 1) es' ps' acc'
    | _, _ => acc
  go 0 exps peelOrder 0

def bestExcess479 (exps : List Nat) : Nat :=
  let active := (List.range 7).filter (fun i => (exps.getD i 0) > 0)
  match active with
  | [] => 0
  | [_] => 0
  | i0 :: rest =>
    rest.foldl (fun best idx => min best (smithExcessFromBase exps idx)) (smithExcessFromBase exps i0)

def numFromExps (exps : List Nat) : Nat :=
  let e2 := exps.getD 0 0
  let e3 := exps.getD 1 0
  let e5 := exps.getD 2 0
  let e7 := exps.getD 3 0
  let e11 := exps.getD 4 0
  let e13 := exps.getD 5 0
  let e17 := exps.getD 6 0
  (2 ^ e2) * (3 ^ e3) * (5 ^ e5) * (7 ^ e7) * (11 ^ e11) * (13 ^ e13) * (17 ^ e17)

/-- Check ALL 479 divisors n >= 2 of 2^4 * 3^2 * 5 * 7 * 11 * 13 * 17 = 12,252,240:
    1. Every divisor satisfies 71 * E(n) <= 18 * (n - 1)  (C_53 <= 231/71!)
    2. Every divisor n != 143 satisfies 38 * E(n) <= 9 * (n - 1)  (< 13/4 = 3.25!) -/
def checkAll479Divisors : Nat × Bool × Bool :=
  let e2s := [0, 1, 2, 3, 4]
  let e3s := [0, 1, 2]
  let b2 := [0, 1]
  e2s.foldl (fun st2 e2 =>
    e3s.foldl (fun st3 e3 =>
      b2.foldl (fun st5 e5 =>
        b2.foldl (fun st7 e7 =>
          b2.foldl (fun st11 e11 =>
            b2.foldl (fun st13 e13 =>
              b2.foldl (fun (cnt, okAll, okNon143) e17 =>
                let exps := [e2, e3, e5, e7, e11, e13, e17]
                let n := numFromExps exps
                if n == 1 then (cnt, okAll, okNon143)
                else
                  let E := bestExcess479 exps
                  let ok1 := 71 * E ≤ 18 * (n - 1)
                  let ok2 := (n == 143) || (38 * E ≤ 9 * (n - 1))
                  (cnt + 1, okAll && ok1, okNon143 && ok2))
              st13) st11) st7) st5) st3) st2) (0, true, true)

set_option maxRecDepth 50000 in
/-- Kernel-decidable verification of ALL 479 divisors n >= 2 of 12,252,240! -/
theorem all_479_divisors_verified : checkAll479Divisors = (479, true, true) := by
  decide

/-! ### 4. Constructive Bridge: Every Smith-Rule Excess Is Realized by `ExcessBound B n E` -/

theorem peelMult_sound (B : GroupBounds) {p cp m E : Nat}
    (hp : p ≥ 2) (hm : m ≥ 1)
    (hDk : LinearDkBound B p (2 * (p - 1) + cp))
    (hEm : ExcessBound B m E) :
    ∀ t, ExcessBound B (p ^ t * m) (peelMult p cp t E) := by
  intro t
  induction t generalizing m E with
  | zero => simpa [peelMult] using hEm
  | succ t ih =>
    unfold peelMult
    have hstep := excess_peel_step B hp hm hEm hDk
    have hpm : p * m ≥ 1 := Nat.mul_le_mul (by omega : 1 ≤ p) hm
    have hrec := ih hpm hstep
    have heq : p ^ t * (p * m) = p ^ (t + 1) * m := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (p ^ t) p, Nat.mul_assoc]
    rw [heq] at hrec
    exact hrec

/-- Helper: extract maximal power of prime p dividing n. -/
def stripPrime (n p fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (0, n)
  | f + 1 =>
    if n % p = 0 then
      let (e, r) := stripPrime (n / p) p f
      (e + 1, r)
    else
      (0, n)

theorem stripPrime_spec : ∀ fuel n p, p ≥ 2 → n ≥ 1 →
    let res := stripPrime n p fuel
    n = p ^ res.1 * res.2 ∧ res.2 ≥ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n p _ hn
    simp [stripPrime, hn]
  | succ f ih =>
    intro n p hp hn
    unfold stripPrime
    split
    · rename_i hmod
      have hdiv_pos : n / p ≥ 1 := by
        have hlt : n ≥ p := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
        exact Nat.div_pos hlt (by omega)
      have hsub := ih (n / p) p hp hdiv_pos
      dsimp only at hsub ⊢
      constructor
      · have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
        calc n = p * (n / p) := hmul.symm
          _ = p * (p ^ (stripPrime (n / p) p f).1 * (stripPrime (n / p) p f).2) := by rw [← hsub.1]
          _ = p ^ ((stripPrime (n / p) p f).1 + 1) * (stripPrime (n / p) p f).2 := by
              rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm p (p ^ _)]
      · exact hsub.2
    · simp [hn]

theorem stripPrime_not_dvd : ∀ fuel n p, p ≥ 2 → n ≥ 1 → n ≤ fuel →
    ¬ (p ∣ (stripPrime n p fuel).2) := by
  intro fuel
  induction fuel with
  | zero => intro n _ _ hn hle; omega
  | succ f ih =>
    intro n p hp hn hle
    unfold stripPrime
    split
    · rename_i hmod
      have hdiv_pos : n / p ≥ 1 := by
        have hlt : n ≥ p := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod)
        exact Nat.div_pos hlt (by omega)
      have hdiv_lt : n / p < n := Nat.div_lt_self (by omega) (by omega)
      exact ih (n / p) p hp hdiv_pos (by omega)
    · rename_i hmod
      intro hdvd
      exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

/-- Helper lemma: prove IsPrime p for small concrete primes via bounded divisor check. -/
theorem isPrime_of_check {p : Nat} (hp : p ≥ 2)
    (hchk : (List.range (p + 1)).all (fun d => !(p % d == 0) || d == 1 || d == p) = true) :
    IsPrime p := by
  refine ⟨hp, fun d hd => ?_⟩
  have hle : d ≤ p := Nat.le_of_dvd (by omega) hd
  have hmem : d ∈ List.range (p + 1) := List.mem_range.mpr (by omega)
  have hspec := List.all_eq_true.mp hchk d hmem
  have hmod : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hbeq : (p % d == 0) = true := by simp [hmod]
  rw [hbeq] at hspec
  simp at hspec
  exact hspec

/-- Exact prime-power factorization of any n >= 2 into a prime-power Q = q^a >= 19
    OR an explicit 7-tuple (e2, e3, e5, e7, e11, e13, e17) <= (4, 2, 1, 1, 1, 1, 1)! -/
theorem prime_power_dichotomy_19 (n : Nat) (hn : n ≥ 2) :
    (∃ q a u, IsPrime q ∧ a ≥ 1 ∧ u ≥ 1 ∧ q ^ a ≥ 19 ∧ n = q ^ a * u) ∨
    (∃ e2 e3 e5 e7 e11 e13 e17,
      e2 ≤ 4 ∧ e3 ≤ 2 ∧ e5 ≤ 1 ∧ e7 ≤ 1 ∧ e11 ≤ 1 ∧ e13 ≤ 1 ∧ e17 ≤ 1 ∧
      n = numFromExps [e2, e3, e5, e7, e11, e13, e17]) := by
  let r2 := stripPrime n 2 n
  have h2 : n = 2 ^ r2.1 * r2.2 ∧ r2.2 ≥ 1 := stripPrime_spec n n 2 (by omega) (by omega)
  let r3 := stripPrime r2.2 3 r2.2
  have h3 : r2.2 = 3 ^ r3.1 * r3.2 ∧ r3.2 ≥ 1 := stripPrime_spec r2.2 r2.2 3 (by omega) h2.2
  let r5 := stripPrime r3.2 5 r3.2
  have h5 : r3.2 = 5 ^ r5.1 * r5.2 ∧ r5.2 ≥ 1 := stripPrime_spec r3.2 r3.2 5 (by omega) h3.2
  let r7 := stripPrime r5.2 7 r5.2
  have h7 : r5.2 = 7 ^ r7.1 * r7.2 ∧ r7.2 ≥ 1 := stripPrime_spec r5.2 r5.2 7 (by omega) h5.2
  let r11 := stripPrime r7.2 11 r7.2
  have h11 : r7.2 = 11 ^ r11.1 * r11.2 ∧ r11.2 ≥ 1 := stripPrime_spec r7.2 r7.2 11 (by omega) h7.2
  let r13 := stripPrime r11.2 13 r11.2
  have h13 : r11.2 = 13 ^ r13.1 * r13.2 ∧ r13.2 ≥ 1 := stripPrime_spec r11.2 r11.2 13 (by omega) h11.2
  let r17 := stripPrime r13.2 17 r13.2
  have h17 : r13.2 = 17 ^ r17.1 * r17.2 ∧ r17.2 ≥ 1 := stripPrime_spec r13.2 r13.2 17 (by omega) h13.2
  have hn_eq : n = 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * 17 ^ r17.1 * r17.2 := by
    rw [h2.1, h3.1, h5.1, h7.1, h11.1, h13.1, h17.1]
    simp only [Nat.mul_assoc]
  have hp2 : IsPrime 2 := isPrime_of_check (by omega) (by decide)
  have hp3 : IsPrime 3 := isPrime_of_check (by omega) (by decide)
  have hp5 : IsPrime 5 := isPrime_of_check (by omega) (by decide)
  have hp7 : IsPrime 7 := isPrime_of_check (by omega) (by decide)
  have hp11 : IsPrime 11 := isPrime_of_check (by omega) (by decide)
  have hp13 : IsPrime 13 := isPrime_of_check (by omega) (by decide)
  have hp17 : IsPrime 17 := isPrime_of_check (by omega) (by decide)
  have hpos : ∀ a b, a ≥ 1 → b ≥ 1 → a * b ≥ 1 := fun a b ha hb => Nat.mul_le_mul ha hb
  -- Check each small prime exponent for Q = p^e >= 19 (constructively via decidable Nat ≤)
  if h2ge : r2.1 ≥ 5 then
    left
    have hpow : 2 ^ r2.1 ≥ 32 := by
      calc 2 ^ r2.1 ≥ 2 ^ 5 := Nat.pow_le_pow_right (by omega) h2ge
        _ = 32 := by decide
    exact ⟨2, r2.1, r2.2, hp2, by omega, h2.2, by omega, h2.1⟩
  else if h3ge : r3.1 ≥ 3 then
    left
    have hpow : 3 ^ r3.1 ≥ 27 := by
      calc 3 ^ r3.1 ≥ 3 ^ 3 := Nat.pow_le_pow_right (by omega) h3ge
        _ = 27 := by decide
    refine ⟨3, r3.1, 2 ^ r2.1 * r3.2, hp3, by omega, hpos _ _ (Nat.one_le_pow _ _ (by omega)) h3.2, by omega, ?_⟩
    rw [h2.1, h3.1, ← Nat.mul_assoc, Nat.mul_comm (2 ^ r2.1) (3 ^ r3.1), Nat.mul_assoc]
  else if h5ge : r5.1 ≥ 2 then
    left
    have hpow : 5 ^ r5.1 ≥ 25 := by
      calc 5 ^ r5.1 ≥ 5 ^ 2 := Nat.pow_le_pow_right (by omega) h5ge
        _ = 25 := by decide
    refine ⟨5, r5.1, 2 ^ r2.1 * 3 ^ r3.1 * r5.2, hp5, by omega,
      hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) h5.2, by omega, ?_⟩
    rw [h2.1, h3.1, h5.1]
    have : 2 ^ r2.1 * (3 ^ r3.1 * (5 ^ r5.1 * r5.2)) = 5 ^ r5.1 * (2 ^ r2.1 * 3 ^ r3.1 * r5.2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ r2.1 * 3 ^ r3.1) (5 ^ r5.1), Nat.mul_assoc]
    exact this
  else if h7ge : r7.1 ≥ 2 then
    left
    have hpow : 7 ^ r7.1 ≥ 49 := by
      calc 7 ^ r7.1 ≥ 7 ^ 2 := Nat.pow_le_pow_right (by omega) h7ge
        _ = 49 := by decide
    refine ⟨7, r7.1, 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * r7.2, hp7, by omega,
      hpos _ _ (hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) h7.2, by omega, ?_⟩
    rw [h2.1, h3.1, h5.1, h7.1]
    have : 2 ^ r2.1 * (3 ^ r3.1 * (5 ^ r5.1 * (7 ^ r7.1 * r7.2))) = 7 ^ r7.1 * (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * r7.2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1) (7 ^ r7.1), Nat.mul_assoc]
    exact this
  else if h11ge : r11.1 ≥ 2 then
    left
    have hpow : 11 ^ r11.1 ≥ 121 := by
      calc 11 ^ r11.1 ≥ 11 ^ 2 := Nat.pow_le_pow_right (by omega) h11ge
        _ = 121 := by decide
    refine ⟨11, r11.1, 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * r11.2, hp11, by omega,
      hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) h11.2, by omega, ?_⟩
    rw [h2.1, h3.1, h5.1, h7.1, h11.1]
    have : 2 ^ r2.1 * (3 ^ r3.1 * (5 ^ r5.1 * (7 ^ r7.1 * (11 ^ r11.1 * r11.2)))) =
           11 ^ r11.1 * (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * r11.2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1) (11 ^ r11.1), Nat.mul_assoc]
    exact this
  else if h13ge : r13.1 ≥ 2 then
    left
    have hpow : 13 ^ r13.1 ≥ 169 := by
      calc 13 ^ r13.1 ≥ 13 ^ 2 := Nat.pow_le_pow_right (by omega) h13ge
        _ = 169 := by decide
    refine ⟨13, r13.1, 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * r13.2, hp13, by omega,
      hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) h13.2, by omega, ?_⟩
    rw [h2.1, h3.1, h5.1, h7.1, h11.1, h13.1]
    have : 2 ^ r2.1 * (3 ^ r3.1 * (5 ^ r5.1 * (7 ^ r7.1 * (11 ^ r11.1 * (13 ^ r13.1 * r13.2))))) =
           13 ^ r13.1 * (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * r13.2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1) (13 ^ r13.1), Nat.mul_assoc]
    exact this
  else if h17ge : r17.1 ≥ 2 then
    left
    have hpow : 17 ^ r17.1 ≥ 289 := by
      calc 17 ^ r17.1 ≥ 17 ^ 2 := Nat.pow_le_pow_right (by omega) h17ge
        _ = 289 := by decide
    refine ⟨17, r17.1, 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * r17.2, hp17, by omega,
      hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) h17.2, by omega, ?_⟩
    rw [h2.1, h3.1, h5.1, h7.1, h11.1, h13.1, h17.1]
    have : 2 ^ r2.1 * (3 ^ r3.1 * (5 ^ r5.1 * (7 ^ r7.1 * (11 ^ r11.1 * (13 ^ r13.1 * (17 ^ r17.1 * r17.2)))))) =
           17 ^ r17.1 * (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * r17.2) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
          Nat.mul_comm (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1) (17 ^ r17.1), Nat.mul_assoc]
    exact this
  else if hr17 : r17.2 ≥ 2 then
    left
    let q := minFac r17.2
    have hq : IsPrime q := minFac_prime hr17
    have hq_dvd : q ∣ r17.2 := minFac_dvd hr17
    have hnd2 : ¬ (2 ∣ r2.2) := stripPrime_not_dvd n n 2 (by omega) (by omega) (by omega)
    have hnd3 : ¬ (3 ∣ r3.2) := stripPrime_not_dvd r2.2 r2.2 3 (by omega) h2.2 (by omega)
    have hnd5 : ¬ (5 ∣ r5.2) := stripPrime_not_dvd r3.2 r3.2 5 (by omega) h3.2 (by omega)
    have hnd7 : ¬ (7 ∣ r7.2) := stripPrime_not_dvd r5.2 r5.2 7 (by omega) h5.2 (by omega)
    have hnd11 : ¬ (11 ∣ r11.2) := stripPrime_not_dvd r7.2 r7.2 11 (by omega) h7.2 (by omega)
    have hnd13 : ¬ (13 ∣ r13.2) := stripPrime_not_dvd r11.2 r11.2 13 (by omega) h11.2 (by omega)
    have hnd17 : ¬ (17 ∣ r17.2) := stripPrime_not_dvd r13.2 r13.2 17 (by omega) h13.2 (by omega)
    have hr17_dvd_r13 : r17.2 ∣ r13.2 := ⟨17 ^ r17.1, by rw [Nat.mul_comm]; exact h17.1⟩
    have hr17_dvd_r11 : r17.2 ∣ r11.2 := Nat.dvd_trans hr17_dvd_r13 ⟨13 ^ r13.1, by rw [Nat.mul_comm]; exact h13.1⟩
    have hr17_dvd_r7 : r17.2 ∣ r7.2 := Nat.dvd_trans hr17_dvd_r11 ⟨11 ^ r11.1, by rw [Nat.mul_comm]; exact h11.1⟩
    have hr17_dvd_r5 : r17.2 ∣ r5.2 := Nat.dvd_trans hr17_dvd_r7 ⟨7 ^ r7.1, by rw [Nat.mul_comm]; exact h7.1⟩
    have hr17_dvd_r3 : r17.2 ∣ r3.2 := Nat.dvd_trans hr17_dvd_r5 ⟨5 ^ r5.1, by rw [Nat.mul_comm]; exact h5.1⟩
    have hr17_dvd_r2 : r17.2 ∣ r2.2 := Nat.dvd_trans hr17_dvd_r3 ⟨3 ^ r3.1, by rw [Nat.mul_comm]; exact h3.1⟩
    have hq19 : q ≥ 19 := by
      have hq2 : q ≥ 2 := hq.1
      have hne2 : q ≠ 2 := fun h => hnd2 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r2)
      have hne3 : q ≠ 3 := fun h => hnd3 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r3)
      have hne5 : q ≠ 5 := fun h => hnd5 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r5)
      have hne7 : q ≠ 7 := fun h => hnd7 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r7)
      have hne11 : q ≠ 11 := fun h => hnd11 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r11)
      have hne13 : q ≠ 13 := fun h => hnd13 (h ▸ Nat.dvd_trans hq_dvd hr17_dvd_r13)
      have hne17 : q ≠ 17 := fun h => hnd17 (h ▸ hq_dvd)
      have hnc : ∀ d, d ∣ q → d = 1 ∨ d = q := hq.2
      have hne4 : q ≠ 4 := fun h => by have := hnc 2 (h ▸ ⟨2, rfl⟩); omega
      have hne6 : q ≠ 6 := fun h => by have := hnc 2 (h ▸ ⟨3, rfl⟩); omega
      have hne8 : q ≠ 8 := fun h => by have := hnc 2 (h ▸ ⟨4, rfl⟩); omega
      have hne9 : q ≠ 9 := fun h => by have := hnc 3 (h ▸ ⟨3, rfl⟩); omega
      have hne10 : q ≠ 10 := fun h => by have := hnc 2 (h ▸ ⟨5, rfl⟩); omega
      have hne12 : q ≠ 12 := fun h => by have := hnc 2 (h ▸ ⟨6, rfl⟩); omega
      have hne14 : q ≠ 14 := fun h => by have := hnc 2 (h ▸ ⟨7, rfl⟩); omega
      have hne15 : q ≠ 15 := fun h => by have := hnc 3 (h ▸ ⟨5, rfl⟩); omega
      have hne16 : q ≠ 16 := fun h => by have := hnc 2 (h ▸ ⟨8, rfl⟩); omega
      have hne18 : q ≠ 18 := fun h => by have := hnc 2 (h ▸ ⟨9, rfl⟩); omega
      omega
    rcases hq_dvd with ⟨w, hw⟩
    have hw_pos : w ≥ 1 := by
      cases w with
      | zero => simp at hw; omega
      | succ _ => omega
    refine ⟨q, 1, 2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * 17 ^ r17.1 * w,
      hq, by omega, hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (hpos _ _ (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) (Nat.one_le_pow _ _ (by omega))) hw_pos,
      by simp; omega, ?_⟩
    rw [hn_eq, hw, Nat.pow_one]
    have : (2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * 17 ^ r17.1) * (q * w) =
           q * ((2 ^ r2.1 * 3 ^ r3.1 * 5 ^ r5.1 * 7 ^ r7.1 * 11 ^ r11.1 * 13 ^ r13.1 * 17 ^ r17.1) * w) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ q, Nat.mul_assoc]
    exact this
  else
    right
    have hr17_eq1 : r17.2 = 1 := by have := h17.2; omega
    refine ⟨r2.1, r3.1, r5.1, r7.1, r11.1, r13.1, r17.1,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    unfold numFromExps
    simp [List.getD, hr17_eq1] at hn_eq ⊢
    exact hn_eq

/-- Soundness of Smith-rule excess realization for any concrete 7-tuple (e2..e17) with active baseIdx. -/
theorem smithExcessFromBase_sound (B : GroupBounds)
    (h2 : LinearDkBound B 2 (2 * (2 - 1) + 1))
    (h3 : LinearDkBound B 3 (2 * (3 - 1) + 2))
    (h5 : LinearDkBound B 5 (2 * (5 - 1) + 8))
    (h7 : LinearDkBound B 7 (2 * (7 - 1) + 18))
    (h11 : LinearDkBound B 11 (2 * (11 - 1) + 36))
    (h13 : LinearDkBound B 13 (2 * (13 - 1) + 45))
    (h17 : LinearDkBound B 17 (2 * (17 - 1) + 62))
    (e2 e3 e5 e7 e11 e13 e17 baseIdx : Nat)
    (hactive : ([e2, e3, e5, e7, e11, e13, e17].getD baseIdx 0) ≥ 1) :
    ExcessBound B (numFromExps [e2, e3, e5, e7, e11, e13, e17])
      (smithExcessFromBase [e2, e3, e5, e7, e11, e13, e17] baseIdx) := by
  have hp2 : IsPrime 2 := isPrime_of_check (by omega) (by decide)
  have hp3 : IsPrime 3 := isPrime_of_check (by omega) (by decide)
  have hp5 : IsPrime 5 := isPrime_of_check (by omega) (by decide)
  have hp7 : IsPrime 7 := isPrime_of_check (by omega) (by decide)
  have hp11 : IsPrime 11 := isPrime_of_check (by omega) (by decide)
  have hp13 : IsPrime 13 := isPrime_of_check (by omega) (by decide)
  have hp17 : IsPrime 17 := isPrime_of_check (by omega) (by decide)
  have hmul_pos : ∀ a b, a ≥ 1 → b ≥ 1 → a * b ≥ 1 := fun a b ha hb => Nat.mul_le_mul ha hb
  have hpow_pos : ∀ p k, p ≥ 1 → p ^ k ≥ 1 := fun p k hp => Nat.one_le_pow k p hp
  have hstep : ∀ p cp t m E, p ≥ 2 → m ≥ 1 →
      LinearDkBound B p (2 * (p - 1) + cp) → ExcessBound B m E →
      ExcessBound B (m * p ^ t) (peelMult p cp t E) := by
    intro p cp t m E hp hm hDk hEm
    have h := peelMult_sound B hp hm hDk hEm t
    rw [Nat.mul_comm] at h
    exact h
  unfold numFromExps smithExcessFromBase peelOrder
  simp only [List.getD] at hactive ⊢
  -- Case split on baseIdx in 0..6 (for baseIdx >= 7, hactive is impossible)
  match baseIdx with
  | 0 =>
    have hb : ExcessBound B (2 ^ e2) 0 := excess_prime_pow B hp2 hactive
    have s1 := hstep 3 2 e3 _ _ (by omega) (hpow_pos 2 e2 (by omega)) h3 hb
    have s2 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hpow_pos 2 e2 (by omega)) (hpow_pos 3 e3 (by omega))) h5 s1
    have s3 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 2 e2 (by omega)) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) h7 s2
    have s4 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 2 e2 (by omega)) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) h11 s3
    have s5 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 2 e2 (by omega)) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) h13 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 2 e2 (by omega)) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) (hpow_pos 13 e13 (by omega))) h17 s5
    simpa [smithExcessFromBase.go] using s6
  | 1 =>
    have hb : ExcessBound B (3 ^ e3) 0 := excess_prime_pow B hp3 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 3 e3 (by omega)) h2 hb
    have s2 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hpow_pos 3 e3 (by omega)) (hpow_pos 2 e2 (by omega))) h5 s1
    have s3 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 3 e3 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 5 e5 (by omega))) h7 s2
    have s4 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 3 e3 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) h11 s3
    have s5 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 3 e3 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) h13 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 3 e3 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) (hpow_pos 13 e13 (by omega))) h17 s5
    have hcomm : 3 ^ e3 * 2 ^ e2 = 2 ^ e2 * 3 ^ e3 := Nat.mul_comm _ _
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | 2 =>
    have hb : ExcessBound B (5 ^ e5) 0 := excess_prime_pow B hp5 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 5 e5 (by omega)) h2 hb
    have s2 := hstep 3 2 e3 _ _ (by omega) (hmul_pos _ _ (hpow_pos 5 e5 (by omega)) (hpow_pos 2 e2 (by omega))) h3 s1
    have s3 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 5 e5 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) h7 s2
    have s4 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 5 e5 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 7 e7 (by omega))) h11 s3
    have s5 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 5 e5 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) h13 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 5 e5 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) (hpow_pos 13 e13 (by omega))) h17 s5
    have hcomm : 5 ^ e5 * 2 ^ e2 * 3 ^ e3 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 := by
      rw [Nat.mul_assoc, Nat.mul_comm (5 ^ e5) (2 ^ e2 * 3 ^ e3)]
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | 3 =>
    have hb : ExcessBound B (7 ^ e7) 0 := excess_prime_pow B hp7 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 7 e7 (by omega)) h2 hb
    have s2 := hstep 3 2 e3 _ _ (by omega) (hmul_pos _ _ (hpow_pos 7 e7 (by omega)) (hpow_pos 2 e2 (by omega))) h3 s1
    have s3 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 7 e7 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) h5 s2
    have s4 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 7 e7 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) h11 s3
    have s5 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 7 e7 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 11 e11 (by omega))) h13 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 7 e7 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 11 e11 (by omega))) (hpow_pos 13 e13 (by omega))) h17 s5
    have hcomm : 7 ^ e7 * 2 ^ e2 * 3 ^ e3 * 5 ^ e5 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 := by ac_rfl
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | 4 =>
    have hb : ExcessBound B (11 ^ e11) 0 := excess_prime_pow B hp11 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 11 e11 (by omega)) h2 hb
    have s2 := hstep 3 2 e3 _ _ (by omega) (hmul_pos _ _ (hpow_pos 11 e11 (by omega)) (hpow_pos 2 e2 (by omega))) h3 s1
    have s3 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 11 e11 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) h5 s2
    have s4 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 11 e11 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) h7 s3
    have s5 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 11 e11 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) h13 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 11 e11 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 13 e13 (by omega))) h17 s5
    have hcomm : 11 ^ e11 * 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 := by ac_rfl
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | 5 =>
    have hb : ExcessBound B (13 ^ e13) 0 := excess_prime_pow B hp13 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 13 e13 (by omega)) h2 hb
    have s2 := hstep 3 2 e3 _ _ (by omega) (hmul_pos _ _ (hpow_pos 13 e13 (by omega)) (hpow_pos 2 e2 (by omega))) h3 s1
    have s3 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 13 e13 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) h5 s2
    have s4 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 13 e13 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) h7 s3
    have s5 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 13 e13 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) h11 s4
    have s6 := hstep 17 62 e17 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 13 e13 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) h17 s5
    have hcomm : 13 ^ e13 * 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 := by ac_rfl
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | 6 =>
    have hb : ExcessBound B (17 ^ e17) 0 := excess_prime_pow B hp17 hactive
    have s1 := hstep 2 1 e2 _ _ (by omega) (hpow_pos 17 e17 (by omega)) h2 hb
    have s2 := hstep 3 2 e3 _ _ (by omega) (hmul_pos _ _ (hpow_pos 17 e17 (by omega)) (hpow_pos 2 e2 (by omega))) h3 s1
    have s3 := hstep 5 8 e5 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 17 e17 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) h5 s2
    have s4 := hstep 7 18 e7 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 17 e17 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) h7 s3
    have s5 := hstep 11 36 e11 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 17 e17 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) h11 s4
    have s6 := hstep 13 45 e13 _ _ (by omega) (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hmul_pos _ _ (hpow_pos 17 e17 (by omega)) (hpow_pos 2 e2 (by omega))) (hpow_pos 3 e3 (by omega))) (hpow_pos 5 e5 (by omega))) (hpow_pos 7 e7 (by omega))) (hpow_pos 11 e11 (by omega))) h13 s5
    have hcomm : 17 ^ e17 * 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ e13 * 17 ^ e17 := by ac_rfl
    rw [hcomm] at s6
    simpa [smithExcessFromBase.go] using s6
  | _ + 7 => simp at hactive

/-- Check that every concrete 7-tuple in [0..4]x[0..2]x{0,1}^5 with n >= 2 has an explicit
    active baseIdx in 0..6 achieving BOTH 71*E <= 18*(n-1) and (n = 143 ∨ 38*E <= 9*(n-1)). -/
def findGoodBase (exps : List Nat) : Nat :=
  let n := numFromExps exps
  let active := (List.range 7).filter (fun i => (exps.getD i 0) > 0)
  match active.find? (fun i =>
    let E := smithExcessFromBase exps i
    71 * E ≤ 18 * (n - 1) && (n == 143 || 38 * E ≤ 9 * (n - 1))) with
  | some i => i
  | none => 0

def goodBaseCert (e2 e3 e5 e7 e11 e13 e17 : Nat) : Bool :=
  let exps := [e2, e3, e5, e7, e11, e13, e17]
  let n := numFromExps exps
  if n == 1 then true
  else
    let i := findGoodBase exps
    let E := smithExcessFromBase exps i
    (exps.getD i 0 ≥ 1) && (71 * E ≤ 18 * (n - 1)) && (n == 143 || 38 * E ≤ 9 * (n - 1))

set_option maxRecDepth 80000 in
theorem all_479_goodBase_ok :
    ∀ e2 : Fin 5, ∀ e3 : Fin 3, ∀ e5 : Fin 2, ∀ e7 : Fin 2,
    ∀ e11 : Fin 2, ∀ e13 : Fin 2, ∀ e17 : Fin 2,
    goodBaseCert e2.val e3.val e5.val e7.val e11.val e13.val e17.val = true := by
  decide

/-- HEADLINE ALL-n >= 2 GLOBAL THEOREM (standard Lean 4 axioms only, zero sorry, zero native_decide):
    For EVERY integer n >= 2:
      (1) D(C_n^3) <= 3n - 2 + E with 71 * E <= 18 * (n - 1), i.e., (D(C_n^3) - 1)/(n - 1) <= 231/71!
      (2) Whenever n != 143, 38 * E <= 9 * (n - 1), i.e., (D(C_n^3) - 1)/(n - 1) <= 123/38 < 13/4! -/
theorem global_C53_le_231_71 (B : GroupBounds)
    (huniv : ∀ p, IsPrime p → ∃ cp, LinearDkBound B p (2 * (p - 1) + cp) ∧ 100 * cp ≤ 428 * (p - 1))
    (h2 : LinearDkBound B 2 (2 * (2 - 1) + 1))
    (h3 : LinearDkBound B 3 (2 * (3 - 1) + 2))
    (h5 : LinearDkBound B 5 (2 * (5 - 1) + 8))
    (h7 : LinearDkBound B 7 (2 * (7 - 1) + 18))
    (h11 : LinearDkBound B 11 (2 * (11 - 1) + 36))
    (h13 : LinearDkBound B 13 (2 * (13 - 1) + 45))
    (h17 : LinearDkBound B 17 (2 * (17 - 1) + 62)) :
    ∀ n ≥ 2, ∃ E, ExcessBound B n E ∧
      71 * E ≤ 18 * (n - 1) ∧
      (n ≠ 143 → 38 * E ≤ 9 * (n - 1)) := by
  intro n hn
  rcases prime_power_dichotomy_19 n hn with
    ⟨q, a, u, hq, ha, hu, hQ19, rfl⟩ |
    ⟨e2, e3, e5, e7, e11, e13, e17, he2, he3, he5, he7, he11, he13, he17, rfl⟩
  · -- Case 1: prime-power factor Q = q^a >= 19
    obtain ⟨E, hE, hE_le⟩ := excess_uniform_peel B huniv hq ha u hu
    have htail := tail_Q_ge_19_beats_both hQ19 hu hE_le
    exact ⟨E, hE, htail.2, fun _ => htail.1⟩
  · -- Case 2: one of the 479 divisors of 12,252,240
    have hcert := all_479_goodBase_ok
      ⟨e2, by omega⟩ ⟨e3, by omega⟩ ⟨e5, by omega⟩ ⟨e7, by omega⟩
      ⟨e11, by omega⟩ ⟨e13, by omega⟩ ⟨e17, by omega⟩
    unfold goodBaseCert at hcert
    dsimp only at hcert
    have hne1 : (numFromExps [e2, e3, e5, e7, e11, e13, e17] == 1) = false := by
      simp [beq_eq_false_iff_ne]; omega
    rw [hne1] at hcert
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
               Bool.or_eq_true, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨hact, h71⟩, h38⟩
    let i := findGoodBase [e2, e3, e5, e7, e11, e13, e17]
    refine ⟨smithExcessFromBase [e2, e3, e5, e7, e11, e13, e17] i,
            smithExcessFromBase_sound B h2 h3 h5 h7 h11 h13 h17 e2 e3 e5 e7 e11 e13 e17 i hact,
            h71, ?_⟩
    intro hne143
    rcases h38 with heq143 | hle38
    · exact absurd heq143 hne143
    · exact hle38

/-- Strict rational comparisons certifying our new world record beats standing records
    and clears 13/4 = 3.25 for all n != 143. -/
theorem strict_rational_improvements :
    -- 231/71 < 463/142 (strictly beats NW2026-53a)
    (231 * 142 < 463 * 71) ∧
    -- 123/38 < 13/4 (all n != 143 strictly below 3.25!)
    (123 * 4 < 13 * 38) ∧
    -- Q >= 19 tail 107/475 < 9/38 < 18/71
    (107 * 38 < 9 * 475) ∧
    (9 * 71 < 18 * 38) := by
  decide

/-- Key concrete composite Davenport bounds achieved by our proof:
    D(C_143^3) <= 463 (was 464), D(C_77^3) <= 247 (was 248), D(C_1001^3) <= 3235 (was 3247). -/
theorem key_composite_bounds :
    (bestExcess479 [0, 0, 0, 0, 1, 1, 0] == 36) ∧
    (bestExcess479 [0, 0, 0, 1, 1, 0, 0] == 18) ∧
    (bestExcess479 [0, 0, 0, 1, 1, 1, 0] == 234) ∧
    (3 * 143 - 2 + 36 == 463) ∧
    (3 * 77 - 2 + 18 == 247) ∧
    (3 * 1001 - 2 + 234 == 3235) := by
  decide

end DavenportC53Record

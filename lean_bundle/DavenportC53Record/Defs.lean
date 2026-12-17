/-
  DavenportC53Record/Defs.lean
  Standalone pure-Init Lean 4.34.1 formalization (zero Mathlib, zero Classical.choice, zero sorry).
  Constructive definitions for C_n^3, Freeze-Schmid multi-zero-sum iteration, linear stabilization,
  and prime-power excess peeling.
-/

namespace DavenportC53Record

/-- Pure-Init primality predicate. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Concrete element of C_n^3 = (Z/nZ)^3. -/
structure Vec3 (n : Nat) where
  x : Fin n
  y : Fin n
  z : Fin n
deriving DecidableEq, Repr

def zero3 (n : Nat) (hn : n > 0) : Vec3 n :=
  ⟨⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩⟩

def add3 {n : Nat} (hn : n > 0) (u v : Vec3 n) : Vec3 n :=
  ⟨⟨(u.x.val + v.x.val) % n, Nat.mod_lt _ hn⟩,
   ⟨(u.y.val + v.y.val) % n, Nat.mod_lt _ hn⟩,
   ⟨(u.z.val + v.z.val) % n, Nat.mod_lt _ hn⟩⟩

def sum3 {n : Nat} (hn : n > 0) : List (Vec3 n) → Vec3 n
  | [] => zero3 n hn
  | v :: vs => add3 hn v (sum3 hn vs)

/-- Abstract constructive interface for Davenport / multi-zero-sum / short-zero-sum bounds
    on C_n^3, mirroring the exact Freeze-Schmid and inductive peeling laws. -/
structure GroupBounds where
  /-- D(C_n^3) ≤ d -/
  D : Nat → Nat → Prop
  /-- D_k(C_p^3) ≤ d (k pairwise disjoint nonempty zero-sum subsequences) -/
  Dk : Nat → Nat → Nat → Prop
  /-- s_{≤ L}(C_p^3) ≤ s (nonempty zero-sum subsequence of length ≤ L) -/
  sLe : Nat → Nat → Nat → Prop
  /-- Monotonicity of D, Dk -/
  D_mono : ∀ {n d1 d2}, D n d1 → d1 ≤ d2 → D n d2
  Dk_mono : ∀ {p k d1 d2}, Dk p k d1 → d1 ≤ d2 → Dk p k d2
  /-- Olson's prime-power theorem: D(C_{q^a}^3) ≤ 3*q^a - 2 -/
  olson_prime_pow : ∀ {q a}, IsPrime q → a ≥ 1 → D (q ^ a) (3 * q ^ a - 2)
  /-- Inductive method: D(C_{p*m}^3) ≤ D_{D(C_m^3)}(C_p^3) -/
  inductive_peel : ∀ {p m dm d}, p ≥ 2 → m ≥ 1 → D m dm → Dk p dm d → D (p * m) d
  /-- Freeze-Schmid Proposition 3.1: D_{k+1} ≤ max(D_k + L, s_{≤ L} - 1) -/
  freeze_schmid : ∀ {p k L dk sL}, Dk p k dk → sLe p L sL →
    Dk p (k + 1) (max (dk + L) (sL - 1))

/-- Excess E(n) := D(C_n^3) - (3n - 2): D(C_n^3) ≤ 3n - 2 + E. -/
def ExcessBound (B : GroupBounds) (n E : Nat) : Prop :=
  B.D n (3 * n - 2 + E)

/-- Uniform linear multi-zero-sum bound: ∀ k ≥ 1, D_k(C_p^3) ≤ p*k + A. -/
def LinearDkBound (B : GroupBounds) (p A : Nat) : Prop :=
  ∀ k ≥ 1, B.Dk p k (p * k + A)

/-- Constructive linear stabilization from Freeze-Schmid Proposition 3.1. -/
theorem linear_stabilization (B : GroupBounds) {p k0 A eta : Nat}
    (h0 : B.Dk p k0 (p * k0 + A))
    (heta : B.sLe p p eta)
    (hstab : p * (k0 + 1) + A ≥ eta - 1) :
    ∀ k ≥ k0, B.Dk p k (p * k + A) := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    have hstep := B.freeze_schmid (ih (by omega)) heta
    have hle : max (p * (k0 + m) + A + p) (eta - 1) ≤ p * (k0 + (m + 1)) + A := by
      have h1 : p * (k0 + m) + A + p = p * (k0 + (m + 1)) + A := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have h2 : eta - 1 ≤ p * (k0 + (m + 1)) + A := by
        have hmul : p * (k0 + 1) ≤ p * (k0 + (m + 1)) := Nat.mul_le_mul_left p (by omega)
        omega
      rw [h1]
      exact Nat.max_le.mpr ⟨Nat.le_refl _, h2⟩
    exact B.Dk_mono hstep hle

/-- Pure-Init algebraic identity for excess peeling:
    p * (3*m - 2 + E) + (2*(p - 1) + cp) = 3*(p*m) - 2 + (p*E + cp) for p ≥ 2, m ≥ 1. -/
theorem peel_arith_eq {p m E cp : Nat} (hp : p ≥ 2) (hm : m ≥ 1) :
    p * (3 * m - 2 + E) + (2 * (p - 1) + cp) = 3 * (p * m) - 2 + (p * E + cp) := by
  have h3m : 3 * m ≥ 2 := by omega
  have h1 : p * (3 * m - 2 + E) = p * (3 * m - 2) + p * E := Nat.mul_add p (3 * m - 2) E
  have h2 : p * (3 * m - 2) + 2 * p = p * (3 * m) := by
    have h3 : 3 * m - 2 + 2 = 3 * m := by omega
    calc p * (3 * m - 2) + 2 * p
        = p * (3 * m - 2) + p * 2 := by rw [Nat.mul_comm 2 p]
      _ = p * (3 * m - 2 + 2) := (Nat.mul_add p (3 * m - 2) 2).symm
      _ = p * (3 * m) := by rw [h3]
  have h3 : p * (3 * m) = 3 * (p * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 3, Nat.mul_assoc]
  have h4 : 2 * (p - 1) + 2 = 2 * p := by omega
  have hpm : 3 * (p * m) ≥ 2 := by
    have : p * m ≥ 2 * 1 := Nat.mul_le_mul hp hm
    omega
  omega

/-- Excess peeling induction step: E(p*m) ≤ p*E(m) + c(p). -/
theorem excess_peel_step (B : GroupBounds) {p m E cp : Nat}
    (hp : p ≥ 2) (hm : m ≥ 1)
    (hEm : ExcessBound B m E)
    (hDk : LinearDkBound B p (2 * (p - 1) + cp)) :
    ExcessBound B (p * m) (p * E + cp) := by
  unfold ExcessBound at *
  have hdm_ge1 : 3 * m - 2 + E ≥ 1 := by omega
  have h1 := hDk (3 * m - 2 + E) hdm_ge1
  have h2 := B.inductive_peel hp hm hEm h1
  rw [peel_arith_eq hp hm] at h2
  exact h2

/-- Prime-power excess base: E(q^a) = 0. -/
theorem excess_prime_pow (B : GroupBounds) {q a : Nat}
    (hq : IsPrime q) (ha : a ≥ 1) :
    ExcessBound B (q ^ a) 0 := by
  unfold ExcessBound
  simpa using B.olson_prime_pow hq ha

/-- Excess monotonicity. -/
theorem excess_mono (B : GroupBounds) {n E1 E2 : Nat}
    (h : ExcessBound B n E1) (hle : E1 ≤ E2) : ExcessBound B n E2 := by
  unfold ExcessBound at *
  exact B.D_mono h (by omega)

end DavenportC53Record

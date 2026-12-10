import Mathlib

open scoped BigOperators

abbrev HKNNConfiguration (m : ℕ) := Fin (2 * m) → Bool

abbrev HKNNPairing (m : ℕ) :=
  {p : Equiv.Perm (Fin (2 * m)) // Function.Involutive p ∧ ∀ i, p i ≠ i}

abbrev HKNNState (m : ℕ) := EuclideanSpace ℂ (HKNNConfiguration m)

-- False is spin up and true is spin down.
def hknnSingletCoefficient : Bool → Bool → ℤ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

def hknnPairingTerm (m : ℕ) (σ : HKNNConfiguration m) (p : HKNNPairing m) : ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i => i < p.val i),
    hknnSingletCoefficient (σ i) (σ (p.val i))

-- Each pairing contributes with coefficient one in the sum of singlet products.
noncomputable def hknnCoefficient (m : ℕ) (σ : HKNNConfiguration m) : ℤ := by
  classical
  letI : Fintype (HKNNPairing m) := Fintype.ofFinite _
  exact ∑ p : HKNNPairing m, hknnPairingTerm m σ p

noncomputable def hknnVector (m : ℕ) : HKNNState m :=
  WithLp.toLp 2 (fun σ => (hknnCoefficient m σ : ℂ))

def hknnShift (m : ℕ) (σ : HKNNConfiguration m) : HKNNConfiguration m := fun i =>
  σ ⟨(i.val + (2 * m - 1)) % (2 * m), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def hknnBlock (m : ℕ) : HKNNConfiguration m := fun i => decide (i.val < m)

noncomputable def hknnPhase (m : ℕ) (t j : Fin (2 * m)) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * (j.val : ℂ) /
    ((2 * m : ℕ) : ℂ))

noncomputable def hknnBloch (m : ℕ) (σ : HKNNConfiguration m) (t : Fin (2 * m)) :
    HKNNState m :=
  ∑ j : Fin (2 * m), hknnPhase m t j •
    EuclideanSpace.single (((hknnShift m)^[j.val]) σ) (1 : ℂ)

noncomputable def hknnWeight (m : ℕ) (σ : HKNNConfiguration m) (t : Fin (2 * m)) : ℝ :=
  ‖inner ℂ (hknnBloch m σ t) (hknnVector m)‖ ^ 2 /
    (‖hknnBloch m σ t‖ ^ 2 * ‖hknnVector m‖ ^ 2)

def wishpool_target_prop : Prop := ∀ (m : ℕ) (hm : 1 ≤ m),
  let middle : Fin (2 * m) := ⟨m, by omega⟩
  hknnBloch m (hknnBlock m) middle ≠ 0 ∧
  ∀ (σ : HKNNConfiguration m) (t : Fin (2 * m)), hknnBloch m σ t ≠ 0 →
    ¬ ((∃ j : ℕ, σ = ((hknnShift m)^[j]) (hknnBlock m)) ∧ t.val = m) →
    hknnWeight m σ t < hknnWeight m (hknnBlock m) middle

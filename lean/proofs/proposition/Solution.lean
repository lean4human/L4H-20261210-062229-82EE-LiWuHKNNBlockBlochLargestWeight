-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.SpinChains.HKNNBlockBlochLargestWeight

open D5.S3.Quantum.SpinChains

private theorem hknnCoefficient_eq (m : ℕ) (σ : HKNNConfiguration m) :
    hknnCoefficient m σ = HKNNBlockBlochLargestWeight.psi m σ := by
  unfold hknnCoefficient HKNNBlockBlochLargestWeight.psi
  refine Finset.sum_congr ?_ ?_
  · ext pairing <;> simp only [Finset.mem_univ]
  · intro pairing _
    rfl

private theorem hknnVector_eq (m : ℕ) : hknnVector m = HKNNBlockBlochLargestWeight.psiVector m := by
  simp only [hknnVector, HKNNBlockBlochLargestWeight.psiVector, hknnCoefficient_eq]

private theorem hknnBloch_eq (m : ℕ) (σ : HKNNConfiguration m) (t : Fin (2 * m)) :
    hknnBloch m σ t = HKNNBlockBlochLargestWeight.bloch m σ t := rfl

private theorem hknnWeight_eq (m : ℕ) (σ : HKNNConfiguration m) (t : Fin (2 * m)) :
    hknnWeight m σ t = HKNNBlockBlochLargestWeight.weight m σ t := by
  simp only [hknnWeight, HKNNBlockBlochLargestWeight.weight, hknnBloch_eq, hknnVector_eq]

private theorem hknnBlock_eq (m : ℕ) :
    hknnBlock m = HKNNBlockBlochLargestWeight.block m := by
  first
  | rfl
  | funext i
    simp [hknnBlock, HKNNBlockBlochLargestWeight.block] <;> omega

private theorem hknnShift_eq (m : ℕ) :
    hknnShift m = HKNNBlockBlochLargestWeight.shift m := rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro m hm
  let middle : Fin (2 * m) := ⟨m, by omega⟩
  have hResult := HKNNBlockBlochLargestWeight.result m hm
  change HKNNBlockBlochLargestWeight.bloch m (HKNNBlockBlochLargestWeight.block m)
    middle ≠ 0 ∧ _ at hResult
  change hknnBloch m (hknnBlock m) middle ≠ 0 ∧ _
  constructor
  · rw [hknnBloch_eq, hknnBlock_eq]
    exact hResult.1
  · intro σ t hBloch hExcluded
    rw [hknnBloch_eq] at hBloch
    rw [hknnShift_eq, hknnBlock_eq] at hExcluded
    rw [hknnWeight_eq m σ t, hknnWeight_eq, hknnBlock_eq]
    exact hResult.2 σ t hBloch hExcluded

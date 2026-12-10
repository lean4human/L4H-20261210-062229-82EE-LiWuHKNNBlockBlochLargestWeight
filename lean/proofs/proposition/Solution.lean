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

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro m hm
  simpa only [hknnBloch_eq, hknnWeight_eq, hknnBlock, HKNNBlockBlochLargestWeight.block,
    hknnShift, HKNNBlockBlochLargestWeight.shift] using
    (HKNNBlockBlochLargestWeight.result m hm)

-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.QuantumChannels.FockAttenuator.FiniteFockBeamSplitterNonExtremality

open scoped BigOperators ComplexOrder Matrix
open D5.S3.Quantum.QuantumChannels.FockAttenuator

private theorem frozen_fock_expansion (m n : ℕ) :
    BeamSplitter.beamSplitter (1 / 2) (by constructor <;> norm_num)
        (BeamSplitter.fockPair m n) =
      BeamSplitter.fockExpansion (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) m n := by
  unfold BeamSplitter.beamSplitter
  convert BeamSplitter.beamUnitary_fock _ _ _ m n using 1 <;> norm_num

private noncomputable def frozenJointOutput {N : ℕ} (ψ φ : Fin (N + 1) → ℂ) :=
  BeamSplitter.beamSplitter (1 / 2) (by constructor <;> norm_num)
    (∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
      (ψ m * φ n) • BeamSplitter.fockPair m.val n.val)

private theorem frozen_output_apply {N : ℕ} (ψ φ : Fin (N + 1) → ℂ) (p q : ℕ) :
    frozenJointOutput ψ φ q p = FockBeamSplitterTarget.outputAmplitude ψ φ p q := by
  have hExpansion :
      frozenJointOutput ψ φ =
        ∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
          (ψ m * φ n) •
            BeamSplitter.fockExpansion (Real.sqrt (1 / 2)) (Real.sqrt (1 / 2)) m.val n.val := by
    simp only [frozenJointOutput, map_sum, map_smul, frozen_fock_expansion]
  rw [hExpansion]
  simp only [FockBeamSplitterTarget.outputAmplitude, FockBeamSplitterTarget.fockAmplitude,
    BeamSplitter.fockExpansion, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, FiniteFockBeamSplitterNonExtremality.fockPair_apply]

private theorem frozen_state_eq {N : ℕ} (ψ φ : Fin (N + 1) → ℂ) :
    FockBeamSplitterTarget.state ψ φ = FiniteFockBeamSplitterNonExtremality.bsState ψ φ := by
  ext i j
  change (∑' q : ℕ, FockBeamSplitterTarget.outputAmplitude ψ φ i.val q *
      (starRingEnd ℂ) (FockBeamSplitterTarget.outputAmplitude ψ φ j.val q)) =
    (∑' q : ℕ, frozenJointOutput ψ φ q i.val *
      (starRingEnd ℂ) (frozenJointOutput ψ φ q j.val))
  simp only [frozen_output_apply]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply FiniteFockBeamSplitterNonExtremality.result
  intro N ψ φ hψ hφ
  have hExtreme := h N ψ φ hψ hφ
  change FiniteFockBeamSplitterNonExtremality.IsExtremeWPS (2 * N)
    (FockBeamSplitterTarget.state ψ φ) at hExtreme
  rw [frozen_state_eq] at hExtreme
  exact hExtreme

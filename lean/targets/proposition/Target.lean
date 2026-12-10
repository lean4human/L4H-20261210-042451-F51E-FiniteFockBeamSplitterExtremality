import Mathlib

open scoped BigOperators ComplexOrder Matrix

noncomputable def FockBeamSplitterTarget.genLaguerre (k m : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * ((m + k).choose (m - i) : ℝ) *
    x ^ i / (i.factorial : ℝ)

noncomputable def FockBeamSplitterTarget.wignerFockUpper (m n : ℕ) (α : ℂ) : ℂ :=
  ((2 / Real.pi * (-1 : ℝ) ^ m * Real.sqrt ((m.factorial : ℝ) / (n.factorial : ℝ))) : ℂ) *
    (2 * α) ^ (n - m) * (FockBeamSplitterTarget.genLaguerre (n - m) m (4 * ‖α‖ ^ 2) : ℂ) *
    (Real.exp (-2 * ‖α‖ ^ 2) : ℂ)

noncomputable def FockBeamSplitterTarget.wignerFock (m n : ℕ) (α : ℂ) : ℂ :=
  if m ≤ n then FockBeamSplitterTarget.wignerFockUpper m n α
  else (starRingEnd ℂ) (FockBeamSplitterTarget.wignerFockUpper n m α)

noncomputable def FockBeamSplitterTarget.wigner {K : ℕ}
    (A : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) (α : ℂ) : ℂ :=
  ∑ m, ∑ n, A m n * FockBeamSplitterTarget.wignerFock m.val n.val α

noncomputable def FockBeamSplitterTarget.wps (K : ℕ) : Set (Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) :=
  {A | A.PosSemidef ∧ A.trace = 1 ∧ ∀ α, 0 ≤ FockBeamSplitterTarget.wigner A α}

def FockBeamSplitterTarget.isExtreme (K : ℕ)
    (σ : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) : Prop :=
  σ ∈ FockBeamSplitterTarget.wps K ∧
    ∀ x ∈ FockBeamSplitterTarget.wps K, ∀ y ∈ FockBeamSplitterTarget.wps K,
      σ = (1 / 2 : ℝ) • (x + y) → x = σ ∧ y = σ

-- Amplitude for output levels p, q from input Fock levels m, n.
noncomputable def FockBeamSplitterTarget.fockAmplitude (m n p q : ℕ) : ℂ :=
  let t := Real.sqrt (1 / 2)
  let r := Real.sqrt (1 / 2)
  ∑ i : Fin (m + 1), ∑ j : Fin (n + 1),
    (((m.choose i : ℝ) * (n.choose j : ℝ) * t ^ (i : ℕ) * r ^ (m - i) *
        (-r) ^ (j : ℕ) * t ^ (n - j) *
        Real.sqrt ((i + j : ℕ).factorial : ℝ) *
        Real.sqrt ((m - i + (n - j) : ℕ).factorial : ℝ) /
        (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ)) : ℝ) : ℂ) *
      (if p = i + j ∧ q = m - i + (n - j) then 1 else 0)

noncomputable def FockBeamSplitterTarget.outputAmplitude {N : ℕ}
    (ψ φ : Fin (N + 1) → ℂ) (p q : ℕ) : ℂ :=
  ∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
    (ψ m * φ n) * FockBeamSplitterTarget.fockAmplitude m.val n.val p q

-- Partial trace over the second mode. The amplitudes vanish for q > 2 * N.
noncomputable def FockBeamSplitterTarget.state {N : ℕ} (ψ φ : Fin (N + 1) → ℂ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℂ :=
  fun p p' => ∑' q : ℕ, FockBeamSplitterTarget.outputAmplitude ψ φ p.val q *
    (starRingEnd ℂ) (FockBeamSplitterTarget.outputAmplitude ψ φ p'.val q)

def wishpool_target_prop : Prop :=
  ∀ (N : ℕ) (ψ φ : Fin (N + 1) → ℂ),
    (∑ i, ‖ψ i‖ ^ 2) = 1 → (∑ i, ‖φ i‖ ^ 2) = 1 →
    FockBeamSplitterTarget.isExtreme (2 * N) (FockBeamSplitterTarget.state ψ φ)

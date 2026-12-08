import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic

open scoped BigOperators Matrix

/-- The amplitudes of a binary bond-two MPS with two open boundaries. -/
noncomputable def critchMortonOpenMpsState (n : ℕ) (A₀ A₁ : Matrix (Fin 2) (Fin 2) ℂ)
    (b₀ b₁ : Fin 2 → ℂ) : (Fin n → Fin 2) → ℂ :=
  fun w => dotProduct b₀
    ((List.ofFn fun j => (![A₀, A₁] : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (w j)).prod
      *ᵥ b₁)

/-- The actual open-boundary model with the same two site matrices at every site. -/
def critchMortonOpenMps (n : ℕ) : Set ((Fin n → Fin 2) → ℂ) :=
  {ψ | ∃ A₀ A₁ b₀ b₁, ψ = critchMortonOpenMpsState n A₀ A₁ b₀ b₁}

/-- The ideal of complex polynomials vanishing on the actual model. -/
noncomputable def critchMortonOpenMpsIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n → Fin 2) ℂ) :=
  MvPolynomial.vanishingIdeal ℂ (critchMortonOpenMps n)

/-- The affine Zariski closure of the open-boundary model. -/
def critchMortonOpenMpsClosure (n : ℕ) : Set ((Fin n → Fin 2) → ℂ) :=
  MvPolynomial.zeroLocus ℂ (critchMortonOpenMpsIdeal n)

/-- Sum amplitudes over every site outside the consecutive triple starting at `a`. -/
noncomputable def critchMortonImproperMarginal (n a : ℕ) (h : a + 3 ≤ n)
    (ψ : (Fin n → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ :=
  fun t => ∑ w : Fin n → Fin 2,
    if (fun j : Fin 3 => w ⟨a + j.val, by omega⟩) = t then ψ w else 0

/-- A single rational inverse on a nonempty principal open of the target and its preimage. -/
def critchMortonBirationalVia (n a : ℕ) (h : a + 3 ≤ n) : Prop :=
  ∃ (g q : MvPolynomial (Fin 3 → Fin 2) ℂ)
    (p : (Fin n → Fin 2) → MvPolynomial (Fin 3 → Fin 2) ℂ),
    let marginal := critchMortonImproperMarginal n a h
    let inverse := fun t w => MvPolynomial.eval t (p w) / MvPolynomial.eval t q
    (∃ ψ ∈ critchMortonOpenMpsClosure n, MvPolynomial.eval (marginal ψ) g ≠ 0) ∧
    (∀ t ∈ critchMortonOpenMpsClosure 3, MvPolynomial.eval t g ≠ 0 →
      MvPolynomial.eval t q ≠ 0 ∧ inverse t ∈ critchMortonOpenMpsClosure n ∧
      MvPolynomial.eval (marginal (inverse t)) g ≠ 0 ∧ marginal (inverse t) = t) ∧
    (∀ ψ ∈ critchMortonOpenMpsClosure n, MvPolynomial.eval (marginal ψ) g ≠ 0 →
      MvPolynomial.eval (marginal ψ) q ≠ 0 ∧ inverse (marginal ψ) = ψ)

/-- Critch–Morton Conjecture 8 in affine coordinates. -/
def wishpool_target_prop : Prop :=
  ∀ n a : ℕ, 4 ≤ n → ∀ h : a + 3 ≤ n,
    (critchMortonOpenMpsIdeal n).IsPrime ∧ (critchMortonOpenMpsIdeal 3).IsPrime ∧
    Set.MapsTo (critchMortonImproperMarginal n a h)
      (critchMortonOpenMpsClosure n) (critchMortonOpenMpsClosure 3) ∧
    critchMortonBirationalVia n a h

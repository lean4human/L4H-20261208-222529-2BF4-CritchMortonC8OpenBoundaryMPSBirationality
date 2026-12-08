-- trureturing-ref: e1232e1d7d19b06c360ba2a2ced25cdf56be908e
import Target
import D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSMarginalBirationality

open scoped BigOperators Matrix

private theorem critchMortonMarginalMapsTo (n a : ℕ) (h : a + 3 ≤ n) :
    Set.MapsTo (critchMortonImproperMarginal n a h)
      (critchMortonOpenMpsClosure n) (critchMortonOpenMpsClosure 3) := by
  let coordinates (t : Fin 3 → Fin 2) : MvPolynomial (Fin n → Fin 2) ℂ :=
    ∑ w : Fin n → Fin 2,
      if (fun j : Fin 3 => w ⟨a + j.val, by omega⟩) = t then MvPolynomial.X w else 0
  have evaluateCoordinates (ψ : (Fin n → Fin 2) → ℂ) :
      (MvPolynomial.eval ψ ∘ coordinates) = critchMortonImproperMarginal n a h ψ := by
    funext t
    change MvPolynomial.eval ψ (coordinates t) = critchMortonImproperMarginal n a h ψ t
    dsimp only [coordinates]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro w _
    split <;> simp only [MvPolynomial.eval_X, map_zero]
  intro ψ hψ f hf
  let pullback := MvPolynomial.eval₂ MvPolynomial.C coordinates f
  have evaluatePullback (x : (Fin n → Fin 2) → ℂ) :
      MvPolynomial.eval x pullback =
        MvPolynomial.eval (critchMortonImproperMarginal n a h x) f := by
    change MvPolynomial.eval x (MvPolynomial.eval₂ MvPolynomial.C coordinates f) = _
    rw [← MvPolynomial.eval_assoc, evaluateCoordinates]
  have hPullback : pullback ∈ critchMortonOpenMpsIdeal n := by
    intro x hx
    change MvPolynomial.eval x pullback = 0
    rw [evaluatePullback]
    apply hf
    obtain ⟨A₀, A₁, b₀, b₁, rfl⟩ := hx
    refine ⟨A₀, A₁, b₀ ᵥ* (A₀ + A₁) ^ a, (A₀ + A₁) ^ (n - 3 - a) *ᵥ b₁, ?_⟩
    exact D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSMarginalBirationality.outside_sum
      n a h A₀ A₁ b₀ b₁
  change MvPolynomial.eval (critchMortonImproperMarginal n a h ψ) f = 0
  rw [← evaluatePullback]
  exact hψ pullback hPullback

theorem wishpool_solution : wishpool_target_prop := by
  intro n a hn h
  obtain ⟨sourcePrime, targetPrime, birational⟩ :=
    D5.S3.Quantum.TensorNetworks.OpenBoundaryMPSMarginalBirationality.result n a hn h
  exact ⟨sourcePrime, targetPrime, critchMortonMarginalMapsTo n a h, birational⟩

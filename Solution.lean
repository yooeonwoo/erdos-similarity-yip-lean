module

public import ErdosSimilarityYip

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace ErdosSimilarityYip

/-- Lemma 2.1. One bounded open region meets every affine image in a compact parameter window. -/
public theorem local_avoidance (A : Set ℝ) (hA : ¬ Bornology.IsBounded A) (hpos : A ⊆ Ioi 0)
    (δ c C T R : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < c) (hcC : c ≤ C)
    (hT : 0 < T) (hR : 0 < R) :
    ∃ (F : Finset ℝ) (U : Set ℝ), (F : Set ℝ) ⊆ A ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      U ⊆ Ioi R ∧ IsLargeSet δ Uᶜ ∧ ∀ lam t : ℝ, c ≤ lam → lam ≤ C → |t| ≤ T →
        (affineImage lam t (F : Set ℝ) ∩ U).Nonempty :=
  local_avoidance_proof A hA hpos δ c C T R hδ hδ' hc hcC hT hR

/-- Theorem 1.1. A closed symmetric large set of limiting unit density misses infinitely many points of each affine image. -/
public theorem erdos_similarity_in_the_large (A : Set ℝ) (hA : ¬ Bornology.IsBounded A)
    (ε R₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hR : 0 < R₀) :
    ∃ S : Set ℝ, IsClosed S ∧ IsSymmetricSet S ∧ IsLargeSet ε S ∧
      Icc (-R₀) R₀ ⊆ S ∧ HasUnitLimitDensity S ∧
      ∀ lam t : ℝ, lam ≠ 0 → (affineImage lam t A \ S).Infinite :=
  erdos_similarity_in_the_large_proof A hA ε R₀ hε hε' hR

/-- Proposition 3.1. A summable defect envelope forces a positive dilate into a Lebesgue-measurable set. -/
public theorem rate_restriction (η : ℝ → ℝ) (hη : AntitoneOn η (Ici 1))
    (hpos : ∀ x ≥ 1, 0 < η x) (hlim : Tendsto η atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : StrictMono a) (ha₀ : 1 ≤ a 0)
    (hsum : Summable (fun n => η (a n))) (S : Set ℝ) (hS : NullMeasurableSet S volume)
    (hgap : ∀ x ≥ 1, volume (Icc x (x + 1) \ S) ≤ ENNReal.ofReal (η x)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S :=
  rate_restriction_proof η hη hpos hlim a ha ha₀ hsum S hS hgap

/-- Section 3. A Lebesgue-measurable set with finite-measure complement permits a positive dilate of any reciprocally summable sequence. -/
public theorem finite_complement_dilate (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n)
    (hsum : Summable (fun n => (a n)⁻¹)) (S : Set ℝ) (hS : NullMeasurableSet S volume)
    (hfinite : volume Sᶜ < ⊤) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S :=
  finite_complement_dilate_proof a ha hsum S hS hfinite

end ErdosSimilarityYip

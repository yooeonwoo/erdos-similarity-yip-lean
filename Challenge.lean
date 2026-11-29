/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
# A Resolution of the Erdős Similarity Problem in the Large

Formalizes the main results of Chi Hoi Yip, *A resolution of the Erdős similarity problem in the
large* (arXiv:2611.14056, 2026):

* `ErdosSimilarityYip.local_avoidance` (Lemma 2.1): a bounded open set `U ⊆ (R, ∞)` whose complement
  is `(1 - δ)`-large and that intersects every affine copy `λ F + t` in a compact parameter window;
* `ErdosSimilarityYip.erdos_similarity_in_the_large` (Theorem 1.1): for every unbounded real set
  `A`, `0 < ε < 1`, and `R₀ > 0`, a closed symmetric `(1 - ε)`-large set `S ⊇ [-R₀, R₀]` with
  `|S ∩ [x, x + 1]| → 1` as `|x| → ∞` such that `(λ A + t) \ S` is infinite for every `λ ≠ 0`, `t`;
* `ErdosSimilarityYip.rate_restriction` (Proposition 3.1): a summable convergence-rate envelope
  forces `S` to contain a positive dilate of `{a_n}`;
* `ErdosSimilarityYip.finite_complement_dilate` (Section 3): a measurable set with finite-measure
  complement contains a positive dilate of every sequence with `∑ a_n⁻¹ < ∞`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ErdosSimilarityYip

/-- A Lebesgue measurable set `S ⊆ ℝ` is `(1 - ε)`-large if every closed unit interval `[x, x + 1]`
intersects `S` in a set of Lebesgue measure at least `1 - ε`. -/
def IsLargeSet (ε : ℝ) (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ ∀ x : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (S ∩ Icc x (x + 1))

/-- The affine image `λ A + t` of a set `A ⊆ ℝ`. -/
def affineImage (lam t : ℝ) (A : Set ℝ) : Set ℝ :=
  (fun a => lam * a + t) '' A

/-- Symmetry of a subset of `ℝ` under negation. -/
def IsSymmetricSet (S : Set ℝ) : Prop :=
  ∀ x : ℝ, x ∈ S ↔ -x ∈ S

/-- Limiting unit density at infinity: `|S ∩ [x, x + 1]| → 1` as `|x| → ∞`. -/
def HasUnitLimitDensity (S : Set ℝ) : Prop :=
  Tendsto (fun x : ℝ => (volume (S ∩ Icc x (x + 1))).toReal) (cocompact ℝ) (𝓝 1)

/-- **Lemma 2.1.** One bounded open region in `(R, ∞)` with `(1 - δ)`-large complement meets every
affine image `λ F + t` for `c ≤ λ ≤ C` and `|t| ≤ T`. -/
public theorem local_avoidance (A : Set ℝ) (hA : ¬ Bornology.IsBounded A) (hpos : A ⊆ Ioi 0)
    (δ c C T R : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < c) (hcC : c ≤ C)
    (hT : 0 < T) (hR : 0 < R) :
    ∃ (F : Finset ℝ) (U : Set ℝ), (F : Set ℝ) ⊆ A ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      U ⊆ Ioi R ∧ IsLargeSet δ Uᶜ ∧ ∀ lam t : ℝ, c ≤ lam → lam ≤ C → |t| ≤ T →
        (affineImage lam t (F : Set ℝ) ∩ U).Nonempty := by
  sorry

/-- **Theorem 1.1.** For every unbounded set `A ⊆ ℝ`, `0 < ε < 1`, and `R₀ > 0`, there exists a
closed, symmetric, `(1 - ε)`-large set `S ⊇ [-R₀, R₀]` of limiting unit density that omits
infinitely many points of every nontrivial affine copy of `A`. -/
public theorem erdos_similarity_in_the_large (A : Set ℝ) (hA : ¬ Bornology.IsBounded A)
    (ε R₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hR : 0 < R₀) :
    ∃ S : Set ℝ, IsClosed S ∧ IsSymmetricSet S ∧ IsLargeSet ε S ∧
      Icc (-R₀) R₀ ⊆ S ∧ HasUnitLimitDensity S ∧
      ∀ lam t : ℝ, lam ≠ 0 → (affineImage lam t A \ S).Infinite := by
  sorry

/-- **Proposition 3.1.** A summable defect envelope `η(a_n)` forces a Lebesgue-measurable set `S`
to contain a positive dilate of `{a_n}`. -/
public theorem rate_restriction (η : ℝ → ℝ) (hη : AntitoneOn η (Ici 1))
    (hpos : ∀ x ≥ 1, 0 < η x) (hlim : Tendsto η atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : StrictMono a) (ha₀ : 1 ≤ a 0)
    (hsum : Summable (fun n => η (a n))) (S : Set ℝ) (hS : NullMeasurableSet S volume)
    (hgap : ∀ x ≥ 1, volume (Icc x (x + 1) \ S) ≤ ENNReal.ofReal (η x)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S := by
  sorry

/-- **Section 3.** A Lebesgue-measurable set with finite-measure complement contains a positive
dilate of every sequence `a_n ≥ 1` with `∑ a_n⁻¹ < ∞`. -/
public theorem finite_complement_dilate (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n)
    (hsum : Summable (fun n => (a n)⁻¹)) (S : Set ℝ) (hS : NullMeasurableSet S volume)
    (hfinite : volume Sᶜ < ⊤) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S := by
  sorry

end ErdosSimilarityYip

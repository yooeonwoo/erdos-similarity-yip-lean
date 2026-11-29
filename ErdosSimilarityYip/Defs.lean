module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ErdosSimilarityYip

def IsLargeSet (ε : ℝ) (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ ∀ x : ℝ, ENNReal.ofReal (1 - ε) ≤ volume (S ∩ Icc x (x + 1))

def affineImage (lam t : ℝ) (A : Set ℝ) : Set ℝ :=
  (fun a => lam * a + t) '' A

def IsSymmetricSet (S : Set ℝ) : Prop :=
  ∀ x : ℝ, x ∈ S ↔ -x ∈ S

def HasUnitLimitDensity (S : Set ℝ) : Prop :=
  Tendsto (fun x : ℝ => (volume (S ∩ Icc x (x + 1))).toReal) (cocompact ℝ) (𝓝 1)

end ErdosSimilarityYip

module

public import ErdosSimilarityYip.Defs
public import Mathlib.Tactic

open MeasureTheory Set
open scoped ENNReal

namespace ErdosSimilarityYip

/-- Cover an interval by consecutive unit intervals, starting at its left endpoint. -/
public theorem interval_cover (U : Set ℝ) (x : ℝ) {m : ℝ≥0∞}
    (hm : ∀ y ≥ x, volume (Icc y (y+1) ∩ U) ≤ m) (n : ℕ) :
    volume (Icc x (x+n) ∩ U) ≤ n * m := by
  induction n with
  | zero =>
    apply le_trans (measure_mono inter_subset_left)
    simp
  | succ n ih =>
    have hsub : Icc x (x + (n+1 : ℕ)) ∩ U ⊆
        (Icc x (x+n) ∩ U) ∪ (Icc (x+n) ((x+n)+1) ∩ U) := by
      rintro y ⟨⟨hy,hy'⟩,hu⟩
      push_cast at hy'
      by_cases h : y ≤ x+n
      · exact Or.inl ⟨⟨hy,h⟩,hu⟩
      · exact Or.inr ⟨⟨le_of_not_ge h, by linarith⟩,hu⟩
    calc
      _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ n*m + m := add_le_add ih (hm _ (le_add_of_nonneg_right (Nat.cast_nonneg n)))
      _ = _ := by push_cast; rw [add_mul, one_mul]

public theorem scaled_interval (U : Set ℝ) {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    volume (Icc x y ∩ (· * a) ⁻¹' U) ≤
      ENNReal.ofReal a⁻¹ * volume (Icc (x*a) (y*a) ∩ U) := by
  rw [← abs_of_pos (inv_pos.mpr ha), ← Real.volume_preimage_mul_right ha.ne']
  apply measure_mono
  rintro z ⟨⟨hz,hz'⟩,hu⟩
  exact ⟨⟨mul_le_mul_of_nonneg_right hz ha.le, mul_le_mul_of_nonneg_right hz' ha.le⟩,hu⟩

end ErdosSimilarityYip

module

public import ErdosSimilarityYip.Measure
public import Mathlib.MeasureTheory.Measure.Real

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ErdosSimilarityYip

public theorem window_volume (x : ℝ) : volume (Icc x (x+1)) = 1 := by simp [Real.volume_Icc]

public theorem window_split (U : Set ℝ) (hU : MeasurableSet U) (x : ℝ) :
    (volume (Icc x (x+1) ∩ U)).toReal + (volume (Uᶜ ∩ Icc x (x+1))).toReal = 1 := by
  have h := measureReal_inter_add_sdiff (μ := volume) (s := Icc x (x+1)) hU
    (by rw [window_volume]; norm_num)
  simpa [measureReal_def, window_volume, sdiff_eq, inter_comm] using h

public theorem large_of_gap {δ : ℝ} (hδ : 0 ≤ δ) {U : Set ℝ} (hU : MeasurableSet U)
    (h : ∀ x : ℝ, volume (Icc x (x+1) ∩ U) ≤ ENNReal.ofReal δ) : IsLargeSet δ Uᶜ := by
  refine ⟨hU.compl, fun x => ?_⟩
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h x)
  rw [ENNReal.toReal_ofReal hδ] at h'
  apply (ENNReal.ofReal_le_ofReal (show 1-δ ≤ (volume (Uᶜ ∩ Icc x (x+1))).toReal by
    linarith [window_split U hU x])).trans
  exact ENNReal.ofReal_toReal_le

public theorem gap_of_large {δ : ℝ} (hδ : δ ≤ 1) {U : Set ℝ}
    (hU : MeasurableSet U) (h : IsLargeSet δ Uᶜ) (x : ℝ) :
    volume (Icc x (x+1) ∩ U) ≤ ENNReal.ofReal δ := by
  have hfin (W : Set ℝ) : volume (Icc x (x+1) ∩ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [window_volume]; norm_num) (measure_mono inter_subset_left)
  have hc : volume (Uᶜ ∩ Icc x (x+1)) ≠ ⊤ := by rw [inter_comm]; exact hfin _
  have h' := ENNReal.toReal_mono hc (h.2 x)
  rw [ENNReal.toReal_ofReal (by linarith)] at h'
  rw [← ENNReal.ofReal_toReal (hfin U)]
  exact ENNReal.ofReal_le_ofReal (by linarith [window_split U hU x])

/-- A unit interval meeting two members of the family would violate their separation. -/
public theorem single_window {ι : Type*} (V : ι → Set ℝ) (x : ℝ)
    (hsep : ∀ i j, (Icc x (x+1) ∩ V i).Nonempty → (Icc x (x+1) ∩ V j).Nonempty → i = j)
    {d : ℝ≥0∞} (hd : ∀ i, (Icc x (x+1) ∩ V i).Nonempty → volume (Icc x (x+1) ∩ V i) ≤ d) :
    volume (Icc x (x+1) ∩ ⋃ i, V i) ≤ d := by
  classical
  by_cases h : (Icc x (x+1) ∩ ⋃ i, V i).Nonempty
  · obtain ⟨y,hy,hy'⟩ := h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
    have hit : (Icc x (x+1) ∩ V i).Nonempty := ⟨y,hy,hi⟩
    apply le_trans (measure_mono (t := Icc x (x+1) ∩ V i) ?_) (hd i hit)
    rintro z ⟨hz,hz'⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    exact ⟨hz,hsep j i ⟨z,hz,hj⟩ hit ▸ hj⟩
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

end ErdosSimilarityYip

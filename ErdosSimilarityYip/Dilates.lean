module

public import ErdosSimilarityYip.Measure
public import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ErdosSimilarityYip

private theorem escape {D : Set ℝ} {V : ℕ → Set ℝ}
    (h : (∑' n, volume (D ∩ V n)) < volume D) :
    ∃ x ∈ D, ∀ n, x ∉ V n := by
  classical
  by_contra! hn
  have inc : D ⊆ ⋃ n, D ∩ V n := by
    intro x hx
    obtain ⟨n,hn⟩ := hn x hx
    exact mem_iUnion.mpr ⟨n,hx,hn⟩
  exact (not_le_of_gt h) ((measure_mono inc).trans (measure_iUnion_le _))

private theorem small_dilate_on {S : Set ℝ} {η : ℝ → ℝ} (hη : AntitoneOn η (Ici 1))
    (hpos : ∀ x ≥ 1, 0 < η x)
    (hgap : ∀ x ≥ 1, volume (Icc x (x+1) \ S) ≤ ENNReal.ofReal (η x))
    {B a : ℝ} (hB : 1 ≤ B) (ha : 1 ≤ a) :
    volume (Icc B (2*B) ∩ (· * a) ⁻¹' Sᶜ) ≤ ENNReal.ofReal (B * (2 * η (B*a))) := by
  have hx : 1 ≤ B*a := one_le_mul_of_one_le_of_one_le hB ha
  have hp := hpos _ hx
  let k := ⌈B*a⌉₊
  have hkc : B*a ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ 2*(B*a) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ B*a by linarith)
    dsimp [k]; linarith
  have cov := interval_cover Sᶜ (B*a) (m := ENNReal.ofReal (η (B*a))) (fun y hy =>
    (hgap y (hx.trans hy)).trans (ENNReal.ofReal_le_ofReal (hη hx (hx.trans hy) hy))) k
  have ha' : 0 < a := by linarith
  calc
    _ ≤ _ := scaled_interval _ ha' _ _
    _ ≤ ENNReal.ofReal a⁻¹ * volume (Icc (B*a) (B*a+k) ∩ Sᶜ) := by
      exact mul_le_mul_right (measure_mono (inter_subset_inter_left Sᶜ (Icc_subset_Icc_right (by nlinarith : (2*B)*a ≤ B*a+k)))) _
    _ ≤ ENNReal.ofReal a⁻¹ * (k * ENNReal.ofReal (η (B*a))) := mul_le_mul_right cov _
    _ = ENNReal.ofReal (a⁻¹ * (k * η (B*a))) := by
      simp [ENNReal.ofReal_mul (inv_nonneg.mpr ha'.le), ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ a⁻¹ * (2*(B*a) * η (B*a)) := by gcongr
        _ = _ := by field_simp

public theorem rate_restriction_proof (η : ℝ → ℝ) (hη : AntitoneOn η (Ici 1))
    (hpos : ∀ x ≥ 1, 0 < η x) (hlim : Tendsto η atTop (𝓝 0))
    (a : ℕ → ℝ) (ha : StrictMono a) (ha₀ : 1 ≤ a 0)
    (hsum : Summable (fun n => η (a n))) (S : Set ℝ) (_hS : NullMeasurableSet S volume)
    (hgap : ∀ x ≥ 1, volume (Icc x (x + 1) \ S) ≤ ENNReal.ofReal (η x)) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S := by
  have han (n : ℕ) : 1 ≤ a n := ha₀.trans (ha.monotone (Nat.zero_le n))
  have hbnd : ∀ᶠ B : ℝ in atTop, ∀ n, ‖2 * η (B * a n)‖ ≤ 2 * η (a n) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB n
    have h : a n ≤ B*a n := le_mul_of_one_le_left (by linarith [han n]) hB
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hpos _ ((han n).trans h)])]
    linarith [hη (han n) ((han n).trans h) h]
  have hpt (n : ℕ) : Tendsto (fun B : ℝ => 2 * η (B*a n)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (hlim.comp (tendsto_id.atTop_mul_const (by linarith [han n] : 0 < a n))).const_mul 2
  have hsum' := hsum.mul_left 2
  have hconv := tendsto_tsum_of_dominated_convergence hsum' hpt hbnd
  simp only [tsum_zero] at hconv
  obtain ⟨B,hB,hlt,hbound⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((hconv.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).and hbnd)).exists
  have hB' : 0 < B := by linarith
  have hn (n : ℕ) : 0 ≤ 2*η (B*a n) := by
    linarith [hpos _ (one_le_mul_of_one_le_of_one_le hB (han n))]
  have habs : Summable (fun n => 2 * η (B * a n)) := hsum'.of_norm_bounded hbound
  have hscaled := habs.mul_left B
  obtain ⟨lam,hlam,hout⟩ := escape (D := Icc B (2*B)) (V := fun n => (· * a n) ⁻¹' Sᶜ) (by
    calc
      _ ≤ _ := ENNReal.tsum_le_tsum (fun n => small_dilate_on hη hpos hgap hB (han n))
      _ = ENNReal.ofReal (∑' n, B * (2 * η (B*a n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hB'.le (hn n)) hscaled).symm
      _ < _ := by
        rw [tsum_mul_left, Real.volume_Icc, show 2*B-B=B by ring]
        apply (ENNReal.ofReal_lt_ofReal_iff hB').mpr
        simpa using mul_lt_mul_of_pos_left hlt hB')
  exact ⟨lam,hB'.trans_le hlam.1,fun n => by simpa using hout n⟩

public theorem finite_complement_dilate_proof (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n)
    (hsum : Summable (fun n => (a n)⁻¹)) (S : Set ℝ) (_hS : NullMeasurableSet S volume)
    (hfinite : volume Sᶜ < ⊤) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ n, lam * a n ∈ S := by
  have hp (n : ℕ) : 0 < a n := lt_of_lt_of_le zero_lt_one (ha n)
  obtain ⟨lam,hlam,hout⟩ := escape (D := Ioi 0) (V := fun n => (· * a n) ⁻¹' Sᶜ) (by
    rw [Real.volume_Ioi]
    calc
      _ ≤ ∑' n, volume ((· * a n) ⁻¹' Sᶜ) := ENNReal.tsum_le_tsum (fun _ => measure_mono inter_subset_right)
      _ = (∑' n, ENNReal.ofReal (a n)⁻¹) * volume Sᶜ := by
        rw [← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro n
        rw [Real.volume_preimage_mul_right (hp n).ne', abs_of_pos (inv_pos.mpr (hp n))]
      _ < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (inv_pos.mpr (hp n)).le) hsum]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)
  exact ⟨lam,hlam,fun n => by simpa using hout n⟩

end ErdosSimilarityYip

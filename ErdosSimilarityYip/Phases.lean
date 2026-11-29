module

public import ErdosSimilarityYip.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace ErdosSimilarityYip

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; norm_num⟩

/-- Mass missed by one random phase on the unit circle. -/
private theorem miss_mass (z : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (h' : 2*h ≤ 1) :
    volume (closedBall z h)ᶜ = ENNReal.ofReal (1-2*h) := by
  rw [measure_compl measurableSet_closedBall (measure_ne_top _ _), measure_univ,
    AddCircle.volume_closedBall, min_eq_right h', ENNReal.ofReal_sub _ (by linarith),
    ENNReal.ofReal_one]

/-- Tonelli and independence give phases whose common exceptional set has small measure. -/
public theorem choose_phases {κ : Type*} [Fintype κ] {k : ℕ} (μ : Measure ℝ)
    [IsFiniteMeasure μ] (z : κ → Fin k → ℝ → UnitAddCircle) (hz : ∀ j i, Continuous (z j i))
    {h d : ℝ} (hh : 0 ≤ h) (h' : 2*h ≤ 1)
    (hd : (Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (1-2*h)^k * μ univ < ENNReal.ofReal d) :
    ∃ θ : Fin k → UnitAddCircle,
      μ {y | ∃ j, ∀ i, h < dist (θ i) (z j i y)} < ENNReal.ofReal d := by
  classical
  let E : Set ((Fin k → UnitAddCircle) × ℝ) :=
    {p | ∃ j, ∀ i, h < dist (p.1 i) (z j i p.2)}
  have hE : IsOpen E := by
    have heq : E = ⋃ j, ⋂ i, {p : (Fin k → UnitAddCircle) × ℝ | h < dist (p.1 i) (z j i p.2)} := by ext; simp [E]
    rw [heq]
    apply isOpen_iUnion
    intro j
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    exact ((continuous_apply i).comp continuous_fst).dist ((hz j i).comp continuous_snd)
  have hsec (y : ℝ) :
      volume ((fun θ => (θ,y)) ⁻¹' E) ≤ (Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (1-2*h)^k := by
    let box (j : κ) := univ.pi fun i => (closedBall (z j i y) h)ᶜ
    have inc : (fun θ => (θ,y)) ⁻¹' E ⊆ ⋃ j, box j := by
      rintro θ ⟨j,hj⟩
      exact mem_iUnion.mpr ⟨j, fun i _ => not_le.mpr (hj i)⟩
    calc
      _ ≤ _ := measure_mono inc
      _ ≤ _ := measure_iUnion_fintype_le volume box
      _ = _ := by simp [box, volume_pi_pi, miss_mass _ hh h', nsmul_eq_mul]
  have htotal : (volume.prod μ) E < ENNReal.ofReal d := by
    rw [Measure.prod_apply_symm hE.measurableSet]
    exact (lintegral_mono hsec).trans_lt (by simpa using hd)
  by_contra! hbad
  rw [Measure.prod_apply hE.measurableSet] at htotal
  have hlo : (∫⁻ _ : Fin k → UnitAddCircle, ENNReal.ofReal d) ≤
      ∫⁻ θ, μ (Prod.mk θ ⁻¹' E) := lintegral_mono hbad
  simpa using hlo.trans_lt htotal

/-- A pulled-back circular ball occupies at most eight bandwidths in every unit interval. -/
public theorem stripe_mass {q h : ℝ} (hq : 1 ≤ q) (hh : 0 ≤ h) (z : UnitAddCircle) (x : ℝ) :
    volume (Icc x (x+1) ∩ {y : ℝ | dist ((y*q : ℝ) : UnitAddCircle) z < 2*h}) ≤
      ENNReal.ofReal (8*h) := by
  let V := ((↑) : ℝ → UnitAddCircle) ⁻¹' closedBall z (2*h)
  have hm (y : ℝ) : volume (Icc y (y+1) ∩ V) ≤ ENNReal.ofReal (4*h) := by
    have m := (AddCircle.add_projection_respects_measure (1:ℝ) y
      (measurableSet_closedBall (x := z) (ε := 2*h))).symm
    calc
      _ = volume (V ∩ Ioc y (y+1)) := by
        rw [inter_comm]; exact measure_congr (EventuallyEqSet.inter (ae_eq_refl _) Ioc_ae_eq_Icc.symm)
      _ = _ := m
      _ ≤ _ := by rw [AddCircle.volume_closedBall]; apply ENNReal.ofReal_le_ofReal; linarith [min_le_right (1:ℝ) (2*(2*h))]
  have hq' : 0 < q := by linarith
  let k := ⌈q⌉₊
  have hkc : q ≤ (k : ℝ) := Nat.le_ceil _
  have hku : (k : ℝ) ≤ 2*q := by have := Nat.ceil_lt_add_one hq'.le; dsimp [k]; linarith
  calc
    _ ≤ volume (Icc x (x+1) ∩ (· * q) ⁻¹' V) := by
      apply measure_mono
      intro y hy
      exact ⟨hy.1, Metric.mem_closedBall.mpr (le_of_lt hy.2)⟩
    _ ≤ _ := scaled_interval V hq' x (x+1)
    _ ≤ ENNReal.ofReal q⁻¹ * volume (Icc (x*q) (x*q+k) ∩ V) := by
      exact mul_le_mul_right (measure_mono (inter_subset_inter_left V (Icc_subset_Icc_right (by nlinarith : (x+1)*q ≤ x*q+k)))) _
    _ ≤ ENNReal.ofReal q⁻¹ * (k * ENNReal.ofReal (4*h)) :=
      mul_le_mul_right (interval_cover V (x*q) (fun y _ => hm y) k) _
    _ = ENNReal.ofReal (q⁻¹*(k*(4*h))) := by
      simp [ENNReal.ofReal_mul (inv_nonneg.mpr hq'.le), ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ q⁻¹*(2*q*(4*h)) := by gcongr
        _ = _ := by field_simp; ring

end ErdosSimilarityYip

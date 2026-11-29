module

public import ErdosSimilarityYip.Phases
public import ErdosSimilarityYip.Windows

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal

namespace ErdosSimilarityYip

public theorem local_avoidance_proof (A : Set ℝ) (hA : ¬ Bornology.IsBounded A) (hpos : A ⊆ Ioi 0)
    (δ c C T R : ℝ) (hδ : 0 < δ) (hδ' : δ < 1) (hc : 0 < c) (hcC : c ≤ C)
    (hT : 0 < T) (_hR : 0 < R) :
    ∃ (F : Finset ℝ) (U : Set ℝ), (F : Set ℝ) ⊆ A ∧ IsOpen U ∧ Bornology.IsBounded U ∧
      U ⊆ Ioi R ∧ IsLargeSet δ Uᶜ ∧ ∀ lam t : ℝ, c ≤ lam → lam ≤ C → |t| ≤ T →
        (affineImage lam t (F : Set ℝ) ∩ U).Nonempty := by
  classical
  have ha : ∀ x : ℝ, ∃ a ∈ A, x < a := not_bddAbove_iff.mp
    (fun hab => hA ((show BddBelow A from ⟨0,fun _ hy => (hpos hy).le⟩).isBounded hab))
  obtain ⟨a₀,ha₀,haR⟩ := ha ((R+T+1)/c)
  have hab (x : ℝ) : ∃ y ∈ A, x < y ∧ (C*x+2*T+5)/c < y := by
    obtain ⟨y,hy,hy'⟩ := ha (max x ((C*x+2*T+5)/c))
    exact ⟨y,hy,(le_max_left _ _).trans_lt hy',(le_max_right _ _).trans_lt hy'⟩
  choose next hn using hab
  let b (n : ℕ) : ℝ := Nat.rec a₀ (fun _ x => next x) n
  have bzero : b 0 = a₀ := rfl
  have bsucc (n : ℕ) : b (n+1) = next (b n) := rfl
  have bmem (n : ℕ) : b n ∈ A := by cases n with
    | zero => exact ha₀
    | succ n => exact (hn (b n)).1
  have bpos (n : ℕ) : 0 < b n := hpos (bmem n)
  have bmono : StrictMono b := strictMono_nat_of_lt_succ fun n => (hn (b n)).2.1
  have sep {n m : ℕ} (hnm : n < m) : C*b n+2*T+5 < c*b m := by
    have h := (div_lt_iff₀ hc).mp (hn (b n)).2.2
    have h' := mul_le_mul_of_nonneg_left (bmono.monotone (show n+1 ≤ m from hnm)) hc.le
    rw [bsucc] at h'; linarith
  let W (n : ℕ) := Ioo (c*b n-T-1) (C*b n+T+1)
  have Wfar {n : ℕ} {y : ℝ} (hy : y ∈ W n) : R < y := by
    have h₁ := (div_lt_iff₀ hc).mp haR
    have h₂ := mul_le_mul_of_nonneg_left (bmono.monotone (Nat.zero_le n)) hc.le
    rw [bzero] at h₂
    linarith [hy.1]
  have Wmem (lam t : ℝ) (hl : c ≤ lam) (hu : lam ≤ C) (ht : |t| ≤ T) (n : ℕ) :
      lam*b n+t ∈ W n := by
    obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (bpos n).le,
      mul_le_mul_of_nonneg_right hu (bpos n).le]
  let h := δ/16
  have hh : 0 < h := by dsimp [h]; positivity
  have hsmall : 2*h ≤ 1 := by dsimp [h]; linarith
  obtain ⟨J,_,hJ,hcover⟩ := (isCompact_univ (X := UnitAddCircle)).finite_cover_balls hh
  let : Fintype J := hJ.fintype
  let μ := volume.restrict (W 0)
  let w := (C*b 0+T+1)-(c*b 0-T-1)
  have hw : 0 ≤ w := by dsimp [w]; nlinarith [mul_le_mul_of_nonneg_right hcC (bpos 0).le]
  have hm : μ univ = ENNReal.ofReal w := by simp [μ,W,w, Real.volume_Ioo]
  let : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioo _ _
  have hq0 : 0 ≤ 1-2*h := by linarith
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (by linarith : 1-2*h < 1)).const_mul
    ((Fintype.card J : ℝ)*w)
  simp only [mul_zero] at hp
  obtain ⟨k,hk⟩ := (hp.eventually_lt_const hh).exists
  let L := (b (k+1)-b 0)/b 0
  let q (i : Fin k) := (b (k+1)-b 0)/(b (i.val+1)-b 0)
  have hden (i : Fin k) : 0 < b (i.val+1)-b 0 := sub_pos.mpr (bmono (Nat.succ_pos _))
  have hq (i : Fin k) : 1 ≤ q i := by
    apply (le_div_iff₀ (hden i)).mpr
    have := bmono.monotone (Nat.succ_le_succ (Nat.le_of_lt i.isLt)); linarith
  let z (j : J) (i : Fin k) (y : ℝ) : UnitAddCircle := (((L+q i)*y : ℝ) : UnitAddCircle) - j.val
  have hz (j : J) (i : Fin k) : Continuous (z j i) :=
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_id)).sub continuous_const
  obtain ⟨θ,hθ⟩ := choose_phases μ z hz hh.le hsmall (d := h) (by
    rw [hm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hq0,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_lt_ofReal_iff hh).mpr (by nlinarith))
  let E : Set ℝ := {y | ∃ j, ∀ i, h < dist (θ i) (z j i y)}
  have eopen : IsOpen E := by
    have heq : E = ⋃ j, ⋂ i, {y | h < dist (θ i) (z j i y)} := by ext; simp [E]
    rw [heq]; exact isOpen_iUnion fun j => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_const.dist (hz j i))
  let U₀ := E ∩ W 0
  have hU₀ : volume U₀ < ENNReal.ofReal h := by
    change μ E < _ at hθ
    rwa [show μ E = volume U₀ from Measure.restrict_apply eopen.measurableSet] at hθ
  let V (i : Fin k) := W (i.val+1) ∩ {y : ℝ | dist ((y*q i : ℝ) : UnitAddCircle) (θ i) < 2*h}
  have vo (i : Fin k) : IsOpen (V i) := isOpen_Ioo.inter (isOpen_lt
    (((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_id.mul continuous_const)).dist continuous_const)
    continuous_const)
  let U := U₀ ∪ ⋃ i, V i
  have uopen : IsOpen U := (eopen.inter isOpen_Ioo).union (isOpen_iUnion vo)
  let F : Finset ℝ := insert (b 0) (Finset.univ.image (fun i : Fin k => b (i.val+1)))
  refine ⟨F,U,?_,uopen,?_,?_,large_of_gap hδ.le uopen.measurableSet ?_,?_⟩
  · intro a hFa
    rcases Finset.mem_insert.mp hFa with heq | himg
    · exact heq ▸ bmem 0
    · obtain ⟨i,_,heq⟩ := Finset.mem_image.mp himg
      exact heq ▸ bmem (i.val+1)
  · exact ((isBounded_Ioo _ _).subset (show U₀ ⊆ W 0 from inter_subset_right)).union
      (Bornology.isBounded_iUnion.mpr fun i => (isBounded_Ioo _ _).subset (show V i ⊆ W (i.val+1) from inter_subset_left))
  · intro y hy
    rcases hy with hy | hy
    · exact Wfar (n := 0) hy.2
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact Wfar (n := i.val+1) hi.1
  · intro x
    have dis (i j : Fin k) (hij : i < j) (hi : (Icc x (x+1) ∩ V i).Nonempty)
        (hj : (Icc x (x+1) ∩ V j).Nonempty) : False := by
      rcases hi with ⟨y,⟨hyl,hyu⟩,hyw,-⟩
      rcases hj with ⟨v,⟨hvl,hvu⟩,hvw,-⟩
      have hs := sep (Nat.succ_lt_succ (show i.val < j.val from hij))
      linarith [hyw.2,hvw.1]
    have hV := single_window V x (fun i j hi hj => by
      rcases lt_trichotomy i j with h | h | h
      · exact (dis _ _ h hi hj).elim
      · exact h
      · exact (dis _ _ h hj hi).elim) (d := ENNReal.ofReal (8*h)) (fun i _ =>
        (measure_mono (inter_subset_inter_right _ (show V i ⊆ _ from inter_subset_right))).trans
          (stripe_mass (hq i) hh.le (θ i) x))
    change volume (Icc x (x+1) ∩ (U₀ ∪ ⋃ i, V i)) ≤ _
    rw [inter_union_distrib_left]
    apply (measure_union_le _ _).trans
    apply (add_le_add ((measure_mono inter_subset_right).trans hU₀.le) hV).trans
    rw [← ENNReal.ofReal_add hh.le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [h]; linarith)
  · intro lam t hl hu ht
    let y (n : ℕ) := lam*b n+t
    have hy (n : ℕ) := Wmem lam t hl hu ht n
    by_cases he : y 0 ∈ E
    · exact ⟨y 0,⟨b 0,by simp [F],rfl⟩,Or.inl ⟨he,hy 0⟩⟩
    let v : UnitAddCircle := ((L*t : ℝ) : UnitAddCircle)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hcover (mem_univ v))
    obtain ⟨hjJ,hvj⟩ := mem_iUnion.mp hj
    have hhj : dist v j < h := hvj
    change ¬ ∃ j, ∀ i, h < dist (θ i) (z j i (y 0)) at he
    push Not at he
    obtain ⟨i,hi⟩ := he ⟨j,hjJ⟩
    have hid : y (i.val+1)*q i = (L+q i)*y 0 - L*t := by
      have hqeq : q i * (b (i.val+1)-b 0) = L*b 0 := by
        dsimp [L,q]; field_simp [(hden i).ne', (bpos 0).ne']
      dsimp [y]; linear_combination lam * hqeq
    have hzv : ((y (i.val+1)*q i : ℝ) : UnitAddCircle) = (((L+q i)*y 0 : ℝ) : UnitAddCircle) - v := by
      rw [hid, AddCircle.coe_sub]
    have hit : y (i.val+1) ∈ V i := by
      refine ⟨hy (i.val+1),?_⟩
      change dist ((y (i.val+1)*q i : ℝ) : UnitAddCircle) (θ i) < _
      rw [hzv]
      calc
        _ ≤ _ := dist_triangle _ (z ⟨j,hjJ⟩ i (y 0)) _
        _ < _ := by rw [dist_comm (z _ _ _) (θ i)]; dsimp [z]; rw [dist_sub_left]; linarith
    exact ⟨y (i.val+1), ⟨b (i.val+1),by simp [F],rfl⟩,
      Or.inr (mem_iUnion.mpr ⟨i,hit⟩)⟩

end ErdosSimilarityYip

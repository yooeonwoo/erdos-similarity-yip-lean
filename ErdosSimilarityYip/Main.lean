module

public import ErdosSimilarityYip.Local
public import Mathlib.Analysis.SpecificLimits.Basic

open Set Metric Filter MeasureTheory
open scoped ENNReal Topology

namespace ErdosSimilarityYip

private theorem abs_window {x y z : ℝ} (hy : y ∈ Icc x (x+1)) (hz : z ∈ Icc x (x+1)) :
    |y| ≤ |z|+1 := by
  apply abs_le.mpr
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2,le_abs_self z,neg_le_abs z]

private theorem reflect_mass {V : Set ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x : ℝ, volume (Icc x (x+1) ∩ V) ≤ ENNReal.ofReal d) (x : ℝ) :
    volume (Icc x (x+1) ∩ abs ⁻¹' V) ≤ ENNReal.ofReal (2*d) := by
  let y := -(x+1)
  have inc : Icc x (x+1) ∩ abs ⁻¹' V ⊆ (Icc x (x+1) ∩ V) ∪
      Neg.neg ⁻¹' (Icc y (y+1) ∩ V) := by
    rintro z ⟨hz,hz'⟩
    change |z| ∈ V at hz'
    by_cases hp : 0 ≤ z
    · exact Or.inl ⟨hz,abs_of_nonneg hp ▸ hz'⟩
    · refine Or.inr ⟨⟨?_,?_⟩,abs_of_neg (lt_of_not_ge hp) ▸ hz'⟩ <;> dsimp [y] <;> linarith [hz.1,hz.2]
  have hm : volume (Neg.neg ⁻¹' (Icc y (y+1) ∩ V)) = volume (Icc y (y+1) ∩ V) := by
    simpa only [mul_neg_one, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using
      Real.volume_preimage_mul_right (by norm_num : (-1 : ℝ) ≠ 0) (Icc y (y+1) ∩ V)
  calc
    _ ≤ _ := measure_mono inc
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal d := add_le_add (h x) (hm.le.trans (h y))
    _ = _ := by rw [← ENNReal.ofReal_add hd hd, two_mul]

private def Conclusion (A : Set ℝ) (ε R₀ : ℝ) : Prop :=
  ∃ S : Set ℝ, IsClosed S ∧ IsSymmetricSet S ∧ IsLargeSet ε S ∧
    Icc (-R₀) R₀ ⊆ S ∧ HasUnitLimitDensity S ∧
    ∀ lam t : ℝ, lam ≠ 0 → (affineImage lam t A \ S).Infinite

private theorem main_upward {A : Set ℝ} (hA : ¬ BddAbove A)
    {ε R₀ : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hR : 0 < R₀) : Conclusion A ε R₀ := by
  classical
  let B := A ∩ Ioi 0
  have hB : ¬ Bornology.IsBounded B := by
    intro hb
    obtain ⟨M,hM⟩ := hb.bddAbove
    obtain ⟨y,hy,hym⟩ := not_bddAbove_iff.mp hA (max M 0)
    have hy' : y ∈ B := ⟨hy,(le_max_right _ _).trans_lt hym⟩
    exact (not_le_of_gt ((le_max_left _ _).trans_lt hym)) (hM hy')
  let p (n : ℕ) := (n : ℝ)+1
  have hp (n : ℕ) : 1 ≤ p n := by dsimp [p]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp' (n : ℕ) : 0 < p n := zero_lt_one.trans_le (hp n)
  let d (n : ℕ) := ε / p n / 2
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity [hp' n]
  have hde (n : ℕ) : 2*d n ≤ ε := by
    have := div_le_self hε.le (hp n); dsimp [d]; linarith
  have hd' (n : ℕ) : d n < 1 := by linarith [hde n, hd n]
  have stage (n : ℕ) (r : ℝ) : ∃ (U : Set ℝ) (v : ℝ),
      IsOpen U ∧ (∀ y ∈ U, r < y ∧ y ≤ v) ∧ IsLargeSet (d n) Uᶜ ∧
      ∀ l t : ℝ, 1/p n ≤ l → l ≤ p n → |t| ≤ p n → (affineImage l t A ∩ U).Nonempty := by
    obtain ⟨F,U,hF,hopen,hbdd,hfar,hlarge,hhit⟩ := local_avoidance_proof B hB inter_subset_right
      (d n) (1/p n) (p n) (p n) (max r 1) (hd n) (hd' n) (by positivity [hp' n])
      ((one_div_le_one_div_of_le zero_lt_one (hp n)).trans (by simpa using hp n))
      (hp' n) (zero_lt_one.trans_le (le_max_right _ _))
    obtain ⟨v,hv⟩ := hbdd.bddAbove
    refine ⟨U,v,hopen,fun y hy => ⟨(le_max_left _ _).trans_lt (hfar hy),hv hy⟩,hlarge,?_⟩
    intro l t hl hu ht
    obtain ⟨y,⟨a,ha,hay⟩,hy⟩ := hhit l t hl hu ht
    exact ⟨y,⟨a,(hF ha).1,hay⟩,hy⟩
  choose U upper H using stage
  let r (n : ℕ) : ℝ := Nat.rec (R₀+2) (fun n s => max (s+1) (upper n s+2)) n
  have rstep (n : ℕ) : r n+1 ≤ r (n+1) := le_max_left _ _
  have rupper (n : ℕ) : upper n (r n)+2 ≤ r (n+1) := le_max_right _ _
  have rmono : Monotone r := monotone_nat_of_le_succ fun n => by linarith [rstep n]
  have rbase (n : ℕ) : R₀+2 ≤ r n := rmono (Nat.zero_le n)
  have rn (n : ℕ) : (n : ℝ) ≤ r n := by
    induction n with
    | zero => simp [r]; linarith
    | succ n ih => push_cast; linarith [rstep n]
  let V (n : ℕ) := abs ⁻¹' U n (r n)
  let D := ⋃ n, V n
  have vo (n : ℕ) : IsOpen (V n) := (H n (r n)).1.preimage continuous_abs
  have ho : IsOpen D := isOpen_iUnion vo
  have shell {n : ℕ} {y : ℝ} (hy : y ∈ V n) : r n < |y| ∧ |y|+2 ≤ r (n+1) := by
    obtain ⟨hl,hu⟩ := (H n (r n)).2.1 |y| hy
    exact ⟨hl,by linarith [rupper n]⟩
  have unique (x : ℝ) (i j : ℕ) (hi : (Icc x (x+1) ∩ V i).Nonempty)
      (hj : (Icc x (x+1) ∩ V j).Nonempty) : i = j := by
    obtain ⟨u,hu,hu'⟩ := hi
    obtain ⟨v,hv,hv'⟩ := hj
    rcases lt_trichotomy i j with h | h | h
    · have h₁ := shell (n := i) hu'; have h₂ := shell (n := j) hv'
      linarith [rmono (show i+1 ≤ j from h),abs_window hv hu]
    · exact h
    · have h₁ := shell (n := i) hu'; have h₂ := shell (n := j) hv'
      linarith [rmono (show j+1 ≤ i from h),abs_window hu hv]
  have vm (n : ℕ) (x : ℝ) : volume (Icc x (x+1) ∩ V n) ≤ ENNReal.ofReal (2*d n) :=
    reflect_mass (hd n).le
      (gap_of_large (hd' n).le (H n (r n)).1.measurableSet (H n (r n)).2.2.1) x
  have sym : IsSymmetricSet Dᶜ := by
    intro x
    simp [D,V,abs_neg]
  refine ⟨Dᶜ,ho.isClosed_compl,sym,large_of_gap hε.le ho.measurableSet (fun x =>
    single_window V x (unique x) fun n _ => (vm n x).trans (ENNReal.ofReal_le_ofReal (hde n))),?_,?_,?_⟩
  · intro y hy hyD
    obtain ⟨n,hn⟩ := mem_iUnion.mp hyD
    have := (shell (n := n) hn).1
    linarith [abs_le.mpr hy,rbase n]
  · rw [HasUnitLimitDensity, Metric.tendsto_nhds]
    intro e he
    have ht : Tendsto (fun n : ℕ => 2*d n) atTop (𝓝 0) := by
      simpa [d,p,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const he)
    let K := r N+2
    filter_upwards [isCompact_Icc.compl_mem_cocompact (s := Icc (-K) K)] with x hx
    have far : K < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    have hf : volume (Icc x (x+1) ∩ D) ≤ ENNReal.ofReal (max 0 (2*d N)) := by
      apply single_window V x (unique x)
      intro n hn
      obtain ⟨y,hy,hy'⟩ := hn
      have hNn : N ≤ n := by
        by_contra! hh
        have := (shell (n := n) hy').2
        have hmove := abs_window (x := x) (y := x) (by constructor <;> linarith) hy
        dsimp [K] at far; linarith [rmono (show n+1 ≤ N from hh)]
      have hpn : p N ≤ p n := by dsimp [p]; exact_mod_cast Nat.add_le_add_right hNn 1
      have hdn := div_le_div_of_nonneg_left hε.le (hp' N) hpn
      exact (vm n x).trans (ENNReal.ofReal_le_ofReal (le_max_of_le_right (by dsimp [d]; linarith)))
    have hsmall := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
    rw [ENNReal.toReal_ofReal (le_max_left _ _), max_eq_right (by positivity [hd N])] at hsmall
    rw [Real.dist_eq,abs_lt]
    have hsplit := window_split D ho.measurableSet x
    constructor <;> linarith [hN N le_rfl, ENNReal.toReal_nonneg (a := volume (Icc x (x+1) ∩ D))]
  · have hitpos (l t : ℝ) (hl : 0 < l) : (affineImage l t A \ Dᶜ).Infinite := by
      intro hf
      obtain ⟨M,hM⟩ := hf.bddAbove
      obtain ⟨n,hn⟩ := exists_nat_gt (max (max (1/l) l) (max |t| M))
      have hn₁ := (le_max_left _ _).trans_lt hn
      have hn₂ := (le_max_right _ _).trans_lt hn
      have hp₁ : 1/l ≤ p n := by dsimp [p]; linarith [le_max_left (1/l) l]
      have hl' : 1/p n ≤ l := by
        apply (div_le_iff₀ (hp' n)).mpr
        have := (div_le_iff₀ hl).mp hp₁; linarith
      obtain ⟨y,hay,hy⟩ := (H n (r n)).2.2.2 l t hl'
        (by dsimp [p]; linarith [le_max_right (1/l) l])
        (by dsimp [p]; linarith [le_max_left |t| M])
      have hyr := ((H n (r n)).2.1 y hy).1
      have hpos : 0 ≤ y := by linarith [rn n, Nat.cast_nonneg (α := ℝ) n]
      have hyV : y ∈ V n := by simpa [V,abs_of_nonneg hpos] using hy
      have hmem : y ∈ affineImage l t A \ Dᶜ := ⟨hay,fun h => h (mem_iUnion.mpr ⟨n,hyV⟩)⟩
      linarith [hM hmem,rn n,le_max_right |t| M]
    intro l t hl
    rcases lt_or_gt_of_ne hl with hneg | hpos
    · apply ((hitpos (-l) (-t) (neg_pos.mpr hneg)).image (neg_injective : Function.Injective (Neg.neg : ℝ → ℝ)).injOn).mono
      rintro _ ⟨y,⟨⟨a,ha,rfl⟩,hy⟩,rfl⟩
      exact ⟨⟨a,ha,by ring⟩,fun h => hy ((sym _).mpr h)⟩
    · exact hitpos _ _ hpos

public theorem erdos_similarity_in_the_large_proof (A : Set ℝ) (hA : ¬ Bornology.IsBounded A)
    (ε R₀ : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hR : 0 < R₀) :
    ∃ S : Set ℝ, IsClosed S ∧ IsSymmetricSet S ∧ IsLargeSet ε S ∧
      Icc (-R₀) R₀ ⊆ S ∧ HasUnitLimitDensity S ∧
      ∀ lam t : ℝ, lam ≠ 0 → (affineImage lam t A \ S).Infinite := by
  classical
  by_cases hab : BddAbove A
  · let B := Neg.neg ⁻¹' A
    have hB : ¬ BddAbove B := by
      rintro ⟨M,hM⟩
      apply hA (hab.isBounded ⟨-M,?_⟩)
      intro x hx
      have hy : -x ∈ B := by simpa [B] using hx
      linarith [hM hy]
    obtain ⟨S,ho,hs,hd,hr,hl,hout⟩ := main_upward hB hε hε' hR
    refine ⟨S,ho,hs,hd,hr,hl,fun l t h => (hout (-l) t (neg_ne_zero.mpr h)).mono ?_⟩
    rintro y ⟨⟨a,ha,rfl⟩,hy⟩
    exact ⟨⟨-a,ha,by ring⟩,hy⟩
  · exact main_upward hab hε hε' hR

end ErdosSimilarityYip

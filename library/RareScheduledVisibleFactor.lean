module

public import RareStationaryScheduleFactors
public import RareActualStripCost
public import Mathlib.Probability.Independence.InfinitePi
public import RareRawStationaryBlock

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators
namespace RarePhysicalFamilyApprox
open RareAncillaryPadding RareGroupLikelihood RareRawStationaryBlock
noncomputable section

def retainedIncrement {Y : Type*} (r : Y → ℝ) (a q : ℝ) (m : ℕ) (w : ℕ → Y) :=
  a * ∑ i ∈ Finset.range m, (max 0 (Z ((1-q)/q) i (fun j => q*r (w j)))-1)

theorem retainedIncrement_measurable {Y : Type*} [MeasurableSpace Y]
    (r : Y → ℝ) (mr : Measurable r) (a q : ℝ) (m : ℕ) :
    Measurable (retainedIncrement r a q m) := by
  unfold retainedIncrement
  have mA : Measurable (fun w : ℕ → Y => fun j : ℕ => q*r (w j)) :=
    Measurable.of_eval fun j => measurable_const.mul (mr.comp (measurable_pi_apply j))
  have mZ (i : ℕ) : Measurable (fun w : ℕ → Y =>
      max 0 (Z ((1-q)/q) i (fun j => q*r (w j)))-1) :=
    (measurable_const.max ((measurable_Z ((1-q)/q) i).comp mA)).sub_const 1
  exact measurable_const.mul (Finset.measurable_sum (Finset.range m) (fun i _ => mZ i))

theorem retained_affine_eq {Y : Type*} [MeasurableSpace Y]
    (r : Y → ℝ) (a h q : ℝ) (m : ℕ) (w : ℕ → Y) :
    stationaryAffine r (h*a) q (Finset.range m) w =
      1+h*retainedIncrement r a q m w := by
  unfold stationaryAffine retainedIncrement
  rw [← mul_assoc, Finset.mul_sum]

theorem stationaryVisibleFactor {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ)
    (mr : Measurable r) (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {a q : ℝ} (ha : 0≤a) (hq : 0<q) (hq1 : q<1) (B d : ℕ)
    (haB : (B:ℝ)*a≤1/2) (y₀ : Y) :
    let z := retainedIncrement r a q (B-(d+1))
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (∀ w, -(1/2 : ℝ) ≤ z w) ∧ Integrable z P ∧ (∫ w,z w ∂P)=0 := by
  dsimp only
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let z := retainedIncrement r a q (B-(d+1))
  let G := Finset.range (B-(d+1))
  have hfit : ∀ i∈G, i+(d+1)≤B := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hs : (G.card:ℝ)*a≤1/2 := by
    dsimp [G]
    rw [Finset.card_range]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le B (d+1)) ha).trans haB
  have hf := padded_affine_factor μ r mr hr ir h1 ha hq hq1 B d G y₀ hfit hs
  dsimp only at hf
  have he (w : ℕ → Y) : stationaryAffine r a q G w = 1+z w := by
    simpa only [one_mul] using retained_affine_eq r a 1 q (B-(d+1)) w
  have hi : Integrable z P := by
    have h := hf.2.2.2.2.1.sub (integrable_const 1)
    convert h using 1
    funext w
    change z w = stationaryAffine r a q G w - 1
    rw [he]
    ring
  refine ⟨fun w => ?_, hi, ?_⟩
  · have hsum := Finset.sum_le_sum (s := G) (fun i _ =>
      show (-1:ℝ) ≤ max 0 (Z ((1-q)/q) i (fun j => q*r (w j)))-1 from
        by linarith [le_max_left 0 (Z ((1-q)/q) i (fun j => q*r (w j)))])
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at hsum
    have hd := mul_le_mul_of_nonneg_left hsum ha
    change -(1/2:ℝ) ≤ a * ∑ i ∈ G, _
    nlinarith
  · have hm := hf.2.2.2.2.2.2.1
    simp_rw [he] at hm
    rw [integral_add (integrable_const 1) hi] at hm
    simpa using hm


open ProbabilityTheory in
theorem retainedIncrement_ae_block {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (r : Y → ℝ) (mr : Measurable r)
    (hr : ∀ y, 0≤r y) (ir : Integrable r μ) (h1 : (∫ y, r y ∂μ)=1)
    {q : ℝ} (hq : 0<q) (hq1 : q<1) (a : ℝ) (m : ℕ) :
    retainedIncrement r a q m =ᵐ[Measure.infinitePi (fun _ : ℕ => μ)]
      fun w => a*block ((1-q)/q) 0 m (fun j => q*r (w j)) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let A (j : ℕ) (w : ℕ → Y) := q*r (w j)
  have mA (j : ℕ) : Measurable (A j) := (mr.const_mul q).comp (measurable_pi_apply j)
  have iA : iIndepFun A P := iIndepFun_infinitePi (X := fun _ => fun y => q*r y)
    (fun _ => mr.const_mul q)
  have hAn (j : ℕ) (w : ℕ → Y) : 0≤A j w := mul_nonneg hq.le (hr (w j))
  have hM (j : ℕ) : (∫⁻ w, ENNReal.ofReal (A j w) ∂P) = ENNReal.ofReal q := by
    have mm : Measurable (fun y : Y => ENNReal.ofReal (q*r y)) := (mr.const_mul q).ennreal_ofReal
    have me : Measurable (fun w : ℕ → Y => w j) := measurable_pi_apply j
    have hmap : Measure.map (fun w : ℕ → Y => w j) P = μ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).map_eq
    calc
      _ = ∫⁻ y, ENNReal.ofReal (q*r y) ∂Measure.map (fun w : ℕ → Y => w j) P :=
        (lintegral_map mm me).symm
      _ = ENNReal.ofReal q := by
        rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (ir.const_mul q)
          (ae_of_all _ fun y => mul_nonneg hq.le (hr y)), integral_const_mul,h1,mul_one]
  have hZ (i : ℕ) : ∀ᵐ w ∂P, 0≤Z ((1-q)/q) i (fun j => A j w) := by
    have hq' : ENNReal.ofReal q<1 := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1)).2 hq1
    have e := RareActualStripCost.positive_visit P (fun j => A (i+j))
      (fun j => mA (i+j)) (iA.precomp (g := fun j => i+j) (fun _ _ => Nat.add_left_cancel))
      (fun j => hAn (i+j)) _ hq' (fun j => hM (i+j)) (c := (1-q)/q)
      (div_nonneg (by linarith) hq.le)
    simpa only [Z,Nat.zero_add] using e
  filter_upwards [ae_all_iff.mpr hZ] with w hw
  unfold retainedIncrement block
  simp only [Nat.zero_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [max_eq_right (hw i)]

end
end RarePhysicalFamilyApprox

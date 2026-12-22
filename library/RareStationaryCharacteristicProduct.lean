module

public import RareHeavyStationaryBlock
public import RareCharacteristicPowerLimit

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology BigOperators
namespace RareStationaryCharacteristicProduct

theorem complete_blocks (n B : ℝ → ℕ) (s : ℝ → ℝ) {τ : ℝ}
    (hS : Tendsto (fun a => (B a:ℝ)*s a) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hT : Tendsto (fun a => (n a:ℝ)*s a) (𝓝[>] (0:ℝ)) (𝓝 τ))
    (hs : ∀ᶠ a in 𝓝[>] (0:ℝ), 0≤s a) (hB : ∀ᶠ a in 𝓝[>] (0:ℝ), 0<B a) :
    Tendsto (fun a => (n a/B a:ℕ) * (B a:ℝ)*s a) (𝓝[>] (0:ℝ)) (𝓝 τ) := by
  have hr : Tendsto (fun a => (n a % B a:ℕ) * s a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hS
    · filter_upwards [hs] with a ha
      exact mul_nonneg (Nat.cast_nonneg _) ha
    · filter_upwards [hs,hB] with a ha hb
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (n a) hb).le) ha
  have h := hT.sub hr
  refine (by simpa only [sub_zero] using h :
    Tendsto (fun a => (n a:ℝ)*s a - (n a % B a:ℕ)*s a) (𝓝[>] (0:ℝ)) (𝓝 τ)).congr' ?_
  exact Eventually.of_forall (fun a => by
    have e : (n a % B a:ℕ)+(B a:ℝ)*(n a/B a:ℕ)=(n a:ℝ) := by exact_mod_cast Nat.mod_add_div (n a) (B a)
    nlinarith only [congrArg (fun x : ℝ => x*s a) e])

theorem characteristic_of_scaled_blocks {X : Type*} {l : Filter X}
    (N : X → ℕ) (d : X → ℝ) (V : X → ℂ) (C : ℂ) (τ : ℝ)
    (hd : Tendsto d l (𝓝 0))
    (hN : Tendsto (fun a => (N a:ℝ)*d a) l (𝓝 τ))
    (hV : Tendsto V l (𝓝 C)) (hchar : ∀ᶠ a in l, ‖1+d a • V a‖≤1) :
    Tendsto (fun a => (1+d a • V a)^(N a)) l (𝓝 (Complex.exp (τ • C))) := by
  have hsmall : Tendsto (fun a => d a • V a) l (𝓝 0) := by simpa only [zero_smul] using hd.smul hV
  have hstep : Tendsto (fun a => (N a:ℂ) * (d a • V a)) l (𝓝 (τ • C)) := by
    convert hN.smul hV using 1
    funext a
    simp [Complex.real_smul,mul_assoc]
  exact RareCharacteristicProduct.characteristic_power_limit N (fun a => d a • V a) (τ • C)
    hsmall hstep hchar

end RareStationaryCharacteristicProduct

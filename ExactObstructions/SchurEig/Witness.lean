import ExactObstructions.SchurEig.ChainRule

/-!
A worked example with three sensors, two targets and three observations.
-/

namespace ExactObstructions.SchurEig

open ExactMatrix ExactMatrix.Mat

/-- The model `X = L z`, `Y = M z` for independent unit variables `z`. -/
def Joint.ofFactors {d k m : Nat} (L : Mat Rat d m) (M : Mat Rat k m) : Joint d k :=
  ⟨L * Lᵀ, L * Mᵀ, M * Mᵀ⟩

theorem Joint.ofFactors_symm {d k m : Nat} (L : Mat Rat d m) (M : Mat Rat k m) :
    (Joint.ofFactors L M).Symm := by
  constructor <;> simp only [Joint.ofFactors, tr_mul, tr_tr]

theorem Joint.ofFactors_psd {d k m : Nat} (L : Mat Rat d m) (M : Mat Rat k m) :
    PSD (Joint.ofFactors L M).full := by
  intro v
  rw [stack_split v, Joint.quad_full]
  generalize (fun i => v (Fin.castAdd k i)) = a
  generalize (fun j => v (Fin.natAdd d j)) = b
  have h := dot_self_nonneg fun i => Lᵀ.app a i + Mᵀ.app b i
  have h1 : quad (L * Lᵀ) a = dot (Lᵀ.app a) (Lᵀ.app a) := by rw [quad, app_mul, dot_app]
  have h2 : quad (M * Mᵀ) b = dot (Mᵀ.app b) (Mᵀ.app b) := by rw [quad, app_mul, dot_app]
  have h3 : dot a ((L * Mᵀ).app b) = dot (Lᵀ.app a) (Mᵀ.app b) := by rw [app_mul, dot_app]
  have h4 : dot (fun i => Lᵀ.app a i + Mᵀ.app b i) (fun i => Lᵀ.app a i + Mᵀ.app b i) =
      dot (Lᵀ.app a) (Lᵀ.app a) + 2 * dot (Lᵀ.app a) (Mᵀ.app b) + dot (Mᵀ.app b) (Mᵀ.app b) := by
    rw [dot_add, dot_comm _ (Lᵀ.app a), dot_comm _ (Mᵀ.app b), dot_add, dot_add,
      dot_comm (Mᵀ.app b) (Lᵀ.app a)]; grind
  rw [h4] at h
  simp only [Joint.ofFactors]; rw [h1, h2, h3]; exact h

namespace Example

/-- The matrix with the given rows. -/
def table {m n : Nat} (rows : List (List Rat)) : Mat Rat m n := fun i j =>
  (rows.getD i.val []).getD j.val 0

def sensors : Mat Rat 3 5 := table [[2, 1, 0, 3, 1], [1, 2, 1, -2, 2], [0, 1, 2, 1, -3]]
def targets : Mat Rat 2 5 := table [[1, 0, 0, 1, 0], [0, 1, 0, 0, 1]]
def model : Joint 3 2 := Joint.ofFactors sensors targets
/-- Inverse of the target covariance `2 I`. -/
def inverse : Mat Rat 2 2 := table [[1/2, 0], [0, 1/2]]
def probes : Fin 3 → Vec Rat 3 := fun t => (table [[1, -1, 2], [2, 1, -1], [-1, 3, 1]] : Mat Rat 3 3) t
def noise : Fin 3 → Rat := fun t => [1/2, 1/3, 2/5].getD t.val 0

theorem inverse_ok : IsInv model.YY inverse := by
  constructor <;> funext i j <;> revert i j <;> decide +kernel

theorem noise_pos : ∀ t, 0 < noise t := by decide +kernel

theorem gains_value : gains model.XX (model.cond inverse) probes noise = 2648306 / 8281 := by
  decide +kernel

/-- The three expressions for the cumulative gain, with their common value. -/
theorem three_steps :
    gains model.XX (model.cond inverse) probes noise = 2648306 / 8281 ∧
    det model.YY / det (model.run probes noise).YY = 2648306 / 8281 ∧
    det (batch model.XX probes noise) / det (batch (model.cond inverse) probes noise) =
      2648306 / 8281 := by
  have hs : model.Symm := Joint.ofFactors_symm sensors targets
  have hp : PSD model.full := Joint.ofFactors_psd sensors targets
  refine ⟨gains_value, ?_, ?_⟩
  · rw [← gains_eq_det_ratio hs hp inverse_ok probes noise noise_pos]; exact gains_value
  · have hc : (model.cond inverse)ᵀ = model.cond inverse := by
      funext i j; revert i j; decide +kernel
    rw [← gains_eq_batch_ratio hs.1 (Joint.psd_XX hp) hc (Joint.psd_cond hp inverse_ok) probes noise
      noise_pos]
    exact gains_value

end Example

end ExactObstructions.SchurEig

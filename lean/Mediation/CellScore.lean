import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Common normalization of the half Bell functional for a pair of path weights. -/

noncomputable section
namespace Mediation.Cell
open MeasureTheory

def density (h t : ℝ) : ℝ :=
  Real.sqrt (h/Real.pi) * Real.exp (-h*t^2)

def score (L R E : ℝ → ℝ) (h a b v : ℝ) : ℝ :=
  ∫ t : ℝ, density h t * (a*L t + b*R t + 2*Real.sqrt (a*b)*v*E t)

end Mediation.Cell

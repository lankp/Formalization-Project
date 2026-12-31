/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Torsors/TensorOfGeneratorTorsors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# Sections of a tensor product of sheaves of modules

For $\mathcal O_X$-modules $\mathcal L$ and $\mathcal N$ on a ringed space, the map $\mathcal L(U)
\times \mathcal N(U) \to (\mathcal L \otimes \mathcal N)(U)$, $(s, t) \mapsto s \otimes t$, is
linear in each variable.

## Main results

* `DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection_smul_left`,
  `DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection_smul_right`: $rs \otimes t = r (s
  \otimes t) = s \otimes rt$. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TensorProduct TopologicalSpace

universe u

namespace DCAG.SheafOfModules.TensorStalkRingedSpace

variable (X : RingedSpace.{u, u})
  (L N : SheafOfModules.{u} (structureSheafRing X))

/-- $rs \otimes t = r (s \otimes t)$ in $(\mathcal L \otimes \mathcal N)(U)$, for
$r \in \mathcal O_X(U)$. -/
theorem toTensorSheafSection_smul_left (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        ((r • s) ⊗ₜ[X.presheaf.obj (op U)] t) =
      @SMul.smul ((DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [← TensorProduct.smul_tmul']
  exact (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom.map_smul r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

/-- $s \otimes rt = r (s \otimes t)$ in $(\mathcal L \otimes \mathcal N)(U)$, for
$r \in \mathcal O_X(U)$. -/
theorem toTensorSheafSection_smul_right (U : Opens X.carrier) (r : X.presheaf.obj (op U))
    (s : L.val.obj (op U)) (t : N.val.obj (op U)) :
    DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
        (s ⊗ₜ[X.presheaf.obj (op U)] (r • t)) =
      @SMul.smul ((DCAG.SheafOfModules.Tensor.ringSheaf ⟨X.presheaf, X.IsSheaf⟩).obj.obj (op U))
          _ _ r
        (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X L N (op U)
          (s ⊗ₜ t)) := by
  rw [TensorProduct.tmul_smul]
  exact (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
    ⟨X.presheaf, X.IsSheaf⟩).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) L.val N.val)).app (op U)).hom.map_smul r
      (s ⊗ₜ[X.presheaf.obj (op U)] t)

end DCAG.SheafOfModules.TensorStalkRingedSpace

end

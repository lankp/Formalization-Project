/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/EtaleZariskiCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.SpreadingOut.LocalIsomorphism.AwayIsomorphism
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.SitesAndSheaves.Cocontinuous.AlmostCocontinuousDefs
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.BigSiteSheafCohomology

/-!
# Étale and Zariski cohomology of a scheme with strictly henselian local rings

Let `S` be a scheme all of whose local rings are strictly henselian. Then étale cohomology of
an abelian sheaf on the small étale site of `S` agrees in every degree with Zariski cohomology
of its restriction to the open subschemes of `S`.

## References

* [Stacks Project, Tag 09AX](https://stacks.math.columbia.edu/tag/09AX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe w u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-! ### Finite limits of open subschemes inside the small étale site -/

/-- The intersection of two open subschemes, with its two inclusions, as a cone over any cospan
of open subschemes. -/
public def opensInfPullbackCone {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) : PullbackCone f g :=
  PullbackCone.mk (homOfLE inf_le_left : U ⊓ V ⟶ U)
    (homOfLE inf_le_right : U ⊓ V ⟶ V) (Subsingleton.elim _ _)

/-- The intersection of two open subschemes is their fibre product. -/
public def isLimitOpensInfPullbackCone {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) :
    IsLimit (opensInfPullbackCone f g) :=
  PullbackCone.IsLimit.mk _ (fun s => homOfLE (le_inf (s.fst).le (s.snd).le))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _)

end AlgebraicGeometry

end

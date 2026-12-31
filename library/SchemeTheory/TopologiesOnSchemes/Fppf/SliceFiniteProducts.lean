/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Fppf/SliceFiniteProducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Finite products in the big fppf site over a scheme

The big fppf site over `S` has finite products, and its functor to the schemes over `S` is fully
faithful and preserves them: the inclusion of the big site into the schemes preserves fibre
products.

## Main definitions

* `AlgebraicGeometry.fullyFaithfulOverPostBigFppfInclusion`: the functor to the schemes over `S` is
  fully faithful.

## Main results

* `AlgebraicGeometry.hasFiniteProducts_bigFppfOver`
* `AlgebraicGeometry.preservesFiniteProducts_overPost_bigFppfInclusion`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from the big fppf site over `S` to the schemes over `S` preserves the final
object. -/
theorem preservesTerminal_overPost_bigFppfInclusion :
    PreservesLimitsOfShape (Discrete.{0} PEmpty)
      (Over.post (X := B.obj hS) B.inclusion) := by
  have h : IsTerminal ((Over.post (X := B.obj hS) B.inclusion).obj
      (⊤_ (BigFppfOver B S hS))) :=
    IsTerminal.ofIso (Over.mkIdTerminal (X := S))
      ((Over.post (X := B.obj hS) B.inclusion).mapIso
        (terminalIsTerminal.uniqueUpToIso (isTerminalMkIdBigFppfOver B S hS))).symm
  have := preservesTerminal_of_iso (Over.post (X := B.obj hS) B.inclusion)
    (h.uniqueUpToIso terminalIsTerminal)
  exact preservesLimitsOfShape_pempty_of_preservesTerminal _

/-- The big fppf site over `S` has finite products. -/
instance hasFiniteProducts_bigFppfOver : HasFiniteProducts (BigFppfOver B S hS) :=
  hasFiniteProducts_of_has_binary_and_terminal

/-- The functor from the big fppf site over `S` to the schemes over `S` preserves finite
products. -/
theorem preservesFiniteProducts_overPost_bigFppfInclusion :
    PreservesFiniteProducts (Over.post (X := B.obj hS) B.inclusion) := by
  have := preservesTerminal_overPost_bigFppfInclusion B S hS
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- The functor from the big fppf site over `S` to the schemes over `S` is fully faithful. -/
def fullyFaithfulOverPostBigFppfInclusion :
    (Over.post (X := B.obj hS) B.inclusion).FullyFaithful :=
  (Functor.FullyFaithful.ofFullyFaithful B.inclusion).over (X := B.obj hS)

end AlgebraicGeometry

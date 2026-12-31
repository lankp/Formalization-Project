/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The ringed small étale site is essentially small
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The category of the small étale ringed site of an algebraic space is essentially small. -/
instance instEssentiallySmallSmallEtaleRingedSite :
    EssentiallySmall.{u} (smallEtaleRingedSite B S hS F hF).C :=
  SmallEtale.instEssentiallySmall B S hS F

end AlgebraicGeometry.Space

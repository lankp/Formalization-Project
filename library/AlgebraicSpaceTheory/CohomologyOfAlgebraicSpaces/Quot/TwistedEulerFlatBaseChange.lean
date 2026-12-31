/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/TwistedEulerFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction

/-!
# The identity chart of the space of a scheme
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TensorProduct DCAG.Cohomology.SiteModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The identity chart of a scheme -/

section GlobalSections

/-- The identity chart of the space of a scheme `V`. -/
def schemeSpaceSelfChart (V : BigFppfOver B S hS) :
    SmallEtale B S hS ((schemeSpaceFunctor B S hS).obj V).1 :=
  selfChart B S hS V

/-- The structure morphism of the identity chart is an isomorphism. -/
instance isIso_schemeSpaceSelfChart_hom (V : BigFppfOver B S hS) :
    IsIso (schemeSpaceSelfChart V).obj.hom :=
  inferInstanceAs (IsIso (𝟙 (yoneda.obj V)))

/-- The identity chart of the space of an affine scheme is affine. -/
instance isAffine_chartScheme_schemeSpaceSelfChart (V : BigFppfOver B S hS)
    [h : IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    IsAffine (chartScheme (schemeSpaceSelfChart V)) :=
  h

end GlobalSections

end AlgebraicGeometry.Space

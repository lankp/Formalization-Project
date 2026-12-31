/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullnessViaSigmaSite

/-!
# Modules on the site of the charts of an étale covering

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberRestrictionEquivalence`: the modules on `X`
  are equivalent to those on the site of the charts of an étale covering of `X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-- The site of the charts of the members of a family of algebraic spaces étale over `X` is
essentially small. -/
instance essentiallySmall_memberSite : EssentiallySmall.{u} (MemberSite B S hS Yi f hf) :=
  essentiallySmall_of_fully_faithful (memberFunctor B S hS Yi f hf)

/-- A category with all limits has the limits indexed by the comma categories of `memberFunctor`
under a chart of `X`. -/
instance hasLimitsOfShape_structuredArrow_memberFunctor (W : (SmallEtale B S hS X.1)ᵒᵖ)
    (A : Type (u + 1)) [Category.{u} A] [HasLimits A] :
    HasLimitsOfShape (StructuredArrow W (memberFunctor B S hS Yi f hf).op) A :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

section CoverDense

variable [(memberFunctor B S hS Yi f hf).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The equivalence of the `𝒪_X`-modules with the modules on the site of the charts of the `fᵢ`, if
this site is dense in the small étale site of `X`. -/
def memberRestrictionEquivalence :
    Modules.{u, u} B S hS X.1 X.2 ≌ SheafOfModules.{u} (memberRing B S hS Yi f hf) :=
  DCAG.DenseSubsiteModules.moduleRestrictionEquivalence (memberTopology B S hS Yi f hf)
    (SmallEtale.topology B S hS X.1) (memberFunctor B S hS Yi f hf)
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-- Restriction of `𝒪_X`-modules to the charts of the members is an equivalence. -/
instance isEquivalence_memberRestriction : (memberRestriction B S hS Yi f hf).IsEquivalence :=
  (memberRestrictionEquivalence B S hS Yi f hf).isEquivalence_functor

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end

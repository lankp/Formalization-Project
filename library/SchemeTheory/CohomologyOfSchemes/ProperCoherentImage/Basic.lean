/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCoherentImage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCoherentImage.Locality
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Coherence of higher direct images is local on the base

Let `f : X ⟶ S` be a morphism of schemes and `F` a module on `X`.  If `Rᵖ f_* F` is coherent over
the members of an open cover of `S`, then it is coherent.  Hence coherence for proper morphisms
follows from the case of an affine base.

## Main definitions

* `AlgebraicGeometry.ProperCoherentImage.HigherDirectImageIsCoherentOverAffineBase`: coherence of
  the higher direct images of coherent modules along proper morphisms to affine locally Noetherian
  schemes.  It holds:
  `AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase`.

## Main results

* `AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherent_of_overAffineBase`: coherence
  is local.
* `AlgebraicGeometry.ProperCoherentImage.isCoherent_higherDirectImage_of_isProper`: the reduction to
  an affine base.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02O5
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProperCoherentImage

attribute [local instance] HasDerivedCategory.standard

/-- The higher direct images of coherent modules along proper morphisms to affine locally Noetherian
schemes are coherent. -/
def HigherDirectImageIsCoherentOverAffineBase : Prop :=
  ∀ (X S : Scheme.{u}) (f : X ⟶ S), IsAffine S → IsLocallyNoetherian S → IsProper f →
    ∀ F : X.Modules, F.IsCoherent → ∀ i : ℕ,
      (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent

/-- If the higher direct images of coherent modules along proper morphisms to affine locally
Noetherian schemes are coherent, then so are those along proper morphisms to locally Noetherian
schemes. -/
theorem isCoherent_higherDirectImage_of_isProper
    (haff : HigherDirectImageIsCoherentOverAffineBase.{u}) {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [IsProper f] (F : X.Modules) [F.IsCoherent] (i : ℕ) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent :=
  ProjectiveCoherentImage.isCoherent_higherDirectImage_of_cover f F i
    (fun U : S.affineOpens ↦ (U : S.Opens))
    (iSup_affineOpens_eq_top S) fun U ↦ haff _ _ _ U.2 inferInstance inferInstance _
      (Modules.isCoherent_restrict F (f ⁻¹ᵁ (U : S.Opens))) i

end AlgebraicGeometry.ProperCoherentImage

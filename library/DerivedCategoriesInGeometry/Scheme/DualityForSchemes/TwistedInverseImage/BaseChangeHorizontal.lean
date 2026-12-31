/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DerivedQCoh.AffineOpensChaoticQuasicoherentEquality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.Composition
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.UniqueComp
public import Preliminaries.Categories.Comma.Over.PullbackCoherence
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedPushforward.CompositesOfLeftDerivedFunctors
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PastingOfMates
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.EtaleCohomology.SmallEtaleAbelianDerivedFunctors
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import SchemeTheory.Varieties.Geometrically.BaseChange

/-!
# Composition of derived pullbacks as a conjugate

For morphisms of schemes `a : X ⟶ Y` and `b : Y ⟶ Z`, the isomorphism `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` on
`D_QCoh` as the conjugate of `Ra_* ⋙ Rb_* ≅ R(a ≫ b)_*`.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedPullbackCompIsoConj`: this isomorphism.
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.ObjectProperty
open DCAG.Cohomology.DerivedBaseChangePasting (mate_twoSquare_paste)

open scoped CategoryTheory.TwoSquare

universe u

namespace DCAG.Duality





variable {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z)
  (hpusha : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward a).obj K.obj)).IsQuasicoherent)
  (hpushb : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor Z.Modules i).obj
      ((derivedPushforward b).obj K.obj)).IsQuasicoherent)
  (hpushab : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Z.Modules i).obj
      ((derivedPushforward (a ≫ b)).obj K.obj)).IsQuasicoherent)
  (hpulla : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback a).obj K.obj)).IsQuasicoherent)
  (hpullb : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPullback b).obj K.obj)).IsQuasicoherent)
  (hpullab : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPullback (a ≫ b)).obj K.obj)).IsQuasicoherent)

/-- **The isomorphism `Lb^* ⋙ La^* ≅ L(a ≫ b)^*` on `D_QCoh`** that is conjugate to
`Ra_* ⋙ Rb_* ≅ R(a ≫ b)_*` for the adjunctions `Lb^* ⋙ La^* ⊣ Ra_* ⋙ Rb_*` and
`L(a ≫ b)^* ⊣ R(a ≫ b)_*`. -/
def quasiCoherentDerivedPullbackCompIsoConj :
    quasiCoherentDerivedPullback b hpullb ⋙ quasiCoherentDerivedPullback a hpulla ≅
      quasiCoherentDerivedPullback (a ≫ b) hpullab :=
  (conjugateIsoEquiv (quasiCoherentDerivedAdjunction (a ≫ b) hpullab hpushab)
      ((quasiCoherentDerivedAdjunction b hpullb hpushb).comp
        (quasiCoherentDerivedAdjunction a hpulla hpusha))).symm
    (quasiCoherentDerivedPushforwardCompIso a b hpusha hpushb hpushab).symm



end DCAG.Duality

end

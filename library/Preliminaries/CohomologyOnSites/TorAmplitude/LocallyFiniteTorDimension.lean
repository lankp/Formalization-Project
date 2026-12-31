/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/LocallyFiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Preliminaries.Tags.StacksAttribute

/-!
# Locally finite tor-dimension

Let `(C, O)` be a ringed site. An object `E` of `D(O)` has locally finite tor-dimension if every
object of `C` has a covering by objects `V` such that `E|_V` has finite tor-dimension.

The instances of this file say that the assumptions for all objects `U` hold for each ringed site
`C/U`. They are local, and other files switch them on.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedRestriction`: the restriction `D(O) ⟶ D(O_U)`.
* `DCAG.SheafOfModules.DerivedTensorProduct.LocallyHasFiniteTorDimension`

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u v w d

namespace AlgebraicGeometry.RingedSite

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The restriction to `C/U` preserves finite limits. -/
local instance sliceRestrictionPreservesFiniteLimits (U : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U

/-- The restriction to `C/U` preserves finite colimits. -/
local instance sliceRestrictionPreservesFiniteColimits (U : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U

variable [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [hSliceDerived : ∀ U : X.C,
    HasDerivedCategory.{d} (RingedSite.Modules.{max u v, v, w} (X.over U))]

/-- The modules on `C/U` have a derived category. -/
local instance sliceHasDerivedCategory (U : X.C) :
    HasDerivedCategory.{d}
      (SheafOfModules.{w} ((ringSheaf X.O).over U)) :=
  hSliceDerived U

/-- The restriction `D(O) ⟶ D(O_U)`, `E ↦ E|_U`. -/
def derivedRestriction (U : X.C) :
    RingedSite.DerivedModules.{u, v, w, d} X ⥤
      RingedSite.DerivedModules.{max u v, v, w, d} (X.over U) :=
  (SheafOfModules.overFunctor.{w}
    (ringSheaf X.O) U).mapDerivedCategory

end AlgebraicGeometry.RingedSite

namespace DCAG.SheafOfModules.DerivedTensorProduct

open AlgebraicGeometry

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}}
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

variable [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [hSliceDerived : ∀ U : X.C,
    HasDerivedCategory.{d} (RingedSite.Modules.{max u v, v, w} (X.over U))]

/-- The modules on the ringed site `C/U` have a derived category. -/
local instance sliceDerived (U : X.C) :
    HasDerivedCategory.{d} (RingedSite.Modules.{max u v, v, w} (X.over U)) :=
  hSliceDerived U

variable
  [∀ U : X.C,
    (sheafTensor.{max u v, v, w, w, w} (X.over U).O).Additive]
  [∀ (U : X.C) M,
    ((sheafTensor.{max u v, v, w, w, w} (X.over U).O).obj M).Additive]
  [∀ (U : X.C) (K L : CochainComplex (RingedSite.Modules.{max u v, v, w} (X.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (sheafTensor (X.over U).O) (ComplexShape.up ℤ)]

/-- The tensor product of modules on `C/U` is additive in the first factor. -/
local instance sliceTensorAdditive (U : X.C) :
    (sheafTensor.{max u v, v, w, w, w} (X.over U).O).Additive :=
  (inferInstance : ∀ U : X.C,
    (sheafTensor.{max u v, v, w, w, w} (X.over U).O).Additive) U

/-- The tensor product of modules on `C/U` is additive in the second factor. -/
local instance sliceTensorObjAdditive (U : X.C)
    (M : RingedSite.Modules.{max u v, v, w} (X.over U)) :
    ((sheafTensor.{max u v, v, w, w, w}
      (X.over U).O).obj M).Additive :=
  (inferInstance : ∀ (U : X.C) M,
    ((sheafTensor.{max u v, v, w, w, w}
      (X.over U).O).obj M).Additive) U M

/-- Complexes of modules on `C/U` have a tensor product. -/
local instance sliceHasMapBifunctor (U : X.C)
    (K L : CochainComplex (RingedSite.Modules.{max u v, v, w} (X.over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (sheafTensor (X.over U).O) (ComplexShape.up ℤ) :=
  (inferInstance : ∀ (U : X.C) (K L : CochainComplex
      (RingedSite.Modules.{max u v, v, w} (X.over U)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (sheafTensor (X.over U).O) (ComplexShape.up ℤ)) U K L

/-- The object `E` of `D(O)` has locally finite tor-dimension: every object `U` has a covering by
objects `V` such that `E|_V` has finite tor-dimension. -/
@[stacks 08FZ "locally finite tor dimension"]
def LocallyHasFiniteTorDimension
    (T : ∀ U : X.C, DerivedTensorProduct.{max u v, v, w, d} (X.over U))
    (E : RingedSite.DerivedModules.{u, v, w, d} X) : Prop :=
  ∀ U : X.C, ∃ S : Presieve U, Sieve.generate S ∈ X.J U ∧
    ∀ ⦃V : X.C⦄ (f : V ⟶ U), S f →
      HasFiniteTorDimension (T V) ((RingedSite.derivedRestriction.{u, v, w, d} X V).obj E)

end DCAG.SheafOfModules.DerivedTensorProduct

end

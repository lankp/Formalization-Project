/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorsorsAndColimits/KFlatResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove
import Preliminaries.Tags.StacksAttribute

/-!
# A chosen K-flat resolution on a ringed site

## Main definitions

* `DCAG.Cohomology.kFlatResolution`: a chosen K-flat complex with a quasi-isomorphism to a given
  complex of sheaves of modules.
* `DCAG.Cohomology.kFlatResolutionHom`: the quasi-isomorphism.

## Main results

* `DCAG.Cohomology.kFlatResolution_kFlat`: the chosen complex is K-flat.
* `DCAG.Cohomology.kFlatResolutionHom_quasiIso`: the augmentation is a quasi-isomorphism.

## References

* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.SheafOfModules

namespace DCAG.Cohomology

universe u

variable (X : AlgebraicGeometry.RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (G : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf X.O)) ℤ)

/-- A chosen K-flat resolution of a complex of sheaves of modules. -/
def kFlatResolution : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf X.O)) ℤ :=
  (KFlatResolution.exists_kFlatResolution X.O G).choose

/-- The augmentation from the chosen K-flat resolution. -/
def kFlatResolutionHom : kFlatResolution X G ⟶ G :=
  (KFlatResolution.exists_kFlatResolution X.O G).choose_spec.choose

/-- The augmentation from the chosen resolution is a quasi-isomorphism. -/
@[stacks 06YS "quasi-isomorphism of the augmentation"]
theorem kFlatResolutionHom_quasiIso : QuasiIso (kFlatResolutionHom X G) :=
  (KFlatResolution.exists_kFlatResolution X.O G).choose_spec.choose_spec.2.2.1

variable
  [(Tensor.sheafTensor X.O : SheafOfModules.{u} (Tensor.ringSheaf X.O) ⥤
    SheafOfModules.{u} (Tensor.ringSheaf X.O) ⥤
      SheafOfModules.{u} (Tensor.ringSheaf X.O)).Additive]
  [∀ M : SheafOfModules.{u} (Tensor.ringSheaf X.O), ((Tensor.sheafTensor X.O).obj M).Additive]
  [∀ K L : CochainComplex (SheafOfModules.{u} (Tensor.ringSheaf X.O)) ℤ,
    HomologicalComplex.HasMapBifunctor K L (Tensor.sheafTensor X.O) (ComplexShape.up ℤ)]

/-- The chosen resolution is K-flat. -/
@[stacks 06YS "K-flatness of the chosen resolution"]
theorem kFlatResolution_kFlat : IsKFlat X.O (kFlatResolution X G) :=
  (KFlatResolution.exists_kFlatResolution X.O G).choose_spec.choose_spec.1

end DCAG.Cohomology

end

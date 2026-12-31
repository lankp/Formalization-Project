/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/StrictlyPerfectHomKFlatSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.InternalHom.StrictlyPerfectHomKFlat
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat

/-!
# The internal Hom complex out of a strictly perfect complex on a ringed site is K-flat

## Main results

* `AlgebraicGeometry.RingedSite.isKFlat_sheafHomComplex_of_isKFlat`: if `E` is a complex of modules
  on a ringed site with finitely many nonzero terms, all direct summands of finite free modules, and
  `F` is K-flat, then `SheafHom(E, F)` is K-flat.

## References

* [Stacks Project, Tag 0GM5](https://stacks.math.columbia.edu/tag/0GM5)
* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite ZeroObject

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive hasFiniteBiproducts_sheafOfModules

variable (X : RingedSite.{u, u, u})

/-- The zero morphism from the zero complex to an acyclic complex is a quasi-isomorphism: in
every degree both homologies vanish. -/
private theorem quasiIso_zero_of_acyclic₉
    {T : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hT : T.Acyclic) :
    QuasiIso (0 : (0 : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) ⟶ T) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (HomologicalComplex.acyclic_of_isZero _ (isZero_zero _) i).isZero_homology.isIso
    (hT i).isZero_homology _

/-- Let `E` have finitely many nonzero terms, all direct summands of finite free modules. If `T` is
acyclic, then so is `SheafHom(E, T)`. -/
theorem acyclic_sheafHomComplex_of_acyclic
    (E T : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i : ℤ, IsFiniteFreeSummand X (E.X i))
    (hT : T.Acyclic) :
    (sheafHomComplex X E T).obj.Acyclic := by
  have hq : QuasiIso (0 : (0 : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) ⟶ T) :=
    quasiIso_zero_of_acyclic₉ X hT
  have hmap := homMap_quasiIso_of_isFiniteFreeSummand X (0 : (0 : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) ⟶ T) E hE hterm
  refine (HomologicalComplex.acyclic_iff_of_quasiIso _ hmap).1 ?_
  exact HomologicalComplex.acyclic_of_isZero _
    (DCAG.SheafOfModules.sheafHomComplex_isZero_of_isZero_target X E (isZero_zero _))

/-- Let `E` have finitely many nonzero terms, all direct summands of finite free modules. If `F` is
K-flat, then so is `SheafHom(E, F)`. -/
@[stacks 0GM5 "on a ringed site"]
theorem isKFlat_sheafHomComplex_of_isKFlat
    (E F : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i : ℤ, IsFiniteFreeSummand X (E.X i))
    (hF : letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
      DCAG.SheafOfModules.IsKFlat X.O F) :
    letI : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
    DCAG.SheafOfModules.IsKFlat X.O (sheafHomComplex X E F).obj := by
  have : X.J.WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  intro G hG
  have h1 : (tensorTotal X G F).Acyclic :=
    (HomologicalComplex.acyclic_iff_of_quasiIso
      (tensorTotalIsoTensorComplex X G F).hom inferInstance).2 (hF G hG)
  have h2 : (sheafHomComplex X E (tensorTotal X G F)).obj.Acyclic :=
    acyclic_sheafHomComplex_of_acyclic X E _ hE hterm h1
  have h3 : (tensorTotal X G (sheafHomComplex X E F).obj).Acyclic :=
    (HomologicalComplex.acyclic_iff_of_quasiIso _
      (tensorHomInterchange_quasiIso_of_isFiniteFreeSummand X G F E hE hterm)).2 h2
  exact (HomologicalComplex.acyclic_iff_of_quasiIso
    (tensorTotalIsoTensorComplex X G (sheafHomComplex X E F).obj).hom inferInstance).1 h3

end AlgebraicGeometry.RingedSite

end

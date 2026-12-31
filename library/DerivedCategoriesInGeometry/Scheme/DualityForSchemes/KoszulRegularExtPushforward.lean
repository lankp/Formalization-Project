/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulRegularExtPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularDerivedDual
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
import all SchemeTheory.Divisors.OpenIndependence

/-!
# The cohomology sheaves of `R ℰom(𝒪_X, 𝒪_Y)` for a closed immersion, pushed forward

Let `i : X ⟶ Y` be a closed immersion of schemes with ideal sheaf `𝓘 ⊆ 𝒪_Y`, and let `J` be a
K-injective resolution of `𝒪_Y`. The complex `ℰom(𝒪_X, J)` of sheaves of homomorphisms with exact
support represents `R ℰom(𝒪_X, 𝒪_Y)` ([Stacks, Tag 0A76]), and
`i_* Hⁿ(ℰom(𝒪_X, J)) ≅ 𝓔xtⁿ_{𝒪_Y}(𝒪_Y/𝓘, 𝒪_Y)`.

## Main results

* `DCAG.Duality.KoszulRegular.cokernelDefiningIdealIso`: `𝒪_Y/𝓘 ≅ i_* 𝒪_X`.
* `DCAG.Duality.KoszulRegular.nonempty_pushforward_homology_iso_extInto`: the isomorphism of the
  cohomology sheaves.

## References

* [Stacks Project, Tag 0BR0](https://stacks.math.columbia.edu/tag/0BR0)
* [Stacks Project, Tag 0A77](https://stacks.math.columbia.edu/tag/0A77)
* [Stacks Project, Tag 0BQZ](https://stacks.math.columbia.edu/tag/0BQZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction HomologicalComplex

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.Duality.KoszulRegular

open DCAG.AlgebraicGeometry.RegularIdealSheaf

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]

/-- `𝒪_Y/𝓘 ≅ i_* 𝒪_X` for a closed immersion `i : X ⟶ Y` with ideal sheaf `𝓘`: the map
`𝒪_Y ⟶ i_* 𝒪_X` is an epimorphism and `𝓘` is its kernel. -/
@[no_expose] def cokernelDefiningIdealIso :
    cokernel (definingIdealOfHom i).ι ≅
      (modulePushforward (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).obj
        (SheafOfModules.unit (structureSheafRing X.toRingedSpace)) :=
  @DCAG.AlgebraicGeometry.kernelQuotientIsoOfEpi _ _ _ _ _ _ _
    (DCAG.ClosedImmersion.epi_unitToPushforwardObjUnit_structureSheafHom i)

/-- The structure sheaf `𝒪_Y` placed in degree zero, as a complex of modules over the sheaf of
rings of the closed quotient attached to `i`. -/
abbrev structureComplex :
    CochainComplex (SheafOfModules.{u}
      (structureSheafRing (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X)) ℤ :=
  (single _ (ComplexShape.up ℤ) 0).obj
    (SheafOfModules.unit
      (structureSheafRing (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X))

open DCAG.SheafOfModules in
/-- `i_* Hⁿ(ℰom(𝒪_X, J)) ≅ 𝓔xtⁿ_{𝒪_Y}(𝒪_Y/𝓘, 𝒪_Y)`. For a closed immersion `i : X ⟶ Y`
with ideal sheaf `𝓘` and a K-injective resolution `s : 𝒪_Y ⟶ J`, the pushforward of the
cohomology sheaves of the termwise sheaf Hom with exact support `ℰom(𝒪_X, J)` are the Ext sheaves
of `𝒪_Y/𝓘` into `𝒪_Y`. The proof is [Stacks, Tag 0A77]: `Ri_* R ℰom(𝒪_X, -) ≅ R𝓗om(i_*𝒪_X, -)`,
read on cohomology, `i_*` being exact, together with `i_*𝒪_X ≅ 𝒪_Y/𝓘`. -/
theorem nonempty_pushforward_homology_iso_extInto
    {J : CochainComplex (SheafOfModules.{u}
      (structureSheafRing (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).X)) ℤ}
    (s : structureComplex i ⟶ J) [J.IsKInjective] [QuasiIso s] (n : ℤ) :
    Nonempty ((modulePushforward (DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).i).obj
        ((((DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i).sheafHomExactSupport
          |>.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homology n) ≅
      extInto (definingIdealOfHom i)
        (SheafOfModules.unit (structureSheaf Y.toRingedSpace.sheaf)) n) := by
  let S := DCAG.ClosedImmersion.closedQuotientOfClosedImmersion i
  have hQs : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).2 inferInstance
  have e2 : DerivedCategory.Q.obj ((S.sheafHomExactSupport.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj J) ≅
      S.derivedSheafHomExactSupport.obj (DerivedCategory.Q.obj (structureComplex i)) :=
    (S.derivedSheafHomExactSupportKInjectiveIso J).symm ≪≫
      S.derivedSheafHomExactSupport.mapIso (asIso (DerivedCategory.Q.map s)).symm
  have e3 := ((modulePushforward S.i).mapDerivedCategoryHomologyIso n).app
    (S.derivedSheafHomExactSupport.obj (DerivedCategory.Q.obj (structureComplex i)))
  have e4 := (DerivedCategory.homologyFunctor _ n).mapIso
    (S.derivedSheafHomExactSupportPushforwardNatIso.app
      (DerivedCategory.Q.obj (structureComplex i)))
  have e5 : DerivedCategory.Q.obj ((single (StructureSheafModules Y.toRingedSpace.sheaf)
        (ComplexShape.up ℤ) 0).obj (cokernel (definingIdealOfHom i).ι)) ≅
      (modulePushforward S.i).mapDerivedCategory.obj
        (RingedSite.derivedStructureSheaf (DCAG.SheafOfModules.ringedSite S.Z.sheaf)) :=
    DerivedCategory.Q.mapIso ((single _ (ComplexShape.up ℤ) 0).mapIso
        (cokernelDefiningIdealIso i) ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (modulePushforward S.i)
        (ComplexShape.up ℤ) 0).symm.app _) ≪≫
    ((modulePushforward S.i).mapDerivedCategoryFactors.app _).symm
  exact ⟨(modulePushforward S.i).mapIso
      (((DerivedCategory.homologyFunctorFactors _ n).app _).symm ≪≫
        (DerivedCategory.homologyFunctor _ n).mapIso e2) ≪≫ e3.symm ≪≫ e4 ≪≫
      DCAG.SheafOfModules.derivedSheafExtMapIso Y.toRingedSpace.sheaf n e5 (Iso.refl _)⟩

end DCAG.Duality.KoszulRegular

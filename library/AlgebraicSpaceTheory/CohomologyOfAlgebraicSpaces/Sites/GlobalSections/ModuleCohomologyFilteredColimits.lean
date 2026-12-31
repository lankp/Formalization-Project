/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyFilteredColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonAmbient
public import SchemeTheory.ConstructionsOfSchemes.RestrictScalarsColimits.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology of modules on a site and colimits

The cohomology of modules on a ringed site commutes with a colimit if the cohomology of abelian
sheaves commutes with the colimit of the underlying abelian sheaves.

## Main definitions

* `ModuleSheafCohomology.globalSectionsFunctorRightDerivedForgetIso`: the cohomology of a module is
  the cohomology of its underlying abelian sheaf.

## Main results

* `ModuleSheafCohomology.preservesColimit_globalModuleCohomology`: the cohomology of modules
  preserves a colimit if the cohomology of abelian sheaves does.
* `ModuleSheafCohomology.isIso_colimit_post_globalModuleCohomology`: the same for the comparison
  morphism.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

namespace ModuleSheafCohomology

attribute [local instance] Univ.gamma_additive

universe v' w' u v r w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (O : Sheaf J RingCat.{r})

/-- The `p`-th cohomology group of a module is the `p`-th cohomology group of its underlying abelian
sheaf. -/
@[ega "0 12.1.1" "partial", sga "4 V 3.5" "special case"]
def globalSectionsFunctorRightDerivedForgetIso (p : ℕ) :
    have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
      site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
    have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
    globalModuleCohomology.{u, v, r, w} O p ⋙
        forget₂ (ModuleCat.{max u v r w} (RingCat.sectionsSubring O.obj))
          Ab.{max u v r w} ≅
      SheafOfModules.toSheaf.{max u v r w} O ⋙
        (Sheaf.Γ J Ab.{max u v r w}).rightDerived p :=
  have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
    site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
  have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
  DCAG.Cohomology.ModuleComparison.rightDerivedCompIso
      (globalSectionsFunctor.{u, v, r, max u v r w} O)
      (forget₂ (ModuleCat.{max u v r w} (RingCat.sectionsSubring O.obj)) Ab.{max u v r w})
      (SheafOfModules.toSheaf.{max u v r w} O ⋙ Sheaf.Γ J Ab.{max u v r w})
      (globalSectionsForgetAddCommGrpIso.{u, v, r, max v r w} O) p ≪≫
    globalSectionsComparisonIsoAmbient.{u, v, r, w} J O p

/-- Let `D` be a diagram of modules such that `colim H^p(C, D_i) ⟶ H^p(C, colim D_i)` is an
isomorphism for the underlying abelian sheaves. Then the `p`-th cohomology of modules preserves the
colimit of `D`. -/
theorem preservesColimit_globalModuleCohomology (p : ℕ) {I : Type w'}
    [Category.{v'} I] [HasColimitsOfShape I Ab.{max u v r w}]
    (D : I ⥤ SheafOfModules.{max u v r w} O)
    (h : have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
        site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
      have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
      IsIso (colimit.post (D ⋙ SheafOfModules.toSheaf.{max u v r w} O)
        ((Sheaf.Γ J Ab.{max u v r w}).rightDerived p))) :
    PreservesColimit D (globalModuleCohomology.{u, v, r, w} O p) := by
  have hinj : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
    site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
  have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
  have hT : PreservesColimitsOfShape I (SheafOfModules.toSheaf.{max u v r w} O) :=
    DCAG.AlgebraicGeometry.RestrictScalarsColimits.preservesColimitsOfShape_toSheaf.{
      v', w', max u v r w, v, r, u} O I
  have hab : PreservesColimit (D ⋙ SheafOfModules.toSheaf.{max u v r w} O)
      ((Sheaf.Γ J Ab.{max u v r w}).rightDerived p) :=
    have := h
    preservesColimit_of_isIso_post _ _
  have hcomp : PreservesColimit D (SheafOfModules.toSheaf.{max u v r w} O ⋙
      (Sheaf.Γ J Ab.{max u v r w}).rightDerived p) := inferInstance
  have hforget : PreservesColimit D
      (globalModuleCohomology.{u, v, r, w} O p ⋙
        forget₂ (ModuleCat.{max u v r w} (RingCat.sectionsSubring O.obj)) Ab.{max u v r w}) :=
    (preservesColimit_iff_of_natIso D
      (globalSectionsFunctorRightDerivedForgetIso.{u, v, r, w} J O p)).2 hcomp
  exact preservesColimit_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{max u v r w} (RingCat.sectionsSubring O.obj)) Ab.{max u v r w})

/-- Let `D` be a diagram of modules such that `colim H^p(C, D_i) ⟶ H^p(C, colim D_i)` is an
isomorphism for the underlying abelian sheaves. Then it is an isomorphism for the modules. -/
theorem isIso_colimit_post_globalModuleCohomology (p : ℕ) {I : Type w'}
    [Category.{v'} I] [HasColimitsOfShape I Ab.{max u v r w}]
    (D : I ⥤ SheafOfModules.{max u v r w} O)
    (h : have : EnoughInjectives (Sheaf J Ab.{max u v r w}) :=
        site_enoughInjectives_addCommGrp.{u, v, max r w} (J := J)
      have : HasInjectiveResolutions (Sheaf J Ab.{max u v r w}) := inferInstance
      IsIso (colimit.post (D ⋙ SheafOfModules.toSheaf.{max u v r w} O)
        ((Sheaf.Γ J Ab.{max u v r w}).rightDerived p))) :
    IsIso (colimit.post D (globalModuleCohomology.{u, v, r, w} O p)) := by
  have := preservesColimit_globalModuleCohomology.{v', w', u, v, r, w} J O p D h
  infer_instance

end ModuleSheafCohomology

end

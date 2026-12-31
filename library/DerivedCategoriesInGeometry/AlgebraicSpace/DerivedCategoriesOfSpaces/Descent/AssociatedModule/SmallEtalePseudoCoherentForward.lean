/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtalePseudoCoherentForward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtalePseudoCoherent
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines

/-!
# Pseudo-coherence passes from the small Zariski site to the small étale site

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  If an
object `E` of `D(𝒪_S)` is `m`-pseudo-coherent, then so is `ε^*E`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.opensRestrictionSection`: a section of the restriction of
  `𝒪_S`-modules to an open `V`, the direct image along `V ↪ S`

## Main results

* `AlgebraicGeometry.SmallEtale.coversTop_obj_opensToSmallEtale`
* `AlgebraicGeometry.SmallEtale.preservesFiniteLimits_pullback_sliceStructureMap`
* `AlgebraicGeometry.SmallEtale.isPseudoCoherentFromSmallEtale_of_isPseudoCoherentFromZariski`

## References

* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d d'

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The opens of a scheme cover the final object of its small Zariski site. -/
public theorem coversTop_id_opens :
    (Opens.grothendieckTopology ↥S).CoversTop (id : S.Opens → S.Opens) := fun U ↦
  (Opens.grothendieckTopology ↥S).superset_covering (fun T _g _ ↦ ⟨T, ⟨𝟙 T⟩⟩)
    ((Opens.grothendieckTopology ↥S).top_mem U)

/-- The opens of `S` cover the final object of the small étale site of `S`. -/
public theorem coversTop_obj_opensToSmallEtale :
    (topology B S hS).CoversTop (opensToSmallEtale B S hS).obj :=
  coversTop_opensToSmallEtale B S hS (id : S.Opens → S.Opens) (coversTop_id_opens S)

/-! ### Restriction to the slice over an open has a left exact section -/

/-- The direct image along an open immersion `V ↪ S`, as a functor from modules on the slice over
`V` to `𝒪_S`-modules. -/
public noncomputable def opensRestrictionSection (V : S.Opens) :
    SheafOfModules.{u} (S.ringCatSheaf.over V) ⥤ SheafOfModules.{u} S.ringCatSheaf :=
  (Scheme.Modules.overEquiv V).functor ⋙ Scheme.Modules.pushforward V.ι

/-- The functor `opensRestrictionSection` is left exact. -/
public noncomputable instance preservesFiniteLimits_opensRestrictionSection (V : S.Opens) :
    PreservesFiniteLimits (opensRestrictionSection S V) :=
  comp_preservesFiniteLimits (Scheme.Modules.overEquiv V).functor
    (Scheme.Modules.pushforward V.ι)

/-- The direct image along `V ↪ S` followed by the restriction to `V` is the identity. -/
public noncomputable def opensRestrictionSectionIso (V : S.Opens) :
    opensRestrictionSection S V ⋙ SheafOfModules.overFunctor.{u} S.ringCatSheaf V ≅ 𝟭 _ :=
  have h : (opensRestrictionSection S V ⋙ SheafOfModules.overFunctor.{u} S.ringCatSheaf V) ⋙
      (Scheme.Modules.overEquiv V).functor ≅ (Scheme.Modules.overEquiv V).functor :=
    Functor.isoWhiskerLeft (opensRestrictionSection S V)
        (Scheme.Modules.overFunctorEquiv V) ≪≫
      Functor.isoWhiskerLeft (Scheme.Modules.overEquiv V).functor
        (Scheme.Modules.restrictFunctorAdjCounitIso V.ι) ≪≫
      (Scheme.Modules.overEquiv V).functor.rightUnitor
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _ (Scheme.Modules.overEquiv V).unitIso ≪≫
    Functor.isoWhiskerRight h (Scheme.Modules.overEquiv V).inverse ≪≫
    (Scheme.Modules.overEquiv V).unitIso.symm

/-- The functor `ε^*` is left exact on the slices over an open `V` of `S`. -/
public theorem preservesFiniteLimits_pullback_sliceStructureMap (V : S.Opens) :
    PreservesFiniteLimits (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)) := by
  have hF : PreservesFiniteLimits (SheafOfModules.pullback.{u} (structureMap B S hS)) :=
    preservesFiniteLimits_associatedModule B S hS
  exact preservesFiniteLimits_of_natIso
    (F := opensRestrictionSection S V ⋙
      (SheafOfModules.pullback.{u} (structureMap B S hS) ⋙
        SheafOfModules.overFunctor.{u} (structureSheaf B S hS)
          ((opensToSmallEtale B S hS).obj V)))
    ((Functor.isoWhiskerLeft (opensRestrictionSection S V)
        (associatedModuleOverIso B S hS V)).symm ≪≫
      Functor.isoWhiskerRight (opensRestrictionSectionIso S V)
        (SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)) ≪≫
      Functor.leftUnitor _)

variable [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-- If an object `E` of `D(𝒪_S)` is `m`-pseudo-coherent, then so is `ε^*E` on the small étale site
of `S`. -/
@[stacks 08HE "(1) ⇒ (2)"]
public theorem isPseudoCoherentFromSmallEtale_of_isPseudoCoherentFromZariski
    (E : DerivedCategory
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf S.zariskiRingedSite.O)))
    (m : ℤ) :
    IsPseudoCoherentFromZariski S E m → IsPseudoCoherentFromSmallEtale B S hS E m := by
  intro hE
  let G : ∀ V : S.Opens, _ := fun V ↦ SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)
  have hη : ∀ V : S.Opens, _ :=
    fun V ↦ asIso (SheafOfModules.pullbackObjUnitToUnit.{u} (sliceStructureMap B S hS V))
  exact AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_mapDerivedCategory
    (X := smallEtaleRingedSite B S hS)
    (Y := S.zariskiRingedSite)
    (opensToSmallEtale B S hS) (associatedModuleOfSheaf B S hS)
    G
    (additive_associatedModuleOfSheaf B S hS)
    (preservesFiniteLimits_associatedModuleOfSheaf B S hS)
    (preservesFiniteColimits_associatedModuleOfSheaf B S hS)
    (fun V ↦ SheafOfModules.pullback_additive (sliceStructureMap B S hS V))
    (preservesFiniteLimits_pullback_sliceStructureMap B S hS)
    (fun V ↦ PreservesColimitsOfSize.preservesFiniteColimits.{0, 0}
      (F := SheafOfModules.pullback.{u} (sliceStructureMap B S hS V)))
    inferInstance
    (coversTop_obj_opensToSmallEtale B S hS)
    hη
    (associatedModuleOverIso B S hS) E m hE

end AlgebraicGeometry.SmallEtale

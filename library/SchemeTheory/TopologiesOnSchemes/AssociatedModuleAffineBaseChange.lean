/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AssociatedModuleAffineBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.TopologiesOnSchemes.FpqcOverSiteDichotomy

/-!
# The restriction maps of the associated module

Let `S` be a scheme and `F` an `𝒪_S`-module. The associated presheaf of `F` sends a scheme `T` over
`S` to the global sections of the pullback of `F` to `T`. Its restriction map along `g : X ⟶ Y`
pulls a section back along `g`.

## Main definitions

* `DCAG.Sites.pullbackSectionsComparison`: the isomorphism `g⁺ (Y.hom⁺ F) ≅ X.hom⁺ F`.

## Main results

* `DCAG.Sites.pullbackSectionsMap_eq_comp`, `DCAG.Sites.pullbackSectionsComparison_pullbackSection`:
  the restriction map is the pullback of sections followed by this isomorphism.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped ChangeOfRings

universe u

namespace DCAG.Sites

variable {S : Scheme.{u}} (F : S.Modules) {X Y : Over S} (g : X ⟶ Y)

/-- The isomorphism `g⁺ (Y.hom⁺ F) ≅ X.hom⁺ F` for a morphism `g : X ⟶ Y` of schemes over `S`. -/
noncomputable def pullbackSectionsComparison :
    (Scheme.Modules.pullback g.left).obj ((Scheme.Modules.pullback Y.hom).obj F) ≅
      (Scheme.Modules.pullback X.hom).obj F :=
  (Scheme.Modules.pullbackComp g.left Y.hom).app F ≪≫
    (Scheme.Modules.pullbackCongr (Over.w g)).app F

/-- The restriction map of the associated presheaf along `g` is the unit of the adjunction of `g` on
global sections, followed by `DCAG.Sites.pullbackSectionsComparison`. -/
theorem pullbackSectionsMap_eq_comp :
    pullbackSectionsMap F g =
      (((Scheme.Modules.pullbackPushforwardAdjunction g.left).unit.app
          ((Scheme.Modules.pullback Y.hom).obj F)).app ⊤) ≫
        (pullbackSectionsComparison F g).hom.app ⊤ := by
  rw [pullbackSectionsMap_eq_topUnitMap, topUnitMap, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  rfl

/-- The restriction map of the associated presheaf along `g` is the pullback of sections along `g`,
read through `DCAG.Sites.pullbackSectionsComparison`. -/
theorem pullbackSectionsComparison_pullbackSection
    (h : (⊤ : X.left.Opens) ≤ g.left ⁻¹ᵁ (⊤ : Y.left.Opens))
    (m : Γ((Scheme.Modules.pullback Y.hom).obj F, ⊤)) :
    sectionsLinearEquivOfIso (pullbackSectionsComparison F g) ⊤
        (Scheme.Modules.pullbackSection g.left
          ((Scheme.Modules.pullback Y.hom).obj F) ⊤ ⊤ h m) =
      pullbackSectionsMap F g m :=
  have hk := congrArg (fun φ ↦ (ConcreteCategory.hom φ) m) (pullbackSectionsMap_eq_comp F g)
  (congrArg (ConcreteCategory.hom ((pullbackSectionsComparison F g).hom.app ⊤))
    (Scheme.Modules.pullbackSection_top g.left ((Scheme.Modules.pullback Y.hom).obj F) h m)).trans
    hk.symm

end DCAG.Sites

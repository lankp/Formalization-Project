/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Colimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
public import SchemeTheory.PropertiesOfSchemes.CardinalGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Colimit
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects

/-!
# A quasi-coherent module as the colimit of its submodules of finite type

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteTypeSubobjectColimit.AffineSections`: every section over an affine
  open lies in a quasi-coherent submodule of finite type
* `DCAG.AlgebraicGeometry.FiniteTypeSubobjectColimit.isColimitOfAffineSections`: a quasi-coherent
  module with this property is the colimit of its quasi-coherent submodules of finite type

## Implementation notes

On a quasi-compact and quasi-separated scheme `AffineSections` holds by [Stacks, Tag 01PF]. The
proof is that of `DCAG.AlgebraicGeometry.CardinalGeneration.isColimit_cocone_of_exists_mem` for
another class of submodules.

## References

* [Stacks Project, Tag 01PG](https://stacks.math.columbia.edu/tag/01PG)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubobjectColimit

open DCAG.AlgebraicGeometry.CardinalGeneration

variable {X : Scheme.{u}}

/-- The category of quasi-coherent submodules of finite type of a module is essentially small. -/
instance essentiallySmall_finiteTypeQuasicoherentSubobject (F : X.Modules) :
    EssentiallySmall.{u} (FiniteTypeQuasicoherentSubobject F) :=
  inferInstance

/-- The category of modules has colimits indexed by the quasi-coherent submodules of finite type of
a module. -/
theorem hasColimitsOfShape_finiteTypeQuasicoherentSubobject (F : X.Modules) :
    HasColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules :=
  hasColimitsOfShape_of_essentiallySmall _ _

/-- Every section of `F` over an affine open lies in a quasi-coherent submodule of finite type of
`F`. -/
def AffineSections (F : X.Modules) : Prop :=
  ∀ (U : X.affineOpens) (s : Γ(F, U.1)),
    ∃ G : FiniteTypeQuasicoherentSubobject F, s ∈ Set.range (G.obj.arrow.app U.1)

/-- The morphism to `F` from the colimit of its quasi-coherent submodules of finite type is a
monomorphism. -/
private theorem mono_desc_finiteTypeQuasicoherentSubobjectCocone (F : X.Modules)
    [F.IsQuasicoherent] [HasColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules] :
    Mono (colimit.desc (finiteTypeQuasicoherentSubobjectFunctor F)
      (finiteTypeQuasicoherentSubobjectCocone F)) := by
  have : IsFiltered (SmallModel (FiniteTypeQuasicoherentSubobject F)) :=
    IsFiltered.of_equivalence (equivSmallModel _)
  have : HasExactColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules :=
    HasExactColimitsOfShape.of_domain_equivalence X.Modules (equivSmallModel _).symm
  have : IsConnected (FiniteTypeQuasicoherentSubobject F) := IsFiltered.isConnected _
  have : ∀ G : FiniteTypeQuasicoherentSubobject F,
      Mono ((finiteTypeQuasicoherentSubobjectCocone F).ι.app G) :=
    fun G ↦ Subobject.arrow_mono G.obj
  have : Mono (finiteTypeQuasicoherentSubobjectCocone F).ι := NatTrans.mono_of_mono_app _
  refine mono_of_comp_iso_eq _
    (colimMap_comp_constPointIso (finiteTypeQuasicoherentSubobjectCocone F)) ?_
  rw [colimMap_eq]
  exact Functor.map_mono _ _

/-- If `AffineSections F` holds, then every section of `F` comes, near every point, from the colimit
of the quasi-coherent submodules of finite type. -/
private theorem exists_map_mem_range_desc_app (F : X.Modules)
    [HasColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules]
    (hgen : AffineSections F) (U : X.Opens) (s : Γ(F, U)) (x : X) (hxU : x ∈ U) :
    ∃ V : X.Opens, ∃ hVU : V ≤ U, x ∈ V ∧ F.presheaf.map (homOfLE hVU).op s ∈
      Set.range ((colimit.desc (finiteTypeQuasicoherentSubobjectFunctor F)
        (finiteTypeQuasicoherentSubobjectCocone F)).app V) := by
  obtain ⟨-, ⟨V, hVaff, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (U : Set X) from hxU) U.isOpen
  have hle : V ≤ U := hVU
  obtain ⟨G, y, hy⟩ := hgen ⟨V, hVaff⟩ (F.presheaf.map (homOfLE hle).op s)
  have hcomp : colimit.ι (finiteTypeQuasicoherentSubobjectFunctor F) G ≫
      colimit.desc (finiteTypeQuasicoherentSubobjectFunctor F)
        (finiteTypeQuasicoherentSubobjectCocone F) = G.obj.arrow :=
    colimit.ι_desc _ _
  exact ⟨V, hle, hxV, (colimit.ι (finiteTypeQuasicoherentSubobjectFunctor F) G).app V y,
    (comp_app_apply _ _ V y).symm.trans
      ((congrArg (fun f : (finiteTypeQuasicoherentSubobjectFunctor F).obj G ⟶ F ↦ f.app V y)
        hcomp).trans hy)⟩

/-- If `AffineSections F` holds, then the inclusions of the quasi-coherent submodules of finite type
induce an isomorphism from their colimit to the colimit of the constant diagram `F`. -/
theorem isIso_colimMap_ι_of_affineSections (F : X.Modules) [F.IsQuasicoherent]
    [HasColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules]
    (hgen : AffineSections F) :
    IsIso (colimMap (finiteTypeQuasicoherentSubobjectCocone F).ι) := by
  have : IsConnected (FiniteTypeQuasicoherentSubobject F) := IsFiltered.isConnected _
  have hmono := mono_desc_finiteTypeQuasicoherentSubobjectCocone F
  exact isIso_of_comp_iso_eq _
    (colimMap_comp_constPointIso (finiteTypeQuasicoherentSubobjectCocone F))
    (@isIso_of_mono_of_locallySurjective X _ _ _ hmono (exists_map_mem_range_desc_app F hgen))

/-- A quasi-coherent module with `AffineSections` is the colimit of its quasi-coherent submodules of
finite type. -/
def isColimitOfAffineSections (F : X.Modules) [F.IsQuasicoherent]
    (hgen : AffineSections F) :
    IsColimit (finiteTypeQuasicoherentSubobjectCocone F) := by
  have : HasColimitsOfShape (FiniteTypeQuasicoherentSubobject F) X.Modules :=
    hasColimitsOfShape_finiteTypeQuasicoherentSubobject F
  have : IsConnected (FiniteTypeQuasicoherentSubobject F) := IsFiltered.isConnected _
  have := isIso_colimMap_ι_of_affineSections F hgen
  exact Cocone.isColimitOfIsIsoColimMapι _

end DCAG.AlgebraicGeometry.FiniteTypeSubobjectColimit

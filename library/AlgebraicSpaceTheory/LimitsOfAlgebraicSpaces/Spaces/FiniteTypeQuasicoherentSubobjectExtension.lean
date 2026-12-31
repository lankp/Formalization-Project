/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeQuasicoherentSubobjectExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FinitePresentationGeneration.Main
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionOfColimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
import Preliminaries.DerivedCategories.ComponentIso

/-!
# Extension of submodules of finite type from a quasi-compact open subspace

## Main results

* `AlgebraicGeometry.Space.isColimitFiniteTypeQuasicoherentSubobjectCocone`: a quasi-coherent
  module on a quasi-compact and quasi-separated algebraic space is the colimit of its
  quasi-coherent submodules of finite type.
* `AlgebraicGeometry.Space.exists_finiteTypeQuasicoherentSubobject_extension`: let `X` be a
  quasi-compact and quasi-separated algebraic space and `U` a quasi-compact open subspace. A
  quasi-coherent submodule of finite type of `F|_U` is the restriction of one of `F`, for `F`
  quasi-coherent.

## References

* [Stacks Project, Tag 0853](https://stacks.math.columbia.edu/tag/0853)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 07V9](https://stacks.math.columbia.edu/tag/07V9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X : AlgebraicSpaces B S hS}

/-- A quasi-coherent module on a quasi-compact and quasi-separated algebraic space is the colimit
of its quasi-coherent submodules of finite type. -/
def isColimitFiniteTypeQuasicoherentSubobjectCocone
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X) (hqs : IsAbsolutelyQuasiSeparated B S hS X)
    (F : Modules.{u, u} B S hS X hX) [F.IsQuasicoherentOnSite] :
    IsColimit (finiteTypeQuasicoherentSubobjectCocone B S hS X hX F) := by
  refine Classical.choice ?_
  obtain ⟨I, _, _, D, φ, hfp, ⟨hcol⟩⟩ :=
    exists_isFilteredColimit_isFinitePresentationOnSite B S hS hX hqc hqs F ‹_›
  exact nonempty_isColimit_finiteTypeQuasicoherentSubobjectCocone B S hS X hX F I D φ hfp hcol

/-- Let `X` be a quasi-compact and quasi-separated algebraic space, `U` a quasi-compact open
subspace and `F` a quasi-coherent module on `X`. A quasi-coherent submodule of finite type of
`F|_U` is the restriction of one of `F`. -/
@[stacks 0853 "submodules as subobjects, restriction to the open as étale module pullback"]
theorem exists_finiteTypeQuasicoherentSubobject_extension (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hUqc : IsQuasiCompactSpace B S hS U.1)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite]
    (G : Subobject ((etaleModulePullback.{u, u} B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).obj F))
    [(G : Modules.{u, u} B S hS U.1 U.2).IsQuasicoherentOnSite]
    [(G : Modules.{u, u} B S hS U.1 U.2).IsFiniteType] :
    ∃ G' : Subobject F, (G' : Modules.{u, u} B S hS X.1 X.2).IsQuasicoherentOnSite ∧
      (G' : Modules.{u, u} B S hS X.1 X.2).IsFiniteType ∧
      ∃ e : (etaleModulePullback.{u, u} B S hS j
            (isEtale_of_isOpenImmersion B S hS hj)).obj
          (G' : Modules.{u, u} B S hS X.1 X.2) ≅ (G : Modules.{u, u} B S hS U.1 U.2),
        (etaleModulePullback.{u, u} B S hS j
            (isEtale_of_isOpenImmersion B S hS hj)).map G'.arrow = e.hom ≫ G.arrow := by
  have hjqc := isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs hUqc j.hom
  have hjqs := isQuasiSeparated_of_mono B S hS j.hom (mono_of_presheaf_isOpenImmersion hj)
  exact exists_finiteTypeQuasicoherentSubobject_extension_of_isColimit B S hS j hj
    (isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS j hjqc hjqs)
    (fun H _ ↦ ⟨isColimitFiniteTypeQuasicoherentSubobjectCocone B S hS X.2 hXqc hXqs H⟩)
    hUqc F G

end AlgebraicGeometry.Space

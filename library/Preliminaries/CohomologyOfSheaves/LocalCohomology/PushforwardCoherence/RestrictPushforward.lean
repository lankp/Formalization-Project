/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/PushforwardCoherence/RestrictPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison

/-!
# Restriction of a pushforward of sheaves of modules to an open

Restricting a pushforward along `f` to an open `V` of the target is the pushforward along the
restricted morphism `f ∣_ V` of the restriction to `f ⁻¹ᵁ V`. This is the ringed-space comparison
isomorphism of [Stacks, Tag 01E5], read on schemes: the scheme-level restriction functor and the
ringed-space one agree, and so do the two restricted morphisms.

## Main definitions

* `DCAG.LocalCohomology.schemePushforwardRestrictIso`: the comparison isomorphism on schemes.

## Main results

* `DCAG.LocalCohomology.schemeRestrictFunctor_eq_moduleRestriction`: the two restriction
  functors agree.
* `DCAG.LocalCohomology.ringedRestrictEq`: the sheafed-space morphism underlying `f ∣_ V` is
  the ringed-space restricted morphism.

## Implementation notes

`ringedRestrictEq` is proved by cancelling the monomorphism `openSubspaceInclusion`, which the
forgetful functor to presheafed spaces reflects, and then appealing to
`DCAG.Cohomology.HigherDirectImage.restrictedMorphism_comp_openSubspaceInclusion`.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 0BK3](https://stacks.math.columbia.edu/tag/0BK3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Limits

universe u

namespace DCAG.LocalCohomology

/-- The restriction functor on sheaves of modules over a scheme is the ringed-space restriction
functor of [Stacks, Tag 01E5]. -/
public theorem schemeRestrictFunctor_eq_moduleRestriction (X : Scheme.{u}) (V : X.Opens) :
    Scheme.Modules.restrictFunctor V.ι =
      DCAG.Cohomology.HigherDirectImage.moduleRestriction X.toRingedSpace V := by
  change Scheme.Modules.restrictFunctor V.ι =
    restMod (DCAG.Cohomology.HigherDirectImage.asRingSheafedSpace X.toRingedSpace) V
  unfold Scheme.Modules.restrictFunctor restMod
  congr 1
  ext U
  simp [phiSh, Scheme.Opens.ι_appIso]
  rfl

/-- The morphism of sheafed spaces underlying the restriction `f ∣_ V` of a morphism of schemes
is the ringed-space restricted morphism of [Stacks, Tag 01E5]. -/
public theorem ringedRestrictEq
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) :
    (f ∣_ V).toLRSHom.toShHom =
      DCAG.Cohomology.HigherDirectImage.restrictedMorphism f.toLRSHom.toShHom V := by
  have hmono : Mono (DCAG.Cohomology.HigherDirectImage.openSubspaceInclusion
      Y.toRingedSpace V) := by
    apply (SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).mono_of_mono_map
    change Mono ((Y.toRingedSpace.toPresheafedSpace).ofRestrict V.isOpenEmbedding)
    infer_instance
  apply (cancel_mono (DCAG.Cohomology.HigherDirectImage.openSubspaceInclusion
    Y.toRingedSpace V)).mp
  change ((f ∣_ V) ≫ V.ι).toLRSHom.toShHom =
    DCAG.Cohomology.HigherDirectImage.restrictedMorphism f.toLRSHom.toShHom V ≫
      DCAG.Cohomology.HigherDirectImage.openSubspaceInclusion Y.toRingedSpace V
  rw [morphismRestrict_ι]
  change DCAG.Cohomology.HigherDirectImage.openSubspaceInclusion X.toRingedSpace
      (DCAG.Cohomology.HigherDirectImage.preimageOpen f.toLRSHom.toShHom V) ≫
      f.toLRSHom.toShHom =
    DCAG.Cohomology.HigherDirectImage.restrictedMorphism f.toLRSHom.toShHom V ≫
      DCAG.Cohomology.HigherDirectImage.openSubspaceInclusion Y.toRingedSpace V
  exact DCAG.Cohomology.HigherDirectImage.restrictedMorphism_comp_openSubspaceInclusion
    f.toLRSHom.toShHom V

/-- Restricting a pushforward to an open of the target is the pushforward along the restricted
morphism of the restriction to the preimage. -/
public noncomputable def schemePushforwardRestrictIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) :
    Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⋙
        Scheme.Modules.pushforward (f ∣_ V) ≅
      Scheme.Modules.pushforward f ⋙ Scheme.Modules.restrictFunctor V.ι := by
  rw [schemeRestrictFunctor_eq_moduleRestriction X (f ⁻¹ᵁ V),
    schemeRestrictFunctor_eq_moduleRestriction Y V]
  change DCAG.Cohomology.HigherDirectImage.moduleRestriction X.toRingedSpace (f ⁻¹ᵁ V) ⋙
      RingedSpaceModuleAdjunction.modulePushforward (f ∣_ V).toLRSHom.toShHom ≅
    RingedSpaceModuleAdjunction.modulePushforward f.toLRSHom.toShHom ⋙
      DCAG.Cohomology.HigherDirectImage.moduleRestriction Y.toRingedSpace V
  rw [ringedRestrictEq f V]
  exact DCAG.Cohomology.HigherDirectImage.modulePushforwardRestrictIso
    f.toLRSHom.toShHom V

end DCAG.LocalCohomology

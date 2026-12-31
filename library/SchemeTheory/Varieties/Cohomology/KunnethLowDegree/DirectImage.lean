/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/DirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.AssemblyStructureSheaf
public import SchemeTheory.Schemes.AffineBaseChange.StructureSheaf

/-!
# The direct image of the structure sheaf along a projection of a product over a field

Let `fX : X ⟶ Spec k` be proper and geometrically integral, and let `fY : Y ⟶ Spec k` be any
morphism. For the projection `π₂ : X ×_k Y ⟶ Y`, `𝒪_Y ⟶ π₂_* 𝒪` is an isomorphism: by
degree-zero flat base change ([Stacks, Tag 02KH]), since `H⁰(X, 𝒪_X) = k`
([Stacks, Tag 0BUG]).

## Main results

* `DCAG.KunnethLowDegree.flat_of_spec_field`: a morphism to the spectrum of a field is flat.
* `DCAG.KunnethLowDegree.isIso_unitToPushforwardObjUnit_snd`: `𝒪_Y ⟶ π₂_* 𝒪` is an
  isomorphism.
* `DCAG.KunnethLowDegree.pushforwardSndUnitIso`: `π₂_* 𝒪 ≅ 𝒪_Y`.

## References

* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.KunnethLowDegree

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (fX : X ⟶ Spec (.of k))
  (fY : Y ⟶ Spec (.of k))

/-- Morphisms to the spectrum of a field are flat. -/
@[ega "IV 11.9.9" "Parenthetical clause"]
theorem flat_of_spec_field {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) : Flat f :=
  flat_of_isField_stalk _ fun _ ↦ isField_stalk_Spec_field k _

/-- Let `X` be proper and geometrically integral over a field `k`, let `Y` be a scheme over `k` and
let `π₂ : X ×_k Y ⟶ Y` be the projection. Then `𝒪_Y ⟶ π₂_* 𝒪` is an isomorphism. See also [EGA, III
4.3.4]. -/
theorem isIso_unitToPushforwardObjUnit_snd [IsProper fX] [GeometricallyIntegral fX] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit (pullback.snd fX fY).toRingCatSheafHom) := by
  have := flat_of_spec_field fY
  have : IsIso fX.appTop :=
    have := isIso_globalSections_of_geometricallyIntegral k fX
    IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv fX.appTop
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace fX
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  have := DCAG.Groupoids.isIso_structureSheafHom_pullback_snd_of_isIso_appTop fX fY
  rw [← AlgebraicGeometry.Scheme.Hom.isIso_c_iff_isIso_unitToPushforwardObjUnit,
    AlgebraicGeometry.Scheme.Hom.isIso_c_iff]
  intro U
  have : IsIso ((forget₂ CommRingCat RingCat).map ((pullback.snd fX fY).app U)) :=
    NatIso.isIso_app_of_isIso ((sheafToPresheaf _ _).map
      (RingedSpaceModuleAdjunction.structureSheafHom (pullback.snd fX fY).toLRSHom.toShHom)) (op U)
  have : IsIso ((pullback.snd fX fY).app U) :=
    isIso_of_reflects_iso _ (forget₂ CommRingCat RingCat)
  exact ConcreteCategory.bijective_of_isIso _

/-- The isomorphism `π₂_* 𝒪 ≅ 𝒪_Y` for the projection `π₂ : X ×_k Y ⟶ Y`, where `X` is proper and
geometrically integral over the field `k`. -/
def pushforwardSndUnitIso [IsProper fX] [GeometricallyIntegral fX] :
    (Scheme.Modules.pushforward (pullback.snd fX fY)).obj
        (SheafOfModules.unit (pullback fX fY).ringCatSheaf) ≅
      SheafOfModules.unit Y.ringCatSheaf :=
  have := isIso_unitToPushforwardObjUnit_snd fX fY
  (asIso (SheafOfModules.unitToPushforwardObjUnit (pullback.snd fX fY).toRingCatSheafHom)).symm

end DCAG.KunnethLowDegree

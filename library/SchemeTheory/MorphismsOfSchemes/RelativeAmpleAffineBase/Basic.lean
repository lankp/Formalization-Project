/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmpleAffineBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relative ampleness over an affine base

## Main results

* `DCAG.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple`: over an affine base, relative
  ampleness is ampleness.
* `DCAG.RelativeAmpleAffineBase.isAmple_of_isAmple_modulePullback`: a module with ample pullback
  under an isomorphism is ample.
* `DCAG.RelativeAmpleAffineBase.isAffineHom_preimage_ι`: over an affine base, the inclusion of the
  preimage of an affine open is affine.

## References

* [Stacks Project, Tag 01VK](https://stacks.math.columbia.edu/tag/01VK)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample

universe u

namespace DCAG.RelativeAmpleAffineBase

/-! ### Ampleness descends along an isomorphism of schemes -/

/-- If `b ≫ a` is the identity, `b^* a^* M` is isomorphic to `M`. -/
def modulePullbackCompIdIso {A B : RingedSpace.{u, u}} (a : A ⟶ B) (b : B ⟶ A)
    (h : b ≫ a = 𝟙 B) (M : SheafOfModules.{u} (structureSheafRing B)) :
    (modulePullback b).obj ((modulePullback a).obj M) ≅ M :=
  ((DCAG.PullbackPseudofunctor.modulePullbackCompIso a b).app M).symm ≪≫
    eqToIso (congrArg (fun m : B ⟶ B => (modulePullback m).obj M) h) ≪≫
      (DCAG.PullbackPseudofunctor.modulePullbackIdIso B).app M

/-- For an isomorphism of schemes `i`, the pullback of `i^* L` under the inverse is isomorphic to
`L`. -/
def modulePullbackInvIso {X Y : Scheme.{u}} (i : X ⟶ Y) [IsIso i] (L : Y.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule (inv i)
        (DCAG.AmpleLocallyClosed.pullbackModule i L) ≅ L :=
  modulePullbackCompIdIso i.toLRSHom.toShHom (inv i).toLRSHom.toShHom
    (congrArg (fun g : Y ⟶ Y => g.toLRSHom.toShHom) (IsIso.inv_hom_id i)) L

/-- Let `i` be an isomorphism of schemes. If `i^* L` is ample, so is `L`. -/
theorem isAmple_of_isAmple_modulePullback {X Y : Scheme.{u}} (i : X ⟶ Y) [IsIso i]
    (L : Y.Modules) [IsInvertibleModule Y L]
    (h : IsAmple X (DCAG.AmpleLocallyClosed.pullbackModule i L)) : IsAmple Y L :=
  (DCAG.RelativeVeryAmple.isAmple_congr _ _ (modulePullbackInvIso i L)).mp
    (DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom (inv i) _ h)

/-! ### Preimages of affine opens over an affine base -/

/-- For a morphism to an affine scheme, the inclusion of the preimage of an affine open is an affine
morphism. -/
@[ega "II 1.6.2" "(iii), special case"]
theorem isAffineHom_preimage_ι {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) (V : S.Opens)
    (hV : IsAffineOpen V) : IsAffineHom (f ⁻¹ᵁ V).ι := by
  have : IsAffine V.toScheme := hV
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (isPullback_morphismRestrict f V) inferInstance

/-! ### Relative ampleness over an affine base -/

/-- **Stacks 01VK.** For a morphism `f : X ⟶ S` to an affine scheme, an invertible module on `X` is
ample relative to `f` if and only if it is ample. -/
@[stacks 01VK, ega "II 4.6.6"]
theorem isRelativelyAmple_iff_isAmple {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S)
    (L : X.Modules) [IsInvertibleModule X L] :
    DCAG.RelativeAmple.IsRelativelyAmple f L ↔ IsAmple X L := by
  constructor
  · intro h
    have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
    exact isAmple_of_isAmple_modulePullback (⊤ : X.Opens).ι L (h.2 ⊤ (isAffineOpen_top S))
  · intro h
    refine ⟨(quasiCompact_iff_compactSpace f).mpr h.1, fun V hV => ?_⟩
    have := isAffineHom_preimage_ι f V hV
    exact DCAG.AmplePullback.isAmple_modulePullback_of_isAffineHom (f ⁻¹ᵁ V).ι L h

end DCAG.RelativeAmpleAffineBase

end

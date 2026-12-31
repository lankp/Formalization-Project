/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmple/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Relatively ample invertible modules

An invertible module `L` on `X` is *ample relative to* a quasi-compact morphism `f : X ⟶ S` if its
restriction to `f⁻¹(V)` is ample for every affine open `V` of `S`. A scheme is quasi-affine if and
only if an invertible module isomorphic to the structure sheaf is ample.

## Main definitions

* `DCAG.RelativeAmple.IsRelativelyAmple`: an invertible module is relatively ample.
* `DCAG.RelativeAmple.tensorPowModuleIsoUnitModule`: the tensor powers of a module isomorphic to the
  structure sheaf are isomorphic to it.
* `DCAG.RelativeAmple.pullbackUnitModuleIso`: `f^* 𝒪_S ≅ 𝒪_X`.

## Main results

* `DCAG.RelativeAmple.isQuasiAffine_iff_isAmple_of_iso_unitModule`: the characterization of
  quasi-affine schemes.

## References

* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01QE](https://stacks.math.columbia.edu/tag/01QE)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RelativeAmple

/-! ### Tensor powers of a module isomorphic to the structure sheaf -/

section Monoidal

attribute [local instance] DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.braidedCategory

/-- Every tensor power of an invertible module isomorphic to `𝒪_X` is isomorphic to `𝒪_X`. -/
def tensorPowModuleIsoUnitModule (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) (n : ℤ) :
    DCAG.Ample.tensorPowModule X L n ≅ DCAG.Ample.unitModule X :=
  AlgebraicGeometry.SheafOfModules.tensorPowIsoUnit X.presheaf
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L
      (e ≪≫ DCAG.Ample.unitModuleIsoTensorUnit X) n ≪≫
    (DCAG.Ample.unitModuleIsoTensorUnit X).symm

end Monoidal

/-- The nowhere vanishing global section of a tensor power of an invertible module isomorphic to
`𝒪_X` that is the image of the section `1` of `𝒪_X`. -/
def unitLikeTensorPowBasis (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) (n : ℤ) :
    DCAG.Ample.NonvanishingBasis (DCAG.Ample.tensorPowModule X L n) :=
  (DCAG.Ample.unitBasis X).ofIso (tensorPowModuleIsoUnitModule X L e n).symm

/-- A scheme is quasi-affine if and only if an invertible module isomorphic to `𝒪_X` is ample. For
`𝒪_X` this is Stacks 01QE. -/
@[ega "II 5.1.2" "more general", ega "II 5.1.4" "special case", ega "II 6.6.13" "more general"]
theorem isQuasiAffine_iff_isAmple_of_iso_unitModule (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] (e : L ≅ DCAG.Ample.unitModule X) :
    X.IsQuasiAffine ↔ DCAG.Ample.IsAmple X L :=
  DCAG.Ample.isQuasiAffine_iff_isAmpleForPowers X (DCAG.Ample.tensorPowModule X L)
    (unitLikeTensorPowBasis X L e)

/-- The pullback of the structure sheaf along a morphism of schemes is the structure sheaf. -/
def pullbackUnitModuleIso {X S : Scheme.{u}} (f : X ⟶ S) :
    (modulePullback f.toLRSHom.toShHom).obj (DCAG.Ample.unitModule S) ≅
      DCAG.Ample.unitModule X :=
  RingedSpaceModuleAdjunction.modulePullbackObjUnitIso f.toLRSHom.toShHom

/-! ### Relative ampleness -/

/-- **Stacks 01VH.** An invertible `𝒪_X`-module `L` is *ample relative to* `f : X ⟶ S` if `f` is
quasi-compact and the restriction of `L` to `f⁻¹(V)` is ample for every affine open `V` of `S`. -/
@[stacks 01VH, ega "II 4.6.1"]
def IsRelativelyAmple {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] : Prop :=
  QuasiCompact f ∧ ∀ V : S.Opens, IsAffineOpen V →
    DCAG.Ample.IsAmple (f ⁻¹ᵁ V).toScheme
      ((modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj L)

variable {X S : Scheme.{u}} (f : X ⟶ S) (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- A morphism with a relatively ample module is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact (h : IsRelativelyAmple f L) : QuasiCompact f := h.1

/-- The restriction of a relatively ample module to the preimage of an affine open of the base is
ample. -/
theorem IsRelativelyAmple.isAmple_preimage (h : IsRelativelyAmple f L) (V : S.Opens)
    (hV : IsAffineOpen V) :
    DCAG.Ample.IsAmple (f ⁻¹ᵁ V).toScheme
      ((modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj L) := h.2 V hV

end DCAG.RelativeAmple

end

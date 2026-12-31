/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CanonicalSectionRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import SchemeTheory.Divisors.Meromorphic.RegularSections

/-!
# The canonical section of the sheaf of an effective Cartier divisor is regular

Let `X` be a scheme and `D ⊆ X` an effective Cartier divisor. The canonical section `1_D` of `𝒪_X(D)
= SheafHom(ℐ_D, 𝒪_X)` is the inclusion `ℐ_D ⟶ 𝒪_X` read as a global section of the dual. It is a
*regular* section: the morphism `𝒪_X ⟶ 𝒪_X(D)` it determines is a monomorphism.

## Main results

* `DCAG.SheafOfModules.evaluation_unitHom_whiskerRight_val_app`
* `DCAG.Divisors.evaluation_canonicalHom`: the composite `ℐ_D ⟶ 𝒪_X(D) ⊗ ℐ_D ⟶ 𝒪_X` of the canonical
  section and the evaluation pairing is the inclusion of `ℐ_D`
* `DCAG.Divisors.canonicalSection_isRegular`: for `D ⊆ X` an effective Cartier divisor on a scheme,
  the canonical section `1_D` of `𝒪_X(D)` is a regular section

## References

* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory

universe v u

namespace DCAG.SheafOfModules

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  (L : SheafOfModules.{max u v} (structureSheaf 𝒪 h𝒪))

/-- For a global section `s` of `L^∨`, the composite `L ⟶ L^∨ ⊗ L ⟶ 𝒪` of the morphism that `s`
determines and the evaluation pairing is evaluation at `s`. -/
theorem evaluation_unitHom_whiskerRight_val_app
    (s : (dualSheaf 𝒪 h𝒪 L).sections) (V : Cᵒᵖ) (x : L.val.obj V) :
    ((λ_ L).inv ≫ ((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s ▷ L) ≫
        DCAG.SheafOfModules.evaluation 𝒪 h𝒪 L).val.app V x
      = evalSection 𝒪 L.val (SheafOfModules.unit (structureSheaf 𝒪 h𝒪)).val V (s.val V) x := by
  have hone : (((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s).val.app V).hom
      (1 : (structureSheaf 𝒪 h𝒪).obj.obj V) = s.val V :=
    (SheafOfModules.unitHomEquiv_apply_coe _ _ V).symm.trans
      (congrArg (fun t : (dualSheaf 𝒪 h𝒪 L).sections => t.val V)
        ((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.apply_symm_apply s))
  have key : ∀ a : (structureSheaf 𝒪 h𝒪).obj.obj V,
      ((DCAG.SheafOfModules.evaluation 𝒪 h𝒪 L).val.app V).hom
          ((((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s ▷ L).val.app V).hom
            (tensorPt 𝒪 h𝒪 (𝟙_ (SheafOfModules.{max u v} (structureSheaf 𝒪 h𝒪))) L V a x))
        = evalSection 𝒪 L.val (SheafOfModules.unit (structureSheaf 𝒪 h𝒪)).val V
            ((((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s).val.app V).hom a) x := fun a =>
    (congrArg (fun z => ((DCAG.SheafOfModules.evaluation 𝒪 h𝒪 L).val.app V).hom z)
        (tensorPt_whiskerRight 𝒪 h𝒪 ((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s) V a x)).trans
      (evaluation_tensorPt 𝒪 h𝒪 L V _ x)
  exact (congrArg (fun tensorSection => ((DCAG.SheafOfModules.evaluation 𝒪 h𝒪 L).val.app V).hom
      ((((dualSheaf 𝒪 h𝒪 L).unitHomEquiv.symm s ▷ L).val.app V).hom tensorSection))
    (leftUnitor_inv_eq_tensorPt 𝒪 h𝒪 (A := L) V x)).trans
      ((key 1).trans (congrArg (fun t => evalSection 𝒪 L.val
        (SheafOfModules.unit (structureSheaf 𝒪 h𝒪)).val V t x) hone))

end General

end DCAG.SheafOfModules

namespace DCAG.Divisors

variable {X : Scheme.{u}} (D : X.IdealSheafData)

/-- The structure presheaf of a scheme is a sheaf of rings. -/
abbrev schemeIsSheaf (X : Scheme.{u}) := (structureSheafRing X.toRingedSpace).property

/-- The ideal sheaf `𝒪_X(-D) = ℐ_D`, as a module over the structure sheaf. -/
noncomputable abbrev idealModule :
    SheafOfModules.{u} (structureSheaf X.presheaf (schemeIsSheaf X)) :=
  negativeTwist' D

/-- The morphism `𝒪_X ⟶ 𝒪_X(D)` determined by the canonical section `1_D`. -/
noncomputable abbrev canonicalHom :
    𝟙_ (SheafOfModules.{u} (structureSheaf X.presheaf (schemeIsSheaf X))) ⟶
      DCAG.SheafOfModules.dualSheaf X.presheaf (schemeIsSheaf X) (idealModule D) :=
  (DCAG.SheafOfModules.dualSheaf X.presheaf (schemeIsSheaf X)
    (idealModule D)).unitHomEquiv.symm (canonicalSection' D)

/-- The composite `ℐ_D ⟶ 𝒪_X(D) ⊗ ℐ_D ⟶ 𝒪_X` of the canonical section and the evaluation pairing is
the inclusion of `ℐ_D`. -/
theorem evaluation_canonicalHom :
    (λ_ (idealModule D)).inv ≫ (canonicalHom D ▷ idealModule D) ≫
        DCAG.SheafOfModules.evaluation X.presheaf (schemeIsSheaf X) (idealModule D)
      = DCAG.ClosedImmersion.idealSheafι D.subschemeι.toLRSHom.toShHom :=
  SheafOfModules.Hom.ext (PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext (LinearMap.ext fun x =>
      DCAG.SheafOfModules.evaluation_unitHom_whiskerRight_val_app X.presheaf
        (schemeIsSheaf X) (idealModule D) (canonicalSection' D) V x))

/-- For `D ⊆ X` an effective Cartier divisor on a scheme, the canonical section `1_D` of `𝒪_X(D)` is
a regular section. -/
@[stacks 01X0 "canonical_section_regular"]
theorem canonicalSection_isRegular [IsEffectiveCartierDivisor D] :
    AlgebraicGeometry.IsRegularSection X.presheaf
      (structureSheafRing X.toRingedSpace).property (canonicalSection' D) := by
  have hinv : DCAG.SheafOfModules.IsInvertible X.presheaf (schemeIsSheaf X) (idealModule D) :=
    isTensorInvertible_negativeTwist D
  let : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).flip.obj
      (idealModule D)).IsEquivalence :=
    DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor X.presheaf
      (schemeIsSheaf X) (idealModule D)
  have hev : IsIso (DCAG.SheafOfModules.evaluation X.presheaf (schemeIsSheaf X)
      (idealModule D)) :=
    DCAG.SheafOfModules.Scheme.isIso_evaluation_of_isInvertible X (idealModule D)
  have hmono : Mono ((λ_ (idealModule D)).inv ≫ (canonicalHom D ▷ idealModule D) ≫
      DCAG.SheafOfModules.evaluation X.presheaf (schemeIsSheaf X) (idealModule D)) := by
    rw [evaluation_canonicalHom D]
    exact DCAG.ClosedImmersion.mono_idealSheafι _
  have := (mono_comp_iff_of_isIso (λ_ (idealModule D)).inv _).mp hmono
  have hw : Mono (canonicalHom D ▷ idealModule D) :=
    mono_of_mono _ (DCAG.SheafOfModules.evaluation X.presheaf (schemeIsSheaf X) (idealModule D))
  have hmap : Mono (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.sheaf).flip.obj (idealModule D)).map (canonicalHom D)) := by
    rw [show ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        X.sheaf).flip.obj (idealModule D)).map (canonicalHom D) =
        canonicalHom D ▷ idealModule D from
      (DCAG.SheafOfModules.whiskerRight_eq_sheafify_map X.presheaf (schemeIsSheaf X)
        (canonicalHom D) (idealModule D)).symm]
    exact hw
  exact (Functor.reflectsMonomorphisms_of_faithful
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      X.sheaf).flip.obj (idealModule D))).reflects _ hmap

end DCAG.Divisors

end

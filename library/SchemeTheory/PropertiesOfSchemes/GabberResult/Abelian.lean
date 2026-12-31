/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GabberResult/Abelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Quasi-coherent modules on a scheme form an abelian category

For a scheme `X`, the full subcategory of `𝒪_X`-modules cut out by quasi-coherence is an
abelian subcategory of all `𝒪_X`-modules: it contains a zero object and is closed under
kernels, cokernels and finite products.

## Main results

* `AlgebraicGeometry.isQuasicoherent_binaryProduct`: a binary product of quasi-coherent modules is
  quasi-coherent.
* `AlgebraicGeometry.isClosedUnderBinaryProducts_isQuasicoherent`: the same for the property of
  being quasi-coherent.
* `AlgebraicGeometry.instAbelianQuasicoherentModules`: the category of quasi-coherent modules on a
  scheme is abelian.
* `AlgebraicGeometry.instAbelianQuasicoherentModules_toPreadditive`: its additive structure is the
  one the full subcategory inherits.

## References

* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry Scheme.Modules

namespace AlgebraicGeometry

/-- A binary product of quasi-coherent modules is quasi-coherent. -/
lemma isQuasicoherent_binaryProduct (X : Scheme.{u})
    {M N : SheafOfModules X.ringCatSheaf} [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⨯ N).IsQuasicoherent := by
  let P : ObjectProperty (SheafOfModules X.ringCatSheaf) :=
    SheafOfModules.isQuasicoherent X.ringCatSheaf
  have : P.IsClosedUnderColimitsOfShape (Discrete WalkingPair) :=
    ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
      (Discrete.equivalence (Equiv.ulift.{u, 0} (α := WalkingPair)))
  have : HasBinaryBiproduct M N := HasBinaryBiproduct.of_hasBinaryCoproduct M N
  exact P.prop_of_iso (biprod.isoProd M N)
    (P.prop_of_iso (biprod.isoCoprod M N).symm (P.prop_coprod M N ‹_› ‹_›))

/-- Quasi-coherence of modules on a scheme is closed under binary products. -/
lemma isClosedUnderBinaryProducts_isQuasicoherent (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderBinaryProducts := by
  refine ⟨?_⟩
  rintro Z ⟨p⟩
  let A := p.diag.obj ⟨WalkingPair.left⟩
  let B := p.diag.obj ⟨WalkingPair.right⟩
  have hprod : (A ⨯ B).IsQuasicoherent := @isQuasicoherent_binaryProduct X A B
    (p.prop_diag_obj ⟨WalkingPair.left⟩) (p.prop_diag_obj ⟨WalkingPair.right⟩)
  have e : Z ≅ A ⨯ B :=
    p.isLimit.conePointUniqueUpToIso (limit.isLimit p.diag) ≪≫
      HasLimit.isoOfNatIso (Limits.diagramIsoPair p.diag)
  exact ObjectProperty.prop_of_iso _ e.symm hprod

/-- The category of quasi-coherent modules on a scheme is abelian. -/
@[stacks 077P "grothendieck_qcoh"]
noncomputable instance instAbelianQuasicoherentModules (X : Scheme.{u}) :
    Abelian (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := by
  let P : ObjectProperty (SheafOfModules X.ringCatSheaf) :=
    SheafOfModules.isQuasicoherent X.ringCatSheaf
  let U : SheafOfModules X.ringCatSheaf := SheafOfModules.unit X.ringCatSheaf
  have hU : U.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X
  have : P.ContainsZero :=
    ⟨⟨kernel (𝟙 U), isZero_kernel_of_mono (𝟙 U),
      @DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X U U (𝟙 U) hU hU⟩⟩
  have : P.IsClosedUnderKernels := {
    kernels_le := by
      rintro _ ⟨f, k, hk, ⟨hX, hY⟩⟩
      exact P.prop_of_iso (IsLimit.conePointUniqueUpToIso (kernelIsKernel f) hk)
        (@DCAG.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel X _ _ f hX hY)
  }
  have : P.IsClosedUnderCokernels := {
    cokernels_le := by
      rintro _ ⟨f, k, hk, ⟨hX, hY⟩⟩
      exact P.prop_of_iso (IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel f) hk)
        (@DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel X _ _ f hX hY)
  }
  have : P.IsClosedUnderBinaryProducts := isClosedUnderBinaryProducts_isQuasicoherent X
  have : P.IsClosedUnderFiniteProducts :=
    ObjectProperty.IsClosedUnderFiniteProducts.mk'
  infer_instance

/-- The addition of morphisms in the abelian category of quasi-coherent modules is the addition of
morphisms of modules. -/
@[simp]
theorem instAbelianQuasicoherentModules_toPreadditive (X : Scheme.{u}) :
    (instAbelianQuasicoherentModules X).toPreadditive =
      Preadditive.fullSubcategory (SheafOfModules.isQuasicoherent X.ringCatSheaf) := rfl

end AlgebraicGeometry

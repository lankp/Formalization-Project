/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/AffineSliceAlgebraAdjunction.lean
StacksFrontier/AlgebraicGeometry/Topologies/AffineSliceAlgebraEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Schemes over an affine scheme and algebras

Let `S` be a scheme and `U` an object of `Over S` which is affine as a scheme, with `R = Γ(U, 𝒪)`.
The functor `Spec` from the opposite of the category of `R`-algebras to `Over U` is fully faithful
and has the left adjoint `Γ`. The ring `R` is lifted to the universe of the schemes.

## Main definitions

* `AlgebraicGeometry.overAffineAlgSpec`, `AlgebraicGeometry.overAffineAlgΓ`: the two functors.
* `AlgebraicGeometry.overAffineAlgAdjunction`: the adjunction.

## Main results

* `AlgebraicGeometry.essImage_overAffineAlgSpec`: the objects of `Over U` with affine total space
  are the spectra of the `R`-algebras.

## References

* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The universe lift of a commutative ring, as an isomorphism of `CommRingCat`. -/
def uliftCommRingCatIso (R : CommRingCat.{u}) : CommRingCat.of (ULift.{u} R) ≅ R :=
  (ULift.ringEquiv (R := R)).toCommRingCatIso

variable {S : Scheme.{u}} (U : Over S) [IsAffine U.left]

/-- The coordinate ring of `U.left`, lifted to the universe of the schemes. An abbreviation, since
it is only a name for the lifted ring. -/
abbrev overAffineBaseRing : CommRingCat.{u} := CommRingCat.of (ULift.{u} Γ(U.left, ⊤))

/-- The spectrum of the universe-lifted coordinate ring of `U.left` is `U.left`. -/
def specOverAffineBaseRingIso : Spec (overAffineBaseRing U) ≅ U.left :=
  (Scheme.Spec.mapIso (uliftCommRingCatIso Γ(U.left, ⊤)).op).symm ≪≫ U.left.isoSpec.symm

/-- The functor `Spec` from algebras over the coordinate ring of `U.left` to `Over U`. -/
def overAffineAlgSpec : (CommAlgCat.{u} (ULift.{u} Γ(U.left, ⊤)))ᵒᵖ ⥤ Over U :=
  algSpec (overAffineBaseRing U) ⋙ (Over.mapIso (specOverAffineBaseRingIso U)).functor ⋙
    (Over.iteratedSliceEquiv U).inverse

/-- The functor of global sections from `Over U` to algebras over the coordinate ring of
`U.left`. -/
def overAffineAlgΓ : Over U ⥤ (CommAlgCat.{u} (ULift.{u} Γ(U.left, ⊤)))ᵒᵖ :=
  (Over.iteratedSliceEquiv U).functor ⋙ (Over.mapIso (specOverAffineBaseRingIso U)).inverse ⋙
    algΓ (overAffineBaseRing U)

/-- The adjunction `Γ ⊣ Spec` between `Over U` and the algebras over the coordinate ring of
`U.left`. -/
def overAffineAlgAdjunction : overAffineAlgΓ U ⊣ overAffineAlgSpec U :=
  ((Over.iteratedSliceEquiv U).toAdjunction.comp
      (Over.mapIso (specOverAffineBaseRingIso U)).symm.toAdjunction).comp
    (algΓAlgSpecAdjunction (overAffineBaseRing U))

/-- `AlgebraicGeometry.overAffineAlgSpec` is full. -/
instance full_overAffineAlgSpec : (overAffineAlgSpec U).Full :=
  haveI : (algSpec (overAffineBaseRing U)).Full := algSpec.instFull
  inferInstanceAs (Functor.Full (algSpec (overAffineBaseRing U) ⋙
    (Over.mapIso (specOverAffineBaseRingIso U)).functor ⋙ (Over.iteratedSliceEquiv U).inverse))

/-- `AlgebraicGeometry.overAffineAlgSpec` is faithful. -/
instance faithful_overAffineAlgSpec : (overAffineAlgSpec U).Faithful :=
  haveI : (algSpec (overAffineBaseRing U)).Faithful := algSpec.instFaithful
  inferInstanceAs (Functor.Faithful (algSpec (overAffineBaseRing U) ⋙
    (Over.mapIso (specOverAffineBaseRingIso U)).functor ⋙ (Over.iteratedSliceEquiv U).inverse))

/-- `AlgebraicGeometry.overAffineAlgSpec` preserves limits, being a right adjoint. -/
instance preservesLimitsOfSize_overAffineAlgSpec :
    PreservesLimitsOfSize.{0, 0} (overAffineAlgSpec U) :=
  (overAffineAlgAdjunction U).rightAdjoint_preservesLimits

/-! ### The image of `Spec` -/

/-- The essential image of `AlgebraicGeometry.overAffineAlgSpec U` consists of the objects of `Over
U` whose underlying scheme is affine. -/
theorem essImage_overAffineAlgSpec {V : Over U} :
    (overAffineAlgSpec U).essImage V ↔ IsAffine V.left.left :=
  let e := (Over.mapIso (specOverAffineBaseRingIso U)).trans (Over.iteratedSliceEquiv U).symm
  (show (algSpec (overAffineBaseRing U) ⋙ e.functor).essImage V ↔
      (algSpec (overAffineBaseRing U)).essImage (e.inverse.obj V) from
    ⟨fun ⟨Y, ⟨i⟩⟩ ↦ ⟨Y, ⟨e.unitIso.app _ ≪≫ e.inverse.mapIso i⟩⟩,
      fun ⟨Y, ⟨i⟩⟩ ↦ ⟨Y, ⟨e.functor.mapIso i ≪≫ e.counitIso.app V⟩⟩⟩).trans essImage_algSpec

/-- For a morphism `f : W ⟶ U` of `Over S` with `W.left` affine, the spectrum of the coordinate
algebra of `f` is `f`. -/
def overAffineAlgSpecΓIsoMk {W : Over S} (f : W ⟶ U) [IsAffine W.left] :
    (overAffineAlgSpec U).obj ((overAffineAlgΓ U).obj (Over.mk f)) ≅ Over.mk f :=
  haveI := ((overAffineAlgAdjunction U).isIso_unit_app_iff_mem_essImage (Y := Over.mk f)).mpr
    ((essImage_overAffineAlgSpec U).mpr ‹IsAffine W.left›)
  (asIso ((overAffineAlgAdjunction U).unit.app (Over.mk f))).symm

end AlgebraicGeometry

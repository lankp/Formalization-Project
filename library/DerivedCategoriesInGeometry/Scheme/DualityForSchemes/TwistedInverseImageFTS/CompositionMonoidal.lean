/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/CompositionMonoidal.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackTensorIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidalComp

/-!
# The composition isomorphism of derived pullbacks on `D_QCoh` is monoidal

For morphisms of schemes `f₁ : X ⟶ Y` and `f₂ : Y ⟶ Z`, the isomorphism
`Lf₂^* ⋙ Lf₁^* ≅ L(f₁ ≫ f₂)^*` ([Stacks, Tag 0D5S]) on the quasi-coherent derived categories is a
monoidal natural isomorphism for the monoidal structures
`DCAG.Duality.instMonoidalQuasiCoherentDerivedPullback`, that is `Lf^*(K ⊗ᴸ L) ≅ Lf^*K ⊗ᴸ Lf^*L`
([Stacks, Tag 079U]); so is the isomorphism `Lh₁^* ≅ Lh₂^*` attached to an equality `h₁ = h₂`.

## Main results

* `DCAG.Duality.derivedPullbackCompIso_isMonoidal`: on `D(𝒪)`, for the canonical monoidal
  structures.
* `DCAG.Duality.quasiCoherentDerivedPullbackCompIso_isMonoidal`: the isomorphism
  `L(f₁ ≫ f₂)^* ≅ Lf₁^* ∘ Lf₂^*` is monoidal.
* `DCAG.Duality.quasiCoherentDerivedPullbackCongr_isMonoidal`: the isomorphism of derived pullbacks
  along equal morphisms is monoidal.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace DCAG.Duality

variable {X Y Z : Scheme.{u}} (f₁ : X ⟶ Y) (f₂ : Y ⟶ Z)

/-- The composition isomorphism `Lf₂^* ⋙ Lf₁^* ≅ L(f₁ ≫ f₂)^*` on `D(𝒪)` is monoidal, for the
monoidal structures `DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal`
([Stacks, Tag 079U]) at the locally small models. -/
theorem derivedPullbackCompIso_isMonoidal :
    letI := Scheme.Modules.canonicalDerivedMonoidal X
    letI := Scheme.Modules.canonicalDerivedMonoidal Y
    letI := Scheme.Modules.canonicalDerivedMonoidal Z
    letI : (derivedPullback f₁).Monoidal :=
      DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f₁.toLRSHom.toShHom
    letI : (derivedPullback f₂).Monoidal :=
      DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f₂.toLRSHom.toShHom
    letI : (derivedPullback (f₁ ≫ f₂)).Monoidal :=
      DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal
        (f₁ ≫ f₂).toLRSHom.toShHom
    NatTrans.IsMonoidal (derivedPullbackCompIso f₁ f₂).hom :=
  DCAG.Cohomology.DerivedPullbackTensor.isMonoidal_derivedPullbackCompIsoCanonical_hom_canonical
    f₁.toLRSHom.toShHom f₂.toLRSHom.toShHom

/-- The composition isomorphism `Lf₂^* ⋙ Lf₁^* ≅ L(f₁ ≫ f₂)^*` on `D_QCoh` is monoidal, for the
monoidal structures `DCAG.Duality.instMonoidalQuasiCoherentDerivedPullback`. -/
instance quasiCoherentDerivedPullbackCompIso_isMonoidal :
    NatTrans.IsMonoidal (quasiCoherentDerivedPullbackCompIso f₁ f₂).hom :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := Scheme.Modules.canonicalDerivedMonoidal Y
  letI := Scheme.Modules.canonicalDerivedMonoidal Z
  letI : (derivedPullback f₁).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f₁.toLRSHom.toShHom
  letI : (derivedPullback f₂).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f₂.toLRSHom.toShHom
  letI : (derivedPullback (f₁ ≫ f₂)).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal
      (f₁ ≫ f₂).toLRSHom.toShHom
  haveI := derivedPullbackCompIso_isMonoidal f₁ f₂
  ObjectProperty.isMonoidal_lift_comp _ _ _ _ _ _ (derivedPullbackCompIso f₁ f₂).hom _
    (fun _ ↦ rfl)

/-- The isomorphism `Lh₁^* ≅ Lh₂^*` on `D_QCoh` attached to an equality `h₁ = h₂` is the identity
when `h₁` and `h₂` are the same morphism. -/
theorem quasiCoherentDerivedPullbackCongr_refl (h : X ⟶ Y) :
    (quasiCoherentDerivedPullbackCongr (rfl : h = h)).hom = 𝟙 _ := by
  ext K
  rfl

/-- The isomorphism `Lh₁^* ≅ Lh₂^*` on `D_QCoh` attached to an equality `h₁ = h₂` is monoidal, for
the monoidal structures `DCAG.Duality.instMonoidalQuasiCoherentDerivedPullback`. -/
instance quasiCoherentDerivedPullbackCongr_isMonoidal {h₁ h₂ : X ⟶ Y} (e : h₁ = h₂) :
    NatTrans.IsMonoidal (quasiCoherentDerivedPullbackCongr e).hom := by
  subst e
  rw [quasiCoherentDerivedPullbackCongr_refl]
  infer_instance

end DCAG.Duality

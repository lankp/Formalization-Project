/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Pushout/ClosedImmersionIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.Pushout.Affine

/-!
# The affine pushout along a closed immersion and an integral morphism

Let `i : Z ⟶ X` be a closed immersion and `j : Z ⟶ Y` an integral morphism of affine schemes.

## Main definitions

* `DCAG.Pushout.affineModel`: the spectrum of `Γ(Y, ⊤) ×_{Γ(Z, ⊤)} Γ(X, ⊤)`.
* `DCAG.Pushout.affineModelInl`, `DCAG.Pushout.affineModelInr`: the morphisms from `X` and from `Y`
  to it.

## Main results

* `DCAG.Pushout.isClosedImmersion_affineModelInr`: the morphism from `Y` is a closed immersion.
* `DCAG.Pushout.isIntegralHom_affineModelInl`: the morphism from `X` is integral.

## References

* [Stacks Project, Tag 0E25](https://stacks.math.columbia.edu/tag/0E25)
* [Stacks Project, Tag 0ECI](https://stacks.math.columbia.edu/tag/0ECI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.Pushout

variable {X Y Z : Scheme.{u}} (i : Z ⟶ X) (j : Z ⟶ Y)

/-- The fibre product `Γ(Y, ⊤) ×_{Γ(Z, ⊤)} Γ(X, ⊤)`. -/
abbrev affineModelRing : CommRingCat.{u} :=
  CommRingCat.of (j.appTop.hom.pullback i.appTop.hom)

/-- The spectrum of `Γ(Y, ⊤) ×_{Γ(Z, ⊤)} Γ(X, ⊤)`. -/
noncomputable abbrev affineModel : Scheme.{u} := Spec (affineModelRing i j)

/-- The canonical morphism from `X` to the spectrum of the fibre product. -/
noncomputable def affineModelInl [IsAffine X] : X ⟶ affineModel i j :=
  X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (j.appTop.hom.pullbackSnd i.appTop.hom))

/-- The canonical morphism from `Y` to the spectrum of the fibre product. -/
noncomputable def affineModelInr [IsAffine Y] : Y ⟶ affineModel i j :=
  Y.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (j.appTop.hom.pullbackFst i.appTop.hom))

/-- A closed immersion with affine target is surjective on global sections. -/
theorem surjective_appTop_of_isClosedImmersion [IsAffine X] [IsClosedImmersion i] :
    Function.Surjective i.appTop.hom :=
  i.app_surjective ⊤ (isAffineOpen_top X)

/-- An integral morphism with affine target is integral on global sections. -/
theorem isIntegral_appTop_of_isIntegralHom [IsAffine Y] [IsIntegralHom j] :
    j.appTop.hom.IsIntegral :=
  IsIntegralHom.isIntegral_app j ⊤ (isAffineOpen_top Y)

variable [IsAffine X] [IsAffine Y] [IsAffine Z]

/-- For a closed immersion `i`, the morphism from `Y` to the spectrum of the fibre product is a
closed immersion. -/
instance isClosedImmersion_affineModelInr [IsClosedImmersion i] :
    IsClosedImmersion (affineModelInr i j) := by
  have : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (j.appTop.hom.pullbackFst i.appTop.hom))) :=
    isClosedImmersion_specMap_pullbackFst j.appTop.hom i.appTop.hom
      (surjective_appTop_of_isClosedImmersion i)
  exact inferInstanceAs (IsClosedImmersion (Y.isoSpec.hom ≫ _))

/-- For a closed immersion `i` and `j` integral, the morphism from `X` to the spectrum of the fibre
product is integral. -/
instance isIntegralHom_affineModelInl [IsClosedImmersion i] [IsIntegralHom j] :
    IsIntegralHom (affineModelInl i j) := by
  have : IsIntegralHom
      (Spec.map (CommRingCat.ofHom (j.appTop.hom.pullbackSnd i.appTop.hom))) :=
    isIntegralHom_specMap_pullbackSnd j.appTop.hom i.appTop.hom
      (surjective_appTop_of_isClosedImmersion i) (isIntegral_appTop_of_isIntegralHom j)
  exact inferInstanceAs (IsIntegralHom (X.isoSpec.hom ≫ _))

end DCAG.Pushout

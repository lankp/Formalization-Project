/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/TwoGeneratorQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# The spectrum of a quotient ring as a closed subscheme

Let `I` be an ideal of a ring `A`. The ideal sheaf of the closed immersion `Spec (A ⧸ I) ⟶ Spec A`
is the one given by `I`.

## Main results

* `AlgebraicGeometry.ker_Spec_map_quotient_mk`

## References

* [Stacks Project, Tag 0EVH](https://stacks.math.columbia.edu/tag/0EVH)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The inverse image of an ideal along an isomorphism is its image under the inverse. -/
theorem Ideal.comap_hom_eq_map_inv {A B : CommRingCat.{u}} (e : A ≅ B) (J : Ideal B) :
    Ideal.comap e.hom.hom J = Ideal.map e.inv.hom J :=
  Ideal.comap_symm e.symm.commRingCatIsoToRingEquiv

/-- The kernel of the map on global functions given by `Spec φ` is the kernel of `φ`. -/
theorem ker_appTop_Spec_map {A B : CommRingCat.{u}} (φ : A ⟶ B) :
    RingHom.ker (Spec.map φ).appTop.hom =
      Ideal.map (Scheme.ΓSpecIso A).inv.hom (RingHom.ker φ.hom) := by
  have h : (Spec.map φ).appTop = (Scheme.ΓSpecIso A).hom ≫ φ ≫ (Scheme.ΓSpecIso B).inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv _).mpr (Scheme.ΓSpecIso_naturality φ)
  have hinj : Function.Injective (Scheme.ΓSpecIso B).inv.hom :=
    (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv.injective
  rw [h]
  change RingHom.ker (((Scheme.ΓSpecIso B).inv.hom.comp φ.hom).comp
    (Scheme.ΓSpecIso A).hom.hom) = _
  rw [RingHom.comp_assoc, RingHom.ker_comp_of_injective _ hinj, ← RingHom.comap_ker,
    Ideal.comap_hom_eq_map_inv]

/-- The ideal sheaf of `Spec (A ⧸ I) ⟶ Spec A` is the one given by `I`. -/
theorem ker_Spec_map_quotient_mk {A : Type u} [CommRing A] (I : Ideal A) :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom I) := by
  rw [Scheme.ker_of_isAffine, ker_appTop_Spec_map]
  simp

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalSourceTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Transport

/-!
# The ideal sheaf of a morphism in a square with isomorphisms

For an isomorphism `α` of the source, the ideal sheaves of `α ≫ g` and `g` are isomorphic. With an
isomorphism of the target, a square with two parallel isomorphisms identifies the ideal sheaves of
the other two sides.

## Main definitions

* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoOfIsoSource`: the isomorphism `ℐ(α ≫
  g) ≅ ℐ(g)`.
* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare`: the isomorphism
  `ℐ(f) ≅ β^* ℐ(k)` of a square `f ≫ β = ε ≫ k`.
* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict`: the
  ideal sheaf of `i` over an affine open `V` with `i⁻¹V ≅ Spec (Γ(X, V) ⧸ I)`.

## Main results

* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoOfIsoSource_inv_comp_ι`: the
  isomorphism commutes with the inclusions in the structure sheaf.

## References

* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafRestrict

universe u

namespace DCAG.Conormal.AffineCotangent.SourceTransport

variable {A A' B B' : Scheme.{u}} (α : A' ≅ A) (g : A ⟶ B)

/-- The ideal sheaf of `α ≫ g` is sent to zero by `𝒪_B ⟶ g_* 𝒪_A`. -/
theorem ι_comp_structureMap_eq_zero :
    kernel.ι (structureMap (α.hom ≫ g)) ≫ structureMap g = 0 := by
  ext W x
  exact (Transport.mem_ker_app_comp_iso_iff α g W _).1
    (Sections.app_idealSheaf_section_eq_zero (α.hom ≫ g) W x)

/-- The ideal sheaf of `g` is sent to zero by the map `𝒪_B ⟶ (α ≫ g)_* 𝒪_{A'}`. -/
theorem ι_comp_structureMapComp_eq_zero :
    kernel.ι (structureMap g) ≫ structureMap (α.hom ≫ g) = 0 := by
  ext W x
  exact (Transport.mem_ker_app_comp_iso_iff α g W _).2
    (Sections.app_idealSheaf_section_eq_zero g W x)

/-! ### The isomorphism of ideal sheaves -/

/-- The kernels of the maps of structure sheaves of `α ≫ g` and `g` are isomorphic. -/
noncomputable def kernelStructureMapIsoOfIsoSource :
    kernel (structureMap (α.hom ≫ g)) ≅ kernel (structureMap g) where
  hom := kernel.lift (structureMap g) (kernel.ι (structureMap (α.hom ≫ g)))
    (ι_comp_structureMap_eq_zero α g)
  inv := kernel.lift (structureMap (α.hom ≫ g)) (kernel.ι (structureMap g))
    (ι_comp_structureMapComp_eq_zero α g)
  hom_inv_id := by
    rw [← cancel_mono (kernel.ι (structureMap (α.hom ≫ g))), Category.assoc, kernel.lift_ι,
      kernel.lift_ι, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι (structureMap g)), Category.assoc, kernel.lift_ι,
      kernel.lift_ι, Category.id_comp]

/-- For an isomorphism `α : A' ≅ A` and a morphism `g : A ⟶ B`, the isomorphism `ℐ(α ≫ g) ≅ ℐ(g)`.
-/
noncomputable def idealSheafIsoOfIsoSource :
    DCAG.ClosedImmersion.idealSheaf (α.hom ≫ g).toLRSHom.toShHom ≅
      DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom :=
  kernelStructureMapIsoOfIsoSource α g

/-- The isomorphism `ℐ(α ≫ g) ≅ ℐ(g)` commutes with the inclusions in the structure sheaf. -/
theorem idealSheafIsoOfIsoSource_inv_comp_ι :
    (idealSheafIsoOfIsoSource α g).inv ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (α.hom ≫ g).toLRSHom.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom g.toLRSHom.toShHom)) :=
  kernel.lift_ι (structureMap (α.hom ≫ g)) (kernel.ι (structureMap g))
    (ι_comp_structureMapComp_eq_zero α g)

/-- The isomorphism `ℐ(h) ≅ ℐ(g)` for `h = α ≫ g`. -/
noncomputable def idealSheafIsoOfIsoSourceOfCompEq (h : A' ⟶ B) (hh : α.hom ≫ g = h) :
    DCAG.ClosedImmersion.idealSheaf h.toLRSHom.toShHom ≅
      DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom := by
  subst hh
  exact idealSheafIsoOfIsoSource α g

/-! ### Squares with two isomorphisms -/

/-- For a square `f ≫ β = ε ≫ k` with isomorphisms `ε` and `β`, the isomorphism `ℐ(f) ≅ β^* ℐ(k)`.
-/
noncomputable def idealSheafIsoPullbackOfSquare {S S' T T' : Scheme.{u}} (f : S ⟶ T)
    (ε : S ≅ S') (k : S' ⟶ T') (β : T ≅ T') (hsq : f ≫ β.hom = ε.hom ≫ k) :
    DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom ≅
      (modulePullback β.hom.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  (Transport.idealSheafIsoOfIsoTarget f β).symm ≪≫
    (modulePullback β.hom.toLRSHom.toShHom).mapIso
      (idealSheafIsoOfIsoSourceOfCompEq ε k (f ≫ β.hom) hsq.symm)

/-- Let `V` be an affine open of `X` over which `i : Z ⟶ X` is `Spec (Γ(X, V) ⧸ I) ⟶ Spec Γ(X, V)`.
The ideal sheaf of `i ∣_ V` is the pullback of that of the closed immersion of spectra. -/
noncomputable def idealSheafIsoAffineModelOfMorphismRestrict {Z X : Scheme.{u}} (i : Z ⟶ X)
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom ≅
      (modulePullback hV.isoSpec.hom.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom) :=
  idealSheafIsoPullbackOfSquare (i ∣_ V) ((pullbackRestrictIsoRestrict i V).symm ≪≫ e) _
    hV.isoSpec (by
      rw [← cancel_epi (pullbackRestrictIsoRestrict i V).hom, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc,
        pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]
      exact he)

end DCAG.Conormal.AffineCotangent.SourceTransport

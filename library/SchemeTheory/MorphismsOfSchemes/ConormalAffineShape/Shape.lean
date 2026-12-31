/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineShape/Shape.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.PullbackIso
public import SchemeTheory.MorphismsOfSchemes.ConormalSourceTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Coborder

/-!
# The conormal sheaf over an affine open of the ambient scheme

Let an immersion `i : Z ⟶ X` factor through a closed immersion `i' : Z ⟶ U` into an open, and let `V
≤ U` be open. The restriction of the conormal sheaf of `i` to `i⁻¹V` is `(i ∣_ V)^* ℐ(i ∣_ V)`.

## Main definitions

* `DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe`: the isomorphism.
* `DCAG.Conormal.AffineShape.pullbackObjCongr`: pullbacks along equal morphisms.

## Main results

* `DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE`: the restrictions of `i'` and `i` over
  `V` agree.
* `DCAG.Conormal.AffineShape.morphismRestrict_isoSpec_eq`: if `Z ×_X V ≅ Spec (Γ(X, V) ⧸ I)` for an
  affine `V`, then `i ∣_ V` is the closed immersion of spectra.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.AffineShape

/-- The restriction of the inclusion of `U` over an open `V ≤ U` is the isomorphism of the preimage
of `V` in `U` with `V`. -/
theorem morphismRestrict_opens_ι {X : Scheme.{u}} {U V : X.Opens} (hVU : V ≤ U) :
    U.ι ∣_ V = (Scheme.Opens.isoOfLE hVU).hom := by
  rw [← cancel_mono V.ι, morphismRestrict_ι, Scheme.Opens.isoOfLE_hom_ι]

/-- For `i' : Z ⟶ U` and `V ≤ U`, the restriction of `i'` over the preimage of `V` in `U` is that of
`Z ⟶ U ⟶ X` over `V`. -/
theorem morphismRestrict_comp_isoOfLE {Z X : Scheme.{u}} (U : X.Opens) (i' : Z ⟶ U.toScheme)
    (V : X.Opens) (hVU : V ≤ U) :
    i' ∣_ (U.ι ⁻¹ᵁ V) ≫ (Scheme.Opens.isoOfLE hVU).hom = (i' ≫ U.ι) ∣_ V := by
  rw [morphismRestrict_comp, morphismRestrict_opens_ι]

/-- Let an immersion `i` factor through a closed immersion into an open `U`, and `V ≤ U`. The
restriction of the conormal sheaf of `i` to `i⁻¹V` is `(i ∣_ V)^* ℐ(i ∣_ V)`. -/
noncomputable def conormalSheafRestrictIsoOfLe {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (V : X.Opens) (hVU : V ≤ U) :
    (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj (DCAG.Conormal.conormalSheaf i) ≅
      (modulePullback (i ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom) := by
  subst hfac
  exact Locality.conormalSheafRestrictIso (i' ≫ U.ι) U i' rfl (U.ι ⁻¹ᵁ V) ≪≫
    (AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget (i' ∣_ (U.ι ⁻¹ᵁ V))
      (Scheme.Opens.isoOfLE hVU) ((i' ≫ U.ι) ∣_ V)
      (morphismRestrict_comp_isoOfLE U i' V hVU)).symm

/-- The pullbacks of a module along equal morphisms are isomorphic. -/
noncomputable def pullbackObjCongr {A D : Scheme.{u}} {g g' : A ⟶ D} (h : g = g') (M : D.Modules) :
    (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g').obj M := by
  subst h; exact Iso.refl _

/-- If `Z ×_X V` is `Spec (Γ(X, V) ⧸ I)` over an affine open `V`, then `i ∣_ V` is `Spec (Γ(X, V) ⧸
I) ⟶ Spec Γ(X, V)`, up to the isomorphisms of source and target. -/
theorem morphismRestrict_isoSpec_eq {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    (i ∣_ V) ≫ hV.isoSpec.hom =
      ((pullbackRestrictIsoRestrict i V).symm ≪≫ e).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict i V).hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]
  exact he

end DCAG.Conormal.AffineShape

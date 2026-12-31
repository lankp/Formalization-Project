/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpec/PullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Restriction squares of relative spectra

For nested affine opens `U ≤ U'` of a scheme `X` and a sheaf of algebras over the structure
sheaf, the square formed by the spectra of the algebra's sections, the two open subschemes,
and the restriction morphisms is cartesian as soon as the corresponding square of rings is a
pushout.

## Main results

* `specMap_restrict_isoSpec_inv`: For nested affine opens `U ≤ U'`, the spectrum of the restriction
  map on the structure sheaf is the inclusion `U ⟶ U'` of open subschemes, conjugated by the
  canonical affine isomorphisms.
* `isPullback_specMap_of_isPushout`: For nested affine opens `U ≤ U'`, a pushout square of rings
  over the restriction map gives a cartesian square of spectra over the two open subschemes
  ([Stacks, Tag 01LN]).

## References

* [Stacks Project, Tag 01LN](https://stacks.math.columbia.edu/tag/01LN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.RelativeSpec

variable {X : Scheme.{u}}

/-- For nested affine opens `U ≤ U'`, the spectrum of the restriction map on the structure
sheaf is the inclusion `U ⟶ U'` of open subschemes, conjugated by the canonical affine
isomorphisms. -/
theorem specMap_restrict_isoSpec_inv {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U ≤ U') :
    Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU'.isoSpec.inv =
      hU.isoSpec.inv ≫ X.homOfLE h := by
  rw [← cancel_epi hU.isoSpec.hom, Iso.hom_inv_id_assoc, hU.isoSpec_hom,
    Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc, hU'.toSpecΓ_isoSpec_inv,
    Category.comp_id]

/-- For nested affine opens `U ≤ U'`, a pushout square of rings over the restriction map gives a
cartesian square of spectra over the two open subschemes ([Stacks, Tag 01LN]). -/
theorem isPullback_specMap_of_isPushout {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U ≤ U') {B B' : CommRingCat.{u}}
    (a : Γ(X, U) ⟶ B) (a' : Γ(X, U') ⟶ B') (r : B' ⟶ B)
    (hpush : IsPushout a' (X.presheaf.map (homOfLE h).op) r a) :
    IsPullback (Spec.map r) (Spec.map a ≫ hU.isoSpec.inv)
      (Spec.map a' ≫ hU'.isoSpec.inv) (X.homOfLE h) :=
  (isPullback_SpecMap_of_isPushout a' (X.presheaf.map (homOfLE h).op) r a hpush).of_iso
    (Iso.refl _) (Iso.refl _) hU.isoSpec.symm hU'.isoSpec.symm
    (by simp) (by simp) (by simp)
    (by simpa using specMap_restrict_isoSpec_inv hU hU' h)

end DCAG.RelativeSpec

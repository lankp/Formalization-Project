/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers
public import SchemeTheory.Schemes.Immersion.Monomorphism

/-!
# Local rings of schemes étale over a field

Let `U` be a scheme étale over the spectrum of a field `k`.  The local ring of `U` at a point is a
finite separable field extension of `k`.

## Main results

* `AlgebraicGeometry.exists_specStalk_iso_of_etale_over_field`: the local rings of a scheme étale
  over a field are finite separable field extensions ([Stacks, Tag 02GL]).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02GL.

## Tags

étale morphism, field, finite separable extension, local ring
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- **Stacks 02GL**, for the local rings: let `f : U ⟶ Spec k` be étale, for a field `k`, and `u` a
point of `U`.  The local ring `𝒪_{U,u}` is a finite separable field extension `L` of `k`: there is
an isomorphism `Spec 𝒪_{U,u} ≅ Spec L` over `Spec k`.  This is AxiomMath's
`etale_iff_iso_coproduct_spectra_finite_separable` at the summand of `U` that contains `u`. -/
theorem exists_specStalk_iso_of_etale_over_field (k : Type u) [Field k] {U : Scheme.{u}}
    (f : U ⟶ Spec (.of k)) [Etale f] (u : U) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
      (_ : Algebra.IsSeparable k L) (e : Spec (U.presheaf.stalk u) ≅ Spec (.of L)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) = U.fromSpecStalk u ≫ f := by
  obtain ⟨I, K, _, _, _, _, e, he⟩ :=
    (etale_iff_iso_coproduct_spectra_finite_separable k f).1 inferInstance
  -- the open immersion `j` of the summand that contains `u`
  obtain ⟨i, x, hx⟩ := exists_sigmaι_eq (fun i ↦ Spec (.of (K i))) (e.hom u)
  let j : Spec (.of (K i)) ⟶ U := Sigma.ι (fun i ↦ Spec (.of (K i))) i ≫ e.inv
  have hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (K i))) := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, Sigma.ι_comp_desc]
  have hxu : j x = u := (congrArg e.inv hx).trans (e.schemeIsoToHomeo.symm_apply_apply u)
  subst hxu
  have : IsIso ((Spec (.of (K i))).fromSpecStalk x) := by
    obtain rfl : IsLocalRing.closedPoint (K i) = x := Subsingleton.elim (α := Spec (.of (K i))) _ _
    exact Spec_stalkClosedPointIso (.of (K i)) ▸ inferInstance
  refine ⟨K i, _, _, inferInstance, inferInstance, (asIso (Spec.map (j.stalkMap x))).symm ≪≫
    asIso ((Spec (.of (K i))).fromSpecStalk x), ?_⟩
  rw [← hj, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc, IsIso.inv_comp_eq, asIso_hom]
  exact (Scheme.SpecMap_stalkMap_fromSpecStalk_assoc j f).symm

end AlgebraicGeometry

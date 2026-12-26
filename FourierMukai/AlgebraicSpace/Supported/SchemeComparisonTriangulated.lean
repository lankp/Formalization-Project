/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Supported.SchemeComparison
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.EquivalenceGenerators
public import FourierMukai.WeakApproximability.Transport
public import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.SupportedDirectSums
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedPerfectGeneratorAffine

/-!
# The two `D_{qc,Z}` of a scheme as triangulated categories

For a scheme `T` of the big fppf site and `Z ⊆ T`, the equivalence
`FourierMukai.AlgebraicSpace.quasiCoherentSupportedEquivalence` between `D_{QCoh,Z}(𝒪_T)` and
`D_{qc,Z'}(h_T)`, with `Z'` the points of `h_T` over `Z`, is an equivalence of triangulated
categories: its functor is the derived associated-module functor `ε^*` on underlying objects, and
`ε^*` is triangulated.  Hence the generators of the two categories correspond, both the objects
whose shifts detect zero and the classical generators of the compact objects.  This compares the
generators of the two forms of [GL26, Example 2.2],
`FourierMukai.AlgebraicSpace.quasiCoherentSupported_compactlyGenerated` for schemes and
`FourierMukai.AlgebraicSpace.dqcZ_compactlyGenerated` for algebraic spaces.

## Main definitions

* `FourierMukai.AlgebraicSpace.instCommShiftQuasiCoherentSupportedEquivalenceFunctor`: the functor
  of the equivalence commutes with the shifts, as `ε^*` does.

## Main results

* `FourierMukai.AlgebraicSpace.isTriangulated_quasiCoherentSupportedEquivalence`: the equivalence
  is triangulated.
* `FourierMukai.AlgebraicSpace.isZeroDetecting_quasiCoherentSupportedEquivalence_functor_obj_iff`,
  `triangEnvelope_quasiCoherentSupportedEquivalence_functor_obj_eq_isCompactObject_iff`:
  generators, and classical generators of the compact objects, correspond.

## Implementation notes

The model of the derived category is `HasDerivedCategory.standard`, the one of
`quasiCoherentSupportedEquivalence`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space FourierMukai.WeakApproximability

namespace FourierMukai.AlgebraicSpace

universe u

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (T : BigFppfOver B S hS)
  (Z : Set ((BigFppfOver.toScheme B S hS).obj T))

/-! ### Shifts and distinguished triangles -/

/-- `D_{qc,W}(h_T)` is a triangulated subcategory of `D_qc(h_T)`.  This is the instance for an
algebraic space `X`, stated for `X = h_T`, for which instance search does not find it. -/
instance isTriangulated_quasicoherentDerivedSupportedOn_representedSpace
    (W : Set (points B S hS (representedSpace T).1)) :
    (quasicoherentDerivedSupportedOn (representedSpace T) W).IsTriangulated :=
  have h (X : AlgebraicSpaces B S hS) (W : Set (points B S hS X.1)) :
    (quasicoherentDerivedSupportedOn X W).IsTriangulated := inferInstance
  h _ W

/-- The restriction of `ε^*` to `D_{QCoh,Z}(𝒪_T)` commutes with the shifts, as `ε^*` and the
inclusion do.  Instance search does not find this, because the source of `ε^*` is written with
`X.Modules` and the target of the inclusion with `SheafOfModules X.ringCatSheaf`. -/
noncomputable instance instCommShiftιCompRepresentedDerivedAssociatedModule :
    ((Stacks.Duality.quasiCoherentSupported ((BigFppfOver.toScheme B S hS).obj T) Z).ι ⋙
      representedDerivedAssociatedModule B S hS T).CommShift ℤ :=
  let i : Stacks.Duality.QuasiCoherentSupportedDerivedCategory _ Z ⥤
      DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    (Stacks.Duality.quasiCoherentSupported _ Z).ι
  let : i.CommShift ℤ :=
    (inferInstance : (Stacks.Duality.quasiCoherentSupported _ Z).ι.CommShift ℤ)
  (inferInstance : (i ⋙ representedDerivedAssociatedModule B S hS T).CommShift ℤ)

/-- The restriction of `ε^*` to `D_{QCoh,Z}(𝒪_T)` is triangulated, as `ε^*` and the inclusion
are. -/
instance isTriangulated_ιCompRepresentedDerivedAssociatedModule :
    ((Stacks.Duality.quasiCoherentSupported ((BigFppfOver.toScheme B S hS).obj T) Z).ι ⋙
      representedDerivedAssociatedModule B S hS T).IsTriangulated :=
  let i : Stacks.Duality.QuasiCoherentSupportedDerivedCategory _ Z ⥤
      DerivedCategory ((BigFppfOver.toScheme B S hS).obj T).Modules :=
    (Stacks.Duality.quasiCoherentSupported _ Z).ι
  let : i.CommShift ℤ :=
    (inferInstance : (Stacks.Duality.quasiCoherentSupported _ Z).ι.CommShift ℤ)
  have : i.IsTriangulated :=
    (inferInstance : (Stacks.Duality.quasiCoherentSupported _ Z).ι.IsTriangulated)
  (inferInstance : (i ⋙ representedDerivedAssociatedModule B S hS T).IsTriangulated)

/-- The functor of `quasiCoherentSupportedEquivalence` commutes with the shifts: its composite with
the fully faithful inclusion `D_{qc,Z'}(h_T) ⥤ D(𝒪_{h_T})` is `ε^*`, which does. -/
noncomputable instance instCommShiftQuasiCoherentSupportedEquivalenceFunctor :
    (quasiCoherentSupportedEquivalence T Z).functor.CommShift ℤ :=
  .ofComp (quasiCoherentSupportedEquivalenceFunctorCompιIso T Z) ℤ

/-- The identification of the functor of `quasiCoherentSupportedEquivalence` with `ε^*` on
underlying objects is compatible with the shifts. -/
instance commShift_quasiCoherentSupportedEquivalenceFunctorCompιIso_hom :
    NatTrans.CommShift (quasiCoherentSupportedEquivalenceFunctorCompιIso T Z).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ ℤ

/-- The inverse of `quasiCoherentSupportedEquivalence` commutes with the shifts, by adjunction from
its functor. -/
noncomputable instance instCommShiftQuasiCoherentSupportedEquivalenceInverse :
    (quasiCoherentSupportedEquivalence T Z).inverse.CommShift ℤ :=
  (quasiCoherentSupportedEquivalence T Z).commShiftInverse ℤ

/-- The unit and the counit of `quasiCoherentSupportedEquivalence` commute with the shifts. -/
instance commShift_quasiCoherentSupportedEquivalence :
    (quasiCoherentSupportedEquivalence T Z).CommShift ℤ :=
  (quasiCoherentSupportedEquivalence T Z).commShift_of_functor ℤ

/-- **`D_{QCoh,Z}(𝒪_T) ≌ D_{qc,Z'}(h_T)` is an equivalence of triangulated categories**: a triangle
of `D_{QCoh,Z}(𝒪_T)` is distinguished if and only if its image is.  On underlying objects the
functor is `ε^*`, which is triangulated (AxiomMath's
`isTriangulated_representedDerivedAssociatedModule`). -/
instance isTriangulated_quasiCoherentSupportedEquivalence :
    (quasiCoherentSupportedEquivalence T Z).IsTriangulated :=
  .mk' _ <| (Functor.isTriangulated_iff_comp_right
    (quasiCoherentSupportedEquivalenceFunctorCompιIso T Z)).2 inferInstance

/-! ### Generators -/

/-- **A generator corresponds to a generator**: the shifts of an object `G` of
`D_{QCoh,Z}(𝒪_T)` detect zero objects if and only if the shifts of its image in `D_{qc,Z'}(h_T)`
do.  These are the generators of [GL26, Example 2.2] for schemes and for algebraic spaces. -/
theorem isZeroDetecting_quasiCoherentSupportedEquivalence_functor_obj_iff
    (G : Stacks.Duality.QuasiCoherentSupportedDerivedCategory
      ((BigFppfOver.toScheme B S hS).obj T) Z) :
    IsZeroDetecting ((quasiCoherentSupportedEquivalence T Z).functor.obj G) ↔ IsZeroDetecting G :=
  isZeroDetecting_functor_obj_iff (quasiCoherentSupportedEquivalence T Z) G

/-- **A classical generator corresponds to a classical generator**: the thick envelope of an object
`G` of `D_{QCoh,Z}(𝒪_T)` is the subcategory of compact objects if and only if the thick envelope of
its image in `D_{qc,Z'}(h_T)` is.  These are the classical generators of [GL26, Example 2.2]. -/
theorem triangEnvelope_quasiCoherentSupportedEquivalence_functor_obj_eq_isCompactObject_iff
    (G : Stacks.Duality.QuasiCoherentSupportedDerivedCategory
      ((BigFppfOver.toScheme B S hS).obj T) Z) :
    (ObjectProperty.singleton
        ((quasiCoherentSupportedEquivalence T Z).functor.obj G)).triangEnvelope =
          IsCompactObject.{u}
            (C := DqcZ (representedSpace T) (schemePointsHomeomorph B S hS T ⁻¹' Z)) ↔
      (ObjectProperty.singleton G).triangEnvelope =
        IsCompactObject.{u} (C := Stacks.Duality.QuasiCoherentSupportedDerivedCategory
          ((BigFppfOver.toScheme B S hS).obj T) Z) :=
  (quasiCoherentSupportedEquivalence
    T Z).triangEnvelope_singleton_functor_obj_eq_isCompactObject_iff G

end FourierMukai.AlgebraicSpace

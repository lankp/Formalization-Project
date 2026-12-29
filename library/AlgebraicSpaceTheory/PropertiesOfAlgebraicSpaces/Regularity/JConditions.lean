/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus
public import SchemeTheory.MorphismsOfSchemes.SingularLocus.JTwoStandardClasses

/-!
# The conditions J-0, J-1 and J-2 for algebraic spaces

These conditions ask that the regular locus of an algebraic space `X` contains a nonempty open
subset, that it is open, and that the regular locus of every scheme locally of finite presentation
over `X` is open.  The definitions are in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Regularity/RegularLocus/Defs.lean`.

## Main results

* `DCAG.AlgebraicSpace.isJ2_yonedaSpace`: the algebraic space represented by a J-2 scheme is
  J-2.
* `DCAG.AlgebraicSpace.isJ0_fieldSpace`, `DCAG.AlgebraicSpace.isJ1_fieldSpace`,
  `DCAG.AlgebraicSpace.isJ2_fieldSpace`: the spectrum of a field satisfies the three
  conditions.

## References

* [Lan26g, Definition 3.4]
* [Stacks Project, Tag 07R3](https://stacks.math.columbia.edu/tag/07R3)
* [Stacks Project, Tag 07R5](https://stacks.math.columbia.edu/tag/07R5)
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace


attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An algebraic space which is J-1 and regular at some point is J-0. -/
theorem IsJ1.isJ0 {X : AlgebraicSpaces B S hS} (h : IsJ1 X) (hne : (regularLocus X).Nonempty) :
    IsJ0 X :=
  ⟨_, h, hne, subset_rfl⟩

/-- The regular locus of the algebraic space represented by a scheme is open if and only if that of
the scheme is. -/
theorem isOpen_regularLocus_yonedaSpace_iff_scheme (T : BigFppfOver B S hS) :
    IsOpen (regularLocus (AlgebraicGeometry.yonedaSpace B S hS T)) ↔
      IsOpen (AlgebraicGeometry.regularLocus ((BigFppfOver.toScheme B S hS).obj T)) := by
  rw [← (schemePointsHomeomorph B S hS T).isOpen_preimage]
  exact Eq.to_iff (congrArg IsOpen (Set.ext fun q ↦ mem_regularLocus_yonedaSpace_iff T q))

/-- The algebraic space represented by a J-2 scheme ([Stacks, Tag 07R3]) is J-2. -/
theorem isJ2_yonedaSpace (T : BigFppfOver B S hS)
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (h : Scheme.IsJ2 ((BigFppfOver.toScheme B S hS).obj T)) :
    IsJ2 (AlgebraicGeometry.yonedaSpace B S hS T) := by
  intro T' f hf
  obtain ⟨g, hg⟩ := yoneda.map_surjective f.hom
  have : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g) :=
    hf T' T (𝟙 _) (𝟙 _) g
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_of_isIso B S hS _))
      ((isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_of_isIso B S hS _))
      ((Category.comp_id _).trans (hg.trans (Category.id_comp _).symm))
  exact (isOpen_regularLocus_yonedaSpace_iff_scheme T').2
    (h.isOpen_regularLocus ((BigFppfOver.toScheme B S hS).map g))

section Field

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The spectrum of a field is J-2 ([Stacks, Tag 07R5]). -/
theorem isJ2_fieldSpace : IsJ2 (fieldSpace hS hk σ) :=
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of k)))
  have : IsIso (Iso.refl (Spec (.of k))).hom := Iso.isIso_hom _
  isJ2_yonedaSpace _
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k (Iso.refl (Spec (.of k))).hom)

/-- The spectrum of a field is J-1. -/
theorem isJ1_fieldSpace : IsJ1 (fieldSpace hS hk σ) :=
  isJ2_fieldSpace hk σ _ (𝟙 _) (isLocallyOfFinitePresentation_of_isEtale B S hS
    (isEtale_of_isIso B S hS _))

/-- The spectrum of a field is J-0. -/
theorem isJ0_fieldSpace : IsJ0 (fieldSpace hS hk σ) :=
  have h : IsRegular (Spec (.of k)) := fun _ ↦ ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    IsRegularRing.of_ringEquiv (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm⟩
  (isJ1_fieldSpace hk σ).isJ0 ⟨(schemePointsHomeomorph B S hS _).symm
    (IsLocalRing.closedPoint k : Spec (.of k)),
      (mem_regularLocus_yonedaSpace_iff _ _).2 (((isRegular_iff_regular_stalks _).1 h).2 _)⟩

end Field

end DCAG.AlgebraicSpace

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransform.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# Strict transforms of modules and of spaces over an algebraic space

Let `f : X ⟶ A` and `b : A' ⟶ A` be morphisms of algebraic spaces and `E` a subspace of `A'`. The
*strict transform* of an `𝒪_X`-module `F` is the quotient of its inverse image on `X ×_A A'` by the
sections supported on the inverse image of `E`. The *strict transform* of `X` is the closed subspace
of `X ×_A A'` given by the ideal of the functions supported there. For the blowup `b` of `A` in a
closed subspace and its exceptional divisor `E` these are the notions of Stacks 0862.

## Main definitions

* `AlgebraicGeometry.Space.strictTransformPullback` is `X ×_A A'`, with projections
  `AlgebraicGeometry.Space.strictTransformPullbackToSource` and
  `AlgebraicGeometry.Space.strictTransformPullbackToBlowUp`.
* `AlgebraicGeometry.Space.exceptionalPreimageSet` is the set of points of `X ×_A A'` over `E`.
* `AlgebraicGeometry.Space.strictTransformSheaf` is the strict transform of a module.
* `AlgebraicGeometry.Space.strictTransform` is the strict transform of `X`.

## Main results

* `AlgebraicGeometry.Space.range_pointsMap_preimage_ι`: the points of the inverse image of a
  subspace are the preimage of its points.
* `AlgebraicGeometry.Space.strictTransformSubfunctor_eq_of_definingIdealSheaf_eq`: a closed subspace
  whose defining ideal sheaf consists of the functions supported on the inverse image of `E` is the
  strict transform.
* `AlgebraicGeometry.Space.strictTransform_exists_of_cartesian`: such a closed subspace exists if
  this ideal sheaf is cartesian on affine charts.

## Implementation notes

The base space is written `A` and the blowup `A'`, since `B` is the big fppf site. The strict
transform of `X` is defined as an intersection of closed subspaces, since a closed subspace with a
given ideal sheaf exists only if the ideal sheaf is quasi-coherent.

## References

* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The points of a preimage subfunctor -/

section Points

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The points of the inverse image `f⁻¹(Z)` of a subfunctor are the preimage of the points of
`Z`. -/
theorem range_pointsMap_preimage_ι (f : G ⟶ F) (Z : Subfunctor F) :
    Set.range (pointsMap B S hS (Z.preimage f).toFunctor (Z.preimage f).ι) =
      pointsMap B S hS G f ⁻¹' Set.range (pointsMap B S hS Z.toFunctor Z.ι) := by
  have h := preimage_image_pointsMap_of_isPullback B S hS
    (Subfunctor.isPullback_preimage f Z) Set.univ
  simpa [Set.image_univ] using h.symm

end Points

/-! ### The base change and the inverse image of the exceptional divisor -/

section Ambient

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The fibre product `X ×_A A'`, in which the strict transforms lie. -/
noncomputable abbrev strictTransformPullback : AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS f b

/-- The projection `X ×_A A' ⟶ X`. -/
noncomputable abbrev strictTransformPullbackToSource :
    strictTransformPullback B S hS f b ⟶ X :=
  ObjectProperty.homMk (pullback.fst f.hom b.hom)

/-- The projection `X ×_A A' ⟶ A'`. -/
noncomputable abbrev strictTransformPullbackToBlowUp :
    strictTransformPullback B S hS f b ⟶ A' :=
  ObjectProperty.homMk (pullback.snd f.hom b.hom)

/-- The inverse image in `X ×_A A'` of a subspace `E` of `A'`. -/
noncomputable abbrev exceptionalPreimage (E : Subfunctor A'.1) :
    Subfunctor (strictTransformPullback B S hS f b).1 :=
  E.preimage (strictTransformPullbackToBlowUp B S hS f b).hom

/-- The set of points of the inverse image of `E` in `X ×_A A'`. -/
noncomputable abbrev exceptionalPreimageSet (E : Subfunctor A'.1) :
    Set (points B S hS (strictTransformPullback B S hS f b).1) :=
  Set.range (pointsMap B S hS (exceptionalPreimage B S hS f b E).toFunctor
    (exceptionalPreimage B S hS f b E).ι)

/-- The set `exceptionalPreimageSet` is the preimage of the points of `E`. -/
theorem exceptionalPreimageSet_eq_preimage (E : Subfunctor A'.1) :
    exceptionalPreimageSet B S hS f b E =
      pointsMap B S hS (strictTransformPullback B S hS f b).1
          (strictTransformPullbackToBlowUp B S hS f b).hom ⁻¹'
        Set.range (pointsMap B S hS E.toFunctor E.ι) :=
  range_pointsMap_preimage_ι B S hS _ E

/-- The inverse image in `X ×_A A'` of a closed subspace `E ⊆ A'` is a closed subspace. -/
theorem exceptionalPreimage_isClosedSubspace (E : Subfunctor A'.1)
    (hE : IsClosedSubspace B S hS E) :
    IsClosedSubspace B S hS (exceptionalPreimage B S hS f b E) :=
  isClosedSubspace_preimage B S hS _ E A'.2 (strictTransformPullback B S hS f b).2 hE

end Ambient

/-! ### The strict transform of a module -/

section ModuleTransform

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The *strict transform* of an `𝒪_X`-module `F` with respect to `b : A' ⟶ A` and `E ⊆ A'`: the
quotient of the inverse image of `F` on `X ×_A A'` by the sections supported on the inverse image of
`E`. -/
@[stacks 0862 "strict transform of a module"]
noncomputable def strictTransformSheaf (E : Subfunctor A'.1)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    Modules.{u, u} B S hS (strictTransformPullback B S hS f b).1
      (strictTransformPullback B S hS f b).2 :=
  cokernel (supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
    (strictTransformPullback B S hS f b).2 (exceptionalPreimageSet B S hS f b E)
    ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F)).ι

end ModuleTransform

/-! ### The strict transform of an algebraic space -/

section SpaceTransform

variable {A X A' : AlgebraicSpaces B S hS} (f : X ⟶ A) (b : A' ⟶ A)

/-- The ideal sheaf on `X ×_A A'` of the functions supported on the inverse image of `E`. -/
noncomputable abbrev strictTransformIdealSubmodule (E : Subfunctor A'.1) :
    (SheafOfModules.unit
      (structureRingSheaf B S hS (strictTransformPullback B S hS f b))).Submodule :=
  supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
    (strictTransformPullback B S hS f b).2 (exceptionalPreimageSet B S hS f b E)
    (SheafOfModules.unit (structureRingSheaf B S hS (strictTransformPullback B S hS f b)))

/-- The intersection of the closed subspaces of `X ×_A A'` whose defining ideal at every affine
étale chart consists of functions supported on the inverse image of `E`. -/
noncomputable def strictTransformSubfunctor (E : Subfunctor A'.1) :
    Subfunctor (strictTransformPullback B S hS f b).1 :=
  sInf {Z | ∃ hZ : IsClosedSubspace B S hS Z,
    ∀ U : SmallEtale B S hS (strictTransformPullback B S hS f b).1,
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) →
      definingIdealAt B S hS (strictTransformPullback B S hS f b) ⟨Z, hZ⟩ (op U) ≤
        (strictTransformIdealSubmodule B S hS f b E).toSubmodule.obj (op U)}

/-- The subfunctor `strictTransformSubfunctor` is a closed subspace of `X ×_A A'`. -/
theorem strictTransformSubfunctor_isClosedSubspace (E : Subfunctor A'.1) :
    IsClosedSubspace B S hS (strictTransformSubfunctor B S hS f b E) :=
  isClosedSubspace_sInf B S hS (strictTransformPullback B S hS f b).2 _
    fun _ hZ ↦ hZ.elim fun h _ ↦ h

/-- The *strict transform* of an algebraic space `f : X ⟶ A` with respect to `b : A' ⟶ A` and
`E ⊆ A'`: the closed subspace of `X ×_A A'` given by the functions supported on the inverse image of
`E`. -/
@[stacks 0862 "strict transform of a space"]
noncomputable def strictTransform (E : Subfunctor A'.1) :
    ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1 :=
  ⟨strictTransformSubfunctor B S hS f b E,
    strictTransformSubfunctor_isClosedSubspace B S hS f b E⟩

/-- A closed subspace of `X ×_A A'` whose defining ideal sheaf consists of the functions supported
on the inverse image of `E` is the strict transform of `X`. -/
theorem strictTransformSubfunctor_eq_of_definingIdealSheaf_eq (E : Subfunctor A'.1)
    (Z₀ : ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1)
    (hZ₀ : definingIdealSheaf B S hS (strictTransformPullback B S hS f b) Z₀ =
      strictTransformIdealSubmodule B S hS f b E) :
    strictTransformSubfunctor B S hS f b E = Z₀.1 := by
  refine le_antisymm (sInf_le ⟨Z₀.2, fun U _ ↦ ?_⟩) (le_sInf ?_)
  · rw [← hZ₀]
    exact le_rfl
  · rintro Z ⟨hZ, hZle⟩
    refine le_of_forall_definingIdealAt_le B S hS _ Z₀ ⟨Z, hZ⟩ fun U hU ↦ ?_
    rw [← hZ₀] at hZle
    exact hZle U hU

/-- If the ideal sheaf of the functions supported on the inverse image of `E` is cartesian on affine
charts, it is the defining ideal sheaf of a closed subspace of `X ×_A A'`. -/
theorem strictTransform_exists_of_cartesian (E : Subfunctor A'.1)
    (h : IsCartesianOnAffineCharts
      (strictTransformIdealSubmodule B S hS f b E).toSheafOfModules) :
    ∃ Z : ClosedSubspaces B S hS (strictTransformPullback B S hS f b).1,
      definingIdealSheaf B S hS (strictTransformPullback B S hS f b) Z =
        strictTransformIdealSubmodule B S hS f b E :=
  exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts B S hS
    (strictTransformPullback B S hS f b) _ h

end SpaceTransform

end AlgebraicGeometry.Space

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint

/-!
# Quasi-finite morphisms of schemes

A morphism of schemes is quasi-finite at a point when it is of finite type there and its stalk
map is quasi-finite. It is locally quasi-finite when this holds at every point, and quasi-finite
when it is moreover quasi-compact.

## Main definitions

* `AlgebraicGeometry.quasiFiniteAt` expresses that a morphism is quasi-finite at a point.
* `AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.LocallyQuasiFinite` together
  express local quasi-finiteness.
* Adding `AlgebraicGeometry.QuasiCompact` expresses quasi-finiteness.

## Main results

* `AlgebraicGeometry.quasiFiniteAt_iff_exists_affineOpens` identifies `quasiFiniteAt` with
  the affine-neighbourhood formulation in the source.
* `AlgebraicGeometry.forall_quasiFiniteAt_iff` identifies local quasi-finiteness with
  quasi-finiteness at every point.

## Implementation notes

Mathlib's ring-theoretic and scheme-theoretic quasi-finiteness predicates omit the finite-type
condition. Thus quasi-finiteness at a point is the conjunction of
`AlgebraicGeometry.finiteTypeAt` and `Scheme.Hom.QuasiFiniteAt`. Similarly, local
quasi-finiteness is represented by the two typeclasses `LocallyOfFiniteType` and
`LocallyQuasiFinite`. A quasi-finite morphism has in addition the `QuasiCompact` typeclass. The
last characterization explicitly uses
`AlgebraicGeometry.locallyQuasiFinite_iff_isDiscrete_preimage_singleton` to identify
`LocallyQuasiFinite`, under the local finite-type condition, with discreteness of every
set-theoretic fiber.

The statement that a morphism is quasi-finite exactly when it is locally quasi-finite and
quasi-compact is stated with quasi-finiteness as finite type plus discreteness of every fiber and
local quasi-finiteness as `quasiFiniteAt` at every point. It follows from the two
characterizations above together with a reassociation of the conjunction.

## References

* [EGA II, Definition 6.2.3]
* [Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
* [Stacks Project, Tag 01TJ](https://stacks.math.columbia.edu/tag/01TJ)
* [Stacks Project, Tag 01TK](https://stacks.math.columbia.edu/tag/01TK)
-/

@[expose] public section

open CategoryTheory hiding IsDiscrete

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes is quasi-finite at `x` if it is of finite type at `x` and its
stalk map at `x` is quasi-finite. -/
@[stacks 01TD "part (1)"]
public abbrev quasiFiniteAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  AlgebraicGeometry.finiteTypeAt f x ∧ f.QuasiFiniteAt x

/-- Quasi-finiteness at a point is equivalently witnessed on compatible affine
neighbourhoods by a finite-type ring map which is quasi-finite at the corresponding
prime. -/
@[stacks 01TD "part (1), affine-neighbourhood characterization"]
public theorem quasiFiniteAt_iff_exists_affineOpens
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    quasiFiniteAt f x ↔
      ∃ (U : S.affineOpens) (V : X.affineOpens) (hxV : x ∈ V.1)
        (hVU : V.1 ≤ f ⁻¹ᵁ U.1),
        (f.appLE U V hVU).hom.FiniteType ∧
          (f.appLE U V hVU).hom.QuasiFiniteAt
            (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  constructor
  · rintro ⟨⟨U, V, hxV, hVU, hft⟩, hqf⟩
    exact ⟨U, V, hxV, hVU, hft, hqf.quasiFiniteAt V.2 U.2 hVU hxV⟩
  · rintro ⟨U, V, hxV, hVU, hft, hqf⟩
    refine ⟨⟨U, V, hxV, hVU, hft⟩, ?_⟩
    let _ := (f.appLE U V hVU).hom.toAlgebra
    let p := (U.2.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
    let q := (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal
    have : q.LiesOver p :=
      ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V.1 V.2 hVU hxV).1).symm⟩
    let _ := Localization.AtPrime.algebraOfLiesOver p q
    let _ := hqf
    exact (RingHom.QuasiFinite.respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U.1 U.2 V.1 V.2 hVU hxV)).mpr
      (RingHom.quasiFinite_algebraMap.mpr (Algebra.QuasiFinite.of_restrictScalars
        Γ(S, U.1) (Localization.AtPrime p) (Localization.AtPrime q)))

add_to_stacks 01TD "the local finite-type condition in parts (2) and (3)"
  AlgebraicGeometry.LocallyOfFiniteType

add_to_stacks 01TD "the fiber-isolation condition in parts (2) and (3)"
  AlgebraicGeometry.LocallyQuasiFinite

add_to_stacks 01TD "the quasi-compact condition in part (3)"
  AlgebraicGeometry.QuasiCompact

/-- Finite type at a point, unfolded to its affine-neighbourhood form. -/
private lemma finiteTypeAt_iff_exists_affineOpens
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    AlgebraicGeometry.finiteTypeAt f x ↔
      ∃ (U : S.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1)
        (hVU : V.1 ≤ f ⁻¹ᵁ U.1),
        (f.appLE U V hVU).hom.FiniteType := by
  simp only [AlgebraicGeometry.finiteTypeAt]

/-- Finite type ring maps are stable under composition with a principal localization of the
source. -/
private lemma finiteType_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource @RingHom.FiniteType :=
  (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.finiteType_holdsForLocalizationAway).left

/-- A morphism is quasi-finite at every point exactly when it is locally of finite type
and locally quasi-finite. -/
@[stacks 01TD "part (2), pointwise characterization"]
public theorem forall_quasiFiniteAt_iff {X S : Scheme.{u}} (f : X ⟶ S) :
    (∀ x, quasiFiniteAt f x) ↔
      (AlgebraicGeometry.LocallyOfFiniteType f ∧
        AlgebraicGeometry.LocallyQuasiFinite f) := by
  constructor
  · intro h
    have hft : LocallyOfFiniteType f :=
      (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
        finiteType_stableUnderCompositionWithLocalizationAwaySource).mpr
        (fun x ↦ (finiteTypeAt_iff_exists_affineOpens f x).mp (h x).1)
    refine ⟨hft, locallyQuasiFinite_iff_isDiscrete_preimage_singleton.mpr ?_⟩
    intro y
    rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, (rfl : f x = y)⟩
    change IsOpen ({⟨x, by simp⟩} : Set (f ⁻¹' {f x}))
    simpa only [Set.image_singleton, Scheme.Hom.asFiber, Homeomorph.apply_symm_apply]
      using (f.fiberHomeo (f x)).isOpen_image.mpr
        (Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp (h x).2)
  · rintro ⟨hft, hqf⟩ x
    exact ⟨finiteTypeAt_of_locallyOfFiniteType f x, f.quasiFiniteAt x⟩

end AlgebraicGeometry

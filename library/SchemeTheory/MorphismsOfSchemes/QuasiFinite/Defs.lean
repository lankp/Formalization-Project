/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint

/-!
# Quasi-finite morphisms of schemes

A morphism of schemes is quasi-finite at a point if it is of finite type at the point and the stalk
map is quasi-finite. A morphism is locally quasi-finite if it has Mathlib's properties
`AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.LocallyQuasiFinite`, and quasi-finite
if it is in addition quasi-compact.

## Main definitions

* `AlgebraicGeometry.quasiFiniteAt`: a morphism is quasi-finite at a point.

## Main results

* `AlgebraicGeometry.quasiFiniteAt_iff_exists_affineOpens`: the characterization by affine
  neighbourhoods.
* `AlgebraicGeometry.forall_quasiFiniteAt_iff`: a morphism is quasi-finite at every point if and
  only if it is locally quasi-finite.

## References

* [Stacks Project, Tag 01TD](https://stacks.math.columbia.edu/tag/01TD)
-/

@[expose] public section

open CategoryTheory hiding IsDiscrete

universe u

namespace AlgebraicGeometry

/-- **Stacks 01TD, (1).** A morphism of schemes is *quasi-finite at* `x` if it is of finite type at
`x` and its stalk map at `x` is quasi-finite. -/
@[stacks 01TD "part (1)"]
public abbrev quasiFiniteAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  AlgebraicGeometry.finiteTypeAt f x ∧ f.QuasiFiniteAt x

/-- A morphism is quasi-finite at `x` if and only if the ring map of affine open neighbourhoods of
`x` and of its image is of finite type and quasi-finite at the prime of `x`. -/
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

/-- A morphism is of finite type at a point if and only if the ring map of affine open
neighbourhoods is of finite type. -/
private lemma finiteTypeAt_iff_exists_affineOpens
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    AlgebraicGeometry.finiteTypeAt f x ↔
      ∃ (U : S.affineOpens) (V : X.affineOpens) (_ : x ∈ V.1)
        (hVU : V.1 ≤ f ⁻¹ᵁ U.1),
        (f.appLE U V hVU).hom.FiniteType := by
  simp only [AlgebraicGeometry.finiteTypeAt]

/-- Ring maps of finite type remain so if the source is replaced by a ring of which it is a
localization at one element. -/
private lemma finiteType_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource @RingHom.FiniteType :=
  (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
    RingHom.finiteType_holdsForLocalizationAway).left

/-- **Stacks 01TD, (2).** A morphism is quasi-finite at every point if and only if it is locally of
finite type and locally quasi-finite. -/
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

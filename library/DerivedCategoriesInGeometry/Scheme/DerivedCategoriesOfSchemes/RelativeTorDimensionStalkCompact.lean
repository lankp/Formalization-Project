/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeTorDimensionStalkCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorDimensionStalkObject

/-!
# Tor amplitude of the stalks on a compact part of the source

Let `f : X ⟶ S` be a morphism of schemes and `E` an object of `D(𝒪_X)` that locally has finite Tor
dimension over `f⁻¹𝒪_S`, as in the definition of relative perfectness, [Stacks, Tag 0DI0].  Then on
a compact subset of `X` one interval contains the Tor amplitude of all stalks of `E` over `f⁻¹𝒪_S`.

## Main results

* `exists_stalkTorAmplitude_of_locallyHasFiniteTorDimension_of_isCompact` in
  `AlgebraicGeometry.Scheme.Hom`: the bound on a compact subset.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry.Scheme.Hom

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Tor amplitude in `[a, b]` is Tor amplitude in each larger interval. -/
private theorem hasTorAmplitudeCanonical_of_le_of_le {A : Type u} [CommRing A]
    {K : DerivedCategory (ModuleCat.{u} A)} {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b')
    (h : HasTorAmplitudeCanonical A K a b) : HasTorAmplitudeCanonical A K a' b' := by
  obtain ⟨P, hflat, hGE, hLE, e⟩ :=
    (hasTorAmplitudeCanonical_iff_hasFlatRepresentative A K a b).mp h
  let : P.IsStrictlyGE a := hGE
  let : P.IsStrictlyLE b := hLE
  exact (hasTorAmplitudeCanonical_iff_hasFlatRepresentative A K a' b').mpr
    ⟨P, hflat, P.isStrictlyGE_of_ge a' a ha, P.isStrictlyLE_of_le b b' hb, e⟩

/-- The stalks of `f⁻¹𝒪_S` are commutative rings. -/
local instance instCommRingStalkInverseImageBase (y : X) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
      (structureSheafOfRings.{u}
        (RingedSpace.inverseImage S.toRingedSpace f.base)).obj y)) :=
  RingedSpace.commRingStalkStructureSheafOfRings _ _

/-- **One interval contains the Tor amplitude of the stalks on a compact subset.**  If `E` locally
has finite Tor dimension over `f⁻¹𝒪_S` and `W` is a compact subset of `X`, there is an interval
`[a, b]` containing the Tor amplitude over `(f⁻¹𝒪_S)_y` of the stalk of `E` at each `y ∈ W`.  See
also [Stacks, Tag 08CG] and [Stacks, Tag 09U9]. -/
theorem exists_stalkTorAmplitude_of_locallyHasFiniteTorDimension_of_isCompact
    (D : ∀ U : TopologicalSpace.Opens
        (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      RingedSpace.CertifiedDerivedSheafTensoring
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding))
    (hD : IsGenuineRelativeTensorFamily f D)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hE : RingedSpace.LocallyHasFiniteTorDimension
      (RingedSpace.inverseImage S.toRingedSpace f.base) D
      ((derivedScalarRestriction f).obj E))
    (W : Set X) (hW : IsCompact W) :
    ∃ a b : ℤ, ∀ y : X, y ∈ W →
      HasTorAmplitudeCanonical
        (ToType (TopCat.Presheaf.stalk (C := RingCat.{u})
          (structureSheafOfRings.{u}
            (RingedSpace.inverseImage S.toRingedSpace f.base)).obj y))
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
            (structureSheafOfRings.{u}
              (RingedSpace.inverseImage S.toRingedSpace f.base)) y).mapDerivedCategory.obj
          ((derivedScalarRestriction f).obj E)) a b := by
  classical
  obtain ⟨J, U, hUtop, hbound⟩ :=
    (locallyHasFiniteTorDimension_derivedScalarRestriction_iff_exists_cover f D hD E).mp hE
  choose a b hab using hbound
  have hc : W ⊆ ⋃ j, {y : X | y ∈ U j} := by
    intro y _
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (show y ∈ iSup U by rw [hUtop]; trivial)
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun j ↦ {y : X | y ∈ U j})
    (fun j ↦ (U j).isOpen) hc
  obtain ⟨a₀, ha₀⟩ := (t.finite_toSet.image a).bddBelow
  obtain ⟨b₀, hb₀⟩ := (t.finite_toSet.image b).bddAbove
  refine ⟨a₀, b₀, fun y hy ↦ ?_⟩
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hy)
  obtain ⟨hjt, hyj⟩ := Set.mem_iUnion.mp hj
  have hlow : a₀ ≤ a j := ha₀ ⟨j, hjt, rfl⟩
  have hhigh : b j ≤ b₀ := hb₀ ⟨j, hjt, rfl⟩
  exact hasTorAmplitudeCanonical_of_le_of_le hlow hhigh (hab j y hyj)

end AlgebraicGeometry.Scheme.Hom

end

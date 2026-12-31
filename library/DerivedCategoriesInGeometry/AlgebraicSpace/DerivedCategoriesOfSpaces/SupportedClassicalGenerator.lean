/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SupportedClassicalGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived

/-!
# Generators of `D_{QCoh,T}(𝒪_X)` tested in `D(𝒪_X)`

Let `X` be an algebraic space over a scheme `S` and `T ⊆ |X|` a closed subset. An object `G` of
`D_{QCoh,T}(𝒪_X)` generates it if an object `E` of `D_QCoh(𝒪_X)` supported on `T` is zero as soon as
`Hom(G[n], E) = 0` for all `n ∈ ℤ`, the morphisms taken in `D(𝒪_X)` ([Stacks, Tag 0AEC]). Such a `G`
is a weak generator of the full subcategory `D_{QCoh,T}(𝒪_X)`: no nonzero object of the subcategory
is right orthogonal to all shifts of `G` ([Stacks, Tag 09SJ] (3)).

## Main results

* `AlgebraicGeometry.Space.quasicoherentDerivedSupportedOnι`: the composite inclusion
  `D_{QCoh,T}(𝒪_X) ⥤ D_QCoh(𝒪_X) ⥤ D(𝒪_X)`.
* `AlgebraicGeometry.Space.isWeakTriangulatedGenerator_singleton_quasicoherentDerivedSupportedOn`:
  an object that generates in this sense is a weak generator of `D_{QCoh,T}(𝒪_X)`.

## References

* [Stacks Project, Tag 0AEC](https://stacks.math.columbia.edu/tag/0AEC)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
* [Stacks Project, Tag 0GFD](https://stacks.math.columbia.edu/tag/0GFD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The composite inclusion `D_{QCoh,T}(𝒪_X) ⥤ D_QCoh(𝒪_X) ⥤ D(𝒪_X)`. -/
abbrev quasicoherentDerivedSupportedOnι (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) :
    (quasicoherentDerivedSupportedOn X T).FullSubcategory ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2) :=
  (quasicoherentDerivedSupportedOn X T).ι ⋙ ObjectProperty.ι _

/-- **A generator tested in `D(𝒪_X)` is a weak generator of `D_{QCoh,T}(𝒪_X)`.** If an object `E` of
`D_QCoh(𝒪_X)` supported on `T` is zero as soon as `Hom(G[n], E) = 0` for all `n ∈ ℤ`, then `G`, as
an object of `D_{QCoh,T}(𝒪_X)`, is a weak generator of that category. -/
theorem isWeakTriangulatedGenerator_singleton_quasicoherentDerivedSupportedOn
    (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1))
    (G : (quasicoherentDerivedSupportedOn X T).FullSubcategory)
    (hgen : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      CohomologySupportedOn B S hS X.1 X.2 T E.obj →
        (∀ (n : ℤ) (g : G.obj.obj⟦n⟧ ⟶ E.obj), g = 0) → IsZero E.obj) :
    (ObjectProperty.singleton G).IsWeakTriangulatedGenerator := by
  rw [ObjectProperty.isWeakTriangulatedGenerator_iff]
  intro K hK
  let F := quasicoherentDerivedSupportedOnι X T
  have hF : F.FullyFaithful :=
    (quasicoherentDerivedSupportedOn X T).fullyFaithfulι.comp (ObjectProperty.fullyFaithfulι _)
  have hK' : ¬ IsZero K.obj.obj := fun h ↦ hK (by
    rw [IsZero.iff_id_eq_zero]
    exact hF.map_injective (h.eq_of_src _ _))
  have h := mt (hgen K.obj K.property) hK'
  rw [forall_hom_shift_eq_zero_iff] at h
  push Not at h
  obtain ⟨m, g, hg⟩ := h
  refine ⟨G, (ObjectProperty.singleton_iff _ _).2 rfl, m,
    hF.preimage (g ≫ (F.commShiftIso m).inv.app K), fun h0 ↦ hg ?_⟩
  have := congrArg F.map h0
  rw [hF.map_preimage, Functor.map_zero] at this
  rw [← cancel_mono ((F.commShiftIso m).inv.app K), this, zero_comp]

end AlgebraicGeometry.Space

end

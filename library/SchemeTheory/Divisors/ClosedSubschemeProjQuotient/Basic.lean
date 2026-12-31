/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedSubschemeProjQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegreClosedImmersion
public import SchemeTheory.Divisors.HomogeneousQuotient.Basic
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.ProjIdealOfClosedSubscheme

/-!
# A closed subscheme of `Proj` and the quotient by its ideal

Let `𝒮` be a graded ring and `i : Z ⟶ Proj 𝒮` a closed immersion. The homogeneous elements that
vanish on `Z` generate a graded ideal `I`, and the quotient map induces a morphism
`Proj (𝒮 / I) ⟶ Proj 𝒮`. This is the case of the `Proj` of a graded ring of [Stacks, Tag 0801],
which describes a closed subscheme of a relative `Proj` by a graded ideal.

## Main definitions

* `DCAG.ClosedSubschemeProjQuotient.homogeneousIdealOfClosedSubscheme`: the homogeneous ideal of a
  closed subscheme of `Proj 𝒮`
* `DCAG.ClosedSubschemeProjQuotient.projQuotient`: `Proj` of the quotient of `𝒮` by the homogeneous
  ideal of `Z`
* `DCAG.ClosedSubschemeProjQuotient.ambientHom`: the canonical morphism `Proj (𝒮 / I) ⟶ Proj 𝒮`, for
  `I` the homogeneous ideal of `Z`
* `DCAG.ClosedSubschemeProjQuotient.SaturationIdentification`: the closed subscheme `Z` is
  isomorphic over `Proj 𝒮` to `Proj` of the quotient of `𝒮` by its homogeneous ideal

## Main results

* `DCAG.ClosedSubschemeProjQuotient.mapDomain_eq_top`: the morphism induced on `Proj` by the
  quotient map is defined everywhere
* `DCAG.ClosedSubschemeProjQuotient.isClosedImmersion_ambientHom`: `Proj` of the quotient is a
  closed subscheme of `Proj 𝒮`

## References

* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite DirectSum
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.IdealOfClosedSubscheme
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.RingTheory.HomogeneousQuotient

universe u

namespace DCAG.ClosedSubschemeProjQuotient

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] (𝒮 : ℕ → Submodule R S)
  [GradedAlgebra 𝒮]

/-! ### The graded ideal, the quotient, and the morphism to the ambient `Proj` -/

/-- The homogeneous ideal of a closed subscheme of `Proj 𝒮`. -/
@[ega "II 2.9.2", ega "II 3.6.2" "(ii), special case"]
def homogeneousIdealOfClosedSubscheme {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] :
    HomogeneousIdeal 𝒮 :=
  ⟨ProjectiveSpectrum.Proj.idealOfClosedSubscheme 𝒮 i, idealOfClosedSubscheme_isHomogeneous 𝒮 i⟩

/-- `Proj` of the quotient of `𝒮` by the homogeneous ideal of `Z`. -/
abbrev projQuotient {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] : Scheme.{u} :=
  Proj (quotientGrading 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i))

/-! ### The quotient map -/

/-- The quotient map by the homogeneous ideal of `Z` is surjective in all large degrees. -/
theorem eventually_surjective_quotientMk {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮)
    [IsClosedImmersion i] :
    ∀ᶠ d : ℕ in Filter.atTop,
      Function.Surjective
        (GradedRingHom.gradedAddHom (quotientMk 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i)) d) :=
  Filter.Eventually.of_forall 
    (surjective_gradedAddHom_quotientMk 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i))

/-- The morphism induced on `Proj` by the quotient map is defined everywhere. -/
theorem mapDomain_eq_top {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] :
    DCAG.AlgebraicGeometry.ProjShared.mapDomain 𝒮
      (quotientGrading 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i))
      (quotientMk 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i)) = ⊤ :=
  DCAG.AlgebraicGeometry.RelativeProjChain.mapDomain_eq_top_of_eventually_surjective _ _ _
    (eventually_surjective_quotientMk 𝒮 i)

/-- The canonical morphism `Proj (𝒮 / I) ⟶ Proj 𝒮`, for `I` the homogeneous ideal of `Z`. -/
abbrev ambientHom {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] :
    projQuotient 𝒮 i ⟶ Proj 𝒮 :=
  DCAG.AlgebraicGeometry.RelativeProj.mapHomOfTop 𝒮
    (quotientGrading 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i))
    (quotientMk 𝒮 (homogeneousIdealOfClosedSubscheme 𝒮 i)) (mapDomain_eq_top 𝒮 i)

/-- `Proj` of the quotient is a closed subscheme of `Proj 𝒮`. -/
@[ega "II 2.9.2" "(i), special case"]
theorem isClosedImmersion_ambientHom {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] :
    IsClosedImmersion (ambientHom 𝒮 i) :=
  DCAG.AlgebraicGeometry.SegreClosedImmersion.isClosedImmersion_mapHomOfTop _ _ _ _
    (eventually_surjective_quotientMk 𝒮 i)

/-! ### The presentation of a closed subscheme -/

/-- The closed subscheme `Z` is isomorphic over `Proj 𝒮` to `Proj` of the quotient of `𝒮` by its
homogeneous ideal. -/
def SaturationIdentification {Z : Scheme.{u}} (i : Z ⟶ Proj 𝒮) [IsClosedImmersion i] : Prop :=
  ∃ e : Z ≅ projQuotient 𝒮 i, e.hom ≫ ambientHom 𝒮 i = i

end DCAG.ClosedSubschemeProjQuotient

end

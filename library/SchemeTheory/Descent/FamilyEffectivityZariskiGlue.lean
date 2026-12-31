/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityZariskiGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.EffectivityAlongFpqcCovering

/-!
# The canonical descent functor of an fpqc covering of schemes

For an fpqc covering family of a scheme `S`, the functor which assigns to a scheme over `S` its
canonical descent datum is fully faithful.  No quasi-compactness of the family is assumed.

## Main definitions

* `AlgebraicGeometry.idFamily`: the family consisting of the identity of `S`.
* `AlgebraicGeometry.toIdFamilyHom`: every family with target `S` refines it.

## Main results

* `AlgebraicGeometry.DescentData.canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc`: full
  faithfulness.

## Implementation notes

The pullback functor on descent data is locally `implicit_reducible`, so that the components of a
pullback are base changes by definition.

## References

* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

section FullyFaithful

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pullbackFunctor
  CanonicalDatum.datum CanonicalDatum.functor

variable (S : Scheme.{u})

/-- The family consisting of the identity of `S`, indexed by a one-element type in the universe
of the schemes. -/
abbrev idFamily : PreZeroHypercover.{u} S where
  I₀ := PUnit.{u + 1}
  X _ := S
  f _ := 𝟙 S

/-- The canonical descent functor of the family consisting of the identity of `S` is fully
faithful. -/
def canonicalIdFamilyFullyFaithful :
    (canonicalFamilyDescentFunctor (idFamily S).f).functor.FullyFaithful :=
  let h : (Over.pullback (𝟙 S)).FullyFaithful :=
    Functor.FullyFaithful.ofIso (Functor.FullyFaithful.ofFullyFaithful (𝟭 (Over S)))
      Over.pullbackId.symm
  { preimage := fun {_ _} φ ↦ h.preimage (φ.hom ⟨⟩)
    map_preimage := fun {_ _} φ ↦ DescentData.hom_ext fun i ↦ by
      obtain ⟨⟩ := i
      exact h.map_preimage (φ.hom ⟨⟩)
    preimage_map := fun {_ _} g ↦ h.preimage_map g }

variable {S}

/-- A family with target `S` refines the family consisting of the identity of `S`. -/
def toIdFamilyHom (𝒰 : PreZeroHypercover.{u} S) : 𝒰.HomOver (idFamily S) (𝟙 S) where
  s₀ _ := ⟨⟩
  h₀ i := 𝒰.f i
  w₀ _ := by simp

namespace DescentData

/-- The canonical descent functor of an fpqc covering family of schemes is fully faithful. -/
theorem canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) :
    Nonempty (canonicalFamilyDescentFunctor 𝒰.f).functor.FullyFaithful := by
  obtain ⟨hP⟩ := pullbackFunctor_fullyFaithful_of_fpqcRefiningFamily (toIdFamilyHom 𝒰) h𝒰
  exact ⟨Functor.FullyFaithful.ofIso ((canonicalIdFamilyFullyFaithful S).comp hP)
    (canonicalFamilyDescentFunctorPullbackIso (toIdFamilyHom 𝒰))⟩

end DescentData

end FullyFaithful

end AlgebraicGeometry

end

end

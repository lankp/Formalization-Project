/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityZariskiGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.FamilyBaseRestriction
public import Mathlib.AlgebraicGeometry.Gluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descending a scheme over the base along a covering family, and gluing it over the base

Let `𝒰 = {X i ⟶ S}` be a covering family for the fpqc topology. The schemes over `S` then sit
inside the descent data relative to `𝒰` as a full subcategory: a scheme over `S` is determined,
up to unique isomorphism, by its canonical descent datum, and a morphism of canonical descent
data is the canonical datum of exactly one morphism of schemes over `S`. This holds over an
arbitrary base and with no quasi-compactness hypothesis, because the family refines the
one-member family of the identity of `S` and pullback of descent data along a refinement whose
source is an fpqc covering is fully faithful.

The second half of the file is the Zariski side of the same circle of ideas: pieces lying over
the members of an open covering of `S`, with transition morphisms over the double overlaps,
assemble into a single scheme over `S` restricting to the given pieces. This is
`AlgebraicGeometry.Scheme.RelativeGlueData` of Stacks 01LH, presented so that the transition on
triple overlaps is constructed rather than supplied: a transition morphism lies over the base,
so it carries the part of a piece lying over a third member of the covering to the part of the
next piece lying over that same member.

## Main definitions

* `AlgebraicGeometry.pullbackFunctorCanonicalIso`: the natural isomorphism identifying the
  pullback along a refinement of the canonical descent data relative to the coarser family with
  the canonical descent data relative to the refining family.
* `AlgebraicGeometry.idFamily`: the one-member family consisting of the identity of the base.
* `AlgebraicGeometry.toIdFamilyHom`: any family with target `S` as a refinement of that one.

## Main results

* `AlgebraicGeometry.DescentData.canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc`: **the
  canonical-descent-datum functor of a covering family for the fpqc topology is fully
  faithful.**

## Implementation notes

Full faithfulness of the canonical-descent-datum functor is the composite of two full
faithfulnesses, and the natural isomorphism `pullbackFunctorCanonicalIso` is what lets them be
composed: `AlgebraicGeometry.pullbackFunctorCanonicalObjIso` identifies the two functors only
object by object, which is enough to compare essential images but not to transport full
faithfulness. Naturality reduces, component by component, to naturality of
`AlgebraicGeometry.pullbackCompObjIso` in the scheme over the base, which is a pair of
projection identities on the fibre products.

The one-member family is indexed by `PUnit` in the universe of the schemes, since a
`AlgebraicGeometry.MorphismOfSchemeFamilies` carries its families indexed there. Its
canonical-descent-datum functor is fully faithful for a formal reason: its single component is
base change along the identity, which `CategoryTheory.Over.pullbackId` identifies with the
identity functor.

The pullback functor on descent data is made `implicit_reducible` locally, so that a component
of a pulled-back datum and its chosen base change are interchangeable in statements; the
identifications `AlgebraicGeometry.MorphismOfSchemeFamilies.pulledBackDatumObjIso` and the
`obj_eq` field of `AlgebraicGeometry.MorphismOfSchemeFamilies.PullbackFunctor` are then
identities.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

section PullbackComp

variable {S : Scheme.{u}}

/-- The identification of `(W ×_S Y) ×_Y X` with `W ×_S X` preserves the projection to `X`. -/
lemma pullbackCompObjIso_hom_left_snd (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjIso W a g b hw).hom.left ≫ pullback.snd W.hom b =
      pullback.snd (pullback.snd W.hom g) a := by
  simpa only [Over.pullback_obj_hom] using Over.w (pullbackCompObjIso W a g b hw).hom

/-- The identification of `(W ×_S Y) ×_Y X` with `W ×_S X` is natural in `W`. -/
lemma pullbackCompObjIso_naturality {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S) (b : X ⟶ S)
    (hw : a ≫ g = b) {W W' : Over S} (k : W ⟶ W') :
    (Over.pullback a).map ((Over.pullback g).map k) ≫ (pullbackCompObjIso W' a g b hw).hom =
      (pullbackCompObjIso W a g b hw).hom ≫ (Over.pullback b).map k := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;>
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, Over.pullback_obj_hom,
      pullback.lift_fst, pullback.lift_snd, pullbackCompObjIso_hom_left_fst,
      reassoc_of% (pullbackCompObjIso_hom_left_fst W a g b hw), pullback.lift_fst_assoc,
      pullbackCompObjIso_hom_left_snd]

end PullbackComp

section CanonicalRefinement

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pullbackFunctor
  CanonicalDatum.datum CanonicalDatum.functor

/-- The component at `i` of the pullback of a morphism of descent data along a morphism of
families is the base change of the component at the corresponding index. -/
lemma pullbackFunctor_map_hom (F : MorphismOfSchemeFamilies.{u})
    {D E : DescentData F.targetFamily.f} (φ : D ⟶ E) (i : F.sourceFamily.I₀) :
    ((pullbackFunctor F).functor.map φ).hom i =
      (Over.pullback (F.familyHom.h₀ i)).map (φ.hom (F.familyHom.s₀ i)) := by
  have h := (pullbackFunctor F).map D E φ i
  simp only [pulledBackDatumObjIso, eqToIso.hom, eqToHom_refl] at h
  exact h.symm

variable {S : Scheme.{u}} {U V : PreZeroHypercover.{u} S}

/-- The component at `i` of the identification of the pullback along a refinement of the
canonical descent datum of `W` with the canonical descent datum of `W`. -/
lemma pullbackFunctorCanonicalObjIso_hom_hom (α : U.HomOver V (𝟙 S)) (W : Over S) (i : U.I₀) :
    ((pullbackFunctorCanonicalObjIso α W).hom).hom i =
      (refinementCanonicalObjIso α W i).hom := by
  simp [pullbackFunctorCanonicalObjIso, pulledBackCanonicalDatumIso,
    DescentData.isoCanonicalDatum, DescentData.toCanonicalDatum]

/-- **The canonical-descent-datum functors are identified along a refinement.** Pulling the
canonical descent datum relative to `𝒱` back along a refinement of `𝒱` by `𝒰` is, naturally in
the scheme over the base, the canonical descent datum relative to `𝒰`. -/
def pullbackFunctorCanonicalIso (α : U.HomOver V (𝟙 S)) :
    (canonicalFamilyDescentFunctor V.f).functor ⋙ (pullbackFunctor (ofRefinement α)).functor ≅
      (canonicalFamilyDescentFunctor U.f).functor :=
  NatIso.ofComponents (pullbackFunctorCanonicalObjIso α) fun {W W'} g ↦
    DescentData.hom_ext fun i ↦ by
      simp only [DescentData.comp_hom, Functor.comp_map,
        pullbackFunctorCanonicalObjIso_hom_hom, pullbackFunctor_map_hom,
        refinementCanonicalObjIso]
      exact pullbackCompObjIso_naturality (α.h₀ i) (V.f (α.s₀ i)) (U.f i)
        ((α.w₀ i).trans (Category.comp_id _)) g

end CanonicalRefinement

section FullyFaithful

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pullbackFunctor
  CanonicalDatum.datum CanonicalDatum.functor

variable (S : Scheme.{u})

/-- The one-member family consisting of the identity of `S`, indexed by `PUnit` in the universe of
the schemes. -/
abbrev idFamily : PreZeroHypercover.{u} S where
  I₀ := PUnit.{u + 1}
  X _ := S
  f _ := 𝟙 S

/-- The canonical descent datum relative to the one-member family of the identity of `S` is a
fully faithful embedding of the schemes over `S`. -/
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

/-- A family of morphisms with target `S` refines the one-member family of the identity
of `S`. -/
def toIdFamilyHom (𝒰 : PreZeroHypercover.{u} S) : 𝒰.HomOver (idFamily S) (𝟙 S) where
  s₀ _ := ⟨⟩
  h₀ i := 𝒰.f i
  w₀ _ := by simp

namespace DescentData

/-- **Fully faithful descent along an fpqc covering family.** If `𝒰` is a covering family for the
fpqc topology over an arbitrary base, the canonical-descent-datum functor from the schemes over the
base to the descent data relative to `𝒰` is fully faithful. -/
theorem canonicalFamilyDescentFunctor_fullyFaithful_of_fpqc {𝒰 : PreZeroHypercover.{u} S}
    (h𝒰 : Presieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fpqcPrecoverage S) :
    Nonempty (canonicalFamilyDescentFunctor 𝒰.f).functor.FullyFaithful := by
  obtain ⟨hP⟩ := pullbackFunctor_fullyFaithful_of_fpqcRefiningFamily (toIdFamilyHom 𝒰) h𝒰
  exact ⟨Functor.FullyFaithful.ofIso ((canonicalIdFamilyFullyFaithful S).comp hP)
    (pullbackFunctorCanonicalIso (toIdFamilyHom 𝒰))⟩

end DescentData

end FullyFaithful

end AlgebraicGeometry

end

end

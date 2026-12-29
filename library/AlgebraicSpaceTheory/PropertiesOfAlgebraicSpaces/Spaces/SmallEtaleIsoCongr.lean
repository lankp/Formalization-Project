/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleIsoCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EquivalenceOfSites

/-!
# The small étale site is invariant under isomorphism of the base presheaf

Let `B` be a big fppf site containing a scheme `S`, and let `e : F ≅ G` be an isomorphism of
presheaves on the big fppf site of `S`.  Composition with `e` carries an étale chart of `F` to
an étale chart of `G` without changing its source, and this is an isomorphism of sites: it is
an equivalence of categories, it matches the two small étale precoverages exactly, and it
commutes on the nose with the projections to the big fppf site of `S`, to `Sch_κ` and with the
structure presheaf of global regular functions.

The point of the statement is that the small étale site of an algebraic space depends only on
the isomorphism class of the presheaf.  In particular, for a *representable* algebraic space
`F ≅ h_T` it identifies the small étale site of `F` with that of `h_T`, which is the first step
in comparing `𝒪_F`-modules with modules on the representing scheme.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.congr` is the equivalence
  `SmallEtale B S hS F ≌ SmallEtale B S hS G` induced by `e : F ≅ G`.

## Main results

* `AlgebraicGeometry.Space.isEtaleChart_comp_iso_iff` and
  `AlgebraicGeometry.Space.isEtaleChart_inverseImage_mapIso`: a scheme chart of `F` is étale
  exactly when its composite with `e` is an étale chart of `G`.
* `AlgebraicGeometry.Space.SmallEtale.congr_functor_coverPreserving` and
  `AlgebraicGeometry.Space.SmallEtale.congr_inverse_coverPreserving`: both directions carry
  small étale coverings to small étale coverings.

## Implementation notes

An étale chart of `F` is a `CategoryTheory.CostructuredArrow yoneda F` cut out by the property
`AlgebraicGeometry.Space.IsEtaleChart`, so the underlying equivalence of scheme charts is
Mathlib's `CategoryTheory.CostructuredArrow.mapIso`, which post-composes the structure morphism
with `e.hom` and leaves its source untouched.  That the étale-chart condition is transported
both ways is `CategoryTheory.MorphismProperty.relative_respectsIso`: the condition is
`CategoryTheory.MorphismProperty.presheaf` of a property, and every such property respects
isomorphisms.  The equivalence of the full subcategories is then
`CategoryTheory.Equivalence.congrFullSubcategory`.

Because the underlying object of a chart is unchanged, both compatibility statements with the
projections hold by `CategoryTheory.Functor.hext` with `rfl` on objects and morphisms, and the
comparison of topologies is correspondingly short: the small étale precoverage is the chosen
étale precoverage of `Sch_κ` restricted along the projection to schemes
(`AlgebraicGeometry.Space.SmallEtale.precoverage_eq_comap`), so matching the two precoverages
is `CategoryTheory.Precoverage.comap_comp` applied to that compatibility.  Cover preservation
in both directions is then read off the generating families with
`CategoryTheory.coverPreserving_of_generators`, which exhibits the equivalence as a dense
subsite and identifies the restricted topology with the induced one — the same route as
`AlgebraicGeometry.Space.smallEtaleEquivalenceOverChart`.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Composing an étale chart with an isomorphism of the target presheaf gives an étale chart,
and conversely: the étale-chart condition is `CategoryTheory.MorphismProperty.presheaf` of a
property, and such a property respects isomorphisms. -/
theorem isEtaleChart_comp_iso_iff {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)
    {V : BigFppfOver B S hS} (φ : yoneda.obj V ⟶ F) :
    IsEtaleChart B S hS G (CostructuredArrow.mk (φ ≫ e.hom)) ↔
      IsEtaleChart B S hS F (CostructuredArrow.mk φ) :=
  MorphismProperty.cancel_right_of_respectsIso
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)))
    φ e.hom

/-- The étale charts of `F` are exactly the scheme charts of `F` whose composite with `e` is an
étale chart of `G`. -/
theorem isEtaleChart_inverseImage_mapIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    (IsEtaleChart B S hS G).inverseImage (CostructuredArrow.mapIso e).functor =
      IsEtaleChart B S hS F := by
  funext X
  exact propext (isEtaleChart_comp_iso_iff B S hS e X.hom)

namespace SmallEtale

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G)

/-- An isomorphism `e : F ≅ G` of presheaves on the big fppf site of `S` induces an equivalence
of small étale sites, by composing the structure morphism of a chart with `e`. -/
def congr : SmallEtale B S hS F ≌ SmallEtale B S hS G :=
  Equivalence.congrFullSubcategory (CostructuredArrow.mapIso e)
    (isEtaleChart_inverseImage_mapIso B S hS e)

/-- The equivalence of small étale sites is cover preserving: a covering family of charts of
`F` is carried to one of `G`, because the two precoverages are generated by the same families
of schemes. -/
theorem congr_functor_coverPreserving :
    CoverPreserving (topology B S hS F) (topology B S hS G) (congr B S hS e).functor :=
  coverPreserving_toGrothendieck_of_isCovering _ (precoverage B S hS F) (precoverage B S hS G)
    (IsCovering B S hS F) (IsCovering B S hS G) (fun _ _ => mem_precoverage_iff B S hS F)
    (fun _ _ => mem_precoverage_iff B S hS G) (fun _ _ h => h)

/-- The inverse equivalence of small étale sites is cover preserving, by the same argument. -/
theorem congr_inverse_coverPreserving :
    CoverPreserving (topology B S hS G) (topology B S hS F) (congr B S hS e).inverse :=
  coverPreserving_toGrothendieck_of_isCovering _ (precoverage B S hS G) (precoverage B S hS F)
    (IsCovering B S hS G) (IsCovering B S hS F) (fun _ _ => mem_precoverage_iff B S hS G)
    (fun _ _ => mem_precoverage_iff B S hS F) (fun _ _ h => h)

/-- The equivalence of small étale sites is an isomorphism of sites. -/
private theorem congr_isIsoOfSites :
    (congr B S hS e).IsIsoOfSites (topology B S hS F) (topology B S hS G) :=
  ⟨congr_functor_coverPreserving B S hS e, congr_inverse_coverPreserving B S hS e⟩

/-- The equivalence of small étale sites is continuous, so restriction of sheaves along it is
defined. -/
theorem congr_functor_isContinuous :
    (congr B S hS e).functor.IsContinuous (topology B S hS F) (topology B S hS G) :=
  (congr_isIsoOfSites B S hS e).functor_isContinuous

end SmallEtale

end AlgebraicGeometry.Space

end

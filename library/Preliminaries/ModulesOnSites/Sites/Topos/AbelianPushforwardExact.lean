/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/AbelianPushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.Topos.AbelianInverseImageExact
import Preliminaries.Tags.StacksAttribute

/-!
# Exactness of the direct image on abelian sheaves

Let `f : Sh(C) ⟶ Sh(D)` be a morphism of topoi. The direct image of abelian sheaves is always
left exact, being a right adjoint; Stacks 04DB says that it is *exact* as soon as one of four
conditions holds, each of which says that the direct image is in some way compatible with
colimits:

1. `f_*` transforms surjections of sheaves of sets into surjections,
2. `f_*` transforms surjections of abelian sheaves into surjections,
3. `f_*` commutes with coequalizers of sheaves of sets,
4. `f_*` commutes with pushouts of sheaves of sets.

A surjection of sheaves is an epimorphism, so (1) and (2) are preservation of epimorphisms by
the direct image on sheaves of sets and on abelian sheaves respectively, and (3) and (4) are
preservation of colimits of shape `WalkingParallelPair` and of shape `WalkingSpan`.

## Main definitions

* `DCAG.Topos.AbelianPushforward.abelianPushforward`: the direct image of ordinary abelian
  sheaves along a morphism of topoi, obtained by internalizing the group operations, pushing
  them forward, and reading them off on sections again — the construction of
  `CategoryTheory.Sites.abelianInverseImage` with the inverse image replaced by the direct
  image.
* `DCAG.Topos.AbelianPushforward.abelianInverseImageAdjPushforward`: the inverse image of
  abelian sheaves is left adjoint to the direct image.

## Main results

* `CategoryTheory.Functor.preservesEpimorphisms_of_preservesColimitsOfShape_walkingParallelPair`
  and `...walkingSpan`: a functor out of a category in which every epimorphism is regular which
  commutes with coequalizers preserves epimorphisms, and so does any functor commuting with
  pushouts. These are the reductions of alternatives (3) and (4) to alternative (1).

## Implementation notes

The identification of abelian sheaves with the commutative group objects of the topos of
sheaves of sets, and the functor and adjunction it induces on commutative group objects, are
`CategoryTheory.Sites.AbelianSheaf.equivalence`,
`DCAG.Topos.AbelianInverseImage.commGrpPushforward` and
`DCAG.Topos.AbelianInverseImage.commGrpAdjunction`; nothing of that machinery is repeated
here.
Because the direct image is built in exactly the same shape as the inverse image there, the
underlying-sheaf comparison `abelianPushforward_forgetIso` is again `Iso.refl`, which is what
makes the epimorphism transfer between alternatives (1) and (2) a one-line defeq rather than a
transport along a natural isomorphism.

**Hypotheses.** Left exactness needs nothing: the direct image is a right adjoint. Right
exactness is a statement about colimits, so both categories of abelian sheaves have to be
abelian, which is `HasSheafify` for each of the two topologies; the passage from an
epimorphism of abelian sheaves to an epimorphism of the underlying sheaves of sets needs in
addition `CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective` on the source
topology, and alternative (3) needs sheaves of sets on `C` to have a sheafification, since
that is what makes every epimorphism of sheaves of sets regular. All of these hold in the
setting of the source, where the sites are small categories and the sheaves take values in the
site's own universe; the `UnivLE` forms that discharge the first two at any sheaf universe
dominating the site are `CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` and
`.wEqualsLocallyBijective_addCommGrpCat`. The two sites and their two sheaf universes stay
independent throughout.

**Why epimorphisms and not cokernels.** The passage from "preserves epimorphisms" to "right
exact" is `CategoryTheory.Functor.preservesHomology_of_preservesEpis_and_kernels`: a functor
between abelian categories preserving kernels and epimorphisms preserves homology, hence finite
colimits. Kernels are preserved because the functor is left exact.

## References

* [Stacks Project, Tag 04DB](https://stacks.math.columbia.edu/tag/04DB)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Topos.AbelianPushforward

open DCAG.Topos.AbelianInverseImage

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The direct image of ordinary abelian sheaves along a morphism of topoi: internalize the
group operations, apply the geometric direct image, and read the resulting operations off on
sections again. -/
noncomputable def abelianPushforward :
    Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w'} :=
  Sites.AbelianSheaf.internalSheaf J ⋙ commGrpPushforward J f ⋙ Sites.AbelianSheaf.externalSheaf K

/-- The inverse image of abelian sheaves is left adjoint to the direct image: both are the
functors induced on commutative group objects by the geometric adjunction `f⁻¹ ⊣ f_*`, read
through the identification of abelian sheaves with commutative group objects. -/
noncomputable def abelianInverseImageAdjPushforward :
    Sites.abelianInverseImage f ⊣ abelianPushforward J f :=
  ((Sites.AbelianSheaf.equivalence K).toAdjunction.comp (commGrpAdjunction J f)).comp
    (Sites.AbelianSheaf.equivalence J).symm.toAdjunction

/-- The direct image of abelian sheaves preserves all limits, being a right adjoint; in
particular it is left exact. This needs none of the four alternatives of Stacks 04DB. -/
@[sga "4 IV 3.1.2" "special case"]
theorem preservesLimitsOfSize_abelianPushforward :
    PreservesLimitsOfSize.{0, 0} (abelianPushforward J f) :=
  (abelianInverseImageAdjPushforward J f).rightAdjoint_preservesLimits

/-- The direct image of abelian sheaves is left exact, with no hypothesis on the morphism of
topoi, because it is a right adjoint. -/
noncomputable instance abelianPushforward_preservesFiniteLimits :
    PreservesFiniteLimits (abelianPushforward J f) :=
  have := preservesLimitsOfSize_abelianPushforward J f
  inferInstance

/-- The direct image of abelian sheaves is additive, with no hypothesis on the morphism of
topoi, because it is left exact. -/
instance abelianPushforward_additive [HasSheafify J AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w'}] : (abelianPushforward J f).Additive :=
  leftExactFunctor_le_additiveFunctor _ _ (abelianPushforward J f)
    (by rw [leftExactFunctor_iff]; infer_instance)

end DCAG.Topos.AbelianPushforward

end

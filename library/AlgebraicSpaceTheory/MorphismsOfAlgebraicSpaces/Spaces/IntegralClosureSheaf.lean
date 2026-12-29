/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralClosureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The integral closure of the structure sheaf in an algebra on an algebraic space

Let `F` be an algebraic space over `S` and let `A` be a sheaf of commutative `𝒪_F`-algebras on
the small étale site of `F`, in the sense of `AlgebraicGeometry.Space.AlgebraSheaf`.  Stacks
0820 asserts that `A` contains a quasi-coherent `𝒪_F`-subalgebra whose sections over an
*affine* étale chart `U` are the integral closure of `𝒪_F(U)` in `A(U)`.

This file constructs that subalgebra as data.  Its sections over an arbitrary chart are the
*locally integral* sections of `A`, those integral over the structure sheaf on the members of
some étale covering of the chart; the integral sections by themselves do not form a sheaf.
The inclusion into `A` is constructed and shown to be a monomorphism, and the integral
sections over a chart are shown to be sections of the subalgebra.  The two assertions of
Stacks 0820 that this library cannot supply — that over an *affine* chart a locally integral
section is already integral, and quasi-coherence of the subalgebra — are discussed under
Implementation notes; the first is isolated as the hypothesis
`AlgebraicGeometry.Space.AlgebraSheaf.IsIntegralLocalOnAffineCharts` and no statement of the
second is made.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.integralSubfunctor` is the subpresheaf of integral
  sections, and `AlgebraicGeometry.Space.AlgebraSheaf.locallyIntegralSections` is its
  sheafification in the sense of `CategoryTheory.Subfunctor.sheafify`, as a subring of the
  sections of `A` over a chart.
* `AlgebraicGeometry.Space.AlgebraSheaf.integralClosurePresheaf` is the presheaf of locally
  integral sections and `AlgebraicGeometry.Space.AlgebraSheaf.integralClosureSheaf` the
  resulting algebra sheaf, with
  `AlgebraicGeometry.Space.AlgebraSheaf.integralClosureInclusion` its inclusion into `A`.
  These two are the subalgebra named by Stacks 0821 and the inclusion that names it a
  subalgebra, and they carry that tag.
* `AlgebraicGeometry.Space.AlgebraSheaf.IsIntegralLocalOnAffineCharts` is the assertion that
  over an affine étale chart a locally integral section of `A` is integral.

## Implementation notes

**Why the locally integral sections and not the integral ones.**  The integral sections form a
subpresheaf of rings, `integralSubfunctor` together with `integralSections`, but not a
subsheaf.  For a chart `U` which is an infinite disjoint union of affine charts `U n`, a
section whose restriction to `U n` satisfies a monic equation of degree `n` and of no smaller
degree is integral on each member of the covering `{U n}` and is not integral over `𝒪_F(U)`:
there is no single degree in which to write a monic equation over the product ring.  This is
why Stacks 0820 identifies the sections only over *affine* charts, and it is what forces the
sheafification here.  The shape is in any case forced: two subsheaves of `A` whose sections
over the affine charts are the integral closure agree, the affine charts generating the small
étale topology, so the locally integral sections are the only candidate.

**What is missing, and where it lives.**  Two assertions of Stacks 0820 are not proved here.

The first is that over an affine chart a locally integral section is integral, carried as the
hypothesis `IsIntegralLocalOnAffineCharts`.  Discharging it needs the identification
`A(V) = 𝒪_F(V) ⊗_{𝒪_F(U)} A(U)` for a morphism `V ⟶ U` of affine charts, which is what lets
integrality be descended along the faithfully flat ring map `𝒪_F(U) → ∏ 𝒪_F(V i)` of a finite
affine refinement of a covering.  That identification is
`AlgebraicGeometry.Space.IsCartesianOnAffineCharts`, and it is *not* available from
`SheafOfModules.IsQuasicoherentOnSite`: as the implementation notes of
`AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections` record, passing from that
purely local
quasi-coherence predicate to a statement about the sections over one affine chart is Descent,
Proposition 03DX(2), which rests on the vanishing of the higher étale cohomology of a
quasi-coherent module on an affine scheme, Descent, Proposition 03DW.  Neither is available,
which is why `IsCartesianOnAffineCharts` is carried as a hypothesis throughout this part of
the library; the hypothesis here is its counterpart for integrality.

The second is quasi-coherence of the subalgebra.  The source proves it by restricting `A` to
the Zariski site of a chart, forming the integral closure there by Morphisms, Lemma 29.54.1
(Stacks 035F), and identifying the results along étale morphisms of charts by More on
Morphisms, Lemma 37.19.1 (Stacks 081K).  Neither 035F nor 081K is available in this library,
and the first step is again the comparison of Stacks 03DX(2).  No statement of quasi-coherence
is therefore made, and nothing here carries `@[stacks 0820]`: what is constructed is the
subalgebra, and the content of the tag is the two assertions about it.

Stacks 0821 is a different matter, and it is carried here.  That tag introduces no assertion:
it names the subalgebra of Stacks 0820 and fixes the notation `𝒜'` for it, so the construction
is the whole of its content.  Its adjective *quasi-coherent* is one of the two assertions of
0820 and is therefore an unproved property of the object named, not part of what naming it
requires; a consumer that needs quasi-coherence takes it as a hypothesis, as
`StacksFrontier.AlgebraicGeometry.Spaces.NormalizationIn` does.

**The sheaf condition.**  `DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget'` is the
universe-general form of `DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget`: that lemma fixes
the coefficients to `CommRingCat.{u}` for a site whose morphisms live in `Type u`, whereas the
sections of an algebra sheaf live in a universe independent of the schemes.  Only the universe
annotations differ.  Mathlib's `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` does not
apply at all, since it asks the coefficients to have limits of the size of the site.

## References

* [Stacks Project, Tag 0820](https://stacks.math.columbia.edu/tag/0820)
* [Stacks Project, Tag 0821](https://stacks.math.columbia.edu/tag/0821)
* [Stacks Project, Tag 035F](https://stacks.math.columbia.edu/tag/035F)
* [Stacks Project, Tag 081K](https://stacks.math.columbia.edu/tag/081K)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace DCAG.Sites

/-- A presheaf of commutative rings whose underlying presheaf of types is a sheaf is a sheaf,
with the universe of the rings of sections unrelated to the universe of the site.

This is `DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget` with the universe of the
coefficients freed from the universe of the morphisms of the site; the proof is the same.  The
sheaf condition is a limit over each covering sieve, and the forgetful functor to types
reflects that limit: it exists in types by hypothesis, so it is small, and the forgetful
functor preserves it. -/
theorem isSheaf_commRingCat_of_isSheaf_forget' {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ CommRingCat.{m})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{m})) :
    Presheaf.IsSheaf J P := by
  rw [Presheaf.isSheaf_iff_isLimit]
  have h' : Presheaf.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{m}) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 h
  rw [Presheaf.isSheaf_iff_isLimit] at h'
  intro X R hR
  obtain ⟨t⟩ := h' R hR
  let D := R.arrows.diagram.op ⋙ P
  have : HasLimit (D ⋙ CategoryTheory.forget CommRingCat.{m}) := ⟨_, t⟩
  have : Small.{m} (D ⋙ CategoryTheory.forget CommRingCat.{m}).sections :=
    (Types.hasLimit_iff_small_sections _).mp inferInstance
  have : PreservesLimit D (CategoryTheory.forget CommRingCat.{m}) :=
    preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit D)
      (Types.Small.limitConeIsLimit _)
  have : ReflectsLimit D (CategoryTheory.forget CommRingCat.{m}) :=
    reflectsLimit_of_reflectsIsomorphisms D (CategoryTheory.forget CommRingCat.{m})
  exact ⟨isLimitOfReflects (CategoryTheory.forget CommRingCat.{m}) t⟩

end DCAG.Sites

namespace AlgebraicGeometry.Space.AlgebraSheaf

/-! ### The subpresheaf of integral sections -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The sections of an algebra sheaf, as a presheaf of types on the small étale site. -/
abbrev sectionsPresheaf (A : AlgebraSheaf.{u, m} B S hS F hF) :
    (SmallEtale B S hS F)ᵒᵖ ⥤ Type m :=
  A.right.obj ⋙ CategoryTheory.forget CommRingCat.{m}

/-- The sections of an algebra sheaf form a sheaf of types.  The forgetful functor from
commutative rings composes with sheaves, so this is the sheaf condition of the underlying
sheaf of rings read in types. -/
theorem isSheaf_sectionsPresheaf (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Presieve.IsSheaf (SmallEtale.topology B S hS F) A.sectionsPresheaf :=
  (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose (SmallEtale.topology B S hS F)
      (CategoryTheory.forget CommRingCat.{m})).obj A.right).property

end AlgebraicGeometry.Space.AlgebraSheaf

end

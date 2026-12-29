/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescendingTypesOfMorphismsGeneralBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AffineFpqcFamilyEffective
public import SchemeTheory.Descent.DescendingTypesOfMorphisms
public import SchemeTheory.Descent.FamilyEffectivityLargeIndex
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descending types of morphisms over an arbitrary base

Let `P` be a property of morphisms of schemes over a base which is stable under any base change
and preserved by finite disjoint unions, and let `τ` be one of fpqc, fppf, étale, smooth and
syntomic. If every descent datum relative to a surjective morphism of affine schemes which is
flat, flat of finite presentation, étale, smooth or syntomic according to `τ`, and whose member
has `P`, is effective, then every descent datum relative to a `τ`-covering of *any* scheme whose
members have `P` is effective.

This is the general-base half of Stacks 02W3; the base is no longer assumed affine.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_of_affineSingleton` and
  `AlgebraicGeometry.DescentData.isFamilyEffective_of_affineSingleton_of_anyIndex`:
  **Stacks 02W3 over an arbitrary base, for the fppf, étale, smooth and syntomic coverings**,
  for a covering family indexed in the universe of the schemes and in an arbitrary universe.
* `AlgebraicGeometry.DescentData.isFamilyEffective_fpqc_of_affineSingleton` and
  `AlgebraicGeometry.DescentData.isFamilyEffective_fpqc_of_affineSingleton_of_anyIndex`:
  **Stacks 02W3 over an arbitrary base, for the fpqc coverings**, likewise.

## Implementation notes

The reduction to the affine base is the gluing argument of the source, which is already
available in the form the source uses it: the schemes charting the datum over the affine opens
of the base glue, and the glued scheme charts the datum, provided only that the datum restricted
to each affine open of the base is effective. That is
`AlgebraicGeometry.DescentData.nonempty_chart_of_restrictBase_isFamilyEffective`, whose proof
runs through the full faithfulness of Stacks 02W0 for the restriction morphisms and Stacks 01LH
for the gluing. So all that is done here is to supply its hypothesis from the affine-base case
of the tag, which applies because the restriction of a `τ`-covering family to an open of the
base is again a `τ`-covering family of that open and the components of the restricted datum are
base changes of the original ones.

The gluing argument is stated for an fpqc covering family, so for the four topologies other
than fpqc the given covering family has to be recognised as an fpqc covering family: every
covering morphism of the five topologies is flat and locally of finite presentation, so the
family is an fppf covering family, and fppf covering families are fpqc covering families.

Each statement is proved first for a covering family indexed in the universe of the schemes,
which is what the affine-base case is stated for: its refinement step and the pullback functor
of Stacks 02VS both pass through the disjoint union of the family, and a family indexed by a
type that is not `u`-small has no disjoint union in `Scheme.{u}`. The restriction is then removed
by `AlgebraicGeometry.DescentData.isFamilyEffective_of_forall_reindex`, which reduces effectivity
along an fpqc covering family in any index universe to effectivity along its `u`-small covering
subfamilies, so that the source's own convention — a covering indexed by a set — is met. For the
four topologies other than fpqc a subfamily has to be recognised as a `τ`-covering again, which
it is: it is jointly surjective because it is an fpqc covering, and its members are members of
the original family.

## References

* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
* [Stacks Project, Tag 02W3](https://stacks.math.columbia.edu/tag/02W3)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits MorphismOfSchemeFamilies

namespace DescentData

variable {P : MorphismProperty Scheme.{u}}

/-- **Stacks Project, Tag 02W3, for the fpqc coverings.** Let `P` be a property of morphisms of
schemes over a base which is stable under any base change and such that a nonempty finite
disjoint union of morphisms with `P` again has `P`. Suppose that for every surjective flat
morphism of affine schemes, every descent datum relative to it whose member has `P` is
effective. Then every descent datum relative to an fpqc covering of an arbitrary scheme whose
members have `P` is effective. -/
@[stacks 02W3 "for τ = fpqc, over an arbitrary base, for a covering family indexed in the \
universe of the schemes"]
theorem isFamilyEffective_fpqc_of_affineSingleton [P.IsStableUnderBaseChange]
    (hcoprod : ∀ {J : Type u} [Finite J] [Nonempty J] {Y Z : J → Scheme.{u}}
      (g : ∀ j, Y j ⟶ Z j), (∀ j, P (g j)) → P (Limits.Sigma.map g))
    (haffine : ∀ {A T : Scheme.{u}} [IsAffine A] [IsAffine T] (a : A ⟶ T),
      Surjective a → Flat a → ∀ E : DescentDatum a, P (E.obj ()).hom → E.IsEffective)
    {S : Scheme.{u}} (𝒰 : PreZeroHypercover.{u} S)
    (h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData 𝒰.f) (hP : ∀ i, P (D.obj i).hom) :
    D.IsFamilyEffective := by
  refine (nonempty_chart_of_restrictBase_isFamilyEffective h𝒰 D fun U ↦ ?_).elim
    fun C ↦ C.isFamilyEffective
  have : IsAffine U.1.toScheme := U.2
  exact isFamilyEffective_affineBase_fpqc_of_affineSingleton hcoprod haffine
    (PreZeroHypercover.restrictBase 𝒰 U.1)
    (PreZeroHypercover.mem_fpqcPrecoverage_restrictBase 𝒰 U.1 h𝒰) _
    fun i ↦ restrictBase_prop_obj 𝒰 U.1 D i (hP i)

/-- **Stacks Project, Tag 02W3, for the fpqc coverings, with no restriction on the index type of
the covering family.** Let `P` be a property of morphisms of schemes over a base which is stable
under any base change and such that a nonempty finite disjoint union of morphisms with `P` again
has `P`. Suppose that for every surjective flat morphism of affine schemes, every descent datum
relative to it whose member has `P` is effective. Then every descent datum relative to an fpqc
covering of an arbitrary scheme, indexed by a type in an arbitrary universe, whose members have
`P` is effective. -/
@[stacks 02W3 "for τ = fpqc, over an arbitrary base, for a covering family indexed in an \
arbitrary universe"]
theorem isFamilyEffective_fpqc_of_affineSingleton_of_anyIndex [P.IsStableUnderBaseChange]
    (hcoprod : ∀ {J : Type u} [Finite J] [Nonempty J] {Y Z : J → Scheme.{u}}
      (g : ∀ j, Y j ⟶ Z j), (∀ j, P (g j)) → P (Limits.Sigma.map g))
    (haffine : ∀ {A T : Scheme.{u}} [IsAffine A] [IsAffine T] (a : A ⟶ T),
      Surjective a → Flat a → ∀ E : DescentDatum a, P (E.obj ()).hom → E.IsEffective)
    {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S)
    (hf : Presieve.ofArrows X f ∈ Scheme.fpqcPrecoverage S)
    (D : DescentData f) (hP : ∀ i, P (D.obj i).hom) :
    D.IsFamilyEffective :=
  isFamilyEffective_of_forall_reindex f hf D fun J m hm ↦
    isFamilyEffective_fpqc_of_affineSingleton hcoprod haffine
      ⟨J, fun j ↦ X (m j), fun j ↦ f (m j)⟩ hm (D.reindex m) fun j ↦ hP (m j)

end DescentData

end AlgebraicGeometry

end

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsitePicard.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteSheafTensor

/-!
# The Picard group is unchanged by restriction to a dense subsite

Let `X` be a ringed site and let `G : C ⥤ X.C` exhibit `(C, J)` as a dense subsite of
`(X.C, X.J)`, so that `AlgebraicGeometry.RingedSite.denseRestrict J X G` is the site `(C, J)`
with the restricted structure sheaf. Assuming the Comparison Lemma for sheaves of abelian
groups, restriction of sections along `G` is an isomorphism from the Picard group of `X` onto
the Picard group of the restriction, and it sends the class of an invertible sheaf of modules to
the class of its restriction.

This is Stacks 03DG method (2) for the Picard group: the Picard group of a ringed topos does not
depend on the site presenting it.

## Main definitions and results

* `AlgebraicGeometry.RingedSite.denseRestrictModules`: restriction of sheaves of modules to the
  dense subsite.

## Implementation notes

Restriction of sheaves of modules is `DCAG.DenseSubsiteModules.moduleRestriction`, which is
fully faithful for a dense subsite with no further hypothesis and essentially surjective as soon
as the Comparison Lemma holds for `AddCommGrpCat`. Its source and target are spelled here with
`DCAG.SheafOfModules.TensorSheafification.structureSheaf`, which is the spelling the Picard
group and the tensor product sheaf use; `AlgebraicGeometry.RingedSite.ringSheaf` of either site
is definitionally that sheaf of rings but not syntactically, and instance search for the full
subcategory of invertible modules does not see through the difference, so the three instances are
transported once by `inferInstanceAs` and everything downstream is stated in the one spelling.

Invertibility travels in both directions by the tensor-inverse criterion
`DCAG.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit` of Tag 0B8K, using
`DCAG.DenseSubsiteModules.moduleRestriction_sheafTensorRight` for the tensor product and the
fact that restriction carries the structure sheaf to the structure sheaf, which holds on the
nose because `moduleRestriction` is `SheafOfModules.pushforward (𝟙 _)`. The reflecting direction
needs essential surjectivity, to produce a tensor inverse upstairs out of one downstairs, and
full faithfulness, to pull its defining isomorphism back.

On Picard groups the comparison is skeleton transport: both Picard groups are identified with
the skeleton of the category of invertible sheaves of modules by the `classEquiv` field of
`DCAG.SheafOfModules.Picard.picardGroupData`, and a full, faithful, essentially surjective
functor induces a bijection of skeleta (`CategoryTheory.Functor.mapSkeleton_injective` and
`CategoryTheory.Functor.mapSkeleton_surjective`). Additivity is then checked on classes, where
both additions are the tensor product sheaf by
`DCAG.SheafOfModules.Picard.classOf_tensor`.

The hypotheses are the ones the Picard group and the tensor product sheaf already demand, now on
both topologies, together with the Comparison Lemma for `AddCommGrpCat`. The
`HasSheafCompose (forget₂ CommRingCat RingCat)` instances are not hypotheses: they hold on every
site by `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`, and are supplied as
`letI` where the tensor comparison asks for them.

## References

* [Stacks Project, Tag 03DG](https://stacks.math.columbia.edu/tag/03DG), method (2)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU), the Comparison Lemma
* [Stacks Project, Tag 040C](https://stacks.math.columbia.edu/tag/040C)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules

universe w u₁ v₁ u₂ v₂

namespace AlgebraicGeometry.RingedSite

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (X : RingedSite.{u₂, v₂, w}) (G : C ⥤ X.C) [G.IsDenseSubsite J X.J]

/-! ### The sheafification hypotheses on the restricted site

The topology of `AlgebraicGeometry.RingedSite.denseRestrict J X G` is `J`, but only
definitionally, so instance search does not carry a hypothesis on `J` over to it. These
instances do the carrying. -/

/-- Sheaves of abelian groups on the restricted site admit weak sheafification whenever they do
on `J`. -/
instance hasWeakSheafify_denseRestrict [HasWeakSheafify J AddCommGrpCat.{w}] :
    HasWeakSheafify (denseRestrict J X G).J AddCommGrpCat.{w} :=
  inferInstanceAs (HasWeakSheafify J AddCommGrpCat.{w})

/-- On the restricted site, the morphisms of presheaves of abelian groups inverted by
sheafification are the locally bijective ones whenever this holds for `J`. -/
instance wEqualsLocallyBijective_denseRestrict
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    (denseRestrict J X G).J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
  inferInstanceAs (J.WEqualsLocallyBijective AddCommGrpCat.{w})

/-- The abelian group structure on the Picard group of the restricted ringed site, named for the
same reason as `DCAG.Cohomology.Torsors.Generators.picardGroupAddCommGroup`: instance search
does not find it through the projections of `AlgebraicGeometry.RingedSite.denseRestrict`. -/
instance addCommGroupPicardGroupDenseRestrict [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    AddCommGroup (Picard.PicardGroup (denseRestrict J X G).O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf (denseRestrict J X G).O).property) :=
  DCAG.Cohomology.Torsors.Generators.picardGroupAddCommGroup (denseRestrict J X G)

/-! ### Restriction of sheaves of modules -/

/-- **Restriction of sheaves of modules to a dense subsite.** A sheaf of modules over the
structure sheaf of `X` restricts to a sheaf of modules over the structure sheaf of
`AlgebraicGeometry.RingedSite.denseRestrict J X G`. -/
abbrev denseRestrictModules :
    SheafOfModules.{w} (TensorSheafification.structureSheaf X.O.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property) ⥤
      SheafOfModules.{w} (TensorSheafification.structureSheaf (denseRestrict J X G).O.obj
        (DCAG.SheafOfModules.Tensor.ringSheaf (denseRestrict J X G).O).property) :=
  DCAG.DenseSubsiteModules.moduleRestriction J X.J G (DCAG.SheafOfModules.Tensor.ringSheaf X.O)

/-- Restriction of sheaves of modules to a dense subsite is faithful. -/
instance faithful_denseRestrictModules : (denseRestrictModules J X G).Faithful :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Faithful

/-- Restriction of sheaves of modules to a dense subsite is full. -/
instance full_denseRestrictModules : (denseRestrictModules J X G).Full :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).Full

/-- Restriction of sheaves of modules to a dense subsite is essentially surjective, given the
Comparison Lemma for sheaves of abelian groups. -/
instance essSurj_denseRestrictModules
    [(G.sheafPushforwardContinuous AddCommGrpCat.{w} J X.J).IsEquivalence] :
    (denseRestrictModules J X G).EssSurj :=
  inferInstanceAs (DCAG.DenseSubsiteModules.moduleRestriction J X.J G
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).EssSurj

end AlgebraicGeometry.RingedSite

end

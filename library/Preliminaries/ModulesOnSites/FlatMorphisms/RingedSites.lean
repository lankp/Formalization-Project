/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/RingedSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact

/-!
# Flat morphisms of sheaves of rings on a site

A morphism `𝒪 ⟶ 𝒪'` of sheaves of commutative rings is flat if `𝒪'` is a flat `𝒪`-module. The rings
of sections are first lifted to a universe that contains the site, where the tensor product exists.

## Main definitions

* `AlgebraicGeometry.SheafOfModules.commRingCatULift`: the universe lift of commutative rings.
* `AlgebraicGeometry.SheafOfModules.sheafULift`: the universe lift of sheaves of commutative rings.
* `AlgebraicGeometry.SheafOfModules.IsFlatMapULift`: flatness of a morphism of sheaves of
  commutative rings.

## Main results

* `AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat`,
  `AlgebraicGeometry.SheafOfModules.hasSheafify_commRingCat`: sheafification in a universe that
  contains the site.
* `AlgebraicGeometry.SheafOfModules.isRightAdjoint_sheafPushforwardContinuous_commRingCat`: the
  direct image of sheaves of commutative rings has a left adjoint.

## References

* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SheafOfModules

section Sheafification

/-- If the universe of sections contains the site, the morphisms of presheaves of abelian groups
that become isomorphisms after sheafification are the locally bijective ones. -/
lemma wEqualsLocallyBijective_addCommGrpCat.{z, u, v}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [UnivLE.{u, z}] [UnivLE.{v, z}]
    [UnivLE.{max u v z, z}] [UnivLE.{max v z, z}] :
    J.WEqualsLocallyBijective AddCommGrpCat.{z} := by
  have : HasLimitsOfSize.{max v z, max u v z} AddCommGrpCat.{z} :=
    hasLimitsOfSizeOfUnivLE.{z, z, max v z, max u v z} _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v, z, u, z + 1, z} J

/-- If the universe of sections contains the site, presheaves of commutative rings have a
sheafification. -/
lemma hasSheafify_commRingCat.{z, u, v}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [UnivLE.{u, z}] [UnivLE.{v, z}] :
    HasSheafify J CommRingCat.{z} :=
  hasSheafifyEssentiallySmallSite.{v, z, u, z + 1, z} J _

/-- If the universe of sections contains the site, the direct image of sheaves of commutative rings
along a continuous functor has a left adjoint. -/
lemma isRightAdjoint_sheafPushforwardContinuous_commRingCat.{z, u, v}
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {D : Type u} [Category.{v} D] (K : GrothendieckTopology D)
    [UnivLE.{u, z}] [UnivLE.{v, z}] [UnivLE.{max u v z, z}]
    (G : C ⥤ D) [G.IsContinuous J K] :
    (G.sheafPushforwardContinuous CommRingCat.{z} J K).IsRightAdjoint := by
  have : HasSheafify K CommRingCat.{z} := hasSheafify_commRingCat.{z, u, v} K
  have : HasColimitsOfSize.{v, max u v} CommRingCat.{z} :=
    hasColimitsOfSizeOfUnivLE.{z, z, v, max u v} _
  infer_instance

end Sheafification

/-- The lift of commutative rings to a larger universe. -/
def commRingCatULift.{w, z} : CommRingCat.{w} ⥤ CommRingCat.{max w z} where
  obj R := CommRingCat.of (ULift.{z} R)
  map f := CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))

/-- The lift of a sheaf of commutative rings to a universe that contains its sections and the site.
-/
def sheafULift.{w, u, v} {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) :
    Sheaf J CommRingCat.{w} ⥤ Sheaf J CommRingCat.{max w u v} where
  obj O := {
    obj := O.obj ⋙ commRingCatULift.{w, max u v}
    property := by
      have : HasLimitsOfSize.{v, max v u} CommRingCat.{max w u v} :=
        hasLimitsOfSizeShrink.{v, max v u, max w u v, max w u v} _
      apply (Presheaf.isSheaf_iff_isSheaf_comp J _
        (forget CommRingCat.{max w u v})).mpr
      change Presheaf.IsSheaf J ((O.obj ⋙ forget CommRingCat) ⋙ uliftFunctor.{max u v})
      exact Presheaf.isSheaf_comp_of_isSheaf _ _ _
        ((sheafCompose J (forget CommRingCat)).obj O).property }
  map f := ⟨Functor.whiskerRight f.hom commRingCatULift.{w, max u v}⟩

/-- A morphism of sheaves of commutative rings is flat if its lift to a universe that contains the
site is flat. -/
abbrev IsFlatMapULift.{w, u, v} {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {O O' : Sheaf J CommRingCat.{w}} (f : O ⟶ O') : Prop := by
  letI : HasSheafify J AddCommGrpCat.{max w u v} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max w u v, v, u} J
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max w u v} :=
    wEqualsLocallyBijective_addCommGrpCat.{max w u v, u, v} J
  exact IsFlatMap.{v, u, max w u v} ((sheafULift.{w, u, v} J).map f)

end AlgebraicGeometry.SheafOfModules

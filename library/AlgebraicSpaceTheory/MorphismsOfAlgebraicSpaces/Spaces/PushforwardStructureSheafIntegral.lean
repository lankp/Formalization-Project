/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardStructureSheafIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSchemeStructureSharp

/-!
# The pushforward of the structure sheaf along a universally closed morphism

Let `f : X ⟶ Y` be a quasi-compact, quasi-separated and universally closed morphism of
algebraic spaces.  Stacks 0A0Q asserts that the sheaf of algebras `f_*𝒪_X` on the small étale
site of `Y` is integral over `𝒪_Y`, equivalently that `f_*𝒪_X` is its own integral closure.

When `f_*𝒪_X` is integral over `𝒪_Y`, the inclusion of the integral closure `𝒪'` of `𝒪_Y` in
`f_*𝒪_X` is an isomorphism of algebra sheaves, so the normalization of `Y` in `X` is the
relative spectrum `Spec_Y(f_*𝒪_X)` of Stacks 081X.

## Main results

* `CategoryTheory.Sheaf.injective_map_of_singleton_covering`: restriction of the sections of a
  sheaf of types along a one-element covering is injective.
* `AlgebraicGeometry.Space.injective_chartProjection_of_singleton_covering` and
  `AlgebraicGeometry.Space.injective_chartProjection_directImageSectionsEquiv`: a section of
  `f_*𝒪_X` over `V` is determined by its restriction to a single étale scheme chart of `X`
  covering `X ×_Y V`.

## References

* [Stacks Project, Tag 0A0Q](https://stacks.math.columbia.edu/tag/0A0Q)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
* [Stacks Project, Tag 01LQ](https://stacks.math.columbia.edu/tag/01LQ)
* [Stacks Project, Tag 0415](https://stacks.math.columbia.edu/tag/0415)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03KS](https://stacks.math.columbia.edu/tag/03KS)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
* [Stacks Project, Tag 0820](https://stacks.math.columbia.edu/tag/0820)
* [Stacks Project, Tag 0821](https://stacks.math.columbia.edu/tag/0821)
* [Stacks Project, Tag 0822](https://stacks.math.columbia.edu/tag/0822)
* [Stacks Project, Tag 082Y](https://stacks.math.columbia.edu/tag/082Y)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
* [Stacks Project, Tag 05Z1](https://stacks.math.columbia.edu/tag/05Z1)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u m

/-! ### Restriction along a one-element covering -/

namespace CategoryTheory.Sheaf

/-- Restriction of the sections of a sheaf of types along a morphism whose one-element family
generates a covering sieve is injective: a section is determined by its restriction to a
covering. -/
theorem injective_map_of_singleton_covering {C : Type*} [Category C]
    {J : GrothendieckTopology C} (P : Sheaf J (Type u)) {U V : C} (a : V ⟶ U)
    (ha : Sieve.generate (Presieve.singleton a) ∈ J U) :
    Function.Injective (P.obj.map a.op) :=
  Presieve.isSeparatedFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate (Presieve.singleton a)).2
      (((isSheaf_iff_isSheaf_of_type J P.obj).1 P.property) _ ha)).isSeparatedFor

/-- An isomorphism of sheaves of types is bijective on the sections over every object. -/
private theorem bijective_app_of_isIso_sheaf_hom {C : Type*} [Category C]
    {J : GrothendieckTopology C} {P Q : Sheaf J (Type u)} (φ : P ⟶ Q) [IsIso φ] (U : Cᵒᵖ) :
    Function.Bijective (φ.hom.app U) :=
  (isIso_iff_bijective _).1 inferInstance

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Space

/-! ### The structure-algebra map of the pushforward, chartwise -/

section Pushforward

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The comparison of the right Kan extension form of the small étale direct image with the direct
image itself, on the sections of `𝒪_X` over an étale chart `V` of `Y`. -/
noncomputable abbrev directImageRanComparison (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    (pullbackRingSheaf (SmallEtale.topology B S hS Y.1)
        (smallEtaleDirectImageRan B S hS f) (structureRingSheaf B S hS X)).obj.obj (op V) ⟶
      (structureRingSheafDirectImage B S hS f).obj.obj (op V) :=
  (pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
    (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv).hom.app (op V)

/-- The structure-algebra map of `f_*𝒪_X` on an étale chart is the structure map of the morphism of
small étale ringed topoi of Stacks 03G8 on sections. -/
theorem pushforwardAlgebra_algebraMap (g : Over Y) (U : (SmallEtale B S hS Y.1)ᵒᵖ) :
    (pushforwardAlgebra B S hS g).algebraMap U =
      ((smallEtaleRingedToposHom B S hS g.hom).fSharp.hom.app U).hom :=
  rfl

/-- The structure map of the morphism of ringed topoi and the structure map of sheaves of rings
agree on sections: they differ only by forgetting commutativity of the rings. -/
theorem fSharp_app_apply (f : X ⟶ Y) (U : (SmallEtale B S hS Y.1)ᵒᵖ)
    (r : (structureSheaf B S hS Y.1 Y.2).obj.obj U) :
    ((smallEtaleRingedToposHom B S hS f).fSharp.hom.app U).hom r =
      ((structureSharp B S hS f).hom.app U).hom r := by
  have h : ((sheafCompose (SmallEtale.topology B S hS Y.1)
        (forget₂ CommRingCat.{u} RingCat.{u})).map
      (smallEtaleRingedToposHom B S hS f).fSharp).hom.app U =
      (structureSharp B S hS f).hom.app U := by
    rw [forgetCommRingSheaf_map_fSharp]
  exact ConcreteCategory.congr_hom h r

/-! ### Injectivity of a chart projection -/

/-- If the étale scheme chart `j` of `X` above `X ×_Y V` covers `X ×_Y V` in the spaces-étale
topology, the chart projection of Stacks 03G8 is injective on the sections of the direct image
`f_*𝒪_X` over `V`. -/
theorem injective_chartProjection_of_singleton_covering (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (hj : Sieve.generate (Presieve.singleton j.hom.unop) ∈
      SpacesEtale.topology B S hS X (chartBaseChange B S hS f V)) :
    Function.Injective ((chartProjection B S hS f V j).app (structureSetSheaf B S hS X)) := by
  have hres : Function.Injective
      (((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)).obj.map j.hom) :=
    Sheaf.injective_map_of_singleton_covering
      ((smallEtaleComparisonRan B S hS X).obj (structureSetSheaf B S hS X)) j.hom.unop hj
  have hiso := bijective_app_of_isIso_sheaf_hom
    (((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).counit.app
      (structureSetSheaf B S hS X)) j.right
  exact hiso.1.comp hres

end Pushforward

end AlgebraicGeometry.Space

end

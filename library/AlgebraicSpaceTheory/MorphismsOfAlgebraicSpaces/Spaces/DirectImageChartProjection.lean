/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardStructureSheafIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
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
# The projections of the direct image of the structure sheaf to the charts

Let $f \colon X \to Y$ be a morphism of algebraic spaces and `V` an étale chart of `Y`.  The
sections of $f_*\mathcal{O}_X$ over `V` are the compatible families of regular functions on the
étale charts of `X` over $X \times_Y V$.

## Main definitions

* `AlgebraicGeometry.Space.directImageRanComparison`: the comparison of the direct image, as a right
  Kan extension, with the direct image of sheaves of rings.

## Main results

* `AlgebraicGeometry.Space.injective_chartProjection_of_singleton_covering`: a section is determined
  by its value on one chart that covers $X \times_Y V$.
* `AlgebraicGeometry.Space.fSharp_app_apply`: the structure map of the morphism of ringed topoi is
  that of sheaves of rings.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace CategoryTheory.Sheaf

/-- Restriction of the sections of a sheaf of types along a morphism that generates a covering sieve
is injective. -/
theorem injective_map_of_singleton_covering {C : Type*} [Category C]
    {J : GrothendieckTopology C} (P : Sheaf J (Type u)) {U V : C} (a : V ⟶ U)
    (ha : Sieve.generate (Presieve.singleton a) ∈ J U) :
    Function.Injective (P.obj.map a.op) :=
  Presieve.isSeparatedFor_singleton.mp
    ((Presieve.isSheafFor_iff_generate (Presieve.singleton a)).2
      (((isSheaf_iff_isSheaf_of_type J P.obj).1 P.property) _ ha)).isSeparatedFor

/-- An isomorphism of sheaves of types is bijective on sections. -/
private theorem bijective_app_of_isIso_sheaf_hom {C : Type*} [Category C]
    {J : GrothendieckTopology C} {P Q : Sheaf J (Type u)} (φ : P ⟶ Q) [IsIso φ] (U : Cᵒᵖ) :
    Function.Bijective (φ.hom.app U) :=
  (isIso_iff_bijective _).1 inferInstance

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- On the sections of $\mathcal{O}_X$ over an étale chart of `Y`, the comparison of the direct
image, as a right Kan extension, with the direct image of sheaves of rings. -/
noncomputable abbrev directImageRanComparison (f : X ⟶ Y) (V : SmallEtale B S hS Y.1) :
    (pullbackRingSheaf (SmallEtale.topology B S hS Y.1)
        (smallEtaleDirectImageRan B S hS f) (structureRingSheaf B S hS X)).obj.obj (op V) ⟶
      (structureRingSheafDirectImage B S hS f).obj.obj (op V) :=
  (pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
    (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv).hom.app (op V)

/-- On an étale chart, the structure map of the direct image algebra is that of the morphism of
small étale ringed topoi. -/
theorem pushforwardAlgebra_algebraMap (g : Over Y) (U : (SmallEtale B S hS Y.1)ᵒᵖ) :
    (pushforwardAlgebra B S hS g).algebraMap U =
      ((smallEtaleRingedToposHom B S hS g.hom).fSharp.hom.app U).hom :=
  rfl

/-- The structure map of the morphism of ringed topoi and that of sheaves of rings coincide on
sections. -/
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

/-- A section of $f_*\mathcal{O}_X$ over an étale chart `V` of `Y` is determined by its value on one
étale chart of `X` that covers $X \times_Y V$. -/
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

end AlgebraicGeometry.Space

end

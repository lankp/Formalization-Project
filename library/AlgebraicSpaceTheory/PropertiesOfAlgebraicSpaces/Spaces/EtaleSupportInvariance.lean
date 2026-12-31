/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSupportInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# The support of a sheaf under an étale morphism

## Main results

* `AlgebraicGeometry.Space.bijective_colimitTypePrecomp_smallEtaleNeighborhoodPostcomp`: the stalk
  of the restriction of `P` along an étale morphism is the stalk of `P` at the image.
* `AlgebraicGeometry.Space.subsingleton_stalkSet_smallEtalePostcomp_iff`: the stalk of the
  restriction of `P` along an étale morphism has at most one element if and only if that of `P` at
  the image has.
* `AlgebraicGeometry.Space.supportOfSheaf_sheafPushforwardContinuous_smallEtalePostcomp`: the
  support of the restriction of an abelian sheaf along an étale morphism is the inverse image of its
  support.
* `AlgebraicGeometry.Space.supportOfSheaf_toSheaf_etaleModulePullback`: the support of the
  restriction of a module along an étale morphism is the inverse image of its support.
* `AlgebraicGeometry.Space.supportOfSheaf_chartToSpace`: the support of the restriction of a module
  to an étale chart is the inverse image of its support.

## References

* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
-/

@[expose] public section

open CategoryTheory

universe u w

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### Stalks are unchanged by an étale morphism -/

/-- The stalk of the restriction of `P` along an étale morphism is the stalk of `P` at the image. -/
theorem bijective_colimitTypePrecomp_smallEtaleNeighborhoodPostcomp
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (y : GeometricPoint B S hS X.1)
    (P : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w) :
    Function.Bijective (Functor.colimitTypePrecomp
      (SmallEtaleNeighborhood.postcomp B S hS f hf y).op
      (SmallEtaleNeighborhood.sections (x := geometricPointMap f.hom y) P)) :=
  have := SmallEtaleNeighborhood.initial_postcomp B S hS f hf y
  Functor.bijective_colimitTypePrecomp _ _

/-- The stalk of the restriction of `P` along an étale morphism has at most one element if and only
if that of `P` at the image has. -/
theorem subsingleton_stalkSet_smallEtalePostcomp_iff
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (y : GeometricPoint B S hS X.1)
    (P : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ Type w) :
    Subsingleton (stalkSet y ((smallEtalePostcomp B S hS f hf).op ⋙ P)) ↔
      Subsingleton (stalkSet (geometricPointMap f.hom y) P) :=
  (Equiv.ofBijective _
    (bijective_colimitTypePrecomp_smallEtaleNeighborhoodPostcomp B S hS f hf y P)
      : stalkSet y ((smallEtalePostcomp B S hS f hf).op ⋙ P) ≃
          stalkSet (geometricPointMap f.hom y) P).subsingleton_congr

/-! ### The support pulls back along an étale morphism -/

/-- The support of the restriction of an abelian sheaf along an étale morphism is the inverse image
of its support. -/
theorem supportOfSheaf_sheafPushforwardContinuous_smallEtalePostcomp
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
    (G : Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{w}) :
    supportOfSheaf B S hS X.1
        (((smallEtalePostcomp B S hS f hf).sheafPushforwardContinuous
          AddCommGrpCat.{w} (SmallEtale.topology B S hS X.1)
          (SmallEtale.topology B S hS Y.1)).obj G) =
      pointsMap B S hS X.1 f.hom ⁻¹' supportOfSheaf B S hS Y.1 G := by
  have key := fun p ↦ subsingleton_stalkSet_smallEtalePostcomp_iff B S hS f hf p
    (G.obj ⋙ forget AddCommGrpCat.{w})
  ext x
  constructor
  · rintro ⟨p, hp, hn⟩
    refine ⟨geometricPointMap f.hom p, ?_, hn ∘ (key p).mpr⟩
    exact (geometricPointMap_image ..).trans (congrArg _ hp)
  · rintro ⟨q, hq, hn⟩
    obtain ⟨p, hp, hval⟩ :=
      exists_geometricPoint_lift_of_isEtale B S hS X.2 Y.2 f.hom hf q x hq.symm
    obtain rfl : geometricPointMap f.hom p = q := Subtype.ext hval
    exact ⟨p, hp, hn ∘ (key p).mp⟩

/-- The support of the restriction of a module along an étale morphism is the inverse image of its
support. -/
theorem supportOfSheaf_toSheaf_etaleModulePullback
    (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) (M : Modules.{u, w} B S hS Y.1 Y.2) :
    supportOfSheaf B S hS X.1
        ((SheafOfModules.toSheaf _).obj ((etaleModulePullback B S hS f hf).obj M)) =
      pointsMap B S hS X.1 f.hom ⁻¹'
        supportOfSheaf B S hS Y.1 ((SheafOfModules.toSheaf _).obj M) :=
  supportOfSheaf_sheafPushforwardContinuous_smallEtalePostcomp B S hS f hf
    ((SheafOfModules.toSheaf _).obj M)

/-- The support of the restriction of a module to an étale chart is the inverse image of its
support. -/
theorem supportOfSheaf_chartToSpace (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (M : Modules.{u, w} B S hS X.1 X.2) :
    supportOfSheaf B S hS (chartSpace B S hS X U).1
        ((SheafOfModules.toSheaf _).obj ((etaleModulePullback B S hS
          (chartToSpace B S hS X U) (isEtale_chartToSpace B S hS X U)).obj M)) =
      pointsMap B S hS (chartSpace B S hS X U).1 (chartToSpace B S hS X U).hom ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) :=
  supportOfSheaf_toSheaf_etaleModulePullback B S hS _ _ M

end AlgebraicGeometry.Space

end

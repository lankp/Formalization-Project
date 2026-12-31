/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction

/-!
# The restriction of functions of a direct image to étale charts is a ring map

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackRingSectionsHom`: a natural transformation of sections
  functors is a ring map on the sections of a sheaf of rings.
* `AlgebraicGeometry.Space.directImageChartProjectionRingHom`: the restriction of the sections of
  $f_*\mathcal O_X$ to an étale chart as a ring map.

## Main results

* `AlgebraicGeometry.Space.hom_structureSharp_comp_directImageChartProjectionRingHom`: its composite
  with the structure map of $f$ is the pullback of functions.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

namespace DCAG.Sheaves.ToposPullback

universe ww vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  (Φ : Sheaf K (Type ww) ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww})

/-- Let $\Phi$ be a functor of sheaves of sets which preserves finite products, and $\theta$ a
natural map from the sections of $\Phi F$ over $X$ to those of $F$ over $Z$. For a sheaf of rings,
$\theta$ is a ring map. -/
noncomputable def pullbackRingSectionsHom (X : Cᵒᵖ) (Z : Dᵒᵖ)
    (θ : Φ ⋙ sectionsFunctor J X ⟶ sectionsFunctor K Z) :
    (pullbackRingSheaf J Φ O).obj.obj X ⟶ O.obj.obj Z :=
  letI := ringObjRing O (Φ ⋙ sectionsFunctor J X)
  RingCat.ofHom
    { toFun := θ.app (Sheaf.ringSheaf O)
      map_add' := fun x y ↦ (ringAddObj_naturality O θ x y).trans
        (sectionsFunctor_map_ringAddHom O Z _ _)
      map_mul' := fun x y ↦ (ringMulObj_naturality O θ x y).trans
        (sectionsFunctor_map_ringMulHom O Z _ _)
      map_zero' := (ringZeroObj_naturality O θ).trans
        (sectionsFunctor_map_ringZeroHom O Z default)
      map_one' := (ringOneObj_naturality O θ).trans
        (sectionsFunctor_map_ringOneHom O Z default) }

omit [J.HasSheafCompose (forget RingCat.{ww})] in
/-- The value of `pullbackRingSectionsHom` is that of $\theta$. -/
@[simp]
lemma pullbackRingSectionsHom_apply (X : Cᵒᵖ) (Z : Dᵒᵖ)
    (θ : Φ ⋙ sectionsFunctor J X ⟶ sectionsFunctor K Z)
    (a : ToType ((pullbackRingSheaf J Φ O).obj.obj X)) :
    (pullbackRingSectionsHom J K Φ O X Z θ).hom a = θ.app (Sheaf.ringSheaf O) a := rfl

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The restriction of the sections of $f_*\mathcal O_X$ over $V$ to an étale chart over $X \times_Y
V$, as a ring map. -/
noncomputable def directImageChartProjectionRingHom (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    (structureRingSheafDirectImage B S hS f).obj.obj (op V) ⟶
      (structureRingSheaf B S hS X).obj.obj j.right :=
  pullbackRingSectionsHom (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
    (smallEtaleDirectImage B S hS f) (structureRingSheaf B S hS X) (op V) j.right
    (directImageChartProjection B S hS f V j)

/-- The value of `directImageChartProjectionRingHom` is that of the restriction. -/
@[simp]
theorem directImageChartProjectionRingHom_apply (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (a : ToType ((structureRingSheafDirectImage B S hS f).obj.obj (op V))) :
    (directImageChartProjectionRingHom B S hS f V j).hom a =
      (directImageChartProjection B S hS f V j).app (structureSetSheaf B S hS X) a := rfl

/-- The structure map $\mathcal O(V) \to (f_*\mathcal O_X)(V)$ followed by the restriction to an
étale chart $U$ over $X \times_Y V$ is the pullback of functions $\mathcal O(V) \to \mathcal O(U)$.
-/
theorem hom_structureSharp_comp_directImageChartProjectionRingHom (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    ((structureSharp B S hS f).hom.app (op V) ≫
        directImageChartProjectionRingHom B S hS f V j).hom =
      chartPullbackRingHom B S hS f V j :=
  RingHom.ext fun b ↦ directImageChartProjection_structureSharpSet B S hS f V j b

end AlgebraicGeometry.Space

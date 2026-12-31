/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/CoverDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec

/-!
# Dense images of morphisms of schemes, on points

## Main results

* `AlgebraicGeometry.Space.denseRange_pointsMap_yoneda_map_iff`: a morphism of schemes of the site
  has dense image if and only if the morphism of the algebraic spaces they represent has.
* `AlgebraicGeometry.Space.denseRange_pointsMap_yoneda_map_of_comp_isOpenImmersion`: if the
  composite of `a` with an open immersion is dominant, then `a` has dense image on points.

## References

* [Stacks Project, Tag 03BX](https://stacks.math.columbia.edu/tag/03BX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- If the composite of `a` with an open immersion has dense image, then `a` has dense image. -/
theorem denseRange_of_denseRange_comp_isOpenImmersion {A T Z : Scheme.{u}} (a : A ⟶ T)
    (b : T ⟶ Z) (hb : IsOpenImmersion b) (h : DenseRange ⇑(a ≫ b)) : DenseRange ⇑a := by
  have hb' := hb
  refine dense_iff_inter_open.2 fun O hO hOne ↦ ?_
  have hOimg : IsOpen (⇑b.base '' O) := hb'.base_open.isOpenMap O hO
  obtain ⟨z, hzO, y, hzy⟩ := dense_iff_inter_open.1 h (⇑b.base '' O) hOimg
    (hOne.image _)
  obtain ⟨x, hxO, hxz⟩ := hzO
  refine ⟨a.base y, ?_, Set.mem_range_self y⟩
  have hinj : Function.Injective ⇑b.base := hb'.base_open.injective
  have key : b.base (a.base y) = b.base x := by
    change (a ≫ b).base y = b.base x
    rw [hzy, ← hxz]
  rw [hinj key]
  exact hxO

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A map conjugate by homeomorphisms to one with dense image has dense image. -/
private theorem denseRange_of_comm_homeomorph {α α' β β' : Type*} [TopologicalSpace α]
    [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] {g : α → β} {g' : α' → β'} (eU : α ≃ₜ α') (eV : β ≃ₜ β')
    (hnat : ∀ x, eV (g x) = g' (eU x)) (h : DenseRange g) : DenseRange g' := by
  have h' := eV.surjective.denseRange.comp h eV.continuous
  rwa [show eV ∘ g = g' ∘ eU from funext hnat, DenseRange, eU.surjective.range_comp] at h'

/-- A morphism of schemes of the site has dense image on the points of the represented algebraic
spaces if and only if it has dense image. -/
theorem denseRange_pointsMap_yoneda_map_iff {U V : BigFppfOver B S hS} (f : U ⟶ V) :
    DenseRange (pointsMap B S hS (yoneda.obj U) (yoneda.map f)) ↔
      DenseRange ⇑((BigFppfOver.toScheme B S hS).map f) := by
  set eU := schemePointsHomeomorph B S hS U with heU
  set eV := schemePointsHomeomorph B S hS V with heV
  have hnat : ∀ x, eV (pointsMap B S hS (yoneda.obj U) (yoneda.map f) x) =
      ((BigFppfOver.toScheme B S hS).map f) (eU x) := fun x ↦
    pointsToScheme_pointsMap_yoneda B S hS f x
  exact ⟨denseRange_of_comm_homeomorph eU eV hnat, denseRange_of_comm_homeomorph eU.symm eV.symm
    fun y ↦ by rw [Homeomorph.symm_apply_eq, hnat, Homeomorph.apply_symm_apply]⟩

/-- If the composite of `a` with an open immersion is dominant, then `a` has dense image on the
points of the represented algebraic spaces. -/
theorem denseRange_pointsMap_yoneda_map_of_comp_isOpenImmersion
    {A T Z : BigFppfOver B S hS} (a : A ⟶ T) (b : T ⟶ Z)
    (hb : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map b))
    (h : _root_.AlgebraicGeometry.IsDominant ((BigFppfOver.toScheme B S hS).map (a ≫ b))) :
    DenseRange (pointsMap B S hS (yoneda.obj A) (yoneda.map a)) := by
  refine (denseRange_pointsMap_yoneda_map_iff B S hS a).2 ?_
  refine denseRange_of_denseRange_comp_isOpenImmersion
    ((BigFppfOver.toScheme B S hS).map a) ((BigFppfOver.toScheme B S hS).map b) hb ?_
  rw [← Functor.map_comp]
  exact (isDominant_iff ((BigFppfOver.toScheme B S hS).map (a ≫ b))).1 h

end Space

end AlgebraicGeometry

end

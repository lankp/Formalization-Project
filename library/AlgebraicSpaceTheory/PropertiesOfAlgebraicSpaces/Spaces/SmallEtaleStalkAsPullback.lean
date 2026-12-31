/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkAsPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# The identity chart of a representable presheaf

For a scheme $T$ over $S$ the identity of $T$ is an étale chart of $T$. It is the terminal object of
the small étale site of $T$.

## Main definitions

* `AlgebraicGeometry.Space.idChart`: the identity chart.
* `AlgebraicGeometry.Space.idChartIsTerminal`: it is terminal.

## References

* [Stacks Project, Tag 04K3](https://stacks.math.columbia.edu/tag/04K3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of $T$ is an étale chart of $T$. -/
theorem isEtaleChart_id (T : BigFppfOver B S hS) :
    IsEtaleChart B S hS (yoneda.obj T) (CostructuredArrow.mk (𝟙 (yoneda.obj T))) :=
  presheaf_etale_id B S hS T

/-- The identity chart of $T$, an object of the small étale site of $T$. -/
def idChart (T : BigFppfOver B S hS) : SmallEtale B S hS (yoneda.obj T) :=
  ⟨CostructuredArrow.mk (𝟙 (yoneda.obj T)), isEtaleChart_id B S hS T⟩

/-- The identity chart of $T$ is a terminal object of the small étale site of $T$. -/
def idChartIsTerminal (T : BigFppfOver B S hS) : IsTerminal (idChart B S hS T) := by
  have hmap (V : SmallEtale B S hS (yoneda.obj T)) (g : V.obj.left ⟶ T) :
      yoneda.map g ≫ (idChart B S hS T).obj.hom = V.obj.hom ↔ g = yonedaEquiv V.obj.hom := by
    rw [show (idChart B S hS T).obj.hom = 𝟙 (yoneda.obj T) from rfl, Category.comp_id]
    exact ⟨fun h ↦ by rw [← h, yonedaEquiv_yoneda_map],
      fun h ↦ h ▸ yonedaEquiv.injective (yonedaEquiv_yoneda_map _)⟩
  refine IsTerminal.ofUniqueHom
    (fun V ↦ ObjectProperty.homMk
      (CostructuredArrow.homMk (yonedaEquiv V.obj.hom) ((hmap V _).2 rfl))) ?_
  exact fun V m ↦ ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ ((hmap V m.hom.left).1 (CostructuredArrow.w m.hom)))

/-- The small étale site of a scheme $T$ over $S$ has a terminal object. -/
instance hasTerminal_smallEtale_yoneda (T : BigFppfOver B S hS) :
    HasTerminal (SmallEtale B S hS (yoneda.obj T)) :=
  (idChartIsTerminal B S hS T).hasTerminal

end AlgebraicGeometry.Space

end

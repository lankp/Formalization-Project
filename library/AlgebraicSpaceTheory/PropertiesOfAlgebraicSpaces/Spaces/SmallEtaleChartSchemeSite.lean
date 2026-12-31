/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleChartSchemeSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite

/-!
# The slice of the small étale site at a chart

Let $F$ be an algebraic space over $S$ and $X$ an étale chart of $F$ with underlying scheme $U$. The
charts of $F$ over $X$ are schemes étale over $U$. A quasi-coherent module $M$ on $U$ gives a sheaf
of modules on this slice, with sections over $W → U$ the global sections of the pullback of $M$ to
$W$.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale.sliceToOver`: the functor from the charts over $X$ to the
  schemes over $U$.
* `AlgebraicGeometry.Space.SmallEtale.sliceRingSheaf`: the structure sheaf of the slice.
* `AlgebraicGeometry.Space.SmallEtale.sliceAssociatedModule`: the module on the slice given by $M$.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.etale_sliceToOver_obj_hom`: a chart over $X$ is étale over
  $U$.
* `AlgebraicGeometry.Space.SmallEtale.instFullSliceToOver`: the functor is full.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The slice as a category of schemes -/

variable (hF : IsAlgebraicSpace B S hS F) (X : SmallEtale B S hS F)

/-- The functor from the étale charts of $F$ over the chart $X$ to the schemes over the scheme $U$
of $X$. -/
abbrev sliceToOver : Over X ⥤ Over (chartScheme X) :=
  Over.post (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS)

/-- An étale chart of $F$ over $X$ is étale over the scheme of $X$. -/
theorem etale_sliceToOver_obj_hom (Z : Over X) :
    Etale ((sliceToOver B S hS F X).obj Z).hom :=
  etale_of_comp_etale_chart B S hS Z.left.property X.property (CostructuredArrow.w Z.hom.hom)

/-- The functor from the charts over $X$ to the schemes over $U$ is full. -/
noncomputable instance instFullSliceToOver : (sliceToOver B S hS F X).Full := by
  constructor
  intro Z₁ Z₂ g
  have hbmap : B.inclusion.map (B.inclusion.preimage g.left) = g.left :=
    B.inclusion.map_preimage _
  have hstar : B.inclusion.preimage g.left ≫ Z₂.hom.hom.left.left = Z₁.hom.hom.left.left :=
    B.inclusion.map_injective (by rw [Functor.map_comp, hbmap]; exact Over.w g)
  have hover : B.inclusion.preimage g.left ≫ Z₂.left.obj.left.hom = Z₁.left.obj.left.hom := by
    rw [← Over.w Z₂.hom.hom.left, ← Category.assoc, hstar, Over.w Z₁.hom.hom.left]
  have hlstar : (Over.homMk (B.inclusion.preimage g.left) hover :
      Z₁.left.obj.left ⟶ Z₂.left.obj.left) ≫ Z₂.hom.hom.left = Z₁.hom.hom.left :=
    Over.OverMorphism.ext hstar
  have htriangle : yoneda.map (Over.homMk (B.inclusion.preimage g.left) hover :
        Z₁.left.obj.left ⟶ Z₂.left.obj.left) ≫ Z₂.left.obj.hom = Z₁.left.obj.hom := by
    rw [← CostructuredArrow.w Z₂.hom.hom, ← Category.assoc, ← Functor.map_comp, hlstar,
      CostructuredArrow.w Z₁.hom.hom]
  refine ⟨Over.homMk (ObjectProperty.homMk (CostructuredArrow.homMk _ htriangle)) ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ hlstar)
  · exact Over.OverMorphism.ext hbmap

/-! ### The structure sheaf -/

/-- The restriction of the structure sheaf of $F$ to the charts over $X$. -/
noncomputable abbrev sliceRingSheaf : Sheaf ((topology B S hS F).over X) RingCat.{u} :=
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).over X

include hF in
/-- The presheaf of functions on the charts over $X$ is a sheaf. -/
theorem isSheaf_sliceStructurePresheaf :
    Presheaf.IsSheaf ((topology B S hS F).over X)
      (DCAG.Sites.structurePresheaf (chartScheme X) (sliceToOver B S hS F X)) :=
  (sliceRingSheaf B S hS F hF X).property

/-- The restriction of an $𝒪_F$-module to the charts over $X$. -/
noncomputable abbrev sliceModule (M : Modules.{u, m} B S hS F hF) :
    SheafOfModules.{m} (sliceRingSheaf B S hS F hF X) :=
  M.over X

/-! ### The module of a quasi-coherent module -/

/-- The sheaf of modules on the charts over $X$ given by a module $M$ on the scheme
$U$ of $X$. Its sections over $W → U$ are the global sections of the pullback of $M$ to $W$; these
form a sheaf by `hM`. -/
noncomputable def sliceAssociatedModule (M : (chartScheme X).Modules)
    (hM : Presheaf.IsSheaf ((topology B S hS F).over X)
      (DCAG.Sites.associatedPresheaf (chartScheme X) M (sliceToOver B S hS F X))) :
    SheafOfModules.{u} (sliceRingSheaf B S hS F hF X) :=
  DCAG.Sites.siteAssociatedModule (chartScheme X) M (sliceToOver B S hS F X)
    ((topology B S hS F).over X) (isSheaf_sliceStructurePresheaf B S hS F hF X) hM

/-- The sections over $W → U$ of the module on the slice given by $M$ are the global sections of the
pullback of $M$ to $W$. -/
@[simp]
theorem sliceAssociatedModule_presheaf (M : (chartScheme X).Modules)
    (hM : Presheaf.IsSheaf ((topology B S hS F).over X)
      (DCAG.Sites.associatedPresheaf (chartScheme X) M (sliceToOver B S hS F X))) :
    (sliceAssociatedModule B S hS F hF X M hM).val.presheaf =
      DCAG.Sites.associatedPresheaf (chartScheme X) M (sliceToOver B S hS F X) :=
  rfl

end AlgebraicGeometry.Space.SmallEtale

end

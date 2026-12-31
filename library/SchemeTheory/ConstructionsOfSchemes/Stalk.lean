/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Hom

/-!
# The comparison of a glued sheaf of modules with its charts, on sections

## Main results

* `AlgebraicGeometry.Scheme.Modules.instAdditiveRestrictFunctor`: restriction of sheaves of modules
  along an open immersion is additive.
* `DCAG.SheafOfModules.ModulesGlueData.chartIso_hom_app`: the isomorphism of the restriction of a
  glued sheaf with the sheaf of a chart, on sections.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- Restriction of sheaves of modules along an open immersion is additive. -/
instance instAdditiveRestrictFunctor : (restrictFunctor f).Additive :=
  Functor.additive_of_iso (restrictFunctorIsoPullback f).symm

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.SheafOfModules

section Scheme

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

namespace ModulesGlueData

/-- Over an open `V` of the `i`-th chart, the isomorphism of the glued sheaf with the `i`-th sheaf
is the identification of the sections of the glued sheaf over the image of `V`, followed by the
restriction along the equality of `V` with the preimage of its image. -/
theorem chartIso_hom_app (D : ModulesGlueData S f) (i : ι) (V : (Y i).Opens)
    (x : ToType (D.glued.val.obj (op (f i ''ᵁ V)))) :
    ((D.chartIso i).hom.val.app (op V)).hom x =
      (D.mod i).val.presheaf.map (eqToHom ((f i).preimage_image_eq V).symm).op
        ((D.chartSectionsIso i ((f i).image_le_opensRange V)).hom x) := rfl

end ModulesGlueData

end Scheme

end DCAG.SheafOfModules

end

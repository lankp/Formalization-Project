/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleEssSurjReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssentialImage

/-!
# Modules with a presentation on the small étale site

A sheaf of modules on the small étale site of a scheme `S` that has a presentation is the associated
module of a quasi-coherent module on `S`.

## Main results

* `AlgebraicGeometry.SmallEtale.hasSheafify_smallEtale`: abelian presheaves on the small étale site
  have an exact sheafification.
* `AlgebraicGeometry.SmallEtale.exists_isQuasicoherent_iso_associatedModule_of_presentation`:
  modules with a presentation are associated modules.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### A globally presented module on `S_étale` is an associated module -/

/-- Abelian presheaves on the small étale site of `S` have an exact sheafification. -/
instance hasSheafify_smallEtale : HasSheafify (topology B S hS) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- A sheaf of modules on the small étale site of `S` that has a presentation is isomorphic to
the associated module of a quasi-coherent module on `S`. -/
theorem exists_isQuasicoherent_iso_associatedModule_of_presentation
    {G : SheafOfModules.{u} (structureSheaf B S hS)} (P : G.Presentation) :
    ∃ G' : S.Modules, G'.IsQuasicoherent ∧
      Nonempty ((associatedModule B S hS).obj G' ≅ G) :=
  exists_isQuasicoherent_iso_associatedModule_of_cokernelFree B S hS
    ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π)
    (by simp) P.isColimit

end AlgebraicGeometry.SmallEtale

end

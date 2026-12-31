/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage

/-!
# The inverse image of the structure sheaf

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackModuleUnitIso`: the inverse image of the structure sheaf, as a
  sheaf of modules, is the structure sheaf of the inverse image.

## References

* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf

namespace DCAG.Sheaves.ToposPullback

/-! ## The unit comparison, at independent coefficient universes -/

section Unit

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'})

/-- The inverse image of the structure sheaf, as a sheaf of modules, is the structure sheaf of the
inverse image. -/
noncomputable def pullbackModuleUnitIso :
    SheafOfModules.unit (pullbackRingSheaf J Φ O) ≅
      (pullbackModuleFunctor J Φ O).obj (SheafOfModules.unit O) :=
  Iso.refl _

end Unit

end DCAG.Sheaves.ToposPullback

end

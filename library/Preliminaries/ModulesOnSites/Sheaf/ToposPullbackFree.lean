/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPullbackFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdditivityOfDirectAndInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The inverse image of a finite free sheaf of modules is finite free

Let `Φ : Sheaf K (Type ww) ⥤ Sheaf J (Type ww)` be a finite-product-preserving functor between
categories of sheaves of sets on two sites, let `O` be a sheaf of rings on `(D, K)`, and let
`DCAG.Sheaves.ToposPullback.pullbackModuleFunctor J Φ O` be the inverse-image functor on sheaves
of modules. The inverse image of a coproduct of finitely many copies of the structure sheaf is a
coproduct of the same number of copies of the inverse-image structure sheaf, and a finite family
of generating sections of a sheaf of modules transports to a family of generating sections of its
inverse image indexed by the same type.

## Main definitions

* `DCAG.Sheaves.ToposPullback.pullbackModuleUnitIso`: the inverse image of the structure sheaf,
  viewed as a module over itself, is the structure sheaf of the inverse-image ring.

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

/-- The inverse image of the structure sheaf, viewed as a module over itself, is the structure
sheaf of the inverse-image ring, with its module structure, at independent coefficient
universes. -/
noncomputable def pullbackModuleUnitIso :
    SheafOfModules.unit (pullbackRingSheaf J Φ O) ≅
      (pullbackModuleFunctor J Φ O).obj (SheafOfModules.unit O) :=
  Iso.refl _

end Unit

end DCAG.Sheaves.ToposPullback

end

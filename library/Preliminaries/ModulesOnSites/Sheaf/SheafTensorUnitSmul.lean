/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafTensorUnitSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Tensor

/-!
# Tensoring with the structure sheaf, and multiplication by a global section

Let `O` be a sheaf of commutative rings on a site and let `G` be a sheaf of `O`-modules. This
file proves the two facts about the endofunctor
`- ⊗_O G = (DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj G` that a base change of a
system of modules needs: that it carries the rank-one module `O` to `G`, and that it commutes
with multiplication by a compatible family of local sections of `O`.

## Main results

* `AlgebraicGeometry.SheafOfModules.sheafTensorRight_map_globalSectionToEnd`: **tensoring
  commutes with multiplication by a global section**, that is, `- ⊗_O G` carries the
  endomorphism `a ·` of a sheaf of modules to the endomorphism `a ·` of its tensor product
  with `G`.

## Implementation notes

`(DCAG.SheafOfModules.Tensor.sheafTensor O).flip.obj G` is the composite of the forgetful
functor to presheaves of modules, the objectwise tensor product
`PresheafOfModules.tensorObj` with `G`, and the sealed sheafification
`DCAG.SheafOfModules.Tensor.sheafification O`, so both statements are proved by descending to
presheaves.

For the first that is all there is to it: the objectwise tensor product with the unit presheaf
is the left unitor of the monoidal structure
`AlgebraicGeometry.SheafOfModules.monoidalCategoryAssociatedRing` on presheaves of modules, and
the sheafification of the presheaf underlying a sheaf is that sheaf, which is the counit of
`DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction` at it.

For the second, both sides are morphisms out of a sheafification, so they agree as soon as their
composites with the unit of `DCAG.SheafOfModules.Tensor.sheafificationAdjunction` do
(`DCAG.SheafOfModules.Tensor.sheafification_hom_ext`). Against the unit the left-hand side is
the objectwise statement `(a · x) ⊗ y = a · (x ⊗ y)` — `TensorProduct.smul_tmul'` — and the
right-hand side is the `O`-linearity of the unit. Multiplication by a family of local sections is
`DCAG.SheafOfModules.globalSectionToEnd`, an endomorphism of the *identity* functor of
`Mod(O)`, so no naturality square has to be checked for it: the two statements here are exactly
the two places where that endomorphism meets a functor that is not the identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w}) (G : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O))

section Smul

variable [∀ U, IsMulCommutative ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj U)]

open scoped IsMulCommutative

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- **Tensoring commutes with multiplication by a global section.** -/
theorem sheafTensorRight_map_globalSectionToEnd
    (a : ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj ⋙ forget RingCat.{w}).sections)
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).map
          ((DCAG.SheafOfModules.globalSectionToEnd
            (DCAG.SheafOfModules.Tensor.ringSheaf O) a).asHom.app M) =
      (DCAG.SheafOfModules.globalSectionToEnd
        (DCAG.SheafOfModules.Tensor.ringSheaf O) a).asHom.app
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).flip.obj G).obj M) := by
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext ?_
  refine (DCAG.SheafOfModules.Tensor.unit_comp_map _).trans ?_
  refine PresheafOfModules.hom_ext fun U => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  exact ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app
      (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).flip.obj G.val).obj
        M.val)).app U |>.hom.map_smul (a.val U) (x ⊗ₜ[(ringPresheaf O.obj).obj U] y)

end Smul

end AlgebraicGeometry.SheafOfModules

end

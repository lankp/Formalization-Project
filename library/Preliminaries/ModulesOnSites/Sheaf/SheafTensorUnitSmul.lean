/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafTensorUnitSmul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.FlatSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification

/-!
# Tensor products and multiplication by a global section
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
/-- The tensor product with `G` takes multiplication by a global section `a` on `M` to
multiplication by `a` on `M ⊗ G`. -/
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
  refine PresheafOfModules.hom_ext fun U ↦ ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  exact ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction O).unit.app
      (((PresheafOfModules.tensorBifunctor.{v, u, w, w, w} O.obj).flip.obj G.val).obj
        M.val)).app U |>.hom.map_smul (a.val U) (x ⊗ₜ[(ringPresheaf O.obj).obj U] y)

end Smul

end AlgebraicGeometry.SheafOfModules

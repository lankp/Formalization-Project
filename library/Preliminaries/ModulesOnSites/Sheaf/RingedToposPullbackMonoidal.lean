/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictBifunctor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit

/-!
# The comparison of the pullback of modules along a morphism of ringed topoi with tensor products

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalUnderlyingRingSheaf

namespace DCAG.SheafOfModules.RingedToposPullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

section Comparisons

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

/-- The morphism `f^*(F ⊗ G) ⟶ f^* F ⊗ f^* G`. -/
def pullbackTensorComparison (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.obj (F ⊗ G) ⟶
      f.pullbackModules.obj F ⊗ f.pullbackModules.obj G :=
  (DCAG.SheafOfModules.pullbackTensorIso f).hom.app (F, G)

/-- The isomorphism `f^*(F ⊗ G) ≅ f^* F ⊗ f^* G`. -/
def pullbackTensorComparisonIso (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    f.pullbackModules.obj (F ⊗ G) ≅
      f.pullbackModules.obj F ⊗ f.pullbackModules.obj G :=
  (DCAG.SheafOfModules.pullbackTensorIso f).app (F, G)

/-- `pullbackTensorComparisonIso` is `pullbackTensorComparison`. -/
theorem pullbackTensorComparisonIso_hom
    (F G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    (pullbackTensorComparisonIso f F G).hom = pullbackTensorComparison f F G :=
  rfl

/-- The isomorphism `f^* O_D ≅ O_C`. -/
def pullbackUnitComparison :
    f.pullbackModules.obj (𝟙_ (_root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))) ≅
      𝟙_ (_root_.SheafOfModules.{w} (Tensor.ringSheaf X.O)) :=
  (pullbackModulesObjUnitIso f).symm

/-- `pullbackTensorComparison` is natural. -/
private theorem pullbackTensorComparison_naturality
    {F F' G G' : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)} (v : F ⟶ F') (u : G ⟶ G') :
    pullbackTensorComparison f F G ≫ (f.pullbackModules.map v ⊗ₘ f.pullbackModules.map u) =
      f.pullbackModules.map (v ⊗ₘ u) ≫ pullbackTensorComparison f F' G' := by
  rw [Strict.tensorHom_eq_tensorSheafBifunctor_map Y.O v u,
    Strict.tensorHom_eq_tensorSheafBifunctor_map X.O (f.pullbackModules.map v)
      (f.pullbackModules.map u)]
  exact ((DCAG.SheafOfModules.pullbackTensorIso f).hom.naturality
    ((v, u) : ((F, G) : _ × _) ⟶ (F', G'))).symm

/-- `pullbackTensorComparison` is natural in the first variable. -/
theorem pullbackTensorComparison_naturality_left
    {F F' : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)} (v : F ⟶ F')
    (G : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) :
    pullbackTensorComparison f F G ≫
        (f.pullbackModules.map v ▷ f.pullbackModules.obj G) =
      f.pullbackModules.map (v ▷ G) ≫ pullbackTensorComparison f F' G := by
  simpa using pullbackTensorComparison_naturality f v (𝟙 G)

/-- `pullbackTensorComparison` is natural in the second variable. -/
theorem pullbackTensorComparison_naturality_right
    (F : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    {G G' : _root_.SheafOfModules.{w'} (Tensor.ringSheaf Y.O)} (u : G ⟶ G') :
    pullbackTensorComparison f F G ≫
        (f.pullbackModules.obj F ◁ f.pullbackModules.map u) =
      f.pullbackModules.map (F ◁ u) ≫ pullbackTensorComparison f F G' := by
  simpa using pullbackTensorComparison_naturality f (𝟙 F) u

end Comparisons

end DCAG.SheafOfModules.RingedToposPullback

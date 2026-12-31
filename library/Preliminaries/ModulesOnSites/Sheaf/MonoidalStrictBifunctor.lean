/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalStrictBifunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingPresheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# Tensor products of morphisms in the strict monoidal structure

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe w v u

namespace DCAG.SheafOfModules.Strict

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (O : Sheaf J CommRingCat.{w})

/-- The strict monoidal structure on sheaves of modules. -/
@[instance_reducible]
def monoidalUnderlyingRingSheaf :
    MonoidalCategory (_root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
  monoidalCategory O.obj (isSheaf_ringPresheaf O)

/-- The braiding of the strict monoidal structure. -/
@[instance_reducible]
def braidedUnderlyingRingSheaf :
    letI := monoidalUnderlyingRingSheaf O
    BraidedCategory (_root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O)) :=
  braidedCategory O.obj (isSheaf_ringPresheaf O)

attribute [local instance] monoidalUnderlyingRingSheaf

variable {F F' G G' : _root_.SheafOfModules.{w}
  (DCAG.SheafOfModules.Tensor.ringSheaf O)}

/-- The tensor product of two morphisms is that of `sheafTensor`. -/
theorem tensorHom_eq_tensorSheafBifunctor_map (a : F ⟶ F') (b : G ⟶ G') :
    a ⊗ₘ b =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map a).app G ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj F').map b :=
  (tensorHom_eq_sheafifyMap O.obj (isSheaf_ringPresheaf O) a b).trans
    (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map O a b).symm

/-- The tensor product `F ⊗ b` is that of `sheafTensor`. -/
theorem whiskerLeft_eq_tensorSheafBifunctor_map (F : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O)) (b : G ⟶ G') :
    F ◁ b =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map (𝟙 F)).app G ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj F).map b :=
  (MonoidalCategory.id_tensorHom F b).symm.trans
    (tensorHom_eq_tensorSheafBifunctor_map O (𝟙 F) b)

/-- The tensor product `a ⊗ G` is that of `sheafTensor`. -/
theorem whiskerRight_eq_tensorSheafBifunctor_map (a : F ⟶ F')
    (G : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    a ▷ G =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).map a).app G ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} O).obj F').map (𝟙 G) :=
  (MonoidalCategory.tensorHom_id a G).symm.trans
    (tensorHom_eq_tensorSheafBifunctor_map O a (𝟙 G))

end DCAG.SheafOfModules.Strict

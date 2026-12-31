/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/TensorExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.Categories.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPreservesColimits

/-!
# Exactness of tensoring a sheaf of modules with a fixed sheaf of modules

## Main results

* `DCAG.ProjTwistFunctor.additive_tensorRightFunctor`: tensoring with a fixed sheaf of modules is
  additive.
* `DCAG.ProjTwistFunctor.shortExact_map_tensorRightFunctor`: if tensoring with `L` is an
  equivalence, it carries short exact sequences to short exact sequences.

## References

* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 05ND](https://stacks.math.columbia.edu/tag/05ND)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u w

namespace DCAG.ProjTwistFunctor

section Additive

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- Tensoring with a fixed sheaf of modules is additive. -/
instance additive_tensorRightFunctor
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    Functor.Additive
      (C := SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩))
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
          L) where
  map_add {_ _} f g :=
    have := Adjunction.left_adjoint_additive (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩)
    (congrArg (DCAG.SheafOfModules.Tensor.sheafification _).map
      (PresheafOfModules.tensorHom_add_left f.val g.val (𝟙 L.val))).trans
      (Functor.map_add _)

/-- If tensoring with `L` is an equivalence, it carries short exact sequences to short exact
sequences. -/
theorem shortExact_map_tensorRightFunctor
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [(((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L)).IsEquivalence]
    {S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩))}
    (hS : S.ShortExact) :
    (S.map (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L))).ShortExact :=
  hS.map_of_exact _

end Additive

end DCAG.ProjTwistFunctor

end

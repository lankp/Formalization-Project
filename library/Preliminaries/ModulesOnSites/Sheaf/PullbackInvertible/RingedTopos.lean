/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackInvertible/RingedTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.Tags.StacksAttribute

/-!
# The inverse image of an invertible module

## References

* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

namespace DCAG.SheafOfModules

variable {X : AlgebraicGeometry.RingedTopos.{v, u, w}}
  {Y : AlgebraicGeometry.RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

/-- The inverse image of an invertible module along a morphism of ringed topoi is invertible. -/
@[stacks 0B8P, instance]
theorem isInvertible_pullbackModules_obj (f : RingedToposHom X Y)
    (L : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    [hL : IsInvertible Y.O.obj (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property L] :
    IsInvertible X.O.obj (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
      ((f.pullbackModules).obj L) := by
  obtain ⟨N, ⟨e⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (hO := (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property) L).mp hL
  refine (isInvertible_iff_exists_tensor_iso_unit
    (hO := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property)
    ((f.pullbackModules).obj L)).mpr ⟨(f.pullbackModules).obj N, ⟨?_⟩⟩
  exact ((pullbackTensorIso f).app (L, N)).symm ≪≫ (f.pullbackModules).mapIso e ≪≫
    (pullbackModulesObjUnitIso f).symm

end DCAG.SheafOfModules

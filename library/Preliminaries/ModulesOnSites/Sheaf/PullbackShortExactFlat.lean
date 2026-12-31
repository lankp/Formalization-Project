/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackShortExactFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Preliminaries.ModulesOnSites.Sheaf.PullbackRightExact
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.Sheaf.ExtendScalarsShortExactFree
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.PullbackFlatInverseImage
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
import Preliminaries.Tags.StacksAttribute

/-!
# Pullback of a short exact sequence with flat quotient

## References

* [Stacks Project, Tag 0G6R](https://stacks.math.columbia.edu/tag/0G6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u w v' u' w'

namespace DCAG.Sheaves.RingedToposModules

open DCAG.Sheaves.ToposPushforward (inverseImageRingSheaf)

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w'}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]
  (f : RingedToposHom X Y)

/-- Extension of scalars along `f♯` is additive. -/
instance extendScalarsFSharp_additive : (extendScalarsFSharp f).Additive := by
  rw [extendScalarsFSharp_eq_changeOfRings f]
  exact DCAG.FlatChangeOfRings.extendScalars_additive (fSharpCommRingSheaf f)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify Y.J AddCommGrpCat] [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')] in
/-- Extension of scalars along `f♯` takes a short exact sequence with flat third term to a short
exact sequence. -/
theorem shortExact_map_extendScalarsFSharp
    (T : ShortComplex (SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))))
    (hT : T.ShortExact)
    (hflat : SheafOfModules.IsFlat (O := inverseImageStructureCommRingSheaf f) T.X₃) :
    (T.map (extendScalarsFSharp f)).ShortExact :=
  DCAG.FlatChangeOfRings.shortExact_map_extendScalars (fSharpCommRingSheaf f) T hT hflat

/-- Pullback along a morphism of ringed topoi takes a short exact sequence with flat third term to a
short exact sequence. -/
@[stacks 0G6R, ega "IV 2.1.8" "(i), G' = O_{Y'}"]
theorem shortExact_map_pullbackModules
    (S : ShortComplex (SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (hS : S.ShortExact)
    (hflat : SheafOfModules.IsFlat (O := Y.O) S.X₃) :
    (S.map (f.pullbackModules)).ShortExact :=
  shortExact_map_extendScalarsFSharp f
    (S.map (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)))
    (shortExact_map_inverseImageModules f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) S hS)
    (isFlat_inverseImageModules_of_isFlat f S.X₃ hflat)

end DCAG.Sheaves.RingedToposModules

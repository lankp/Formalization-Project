/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingedLocalization/RingedToposHomModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom

/-!
# Two notions of a morphism of ringed topoi

A morphism of ringed topoi in `AlgebraicGeometry.RingedToposHom` is a morphism of topoi with a
morphism `O_D ⟶ f_* O_C` of sheaves of commutative rings. The inverse and direct images of sheaves
of modules are defined for `DCAG.Sheaves.RingedToposModules.RingedToposHom`, which has both
`O_D ⟶ f_* O_C` and `f⁻¹ O_D ⟶ O_C` as morphisms of sheaves of rings. This file gives the second
for the first.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom`: the morphism of the second kind.

## Main results

* `AlgebraicGeometry.RingedToposHom.ringSheafMap_ringFsharp`: its two morphisms of sheaves of
  rings are adjunct.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe w w' v u v' u'

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The morphism `f⁻¹ O_D ⟶ O_C` of sheaves of rings of a morphism `f` of ringed topoi. -/
noncomputable def ringFsharpInverseImage :
    inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf X.O :=
  (sheafCompose X.J (forget₂ CommRingCat.{w} RingCat.{w})).map f.fSharpInverseImage

/-- The morphism `O_D ⟶ f_* O_C` of sheaves of rings that is adjunct to `f⁻¹ O_D ⟶ O_C`. -/
noncomputable def ringFsharp :
    DCAG.SheafOfModules.Tensor.ringSheaf Y.O ⟶
      pushforwardRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (ringImageAdjunction f.toToposHom).homEquiv _ _ f.ringFsharpInverseImage

/-- The morphisms `O_D ⟶ f_* O_C` and `f⁻¹ O_D ⟶ O_C` are adjunct as morphisms of sheaves of sets.
-/
theorem ringSheafMap_ringFsharp :
    (sheafCompose Y.J (forget RingCat.{w'})).map f.ringFsharp =
      f.toToposHom.adj.homEquiv _ _
        ((sheafCompose X.J (forget RingCat.{w})).map f.ringFsharpInverseImage) :=
  Sheaf.hom_ext_sections fun _ _ ↦ rfl

/-- A morphism of ringed topoi as the datum for the inverse and direct images of sheaves of modules.
-/
noncomputable def toRingedToposModulesHom :
    DCAG.Sheaves.RingedToposModules.RingedToposHom X Y where
  toToposHom := f.toToposHom
  fSharp := f.ringFsharp
  fSharpInverseImage := f.ringFsharpInverseImage
  fSharp_adjunct := f.ringSheafMap_ringFsharp

/-- The morphism of topoi of `f.toRingedToposModulesHom` is that of `f`. -/
@[simp]
theorem toRingedToposModulesHom_toToposHom :
    f.toRingedToposModulesHom.toToposHom = f.toToposHom :=
  rfl

/-- The morphism `f⁻¹ O_D ⟶ O_C` of `f.toRingedToposModulesHom` is `f.ringFsharpInverseImage`. -/
@[simp]
theorem toRingedToposModulesHom_fSharpInverseImage :
    f.toRingedToposModulesHom.fSharpInverseImage = f.ringFsharpInverseImage :=
  rfl

end AlgebraicGeometry.RingedToposHom

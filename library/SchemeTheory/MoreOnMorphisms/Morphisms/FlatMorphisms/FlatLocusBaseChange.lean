/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/FlatLocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.ModuleIsoFlatness
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MoreOnMorphisms.Morphisms.Flat.FibrewiseFiber
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.Flat.OpenFlatLocus
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Tags.StacksAttribute

/-!
# The relative flat locus and base change

For a cartesian square of schemes, pullback preserves flatness of a quasi-coherent module
relative to the base at a point. Over a base morphism which is flat at the relevant point,
relative flatness also descends. Consequently the open flat locus of a finitely presented
quasi-coherent module over a morphism locally of finite presentation commutes with flat base
change.

For a morphism `f : X ⟶ Y` of schemes over a base `S` with `X` locally of finite presentation
over `S` and `Y` locally of finite type over `S`, and a quasi-coherent `𝒪_X`-module `F` of
finite presentation which is flat over `S`, the locus where `F` is flat over `Y` is open and its
formation commutes with an *arbitrary* base change `S' ⟶ S`, flat or not.

## Main results

* `AlgebraicGeometry.isFlatAt_pullback_fst_of_isFlatAt`: the first projection of a fibre
  product of schemes is flat at a point whenever the opposite base morphism is flat at the
  image of that point.

## Implementation notes

Preservation of relative flatness under an arbitrary base change is proved as
`AlgebraicGeometry.modulePullback_isFlatOverAt`, of which
`AlgebraicGeometry.modulePullback_isFlatOverAt_of_isFlatOverAt` is a restatement. The
identification of the two loci is
pointwise and needs no finite presentation hypotheses, while openness of the base-changed locus
follows from openness over the new base, since finite presentation of both the morphism and the
module is inherited by the base change.

Over an arbitrary, not necessarily flat, base morphism the identification of the two loci is
obtained by passing to the fibres over a point of the new base: flatness of the module over the
base lets the fibrewise criterion
`DCAG.Flatness.isFlatOverBaseAndFiberAt_iff` replace flatness over the intermediate scheme by
flatness on the fibre, and the comparison of fibres is a base change of an extension of residue
fields, hence flat. A point at which the stalk of the module vanishes lies in both loci, which is
why no nonvanishing hypothesis is needed.

The base change is presented by a cartesian square over the intermediate scheme together with one
presenting the intermediate scheme over the new base; pasting them exhibits the new source as the
base change of the old one.

## References

* [Stacks Project, Tag 047C](https://stacks.math.columbia.edu/tag/047C)
* [Stacks Project, Tag 05VJ](https://stacks.math.columbia.edu/tag/05VJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- The first projection out of a fibre product of schemes is flat at a point as soon as the
base morphism it is pulled back along is flat at the image of that point, since the local ring
of the fibre product is a localization of the tensor product of the local rings of the other
three corners. -/
public lemma isFlatAt_pullback_fst_of_isFlatAt
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (t : (Limits.pullback f g).carrier)
    (hg : IsFlatAt g.toLRSHom.toShHom ((Limits.pullback.snd f g).base t)) :
    IsFlatAt (Limits.pullback.fst f g).toLRSHom.toShHom t := by
  let pX : Limits.pullback f g ⟶ X := Limits.pullback.fst f g
  let pY : Limits.pullback f g ⟶ S' := Limits.pullback.snd f g
  let hsq : (pX ≫ f).base t = (pY ≫ g).base t :=
    congrArg (fun k : Limits.pullback f g ⟶ S => k.base t) Limits.pullback.condition
  let R := S.presheaf.stalk ((pX ≫ f).base t)
  let A := X.presheaf.stalk (pX.base t)
  let B := S'.presheaf.stalk (pY.base t)
  let C := (Limits.pullback f g).presheaf.stalk t
  let _ : Algebra R A := (f.stalkMap (pX.base t)).hom.toAlgebra
  let _ : Algebra R B :=
    ((eqToHom (congrArg S.presheaf.stalk hsq)) ≫ g.stalkMap (pY.base t)).hom.toAlgebra
  let _ : Module.Flat R B := by
    change (((g.stalkMap (pY.base t)).hom).comp
      (eqToHom (congrArg S.presheaf.stalk hsq)).hom).Flat
    exact RingHom.Flat.comp (.of_bijective (ConcreteCategory.bijective_of_isIso _)) hg
  obtain ⟨φ, hleft, -, M, hlocal⟩ := BaseChangeStalk.pullback_stalk_isLocalization f g t
  let T := TensorProduct R A B
  let _ : Algebra T C := φ.toAlgebra
  let _ : IsLocalization M C := hlocal
  let _ : Algebra A T := inferInstance
  let _ : Algebra A C := (φ.comp (algebraMap A T)).toAlgebra
  let _ : IsScalarTower A T C := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module.Flat A T := inferInstance
  let _ : Module.Flat T C := IsLocalization.flat C M
  have hAC : Module.Flat A C := Module.Flat.trans A T C
  change (φ.comp (algebraMap A T)).Flat at hAC
  change ((pX.stalkMap t).hom).Flat
  rw [← hleft]
  exact hAC

end AlgebraicGeometry

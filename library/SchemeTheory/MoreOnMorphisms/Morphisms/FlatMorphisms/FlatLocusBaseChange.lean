/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/FlatLocusBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange

/-!
# The relative flat locus and base change

The pullback of a quasi-coherent module which is flat over the base at a point is flat over the new
base at every point over it, and the converse holds if the morphism of bases is flat. So the
formation of the flat locus of a finitely presented quasi-coherent module commutes with flat base
change.

Let `f : X ⟶ Y` be a morphism over `S` with `X` locally of finite presentation and `Y` locally of
finite type over `S`, and let `F` be a quasi-coherent `𝒪_X`-module of finite presentation, flat over
`S`. The locus where `F` is flat over `Y` is open, and its formation commutes with arbitrary base
change `S' ⟶ S`.

## Main results

* `AlgebraicGeometry.isFlatAt_pullback_fst_of_isFlatAt`: a base change of a morphism is flat at the
  points over which the morphism is flat.

## References

* [Stacks Project, Lemma 37.15.2 (Tag 047C)](https://stacks.math.columbia.edu/tag/047C)
* [Stacks Project, Lemma 37.16.5 (Tag 05VJ)](https://stacks.math.columbia.edu/tag/05VJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- The first projection out of a fibre product of schemes is flat at a point as soon as the base
morphism it is pulled back along is flat at the image of that point, since the local ring of the
fibre product is a localization of the tensor product of the local rings of the other three
corners. -/
lemma isFlatAt_pullback_fst_of_isFlatAt
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (t : (Limits.pullback f g).carrier)
    (hg : IsFlatAt g.toLRSHom.toShHom ((Limits.pullback.snd f g).base t)) :
    IsFlatAt (Limits.pullback.fst f g).toLRSHom.toShHom t := by
  let pX : Limits.pullback f g ⟶ X := Limits.pullback.fst f g
  let pY : Limits.pullback f g ⟶ S' := Limits.pullback.snd f g
  let hsq : (pX ≫ f).base t = (pY ≫ g).base t :=
    congrArg (fun k : Limits.pullback f g ⟶ S ↦ k.base t) Limits.pullback.condition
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

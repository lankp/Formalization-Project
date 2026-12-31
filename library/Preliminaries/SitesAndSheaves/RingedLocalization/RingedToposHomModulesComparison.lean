/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingedLocalization/RingedToposHomModulesComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules

/-!
# The two morphisms of ringed topoi of modules agree

`AlgebraicGeometry.RingedToposHom.toModulesHom` and
`AlgebraicGeometry.RingedToposHom.toRingedToposModulesHom` give the datum for the inverse and
direct images of sheaves of modules along a morphism of ringed topoi (Stacks 01D3). The first uses
the adjunction `f⁻¹ ⊣ f_*` for sheaves of rings, the second the one for sheaves of commutative
rings. They are equal.

## Main results

* `AlgebraicGeometry.RingedToposHom.toModulesHom_eq_toRingedToposModulesHom`: the two data are
  equal.
* `AlgebraicGeometry.RingedToposHom.pullbackModules_eq_pullbackModules_toRingedToposModulesHom`:
  so are the inverse images of sheaves of modules.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

/-- The bijection of an adjunction that is restricted along fully faithful functors is that of the
original adjunction, up to the two comparison isomorphisms. -/
theorem _root_.CategoryTheory.Adjunction.map_restrictFullyFaithful_homEquiv
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    {iC : C ⥤ C'} {iD : D ⥤ D'} {L' : C' ⥤ D'} {R' : D' ⥤ C'} (adj : L' ⊣ R')
    (hiC : iC.FullyFaithful) (hiD : iD.FullyFaithful) {L : C ⥤ D} {R : D ⥤ C}
    (comm1 : iC ⋙ L' ≅ L ⋙ iD) (comm2 : iD ⋙ R' ≅ R ⋙ iC) {X : C} {Y : D}
    (f : L.obj X ⟶ Y) :
    iC.map ((adj.restrictFullyFaithful hiC hiD comm1 comm2).homEquiv X Y f) =
      adj.homEquiv _ _ (comm1.hom.app X ≫ iD.map f) ≫ comm2.hom.app Y := by
  rw [Adjunction.restrictFullyFaithful_homEquiv_apply, Functor.FullyFaithful.map_preimage,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, Category.assoc]

section Comparison

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The two morphisms `f⁻¹ O_D ⟶ O_C` of sheaves of rings are equal. -/
theorem fSharpInverseImageRing_eq_ringFsharpInverseImage :
    f.fSharpInverseImageRing = f.ringFsharpInverseImage := by
  have key : ∀ g : (inverseImageCommRingFunctor f.toToposHom).obj Y.O ⟶ X.O,
      (DCAG.forgetCommRingSheaf Y.J).map
          ((commRingImageAdjunction f.toToposHom).homEquiv Y.O X.O g) =
        (ringImageAdjunction f.toToposHom).homEquiv _ _
          ((DCAG.forgetCommRingSheaf X.J).map g) := by
    intro g
    rw [commRingImageAdjunction, Adjunction.map_restrictFullyFaithful_homEquiv]
    have h₁ : (forgetCommRingSheafCompPullbackIso X.J f.toToposHom.inverseImage).hom.app Y.O ≫
        (DCAG.forgetCommRingSheaf X.J).map g = (DCAG.forgetCommRingSheaf X.J).map g :=
      Category.id_comp _
    rw [h₁]
    exact Category.comp_id _
  have h := key f.fSharpInverseImage
  rw [show (commRingImageAdjunction f.toToposHom).homEquiv Y.O X.O f.fSharpInverseImage =
    f.fSharp from ((commRingImageAdjunction f.toToposHom).homEquiv Y.O X.O).apply_symm_apply
      f.fSharp] at h
  unfold fSharpInverseImageRing
  rw [show f.structureRingMap = (DCAG.forgetCommRingSheaf Y.J).map f.fSharp from rfl, h]
  exact Equiv.symm_apply_apply _ _

/-- The two morphisms `O_D ⟶ f_* O_C` of sheaves of rings are equal. -/
theorem fSharpRing_eq_ringFsharp : f.structureRingMap = f.ringFsharp := by
  unfold ringFsharp
  rw [← fSharpInverseImageRing_eq_ringFsharpInverseImage, fSharpInverseImageRing]
  exact (Equiv.apply_symm_apply _ _).symm

/-- The data `f.toModulesHom` and `f.toRingedToposModulesHom` are equal. -/
theorem toModulesHom_eq_toRingedToposModulesHom :
    f.toModulesHom = f.toRingedToposModulesHom := by
  unfold toModulesHom toRingedToposModulesHom
  congr 1
  · exact f.fSharpRing_eq_ringFsharp
  · exact f.fSharpInverseImageRing_eq_ringFsharpInverseImage

/-- The inverse image of sheaves of modules along `f.toModulesHom` is the one along
`f.toRingedToposModulesHom`. -/
theorem pullbackModules_eq_pullbackModules_toRingedToposModulesHom
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    f.toModulesHom.pullbackModules =
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules f.toRingedToposModulesHom :=
  congrArg (fun g ↦ DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules g)
    (toModulesHom_eq_toRingedToposModulesHom f)

end Comparison

end AlgebraicGeometry.RingedToposHom

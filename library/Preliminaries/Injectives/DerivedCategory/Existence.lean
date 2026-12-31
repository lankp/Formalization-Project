/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/DerivedCategory/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Localization.LocallySmall
public import Mathlib.CategoryTheory.Quotient.LocallySmall
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of a Grothendieck abelian category

## Main results

* `DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian`: a Grothendieck abelian category
  that is locally small in a universe `w` has a derived category with morphisms in `w`.

## References

* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w' w v u

namespace DCAG.Injectives

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- A Grothendieck abelian category that is locally small in the universe `w` has a derived
category with morphisms in `w`. -/
@[stacks 079Q "existence of the derived category", instance_reducible]
noncomputable def hasDerivedCategoryOfIsGrothendieckAbelian
    [inst_groth : IsGrothendieckAbelian.{w} C] :
    HasDerivedCategory.{w} C := by
  let : HasDerivedCategory.{max u v} C := HasDerivedCategory.standard C
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let qh := DerivedCategory.Qh (C := C)
  have : LocallySmall.{w} (HomotopyCategory C (ComplexShape.up ℤ)) :=
    CategoryTheory.Quotient.instLocallySmall (homotopic C (ComplexShape.up ℤ))
  let : qh.EssSurj :=
    Localization.essSurj qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  let : LocallySmall.{w, max u v, max u v} (DerivedCategory C) := by
    refine ⟨fun X Y ↦ ?_⟩
    obtain ⟨A, ⟨eA⟩⟩ := Functor.EssSurj.mem_essImage qh X
    obtain ⟨B, ⟨eB⟩⟩ := Functor.EssSurj.mem_essImage qh Y
    obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective B
    let R := (kInjectiveResolutionFunctor C).obj L
    let η := (kInjectiveResolutionInclusion C).app L
    let i := DerivedCategory.quotientCompQhIso C
    let eη : qh.obj (q.obj L) ≅ qh.obj (q.obj R) :=
      i.app L ≪≫ asIso (DerivedCategory.Q.map η) ≪≫ (i.app R).symm
    let eY : qh.obj (q.obj R) ≅ Y := eη.symm ≪≫ eB
    let hbij := CochainComplex.IsKInjective.Qh_map_bijective A R
    let preimage (f : X ⟶ Y) : A ⟶ q.obj R :=
      Classical.choose (hbij.surjective (eA.hom ≫ f ≫ eY.inv))
    have preimage_spec (f : X ⟶ Y) :
        qh.map (preimage f) = eA.hom ≫ f ≫ eY.inv :=
      Classical.choose_spec (hbij.surjective (eA.hom ≫ f ≫ eY.inv))
    refine small_of_injective (f := preimage) fun f g hfg ↦ ?_
    apply (Iso.homCongr eA.symm eY.symm).injective
    simpa only [Iso.homCongr_apply, Iso.symm_inv, Iso.symm_hom] using
      (preimage_spec f).symm.trans ((congrArg qh.map hfg).trans (preimage_spec g))
  exact MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) DerivedCategory.Q

add_to_stacks 079Q "modules over a ring" instIsGrothendieckAbelianModuleCat
add_to_stacks 079Q "sheaves of modules on a ringed site"
  SheafOfModules.instIsGrothendieckAbelian
add_to_sga "3 I 3.2.1" "special case" SheafOfModules.instIsGrothendieckAbelian
add_to_sga "4 II 6.7" "special case" SheafOfModules.instIsGrothendieckAbelian
add_to_sga "6 I 1.3" "partial" SheafOfModules.instIsGrothendieckAbelian

end DCAG.Injectives

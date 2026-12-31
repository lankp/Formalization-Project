/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Charts for the norm of an invertible module

## Main definitions

* `DCAG.Divisors.HasTrivializingTargetCover`: for a morphism `f : X ⟶ Y` and an invertible module
  `L` on `X`, opens `V` with `L` trivial on `f⁻¹V` cover `Y`.
* `DCAG.Divisors.NormChart`: such an open with a trivialization.

## References

* [Stacks Project, Tag 0BCY](https://stacks.math.columbia.edu/tag/0BCY)
* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
* [Stacks Project, Tag 0BD1](https://stacks.math.columbia.edu/tag/0BD1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.SheafOfModules

universe u

namespace DCAG.Divisors

open DCAG.Norm (MorphismNormMap IsDeterminantNorm)

variable {X Y : Scheme.{u}}

/-! ### Charts -/

/-- A target open over which `L` becomes trivial on the inverse image, together with the
trivialization. -/
def NormChart (f : X ⟶ Y) (L : X.Modules) :=
  {U : Y.Opens //
    Nonempty (L.restrict (f ⁻¹ᵁ U).ι ≅ _root_.SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)}

/-- Every point of the target has an open neighbourhood on whose inverse image `L` is trivial. This
holds for `L` invertible and a finite morphism ([Stacks, Tag 0BUT]). -/
def HasTrivializingTargetCover (f : X ⟶ Y) (L : X.Modules) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
    Nonempty (L.restrict (f ⁻¹ᵁ U).ι ≅ _root_.SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)

/-- The chart trivialization, read as a generating section of the restricted module on the top
open of the inverse-image subscheme. -/
noncomputable def normChartGenerator (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    GeneratorSections (f ⁻¹ᵁ i.val).toScheme.toRingedSpace (L.restrict (f ⁻¹ᵁ i.val).ι) ⊤ :=
  generatorOfIso _ (Classical.choice i.property)

/-- The chart basis, read as a section of `L` over the image of the top open. -/
noncomputable def normChartSection (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    Γ(L, (f ⁻¹ᵁ i.val).ι ''ᵁ (⊤ : ((f ⁻¹ᵁ i.val).toScheme).Opens)) :=
  (L.restrictAppIso (f ⁻¹ᵁ i.val).ι ⊤).hom (normChartGenerator f L i).val

/-- The image of the top open of the inverse-image subscheme is the inverse-image open itself,
so the chart basis is a section over `f ⁻¹ᵁ U`. -/
noncomputable def normChartSectionOnPreimage (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    Γ(L, f ⁻¹ᵁ i.val) :=
  L.val.map (eqToHom (f ⁻¹ᵁ i.val).ι_image_top.symm).op (normChartSection f L i)

/-- The chart basis generates `L` over the image of each open of the inverse-image subscheme. -/
private theorem bijective_smul_map_normChartSection (f : X ⟶ Y) (L : X.Modules)
    (i : NormChart f L) (W : (f ⁻¹ᵁ i.val).toScheme.Opens) (y : Γ(L, (f ⁻¹ᵁ i.val).ι ''ᵁ W))
    (hy : L.val.restrictₛₗ (homOfLE ((f ⁻¹ᵁ i.val).ι.image_mono (le_top : W ≤ ⊤))).op
      (normChartSection f L i) = y) :
    Function.Bijective fun r : Γ(X, (f ⁻¹ᵁ i.val).ι ''ᵁ W) ↦ r • y := by
  let B := f ⁻¹ᵁ i.val
  let g := normChartGenerator f L i
  let eR := (B.ι.appIso W).commRingCatIsoToRingEquiv
  let eM := L.restrictAppIso B.ι W
  let xW := (L.restrict B.ι).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g.val
  have hsection : eM.hom xW = y :=
    (congrArg (fun q ↦ q g.val)
      (Scheme.Modules.map_restrictAppIso_hom B.ι L ((homOfLE (le_top : W ≤ ⊤)).op))).trans hy
  have hsmul (r : Γ(X, B.ι ''ᵁ W)) : eM.hom ((eR r) • xW) = (L.smul r).asHom (eM.hom xW) := by
    have hs := Scheme.Modules.smul_restrictAppIso_hom_apply B.ι L W (eR r) xW
    rwa [show (B.ι.appIso W).inv (eR r) = r from eR.symm_apply_apply r] at hs
  have hfun : (fun r : Γ(X, B.ι ''ᵁ W) ↦ r • y) = fun r ↦ eM.hom ((eR r) • xW) :=
    funext fun r ↦ (congrArg (r • ·) hsection.symm).trans (hsmul r).symm
  exact hfun.symm ▸ (ConcreteCategory.bijective_of_isIso eM.hom).comp
    ((g.property W le_top).comp eR.bijective)

/-- The chart basis, read as a section of `L` on `f ⁻¹ᵁ U`, is a generator there. -/
noncomputable def normChartSourceGenerator (f : X ⟶ Y) (L : X.Modules) (i : NormChart f L) :
    GeneratorSections X.toRingedSpace L (f ⁻¹ᵁ i.val) where
  val := normChartSectionOnPreimage f L i
  property V hV := by
    let W : (f ⁻¹ᵁ i.val).toScheme.Opens := (opensRestrict (f ⁻¹ᵁ i.val)).symm ⟨V, hV⟩
    have hW : (f ⁻¹ᵁ i.val).ι ''ᵁ W = V :=
      congrArg Subtype.val ((opensRestrict (f ⁻¹ᵁ i.val)).apply_symm_apply ⟨V, hV⟩)
    clear_value W
    subst hW
    exact bijective_smul_map_normChartSection f L i W _
      ((PresheafOfModules.congr_map_apply L.val (Subsingleton.elim _ _) _).trans
        (PresheafOfModules.map_comp_apply L.val (eqToHom (f ⁻¹ᵁ i.val).ι_image_top.symm).op
          (homOfLE hV).op (normChartSection f L i)))

end DCAG.Divisors

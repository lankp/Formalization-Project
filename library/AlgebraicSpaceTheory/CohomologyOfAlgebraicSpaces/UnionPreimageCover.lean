/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/UnionPreimageCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibrePowerValuativeLift
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SchemeImageSite
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Descent.AssociatedModule.PresheafPullback
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.QuasiCoherentSectionsModule
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.Descent.SectionsPullbackComparison.GeneratingFamily
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# The union of the preimages of an open subscheme under finitely many morphisms

## Main definitions

* `AlgebraicGeometry.Space.unionPreimageObj`: for morphisms `gᵢ : Z ⟶ Y` and an open `W ⊆ Y`, the
  open subscheme `⋃ᵢ gᵢ⁻¹(W)` of `Z`, as an object of the big fppf site.
* `AlgebraicGeometry.Space.unionPreimageIncl`: the inclusion of `gᵢ⁻¹(W)` in it.

## Main results

* `AlgebraicGeometry.isProper_imageι_comp_overProdπ`: the projections of the scheme-theoretic
  image of a morphism to a finite fibre product of proper schemes are proper.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `h` be a morphism to a finite fibre product of proper schemes over `T`. The projections of
its scheme-theoretic image to the factors are proper. -/
theorem isProper_imageι_comp_overProdπ {T : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ T) [∀ i, IsProper (g i)] {V : Scheme.{u}}
    (h : V ⟶ (DCAG.Chow.overProd g).left) (i : Fin n) :
    IsProper (h.imageι ≫ DCAG.Chow.overProdπ g i) :=
  have _ := isProper_overProdπ g i
  inferInstance

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (Z : BigFppfOver B S hS) {Y : Scheme.{u}} {n : ℕ}
    (g : Fin n → (Z.left.obj ⟶ Y)) (W : Y.Opens)

/-- The open subset `⋃ᵢ gᵢ⁻¹(W)` of `Z`. -/
def unionPreimageOpens : Z.left.obj.Opens := ⨆ i, g i ⁻¹ᵁ W

/-- A point lies in `⋃ᵢ gᵢ⁻¹(W)` if and only if some `gᵢ` maps it into `W`. -/
theorem mem_unionPreimageOpens (x : Z.left.obj) :
    x ∈ unionPreimageOpens B S hS Z g W ↔ ∃ i, (g i).base x ∈ W :=
  Opens.mem_iSup

/-- The set `gᵢ⁻¹(W)` is contained in the union. -/
theorem preimage_le_unionPreimageOpens (i : Fin n) :
    g i ⁻¹ᵁ W ≤ unionPreimageOpens B S hS Z g W :=
  le_iSup (fun i ↦ g i ⁻¹ᵁ W) i

/-- The open subscheme `⋃ᵢ gᵢ⁻¹(W)` of `Z`, as an object of the site. -/
def unionPreimageObj : BigFppfOver B S hS :=
  BigFppfOver.openSubObj B S hS Z (unionPreimageOpens B S hS Z g W)

/-- The open subscheme `gᵢ⁻¹(W)` of `Z`, as an object of the site. -/
def preimageObj (i : Fin n) : BigFppfOver B S hS :=
  BigFppfOver.openSubObj B S hS Z (g i ⁻¹ᵁ W)

/-- The inclusion of `gᵢ⁻¹(W)` in the union, as a morphism of the site. -/
def unionPreimageIncl (i : Fin n) : preimageObj B S hS Z g W i ⟶ unionPreimageObj B S hS Z g W :=
  Over.homMk
    (ObjectProperty.homMk
      (X := B.obj (BigFppfOver.contains_opens B Z.left.property (g i ⁻¹ᵁ W)))
      (Y := B.obj (BigFppfOver.contains_opens B Z.left.property
        (unionPreimageOpens B S hS Z g W)))
      (Z.left.obj.homOfLE (preimage_le_unionPreimageOpens B S hS Z g W i)))
    (by
      apply ObjectProperty.hom_ext
      change Z.left.obj.homOfLE (preimage_le_unionPreimageOpens B S hS Z g W i) ≫
        (unionPreimageOpens B S hS Z g W).ι ≫ Z.hom.hom = (g i ⁻¹ᵁ W).ι ≫ Z.hom.hom
      rw [← Category.assoc, Scheme.homOfLE_ι])

/-- The morphism of schemes underlying `unionPreimageIncl` is the inclusion. -/
theorem unionPreimageIncl_toScheme (i : Fin n) :
    (BigFppfOver.toScheme B S hS).map (unionPreimageIncl B S hS Z g W i) =
      Z.left.obj.homOfLE (preimage_le_unionPreimageOpens B S hS Z g W i) :=
  rfl

/-- The inclusion of `gᵢ⁻¹(W)` in the union is an open immersion. -/
theorem isOpenImmersion_unionPreimageIncl (i : Fin n) :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (unionPreimageIncl B S hS Z g W i)) :=
  inferInstanceAs (_root_.AlgebraicGeometry.IsOpenImmersion
    (Z.left.obj.homOfLE (preimage_le_unionPreimageOpens B S hS Z g W i)))

end Space

end AlgebraicGeometry

end

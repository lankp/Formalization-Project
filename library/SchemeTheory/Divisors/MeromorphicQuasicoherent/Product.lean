/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MeromorphicQuasicoherent/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import SchemeTheory.Divisors.GenericPointSheaf.ProductSections
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Basic

/-!
# Quasi-coherence of the generic-point product

The generic-point product of Stacks Tags 0EMF, 02OW and 0EMH is quasi-coherent as soon as each
quasi-compact open of the scheme has finitely many irreducible components. Quasi-coherence is local
on the base, and on an affine open only the finitely many generic points lying in that open
contribute, so the restriction of the product there is a finite product of quasi-coherent modules.

## Main results

* `DCAG.AlgebraicGeometry.MeromorphicQuasicoherent.isQuasicoherent_pi`: a product of
  quasi-coherent modules indexed by a finite type is quasi-coherent.

## Implementation notes

The sections of a product of `𝒪_X`-modules over an open set are the product of the sections of the
factors, through `DCAG.AlgebraicGeometry.GenericPointSheaf.productSectionsIso`; this is what
makes the comparison morphism out of the restricted product checkable on sections, by exactly the
argument of `DCAG.AlgebraicGeometry.GenericPointProduct.isIso_decomposition`. Dropping the
factors which vanish on the open set loses nothing, because a product of modules over a
subsingleton index-subfamily is a subsingleton.

A finite product is a finite coproduct through the biproduct, and coproducts of quasi-coherent
modules are quasi-coherent for an arbitrary index type. `HasFiniteBiproducts` is not an instance
in Mathlib — `CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts` is kept a theorem —
so it is supplied here as a local instance.

## References

* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
* [Stacks Project, Tag 0EMH](https://stacks.math.columbia.edu/tag/0EMH)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.MeromorphicQuasicoherent

open DCAG.AlgebraicGeometry.GenericPointDecomposition
open DCAG.AlgebraicGeometry.GenericPointGluing
open DCAG.AlgebraicGeometry.GenericPointSheaf

/-! ### Sections of a product -/

variable {Y : Scheme.{u}} {ι : Type u}

/-- The sections, over an open set, of a product of `𝒪_Y`-modules, as the dependent function type
of the sections of the factors. -/
noncomputable def sectionsPi (G : ι → Y.Modules) (U : Y.Opens) :
    (sectionsFunctor Y U).obj (∏ᶜ G) ≅
      ModuleCat.of (Y.ringCatSheaf.obj.obj (op U))
        (∀ i : ι, (sectionsFunctor Y U).obj (G i)) :=
  productSectionsIso G U ≪≫ ModuleCat.piIsoPi _

/-- The `i`-th component of the image of a section of a product under `sectionsPi` is the image
of that section under the `i`-th projection. -/
theorem sectionsPi_hom_apply (G : ι → Y.Modules) (U : Y.Opens)
    (x : (sectionsFunctor Y U).obj (∏ᶜ G)) (i : ι) :
    (sectionsPi G U).hom x i = (sectionsFunctor Y U).map (Pi.π G i) x := by
  have h1 : (ModuleCat.piIsoPi fun i ↦ (sectionsFunctor Y U).obj (G i)).hom
      ((productSectionsIso G U).hom x) i =
      (Pi.π (fun i ↦ (sectionsFunctor Y U).obj (G i)) i) ((productSectionsIso G U).hom x) :=
    ConcreteCategory.congr_hom
      (ModuleCat.piIsoPi_hom_ker_subtype (fun i ↦ (sectionsFunctor Y U).obj (G i)) i)
      ((productSectionsIso G U).hom x)
  have h2 : (productSectionsIso G U).hom ≫
      Pi.π (fun i ↦ (sectionsFunctor Y U).obj (G i)) i =
      (sectionsFunctor Y U).map (Pi.π G i) := by
    rw [productSectionsIso, PreservesProduct.iso_hom, piComparison, Pi.lift_comp_π]
  exact h1.trans (by rw [← ConcreteCategory.comp_apply, h2])

/-- Evaluation on an open set, as a functor to modules over the ring of sections, agrees on
elements with the application of a morphism to sections. -/
theorem sectionsFunctor_map_apply {M N : Y.Modules} (φ : M ⟶ N) (U : Y.Opens)
    (x : (sectionsFunctor Y U).obj M) : (sectionsFunctor Y U).map φ x = φ.app U x := rfl

/-- A section of a product of `𝒪_Y`-modules over an open set is determined by its family of
components, and any family of components arises from one. -/
theorem bijective_piApp (G : ι → Y.Modules) (U : Y.Opens) :
    Function.Bijective (fun (x : Γ(∏ᶜ G, U)) (i : ι) ↦ (Pi.π G i).app U x) := by
  have h := ConcreteCategory.bijective_of_isIso (sectionsPi G U).hom
  have key : ∀ x, (fun i ↦ (Pi.π G i).app U x) = (sectionsPi G U).hom x := fun x ↦
    funext fun i ↦ ((sectionsPi_hom_apply G U x i).trans
      (sectionsFunctor_map_apply (Pi.π G i) U x)).symm
  exact ⟨fun a b hab ↦ h.1 ((key a).symm.trans (hab.trans (key b))),
    fun v ↦ (h.2 v).imp fun a ha ↦ (key a).trans ha⟩

/-! ### A product of quasi-coherent modules indexed by a finite type -/

/-- A product of quasi-coherent modules indexed by a finite type is quasi-coherent: it is the
biproduct, hence the coproduct, of the same family. -/
theorem isQuasicoherent_pi [Finite ι] (G : ι → Y.Modules)
    (hG : ∀ i, (G i).IsQuasicoherent) : (∏ᶜ G).IsQuasicoherent :=
  let : Fintype ι := Fintype.ofFinite ι
  let : HasFiniteBiproducts Y.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  let : ∀ i, (G i).IsQuasicoherent := hG
  (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    ((biproduct.isoCoproduct G).symm ≪≫ biproduct.isoProduct G)
    (QuasicoherentColimits.isQuasicoherent_sigma G)

end DCAG.AlgebraicGeometry.MeromorphicQuasicoherent

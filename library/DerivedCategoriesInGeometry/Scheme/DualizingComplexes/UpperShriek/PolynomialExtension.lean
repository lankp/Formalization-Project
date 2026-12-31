/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/PolynomialExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Basic

/-!
# Derived base change to the polynomial algebra of a presentation

Let `P` be the polynomial algebra of a polynomial presentation of a ring homomorphism `R → A`.  As
`P` is flat over `R`, the cohomology of `K ⊗_R^L P` is `Hⁱ(K) ⊗_R P`.  So `- ⊗_R^L P` preserves
boundedness on each side and finiteness of the cohomology, as used in [Stacks, Tag 0BZK].

## Main definitions

* `Dualizing.PolynomialPresentation.derivedExtensionHomologyIso`: `Hⁱ(K ⊗_R^L P) ≅ Hⁱ(K) ⊗_R P`.

## Main results

* `Dualizing.PolynomialPresentation.derivedExtension_isBoundedBelow`: bounded below complexes.
* `Dualizing.PolynomialPresentation.derivedExtension_isBoundedAbove`: bounded above complexes.
* `Dualizing.PolynomialPresentation.derivedExtension_derivedCategoryB`: `D_Coh`.
* `Dualizing.PolynomialPresentation.derivedExtension_derivedCategoryBPlus`: `D⁺_Coh`.
* `Dualizing.PolynomialPresentation.derivedExtension_derivedCategoryBMinus`: `D⁻_Coh`.

## Implementation notes

A coherent module is a finite one, as over a Noetherian ring.  No ring is assumed Noetherian.

## References

* [Stacks Project, Tag 0BZK](https://stacks.math.columbia.edu/tag/0BZK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

namespace PolynomialPresentation

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- **The cohomology of `K ⊗_R^L P` is `Hⁱ(K) ⊗_R P`** for the polynomial algebra `P` of a
presentation. -/
noncomputable def derivedExtensionHomologyIso (p : PolynomialPresentation f)
    (K : DerivedCategory (ModuleCat.{max v u} R)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.Poly) i).obj
        (p.derivedExtension.{u, v}.obj K) ≅
      (ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K) :=
  letI : PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, v} _ p.flat_C
  (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso
    (ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)) i).app K

/-- If `Hⁱ(K) = 0`, then `Hⁱ(K ⊗_R^L P) = 0`. -/
private theorem isZero_homology_derivedExtension (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)} {i : ℤ}
    (h : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} p.Poly) i).obj
      (p.derivedExtension.{u, v}.obj K)) :=
  ((ModuleCat.extendScalars.{u, u, max v u}
    (MvPolynomial.C : R →+* p.Poly)).map_isZero h).of_iso
      (p.derivedExtensionHomologyIso.{u, v} K i)

/-- If `K` is bounded below, so is `K ⊗_R^L P`. -/
theorem derivedExtension_isBoundedBelow (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow (p.derivedExtension.{u, v}.obj K) :=
  hK.imp fun _ h i hi ↦ p.isZero_homology_derivedExtension.{u, v} (h i hi)

/-- If `K` is bounded above, so is `K ⊗_R^L P`. -/
theorem derivedExtension_isBoundedAbove (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.IsBoundedAbove K) :
    DerivedCategoryB.IsBoundedAbove (p.derivedExtension.{u, v}.obj K) :=
  hK.imp fun _ h i hi ↦ p.isZero_homology_derivedExtension.{u, v} (h i hi)

/-- If the cohomology modules of `K` are finite, so are those of `K ⊗_R^L P`. -/
theorem derivedExtension_derivedCategoryB (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryB
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryB
      (fun M : ModuleCat.{max v u} p.Poly ↦ Module.Finite p.Poly M)
      (p.derivedExtension.{u, v}.obj K) := by
  intro i
  let : Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K) := hK i
  have : Module.Finite p.Poly
      ((ModuleCat.extendScalars.{u, u, max v u} (MvPolynomial.C : R →+* p.Poly)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K)) := by
    let : Algebra R p.Poly := (MvPolynomial.C : R →+* p.Poly).toAlgebra
    exact Module.Finite.base_change R p.Poly
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} R) i).obj K)
  exact Module.Finite.equiv (p.derivedExtensionHomologyIso.{u, v} K i).symm.toLinearEquiv

/-- If `K` is in `D⁺_Coh(R)`, then `K ⊗_R^L P` is in `D⁺_Coh(P)`. -/
theorem derivedExtension_derivedCategoryBPlus (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBPlus
      (fun M : ModuleCat.{max v u} p.Poly ↦ Module.Finite p.Poly M)
      (p.derivedExtension.{u, v}.obj K) :=
  ⟨p.derivedExtension_isBoundedBelow.{u, v} hK.1, p.derivedExtension_derivedCategoryB.{u, v} hK.2⟩

/-- If `K` is in `D⁻_Coh(R)`, then `K ⊗_R^L P` is in `D⁻_Coh(P)`. -/
theorem derivedExtension_derivedCategoryBMinus (p : PolynomialPresentation f)
    {K : DerivedCategory (ModuleCat.{max v u} R)}
    (hK : DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{max v u} R ↦ Module.Finite R M) K) :
    DerivedCategoryB.derivedCategoryBMinus
      (fun M : ModuleCat.{max v u} p.Poly ↦ Module.Finite p.Poly M)
      (p.derivedExtension.{u, v}.obj K) :=
  ⟨p.derivedExtension_isBoundedAbove.{u, v} hK.1, p.derivedExtension_derivedCategoryB.{u, v} hK.2⟩

end PolynomialPresentation

end Dualizing

end

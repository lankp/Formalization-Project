/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentAffineAvatar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineCase
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentDerivedPullbackOpenImmersion

/-!
# Quasi-coherent complexes over an affine open

Let `V₀` be an affine open of a scheme `X`.  An object `E` of `D(𝒪_X)` with quasi-coherent
cohomology sheaves restricts to `M^~` on `V₀ ≅ Spec Γ(V₀)` for an object `M` of `D(Γ(V₀))`.  In
particular this holds for each pseudo-coherent `E`.

## Main definitions

* `AlgebraicGeometry.IsDerivedTildeOver`: the restriction of `E` to `V₀` is isomorphic to `M^~`.

## Main results

* `AlgebraicGeometry.exists_isDerivedTildeOver_of_isQuasicoherent`: such an `M` exists if `E` has
  quasi-coherent cohomology sheaves.
* `AlgebraicGeometry.exists_isDerivedTildeOver_of_isPseudoCoherent`: such an `M` exists if `E` is
  pseudo-coherent.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open RingedSpaceModuleAdjunction
open DCAG.TorAmplitude
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

/-- **The restriction of `E` to the affine open `V₀` is `M^~`**: the derived pullback of `E` along
`Spec Γ(V₀) ≅ V₀ ⟶ X` is isomorphic to `M^~`. -/
def IsDerivedTildeOver (X : Scheme.{u}) (V₀ : X.Opens) (hV₀ : IsAffineOpen V₀)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (M : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤))) : Prop :=
  have : IsAffine V₀.toScheme := hV₀
  Nonempty ((derivedPullback (Scheme.isoSpec V₀.toScheme).inv.toLRSHom.toShHom).obj
      ((derivedPullback V₀.ι.toLRSHom.toShHom).obj E) ≅
    derivedTildeObj Γ(V₀.toScheme, ⊤) M)

/-- **An object of `D(𝒪_X)` with quasi-coherent cohomology sheaves restricts to some `M^~` on each
affine open.** Derived pullback preserves quasi-coherent cohomology ([Stacks, Tag 08DW]), and on an
affine scheme every such object is some `M^~` ([Stacks, Tag 06Z0]). -/
theorem exists_isDerivedTildeOver_of_isQuasicoherent (X : Scheme.{u}) (V₀ : X.Opens)
    (hV₀ : IsAffineOpen V₀)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) n).obj E).IsQuasicoherent) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤)), IsDerivedTildeOver X V₀ hV₀ E M := by
  have : IsAffine V₀.toScheme := hV₀
  have hres : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing V₀.toScheme.toRingedSpace)) n).obj
      ((derivedPullback V₀.ι.toLRSHom.toShHom).obj E)).IsQuasicoherent := fun n ↦
    isQuasicoherent_homology_derivedPullback_of_isOpenImmersion V₀.ι E hE n
  have hspec : ∀ n : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing (Spec Γ(V₀.toScheme, ⊤)).toRingedSpace)) n).obj
      ((derivedPullback (Scheme.isoSpec V₀.toScheme).inv.toLRSHom.toShHom).obj
        ((derivedPullback V₀.ι.toLRSHom.toShHom).obj E))).IsQuasicoherent := fun n ↦
    isQuasicoherent_homology_derivedPullback_of_isOpenImmersion
      (Scheme.isoSpec V₀.toScheme).inv _ hres n
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_tilde_mapDerivedCategory Γ(V₀.toScheme, ⊤) _ hspec
  exact ⟨M, ⟨Iso.symm (C := DerivedCategory (SheafOfModules.{u}
    (structureSheafRing (Spec Γ(V₀.toScheme, ⊤)).toRingedSpace))) e⟩⟩

/-- **A pseudo-coherent object of `D(𝒪_X)` restricts to some `M^~` on each affine open.**  See also
[Stacks, Tag 08E5]. -/
theorem exists_isDerivedTildeOver_of_isPseudoCoherent (X : Scheme.{u}) (V₀ : X.Opens)
    (hV₀ : IsAffineOpen V₀)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hE : RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E) :
    ∃ M : DerivedCategory (ModuleCat.{u} Γ(V₀.toScheme, ⊤)), IsDerivedTildeOver X V₀ hV₀ E M :=
  exists_isDerivedTildeOver_of_isQuasicoherent X V₀ hV₀ E
    (isQuasicoherentDerived_of_isPseudoCoherent X E hE)

end AlgebraicGeometry

end

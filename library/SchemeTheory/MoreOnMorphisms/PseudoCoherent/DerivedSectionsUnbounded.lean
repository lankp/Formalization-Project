/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedSectionsUnbounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherence of derived sections of an arbitrary complex

Let `f : X ⟶ S` be a morphism of schemes locally of finite type. This file compares relative
`m`-pseudo-coherence of an object `E` of `D_{QCoh}(𝒪_X)` with `m`-pseudo-coherence of the
complexes of sections `RΓ(U, E)` over the compatible pairs of affine opens `U ⊆ f ⁻¹ᵁ V`, for
every object of `D_{QCoh}(𝒪_X)`, with no boundedness hypothesis.

## Main definitions

* `AlgebraicGeometry.derivedSectionsUnbounded`: `RΓ(U, -) : D(𝒪_X) ⥤ D(Γ(X, U))`, the total
  right derived functor of sections over `U` on the unbounded derived category.
* `AlgebraicGeometry.derivedSectionsUnboundedUnit` and
  `AlgebraicGeometry.derivedSectionsUnboundedUnitPlus`: the comparison exhibiting it as that
  right derived functor, in the unbounded and the bounded below shape.
* `AlgebraicGeometry.Scheme.Hom.DerivedSectionsPseudoCoherentOn'`: `RΓ(U, E)` is
  `m`-pseudo-coherent relative to `Γ(S, V)`, at one compatible pair of affine opens, for an
  arbitrary object `E` of `D(𝒪_X)`.
* `AlgebraicGeometry.DerivedSectionsPseudoCoherentComparison'`: relative `m`-pseudo-coherence of
  `E`, the condition on one affine open covering and the condition at every compatible pair of
  affine opens are equivalent, for an arbitrary object `E` of `D_{QCoh}(𝒪_X)`.

## Main results

* `AlgebraicGeometry.exists_affineCover_derivedSectionsPseudoCoherentOn'`: if `RΓ(U, E)` is
  `m`-pseudo-coherent relative to `Γ(S, V)` at every compatible pair of affine opens, then it is
  so on some affine open covering, for an arbitrary object `E` of `D(𝒪_X)`.

## References

* [The Stacks Project, Lemma 36.61.8 (09VF)](https://stacks.math.columbia.edu/tag/09VF)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Definition 15.82.4 (065I)](https://stacks.math.columbia.edu/tag/065I)
* [The Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [The Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

section Sections

variable (X : Scheme.{u}) (U : X.Opens)

/-- `RΓ(U, -)`, the derived sections over an open subscheme `U`, on the unbounded derived
category of `𝒪_X`-modules: the total right derived functor of
`DCAG.Cohomology.sectionsFunctor` along the quasi-isomorphisms of cochain complexes. -/
public abbrev derivedSectionsUnbounded :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  ((DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The canonical comparison from the termwise sections of a cochain complex of `𝒪_X`-modules to
its unbounded derived sections: the unit exhibiting `AlgebraicGeometry.derivedSectionsUnbounded`
as a right derived functor of sections. -/
public abbrev derivedSectionsUnboundedUnit :
    (DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ derivedSectionsUnbounded X U :=
  ((DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

end Sections

section Comparison

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For a compatible pair of affine opens `U ⊆ f ⁻¹ᵁ V` and an arbitrary object `E` of the
derived category of `𝒪_X`-modules, the complex of `Γ(X, U)`-modules `RΓ(U, E)`, taken with
`AlgebraicGeometry.derivedSectionsUnbounded`, is `m`-pseudo-coherent relative to `Γ(S, V)`, where
`Γ(X, U)` is a finite type `Γ(S, V)`-algebra through `f`. -/
public abbrev Scheme.Hom.DerivedSectionsPseudoCoherentOn' [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) : Prop :=
  letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  PseudoCoherence.IsRelativelyPseudoCoherentFrom (R := Γ(S, V)) (A := Γ(X, U))
    ((derivedSectionsUnbounded X U).obj E) m

/-- For `f : X ⟶ S` locally of finite type, `E` an object of the derived category of
`𝒪_X`-modules all of whose cohomology sheaves are quasi-coherent, and `m` an integer, the
following three conditions are equivalent:

1. `E` is `m`-pseudo-coherent relative to `S`, that is
   `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFrom`;
2. there are an affine open covering of `S` and, over each of its members `V i`, an affine open
   covering of `f ⁻¹ᵁ V i` such that `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V i)`
   for each member `U` of the latter;
3. `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V)` for *every* compatible pair of affine
   opens `U ⊆ f ⁻¹ᵁ V`. -/
public abbrev DerivedSectionsPseudoCoherentComparison' [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules)
    (_hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    (m : ℤ) : Prop :=
  List.TFAE [
    Scheme.Hom.IsPseudoCoherentFrom f E m,
    ∃ (ι : Type u) (V : ι → S.affineOpens),
      (⨆ i, (V i : S.Opens)) = ⊤ ∧
        ∀ i, ∃ (κ : Type u) (U : κ → X.affineOpens),
          (⨆ j, (U j : X.Opens)) = f ⁻¹ᵁ (V i).1 ∧
            ∀ j, ∃ h : (U j).1 ≤ f ⁻¹ᵁ (V i).1,
              f.DerivedSectionsPseudoCoherentOn' E m (U j).2 (V i).2 h,
    ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
      (e : U ≤ f ⁻¹ᵁ V), f.DerivedSectionsPseudoCoherentOn' E m hU hV e]

/-- For an arbitrary object `E` of the derived category of `𝒪_X`-modules, if the derived sections
`RΓ(U, E)` are `m`-pseudo-coherent relative to `Γ(S, V)` for every compatible pair of affine
opens, then this holds on an affine open covering: all the affine opens of `S`, and over each of
them all the affine opens of `X` contained in its inverse image. -/
public theorem exists_affineCover_derivedSectionsPseudoCoherentOn' [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
      (e : U ≤ f ⁻¹ᵁ V), f.DerivedSectionsPseudoCoherentOn' E m hU hV e) :
    ∃ (ι : Type u) (V : ι → S.affineOpens),
      (⨆ i, (V i : S.Opens)) = ⊤ ∧
        ∀ i, ∃ (κ : Type u) (U : κ → X.affineOpens),
          (⨆ j, (U j : X.Opens)) = f ⁻¹ᵁ (V i).1 ∧
            ∀ j, ∃ h : (U j).1 ≤ f ⁻¹ᵁ (V i).1,
              f.DerivedSectionsPseudoCoherentOn' E m (U j).2 (V i).2 h :=
  ⟨S.affineOpens, id, iSup_affineOpens_eq_top S, fun V ↦
    ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ (V : S.Opens)}, fun U ↦ U.1,
      iSup_affineOpens_subtype_eq _, fun U ↦ ⟨U.2, h _ U.1.2 _ V.2 _⟩⟩⟩

end Comparison

end AlgebraicGeometry

end

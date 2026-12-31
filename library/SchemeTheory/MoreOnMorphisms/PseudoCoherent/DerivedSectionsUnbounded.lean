/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedSectionsUnbounded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.FiniteTypeBridge
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative

/-!
# Pseudo-coherence of derived sections

Let `f : X ⟶ S` be locally of finite type.  Relative `m`-pseudo-coherence of an object `E` of
`D_{QCoh}(𝒪_X)` is compared with that of the complexes `RΓ(U, E)` for affine opens `U` of `X` over
affine opens of `S`.

## Main definitions

* `AlgebraicGeometry.derivedSectionsUnbounded`: the functor `RΓ(U, -) : D(𝒪_X) ⥤ D(Γ(X, U))`.
* `AlgebraicGeometry.Scheme.Hom.DerivedSectionsPseudoCoherentOn'`: `RΓ(U, E)` is `m`-pseudo-coherent
  relative to `Γ(S, V)`.
* `AlgebraicGeometry.DerivedSectionsPseudoCoherentComparison'`: the equivalence of three conditions
  on `E`: it is `m`-pseudo-coherent relative to `S`; `RΓ(U, E)` is relatively `m`-pseudo-coherent
  for the affine opens `U` of some coverings of `S` and of the inverse images; `RΓ(U, E)` is so for
  all affine opens `U` over affine opens of `S` ([Stacks, Tag 09VF]).

## Main results

* `AlgebraicGeometry.exists_affineCover_derivedSectionsPseudoCoherentOn'`: the condition on all
  pairs of affine opens gives that on an affine open covering.

## References

* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 065I](https://stacks.math.columbia.edu/tag/065I)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

section Sections

variable (X : Scheme.{u}) (U : X.Opens)

/-- The derived functor `RΓ(U, -)` of sections over an open `U`, on the unbounded derived category
of `𝒪_X`-modules. -/
public abbrev derivedSectionsUnbounded :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, U)) :=
  ((DCAG.Cohomology.sectionsFunctor X U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The canonical morphism from the sections over `U` of a complex of `𝒪_X`-modules to its derived
sections. -/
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

/-- For affine opens `U ⊆ f⁻¹ V`, the complex `RΓ(U, E)` of `Γ(X, U)`-modules is `m`-pseudo-coherent
relative to `Γ(S, V)`. -/
public abbrev Scheme.Hom.DerivedSectionsPseudoCoherentOn' [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) : Prop :=
  letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  PseudoCoherence.IsRelativelyPseudoCoherentFrom (R := Γ(S, V)) (A := Γ(X, U))
    ((derivedSectionsUnbounded X U).obj E) m

/-- For an object `E` of `D(𝒪_X)` with quasi-coherent cohomology sheaves and an integer `m`, the
following are equivalent:

1. `E` is `m`-pseudo-coherent relative to `S`;
2. there are affine opens `V i` that cover `S`, and for each of them affine opens `U` that cover
  `f⁻¹ (V i)`, such that `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V i)`;
3. `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V)` for all affine opens `U ⊆ f⁻¹ V`. -/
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

/-- If `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V)` for all affine opens `U ⊆ f⁻¹ V`,
then this holds for the members of an affine open covering. -/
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

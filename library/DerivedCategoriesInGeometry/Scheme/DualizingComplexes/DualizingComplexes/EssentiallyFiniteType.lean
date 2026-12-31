/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingComplexes/EssentiallyFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Dualizing
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs

/-!
# Dualizing complexes over algebras essentially of finite type

If a Noetherian ring has a dualizing complex, then so has every algebra essentially of finite type
over it.

## Main results

* `Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType`: a dualizing complex exists.

## References

* [Stacks Project, Tag 0A7K](https://stacks.math.columbia.edu/tag/0A7K)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- An algebra essentially of finite type is a localization of an algebra of finite type. -/
private theorem exists_finiteType_localization {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (hB : IsEssentiallyOfFiniteType A B (algebraMap A B)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra A T) (_ : Algebra T B) (M : Submonoid T),
      Algebra.FiniteType A T ∧ IsLocalization M B := by
  obtain ⟨T, hT, hAT, hft, M, hTB, -, hloc⟩ := hB
  exact ⟨T, hT, hAT, hTB, M, hft, hloc⟩

/-- An algebra essentially of finite type over a Noetherian ring is Noetherian. -/
theorem isNoetherianRing_of_isEssentiallyOfFiniteType {A B : Type u} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [Algebra A B]
    (hB : IsEssentiallyOfFiniteType A B (algebraMap A B)) : IsNoetherianRing B := by
  obtain ⟨T, _, _, _, M, _, _⟩ := exists_finiteType_localization hB
  exact IsLocalization.isNoetherianRing M B (Algebra.FiniteType.isNoetherianRing A T)

/-- Let the Noetherian ring `A` have a dualizing complex. Then every `A`-algebra essentially of
finite type has a dualizing complex. -/
@[stacks 0A7K]
theorem exists_isDualizingComplex_of_isEssentiallyOfFiniteType {A B : Type u} [CommRing A]
    [CommRing B] [IsNoetherianRing A] [Algebra A B]
    (hB : IsEssentiallyOfFiniteType A B (algebraMap A B))
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    ∃ (hB' : IsNoetherianRing B) (L : DerivedCategory (ModuleCat.{u} B)),
      @IsDualizingComplex B _ hB' _ L := by
  have hBn := isNoetherianRing_of_isEssentiallyOfFiniteType hB
  obtain ⟨T, _, _, _, M, _, _⟩ := exists_finiteType_localization hB
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing A T
  obtain ⟨n, g, hg⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := T)).mp inferInstance
  let p : PolynomialPresentation (algebraMap A T) :=
    { variableCount := n
      toRingHom := g.toRingHom
      commutes := by ext r; exact g.commutes r
      surjective := hg }
  refine ⟨hBn, _,
    isDualizingComplex_localization M (p.upperShriekFunctor.{u, u}.obj K) ?_⟩
  exact p.upperShriekFunctor_isDualizingComplex K hK

end Dualizing

end

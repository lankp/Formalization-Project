/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedSectionsLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairDerivedSections

/-!
# Relative pseudo-coherence and derived sections over affine opens

Let `f : X ⟶ S` be locally of finite type and `E` an object of `D_QCoh(𝒪_X)` such that, on every
affine open `U`, the object `E|_U` is associated with `RΓ(U, E)`. For affine opens `U ⊆ f⁻¹(V)`, the
condition on `E` for `m`-pseudo-coherence relative to `S` is one on `RΓ(U, E)` over `Γ(S, V)`.

## Main definitions

* `AlgebraicGeometry.AffineDerivedSectionsPresentation`

## Main results

* `AlgebraicGeometry.AffineDerivedSectionsPresentation.isPseudoCoherentFromOnAffinePair_iff`

## References

* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- On every affine open `U`, the object `E|_U` is associated with `RΓ(U, E)`. -/
public abbrev AffineDerivedSectionsPresentation (E : DerivedCategory X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U),
    ∃ K : DerivedCategory (ModuleCat.{u} Γ(X, U)),
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E ≅
          (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
            ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K)) ∧
        Nonempty (K ≅ (derivedSectionsUnbounded X U).obj E)

/-- For a pair of affine opens `U ⊆ f⁻¹(V)`, the local condition of [Stacks, Tag 09UI] for `E` holds
if and only if `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V)`. -/
public theorem AffineDerivedSectionsPresentation.isPseudoCoherentFromOnAffinePair_iff
    {E : DerivedCategory X.Modules} (hpres : AffineDerivedSectionsPresentation E) (f : X ⟶ S)
    [LocallyOfFiniteType f] (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
    (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) :
    f.IsPseudoCoherentFromOnAffinePair E m ⟨U, hU⟩ ⟨V, hV⟩ e ↔
      f.DerivedSectionsPseudoCoherentOn' E m hU hV e := by
  obtain ⟨K, ⟨hEK⟩, ⟨hKΓ⟩⟩ := hpres U hU
  exact isPseudoCoherentFromOnAffinePair_iff_derivedSectionsPseudoCoherentOn' f E m hU hV e K
    hEK hKΓ

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae

/-!
# Relative pseudo-coherence on pairs of affine opens

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFromOnAffinePair`: `m`-pseudo-coherence of `E` on an
  affine open `U` relative to an affine open `V` of the base.
* `AlgebraicGeometry.AffinePairComparison`: `E` is `m`-pseudo-coherent relative to `S` if and only
  if it is on all pairs of affine opens.
* `AlgebraicGeometry.AffinePairStructureSheafComparison`: for `𝒪_X` the condition on a pair is one
  on the ring `Γ(X, U)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair`: `E` is
  `m`-pseudo-coherent relative to `S` if it is on all pairs of affine opens.
* `AlgebraicGeometry.relativeStructureSheafComparison_of_affinePair`: the two equivalences give that
  of `AlgebraicGeometry.RelativeStructureSheafComparison`.

## References

* [Stacks Project, Tag 09UJ](https://stacks.math.columbia.edu/tag/09UJ)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09VC](https://stacks.math.columbia.edu/tag/09VC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For affine opens `U ⊆ f⁻¹ V`, the derived pushforward of `E` on `U` along some closed immersion
`U ⟶ 𝔸ⁿ_V` over `V` is `m`-pseudo-coherent. -/
public abbrev Scheme.Hom.IsPseudoCoherentFromOnAffinePair [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ) (U : X.affineOpens) (V : S.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1) : Prop :=
  ∃ (n : ℕ) (i : U.1.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.1.toScheme),
    IsClosedImmersion i ∧
      i ≫ (AffineSpace.over (ULift.{u} (Fin n)) V.1.toScheme).hom = f.resLE V.1 U.1 hUV ∧
      Scheme.Modules.IsPseudoCoherentFromAfterPushforward i
        ((Scheme.Modules.restrictFunctor U.1.ι).mapDerivedCategory.obj E) m

/-- If the condition holds for all affine opens `U ⊆ f⁻¹ V`, then `E` is `m`-pseudo-coherent
relative to `S`. -/
public theorem Scheme.Hom.isPseudoCoherentFrom_of_forall_affinePair [LocallyOfFiniteType f]
    (E : DerivedCategory X.Modules) (m : ℤ)
    (h : ∀ (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
      f.IsPseudoCoherentFromOnAffinePair E m U V hUV) :
    Scheme.Hom.IsPseudoCoherentFrom f E m :=
  ⟨S.affineOpens, id, iSup_affineOpens_eq_top S, fun V ↦
    ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ (V : S.Opens)}, fun U ↦ U.1,
      iSup_affineOpens_subtype_eq _, fun U ↦ ⟨U.2, h U.1 V U.2⟩⟩⟩

/-- The object `E` is `m`-pseudo-coherent relative to `S` if and only if the condition holds for all
affine opens `U ⊆ f⁻¹ V`. -/
public abbrev AffinePairComparison [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (m : ℤ) : Prop :=
  Scheme.Hom.IsPseudoCoherentFrom f E m ↔
    ∀ (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1),
      f.IsPseudoCoherentFromOnAffinePair E m U V hUV

/-- For affine opens `U ⊆ f⁻¹ V`, the condition for `𝒪_X` holds if and only if `Γ(X, U)`, as a
module over itself, is `m`-pseudo-coherent relative to `Γ(S, V)`. -/
public abbrev AffinePairStructureSheafComparison : Prop :=
  ∀ (hft : LocallyOfFiniteType f) (m : ℤ) (U : X.Opens) (hU : IsAffineOpen U)
      (V : S.Opens) (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V),
    letI := hft
    f.IsPseudoCoherentFromOnAffinePair
        ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))
        m ⟨U, hU⟩ ⟨V, hV⟩ e ↔
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
      PseudoCoherence.IsModuleRelativelyPseudoCoherentFrom (R := Γ(S, V)) (A := Γ(X, U))
        Γ(X, U) m

/-- Let `m`-pseudo-coherence of `𝒪_X` relative to `S` be determined on pairs of affine opens, and
there by the sections.  Then it is determined by the sections on affine opens. -/
public theorem relativeStructureSheafComparison_of_affinePair
    (hUJ : ∀ (hft : LocallyOfFiniteType f) (m : ℤ),
      letI := hft
      AffinePairComparison f ((DerivedCategory.singleFunctor X.Modules 0).obj
        (SheafOfModules.unit X.ringCatSheaf)) m)
    (hVF : AffinePairStructureSheafComparison f) :
    RelativeStructureSheafComparison f := by
  intro hft m
  exact (hUJ hft m).trans
    ⟨fun h U hU V hV e ↦ (hVF hft m U hU V hV e).1 (h ⟨U, hU⟩ ⟨V, hV⟩ e),
      fun h U V hUV ↦ (hVF hft m U.1 U.2 V.1 V.2 hUV).2 (h U.1 U.2 V.1 V.2 hUV)⟩

end AlgebraicGeometry

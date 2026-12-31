/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentTfae.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.FiniteTypeBridge
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative

/-!
# Pseudo-coherent morphisms and relative pseudo-coherence of the structure sheaf

## Main definitions

* `AlgebraicGeometry.RelativeStructureSheafComparison`: `𝒪_X` is `m`-pseudo-coherent relative to `S`
  if and only if this holds for the sections on all pairs of affine opens.

## Main results

* `AlgebraicGeometry.pseudoCoherent_iff_isModulePseudoCoherent_of_relativeComparison`: given this
  equivalence, a morphism is pseudo-coherent if and only if it is locally of finite type and `𝒪_X`
  is pseudo-coherent relative to `S`.

## References

* [Stacks Project, Tag 067Y](https://stacks.math.columbia.edu/tag/067Y)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09UJ](https://stacks.math.columbia.edu/tag/09UJ)
* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For `f` locally of finite type, `𝒪_X` is `m`-pseudo-coherent relative to `S` if and only if, for
all affine opens `U ⊆ f⁻¹ V`, the module `Γ(X, U)` over itself is `m`-pseudo-coherent relative to
`Γ(S, V)`. -/
public abbrev RelativeStructureSheafComparison {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (hft : LocallyOfFiniteType f) (m : ℤ),
    letI := hft
    Scheme.Hom.IsModulePseudoCoherentFrom f (SheafOfModules.unit X.ringCatSheaf) m ↔
      ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
        (e : U ≤ f ⁻¹ᵁ V),
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
        letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
        PseudoCoherence.IsModuleRelativelyPseudoCoherentFrom
          (R := Γ(S, V)) (A := Γ(X, U)) Γ(X, U) m

/-- Let `m`-pseudo-coherence of `𝒪_X` relative to `S` be determined by the sections on affine opens.
Then `f` is pseudo-coherent if and only if it is locally of finite type and `𝒪_X` is pseudo-coherent
relative to `S`. -/
public theorem pseudoCoherent_iff_isModulePseudoCoherent_of_relativeComparison
    (hcomp : RelativeStructureSheafComparison f) :
    PseudoCoherent f ↔
      ∃ hft : LocallyOfFiniteType f,
        letI := hft
        Scheme.Hom.IsModulePseudoCoherent f (SheafOfModules.unit X.ringCatSheaf) := by
  rw [pseudoCoherent_iff_locallyOfFiniteType_and_relative]
  constructor
  · rintro ⟨hft, h⟩
    exact ⟨hft, fun m ↦ (hcomp hft m).mpr fun U hU V hV e ↦ h U hU V hV e m⟩
  · rintro ⟨hft, h⟩
    exact ⟨hft, fun U hU V hV e m ↦ (hcomp hft m).mp (h m) U hU V hV e⟩

end AlgebraicGeometry

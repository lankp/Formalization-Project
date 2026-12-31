/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FiniteTypeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import SchemeTheory.MoreOnMorphisms.Morphisms.PseudoCoherent

/-!
# Pseudo-coherent morphisms and relative pseudo-coherence of sections

## Main results

* `AlgebraicGeometry.algebraFiniteType_appLE`: for `f` locally of finite type and affine opens `U ⊆
  f⁻¹ V`, the `Γ(S, V)`-algebra `Γ(X, U)` is of finite type.
* `AlgebraicGeometry.algebraPseudoCoherent_appLE_iff`: this algebra is pseudo-coherent if and only
  if `Γ(X, U)` is pseudo-coherent relative to `Γ(S, V)`.
* `AlgebraicGeometry.pseudoCoherent_iff_locallyOfFiniteType_and_relative`: a morphism is
  pseudo-coherent if and only if it is locally of finite type and this holds for all affine opens.

## References

* [Stacks Project, Tag 067Y](https://stacks.math.columbia.edu/tag/067Y)
* [Stacks Project, Tag 067Z](https://stacks.math.columbia.edu/tag/067Z)
* [Stacks Project, Tag 067H](https://stacks.math.columbia.edu/tag/067H)
* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- For `f` locally of finite type and affine opens `U ⊆ f⁻¹ V`, the `Γ(S, V)`-algebra `Γ(X, U)` is
of finite type. -/
public theorem algebraFiniteType_appLE [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    Algebra.FiniteType Γ(S, V) Γ(X, U) :=
  f.finiteType_appLE hV hU e

/-- For `f` locally of finite type and affine opens `U ⊆ f⁻¹ V`, the `Γ(S, V)`-algebra `Γ(X, U)` is
pseudo-coherent if and only if `Γ(X, U)`, as a module over itself, is pseudo-coherent relative to
`Γ(S, V)`. -/
public theorem algebraPseudoCoherent_appLE_iff [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) :
    letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
    letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
    Algebra.PseudoCoherent Γ(S, V) Γ(X, U) ↔
      PseudoCoherence.IsModuleRelativelyPseudoCoherent (R := Γ(S, V)) (A := Γ(X, U)) Γ(X, U) :=
  letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent

/-- A morphism is pseudo-coherent if and only if it is locally of finite type and, for all affine
opens `U ⊆ f⁻¹ V`, the module `Γ(X, U)` over itself is pseudo-coherent relative to `Γ(S, V)`. -/
public theorem pseudoCoherent_iff_locallyOfFiniteType_and_relative :
    PseudoCoherent f ↔
      ∃ hft : LocallyOfFiniteType f,
        letI := hft
        ∀ (U : X.Opens) (hU : IsAffineOpen U) (V : S.Opens) (hV : IsAffineOpen V)
          (e : U ≤ f ⁻¹ᵁ V),
          letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
          letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
          PseudoCoherence.IsModuleRelativelyPseudoCoherent
            (R := Γ(S, V)) (A := Γ(X, U)) Γ(X, U) := by
  constructor
  · intro hpc
    exact ⟨inferInstance, fun U hU V hV e ↦
      (algebraPseudoCoherent_appLE_iff f U hU V hV e).mp
        (hpc.pseudoCoherent_appLE hV hU e)⟩
  · rintro ⟨hft, h⟩
    exact ⟨fun {V} hV {U} hU e ↦
      (algebraPseudoCoherent_appLE_iff f U hU V hV e).mpr (h U hU V hV e)⟩

end AlgebraicGeometry

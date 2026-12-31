/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalkMap/StandardSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.RingTheory.Etale.Kaehler
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.Syntomic.FiberDimension
public import Preliminaries.CommutativeAlgebra.Smooth.StandardSmoothProperties

/-!
# The dimension of a fibre from a submersive presentation

Let `f : X ⟶ S` be a morphism of schemes that is given near `x` by a presentation with `n` variables
and `c` relations whose Jacobian is invertible. The fibre of `f` through `x` has dimension `n - c`
at `x`.

## Main results

* `DCAG.RelativeDifferentialStalkMap.fiberDimensionAt_eq_of_submersivePresentation`: this statement.

## References

* [Stacks Project, Tag 01V9](https://stacks.math.columbia.edu/tag/01V9)
* [Stacks Project, Tag 00T7](https://stacks.math.columbia.edu/tag/00T7)
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
universe u v w

namespace DCAG.RelativeDifferentialStalkMap

/-- A submersive presentation with variables `ι` and relations `σ` has `|ι| - |σ|` variables that
belong to no relation. -/
theorem natCard_compl_range_map {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.SubmersivePresentation R B ι σ) :
    Nat.card ((Set.range P.map)ᶜ : Set ι) = Nat.card ι - Nat.card σ := by
  classical
  have h := Nat.card_congr (Equiv.Set.sumCompl (Set.range P.map))
  rw [Nat.card_sum, Nat.card_range_of_injective P.map_inj] at h
  lia

variable {X S : Scheme.{u}} (f : X ⟶ S) (x : X)

/-- If `Γ(X, U)` has a submersive presentation over `Γ(S, V)` with variables `ι` and relations `σ`,
then the fibre of `f` through `x ∈ U` has dimension `|ι| - |σ|` at `x`. -/
theorem fiberDimensionAt_eq_of_submersivePresentation
    (U : X.affineOpens) (V : S.affineOpens) (hxU : x ∈ U.1) (hUV : U.1 ≤ f ⁻¹ᵁ V.1)
    [Algebra Γ(S, V.1) Γ(X, U.1)]
    (halg : algebraMap Γ(S, V.1) Γ(X, U.1) = (f.appLE V.1 U.1 hUV).hom)
    {ι σ : Type} [Finite ι] [Finite σ]
    (P : Algebra.SubmersivePresentation Γ(S, V.1) Γ(X, U.1) ι σ) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x)
      = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := by
  have : P.toPresentation.IsRelativeGlobalCompleteIntersection :=
    P.isRelativeGlobalCompleteIntersection
  have key := AlgebraicGeometry.fiberDimensionAt_eq_card_sub_card P.toPresentation
    (U.2.primeIdealOf ⟨x, hxU⟩)
  have hmap : CommRingCat.ofHom (algebraMap Γ(S, V.1) Γ(X, U.1)) = f.appLE V.1 U.1 hUV := by
    rw [halg, CommRingCat.ofHom_hom]
  dsimp only at key
  rw [hmap] at key
  have hsq : U.2.fromSpec ≫ f = Spec.map (f.appLE V.1 U.1 hUV) ≫ V.2.fromSpec :=
    (IsAffineOpen.SpecMap_appLE_fromSpec f V.2 U.2 hUV).symm
  have _ : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have _ : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have hopen := AlgebraicGeometry.fiberDimensionAt_eq_of_open_square
    U.2.fromSpec f (Spec.map (f.appLE V.1 U.1 hUV)) V.2.fromSpec hsq
    (U.2.primeIdealOf ⟨x, hxU⟩)
  rw [U.2.fromSpec_primeIdealOf ⟨x, hxU⟩] at hopen
  exact hopen.symm.trans key

end DCAG.RelativeDifferentialStalkMap

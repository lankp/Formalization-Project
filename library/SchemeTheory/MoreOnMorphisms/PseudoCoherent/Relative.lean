/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Relative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Preliminaries.CohomologyOfSheaves.FromAffineSpace
public import Preliminaries.CohomologyOfSheaves.RestrictExact

/-!
# Relative pseudo-coherence for a morphism of schemes

Let `f : X ⟶ S` be locally of finite type.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFrom`,
  `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherent`: `m`-pseudo-coherence and pseudo-coherence
  relative to `S` of an object of `D(𝒪_X)`.
* `AlgebraicGeometry.Scheme.Hom.IsModulePseudoCoherentFrom`,
  `AlgebraicGeometry.Scheme.Hom.IsModulePseudoCoherent`: the same for a sheaf of modules.

## References

* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 09VC](https://stacks.math.columbia.edu/tag/09VC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme.Hom

universe u

attribute [local instance] HasDerivedCategory.standard

/-- An object `E` of `D(𝒪_X)` is `m`-pseudo-coherent relative to `S` if there are affine opens `V i`
that cover `S`, and for each of them affine opens `U j` that cover `f⁻¹ (V i)`, such that the
derived pushforward of `E` on `U j` along some closed immersion `U j ⟶ 𝔸ⁿ_{V i}` over `V i` is
`m`-pseudo-coherent. -/
@[stacks 09UI "part (1)"]
public abbrev IsPseudoCoherentFrom {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules) (m : ℤ) : Prop :=
  ∃ (ι : Type u) (V : ι → S.affineOpens),
    (⨆ i, (V i : S.Opens)) = ⊤ ∧
      ∀ i, ∃ (κ : Type u) (U : κ → X.affineOpens),
        (⨆ j, (U j : X.Opens)) = f ⁻¹ᵁ (V i).1 ∧
          ∀ j, ∃ (h : (U j).1 ≤ f ⁻¹ᵁ (V i).1),
            ∃ (n : ℕ)
              (e : (U j).1.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) (V i).1.toScheme),
              IsClosedImmersion e ∧
                e ≫ (AffineSpace.over (ULift.{u} (Fin n)) (V i).1.toScheme).hom =
                  f.resLE (V i).1 (U j).1 h ∧
                Scheme.Modules.IsPseudoCoherentFromAfterPushforward e
                  ((Scheme.Modules.restrictFunctor (U j).1.ι).mapDerivedCategory.obj E) m

/-- An object of `D(𝒪_X)` is pseudo-coherent relative to `S` if it is `m`-pseudo-coherent relative
to `S` for all `m`. -/
@[stacks 09UI "part (2)"]
public abbrev IsPseudoCoherent {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules) : Prop :=
  ∀ m : ℤ, IsPseudoCoherentFrom f E m

/-- A sheaf of `𝒪_X`-modules is `m`-pseudo-coherent relative to `S` if it is as a complex in degree
zero. -/
@[stacks 09UI "part (3)"]
public abbrev IsModulePseudoCoherentFrom {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) (m : ℤ) : Prop :=
  IsPseudoCoherentFrom f ((DerivedCategory.singleFunctor X.Modules 0).obj F) m

/-- A sheaf of `𝒪_X`-modules is pseudo-coherent relative to `S` if it is as a complex in degree
zero. -/
@[stacks 09UI "part (4)"]
public abbrev IsModulePseudoCoherent {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) : Prop :=
  IsPseudoCoherent f ((DerivedCategory.singleFunctor X.Modules 0).obj F)

end AlgebraicGeometry.Scheme.Hom

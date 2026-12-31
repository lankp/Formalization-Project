/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/NoetherianInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.HasCompactification

/-!
# A maximal open subspace with a compactification

## Main results

* `AlgebraicGeometry.Space.exists_maximal_isOpenSubspace_hasCompactification`: it exists in a
  Noetherian algebraic space

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `X` be a Noetherian algebraic space, `f : X ⟶ Y` a morphism, and `U₀` an open subspace of
`X` with a compactification over `Y`.  Among the open subspaces of `X` that contain `U₀` and have a
compactification over `Y` there is a maximal one. -/
theorem exists_maximal_isOpenSubspace_hasCompactification
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS X) (f : X ⟶ Y) (U₀ : Subfunctor X)
    (hU₀ : IsOpenSubspace B S hS U₀) (hU₀f : HasCompactification B S hS (U₀.ι ≫ f)) :
    ∃ U : Subfunctor X, IsOpenSubspace B S hS U ∧ U₀ ≤ U ∧
      HasCompactification B S hS (U.ι ≫ f) ∧
      ∀ W : Subfunctor X, IsOpenSubspace B S hS W → U < W →
        ¬ HasCompactification B S hS (W.ι ≫ f) := by
  let := pointTopology B S hS X
  have : NoetherianSpace (points B S hS X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X hX hN.1 hN.2.2
  let e := openSubspacesOrderIso B S hS X hX
  let s : Set (Opens (points B S hS X)) :=
    {V | ∃ W : {G : Subfunctor X // IsOpenSubspace B S hS G},
      e W = V ∧ U₀ ≤ W.1 ∧ HasCompactification B S hS (W.1.ι ≫ f)}
  obtain ⟨V, ⟨W, rfl, hW₀, hWf⟩, hmax⟩ := (wellFounded_gt (α := Opens (points B S hS X))).has_min
    s ⟨e ⟨U₀, hU₀⟩, ⟨U₀, hU₀⟩, rfl, le_rfl, hU₀f⟩
  exact ⟨W.1, W.2, hW₀, hWf, fun W' hW' hlt hW'f ↦ hmax (e ⟨W', hW'⟩)
    ⟨⟨W', hW'⟩, rfl, hW₀.trans hlt.le, hW'f⟩ (e.strictMono (show W < ⟨W', hW'⟩ from hlt))⟩

end AlgebraicGeometry.Space

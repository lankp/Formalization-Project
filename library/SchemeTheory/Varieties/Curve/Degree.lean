/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/Degree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerChar.EulerCharacteristic

/-!
# Degree of a locally free sheaf on a proper curve

On a proper scheme of dimension at most one over a field, the degree of a finite locally free
sheaf of constant rank is its Euler characteristic minus its rank times the Euler
characteristic of the structure sheaf. For an invertible sheaf the rank is one.

## Main definitions

The elided prefix is `AlgebraicGeometry`.

* `curveDegree`: the degree of a finite locally free sheaf of constant rank.
* `invertibleCurveDegree`: the degree of an invertible sheaf.

## Main results

* `curveDegree_eq_eulerCharacteristic_sub`: `deg(ℰ) = χ(X, ℰ) - n · χ(X, 𝒪_X)` for `ℰ` of rank `n`.
* `invertibleCurveDegree_eq_curveDegree`: the degree of an invertible sheaf is its degree as a
  finite locally free sheaf of rank one.
* `invertibleCurveDegree_eq_eulerCharacteristic_sub`: `deg(ℒ) = χ(X, ℒ) - χ(X, 𝒪_X)` for `ℒ`
  invertible.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **[Stacks, Tag 0AYR]** The degree of a finite locally free sheaf `ℰ` of constant rank `n` on a
proper scheme `X` of dimension at most one over a field: its Euler characteristic minus `n` times
the Euler characteristic of `𝒪_X`. -/
@[stacks 0AYR "finite locally free case", stacks 0BRX "the degree formula"]
noncomputable def curveDegree (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (_hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank] : ℤ :=
  (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
    (Module.finrank k (cohomologyOverField k f E n) : ℤ)) -
    (rank : ℤ) * (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k
        (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) : ℤ))

/-- Let `ℰ` be a finite locally free sheaf of constant rank `n` on a proper scheme `X` of dimension
at most one over a field. If `ℰ` and `𝒪_X` are coherent, then `deg(ℰ) = χ(X, ℰ) - n · χ(X, 𝒪_X)`. -/
theorem curveDegree_eq_eulerCharacteristic_sub (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (E : X.Modules) (rank : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E rank]
    [E.IsCoherent] [(SheafOfModules.unit X.ringCatSheaf).IsCoherent] :
    curveDegree k f hdim E rank =
      eulerCharacteristic k f E -
        (rank : ℤ) * eulerCharacteristic k f (SheafOfModules.unit X.ringCatSheaf) := rfl

/-- The degree of an invertible sheaf on a proper scheme of dimension at most one over a
field: its Euler characteristic minus the Euler characteristic of the structure sheaf. -/
@[stacks 0AYR "invertible case"]
noncomputable def invertibleCurveDegree (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (_hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] : ℤ :=
  (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
    (Module.finrank k (cohomologyOverField k f L n) : ℤ)) -
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k
        (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) : ℤ))

/-- The degree of an invertible sheaf is its degree as a finite locally free sheaf of rank one. -/
@[simp] theorem invertibleCurveDegree_eq_curveDegree (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1] :
    invertibleCurveDegree k f hdim L = curveDegree k f hdim L 1 := by
  simp [invertibleCurveDegree, curveDegree]

/-- Let `ℒ` be an invertible sheaf on a proper scheme `X` of dimension at most one over a field. If
`ℒ` and `𝒪_X` are coherent, then `deg(ℒ) = χ(X, ℒ) - χ(X, 𝒪_X)`. -/
theorem invertibleCurveDegree_eq_eulerCharacteristic_sub (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]
    [L.IsCoherent] [(SheafOfModules.unit X.ringCatSheaf).IsCoherent] :
    invertibleCurveDegree k f hdim L =
      eulerCharacteristic k f L -
        eulerCharacteristic k f (SheafOfModules.unit X.ringCatSheaf) := rfl

end AlgebraicGeometry

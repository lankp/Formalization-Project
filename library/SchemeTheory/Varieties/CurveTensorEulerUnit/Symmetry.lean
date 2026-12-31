/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveTensorEulerUnit/Symmetry.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Basic

/-!
# Tensor products of coherent sheaves on a curve

On a curve over a field, finite locally free sheaves and their tensor products with coherent sheaves
are coherent. On a proper scheme over a field, `χ(X, ℱ ⊗ 𝒢) = χ(X, 𝒢 ⊗ ℱ)`, and the structure sheaf
has degree zero if the dimension is at most one.

## Main results

* `AlgebraicGeometry.SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve`: a finite
  locally free sheaf of constant rank on a curve is coherent.
* `AlgebraicGeometry.isCoherent_tensorSheaf_of_isCurve`: the tensor product of such a sheaf with a
  coherent sheaf is coherent.
* `AlgebraicGeometry.eulerCharacteristic_tensorSheaf_comm`: `χ(X, ℱ ⊗ 𝒢) = χ(X, 𝒢 ⊗ ℱ)`.
* `AlgebraicGeometry.curveDegree_unit_eq_zero`: `deg(𝒪_X) = 0`.

## References

* [Stacks Project, Tag 0AYV](https://stacks.math.columbia.edu/tag/0AYV)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SheafOfModules

attribute [instance] isFiniteLocallyFreeOfRank_unit

/-- A finite locally free sheaf of constant rank on a curve over a field is coherent. -/
theorem isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsCurve k f] (E : X.Modules)
    (n : ℕ) [IsFiniteLocallyFreeOfRank.{u, u, u} E n] : _root_.SheafOfModules.IsCoherent E :=
  have := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  have := IsFiniteLocallyFreeOfRank.isFiniteLocallyFree.{u, u, u} E n
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree X E

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj $M).obj $N)

attribute [local instance] isCoherent_sheafTensor

/-- On a curve over a field, the tensor product of a finite locally free sheaf of constant rank with
a coherent sheaf is coherent. -/
theorem isCoherent_tensorSheaf_of_isCurve [IsCurve k f] (E : X.Modules) (n : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E n] (F : X.Modules)
    [SheafOfModules.IsCoherent F] :
    (E ⊗ₛ F).IsCoherent :=
  have := SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f E n
  isCoherent_sheafTensor E F

/-- For coherent sheaves `ℱ` and `𝒢` on a proper scheme over a field,
`χ(X, ℱ ⊗ 𝒢) = χ(X, 𝒢 ⊗ ℱ)`. -/
theorem eulerCharacteristic_tensorSheaf_comm [IsProper f] (F G : X.Modules)
    [SheafOfModules.IsCoherent F] [SheafOfModules.IsCoherent G] :
    eulerCharacteristic k f (F ⊗ₛ G) = eulerCharacteristic k f (G ⊗ₛ F) :=
  eulerCharacteristic_eq_of_iso k f
    (DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace F G)

/-- The structure sheaf of a proper scheme over a field of dimension at most one has degree zero. -/
theorem curveDegree_unit_eq_zero [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    [SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf)] :
    curveDegree k f hdim (SheafOfModules.unit X.ringCatSheaf) 1 = 0 := by
  have : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (SheafOfModules.unit X.ringCatSheaf) 1 := SheafOfModules.isFiniteLocallyFreeOfRank_unit X
  exact (curveDegree_eq_eulerCharacteristic_sub k f hdim (SheafOfModules.unit X.ringCatSheaf)
    1).trans (by rw [Nat.cast_one, one_mul, sub_self])

end AlgebraicGeometry

end

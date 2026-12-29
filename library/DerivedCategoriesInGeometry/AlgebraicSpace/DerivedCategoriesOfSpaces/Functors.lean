/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Categories
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardHigherDirectImages
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral

/-!
# The functors of GL26 §2.2 over algebraic spaces

GL26 §2.2, `sec:prelim_stacks_functors`: for a morphism `f : X ⟶ Y` of algebraic spaces,
the derived pullback `Lf^* : D(Y) ⥤ D(X)`, the derived direct image `Rf_* : D(X) ⥤ D(Y)`,
the adjunction `Lf^* ⊣ Rf_*`, and the derived tensor product `⊗^L` on `D(X)`.  All four are
AxiomMath's, renamed in
`AlgebraicSpace/DerivedCategoriesOfSpaces/DerivedCategory/Defs.lean`
(`results/AXIOMMATH_MAP.md`, A.4):

| here | AxiomMath | Stacks |
|---|---|---|
| `pull f` (`Lf^*`) | `smallEtaleDerivedModulePullback B S hS f` | 06YY, 03G8 |
| `push f` (`Rf_*`) | `smallEtaleDerivedModulePushforward B S hS f` | 07A5 |
| `pullPushAdj f` (`Lf^* ⊣ Rf_*`) | `smallEtaleDerivedAdjunction B S hS f` | 07A6 |
| `tensor X` (`⊗^L`) | `smallEtaleDerivedTensor B S hS X` | 06YU |

`push f` is, by definition, AxiomMath's `derivedModulePushforward B S hS f` (the derived
pushforward of the morphism of small étale ringed topoi; the latter is defined in a module
outside the import list with the same body), and AxiomMath identifies it with the total
right derived functor of the direct image of modules
(`smallEtaleDerivedModulePushforwardIso`).

All four functors are defined on the whole of `D(𝒪)`.  That `Rf_*` preserves `D_qc` (for `f`
quasi-compact and quasi-separated, Stacks 08FA), that `Lf^*` does (Stacks 08F4) and that `⊗^L` does
(Stacks 08F5) are AxiomMath theorems, used in
`AlgebraicSpace/DerivedCategoriesOfSpaces/DqcFunctors/Defs.lean`.

What is added here: the comparison `pullTensorIso` of `Lf^*` with `⊗^L` at two objects; the four
functors send zero objects to zero objects (`pull`/`push` as adjoints, `⊗^L` by exactness in each
variable, which is part of AxiomMath's `DerivedTensorProduct` structure), and `⊗^L` is right
`t`-exact in both variables (`isLE_tensorObj`, AxiomMath's Stacks 06YU).

## References

* [GL26, §2.2]
* [Stacks, Tag 06YU]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

instance (f : X ⟶ Y) : (pull f).IsLeftAdjoint := (pullPushAdj f).isLeftAdjoint

instance (f : X ⟶ Y) : (push f).IsRightAdjoint := (pullPushAdj f).isRightAdjoint

/-- `Lf^*` sends zero objects to zero objects (it is a left adjoint). -/
theorem isZero_pull_obj (f : X ⟶ Y) {E : D B S hS Y} (hE : IsZero E) :
    IsZero ((pull f).obj E) :=
  (pull f).map_isZero hE

/-- `Rf_*` sends zero objects to zero objects (it is a right adjoint). -/
theorem isZero_push_obj (f : X ⟶ Y) {E : D B S hS X} (hE : IsZero E) :
    IsZero ((push f).obj E) :=
  (push f).map_isZero hE

/-- The comparison `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` at `(K, L)` (Stacks 07A4, AxiomMath's
`smallEtaleDerivedPullbackTensorIso`). -/
def pullTensorIso (f : X ⟶ Y) (K L : D B S hS Y) :
    (pull f).obj (tensorObj K L) ≅ tensorObj ((pull f).obj K) ((pull f).obj L) :=
  (smallEtaleDerivedPullbackTensorIso f).app (K, L)

lemma pullTensorIso_hom (f : X ⟶ Y) (K L : D B S hS Y) :
    (pullTensorIso f K L).hom = (smallEtaleDerivedPullbackTensorIso f).hom.app (K, L) :=
  rfl

lemma pullTensorIso_inv (f : X ⟶ Y) (K L : D B S hS Y) :
    (pullTensorIso f K L).inv = (smallEtaleDerivedPullbackTensorIso f).inv.app (K, L) :=
  rfl

/-- `0 ⊗^L F` is zero: tensoring in the left variable is exact (a field of AxiomMath's
`DerivedTensorProduct`). -/
theorem isZero_tensorObj_left {X : AlgebraicSpaces B S hS} {E : D B S hS X} (hE : IsZero E)
    (F : D B S hS X) : IsZero (tensorObj E F) := by
  let T := smallEtaleDerivedTensorProduct B S hS X
  let _ := T.commShift_left F
  have := T.exact_left F
  exact (T.tensor.flip.obj F).map_isZero hE

/-- `E ⊗^L 0` is zero: tensoring in the right variable is exact. -/
theorem isZero_tensorObj_right {X : AlgebraicSpaces B S hS} (E : D B S hS X) {F : D B S hS X}
    (hF : IsZero F) : IsZero (tensorObj E F) := by
  let T := smallEtaleDerivedTensorProduct B S hS X
  let _ := T.commShift_right E
  have := T.exact_right E
  exact (T.tensor.obj E).map_isZero hF

/-- **`⊗^L` is right `t`-exact in both variables** (Stacks 06YU): for `E ∈ D^{≤ a}(X)` and
`F ∈ D^{≤ b}(X)`, `E ⊗^L F ∈ D^{≤ a + b}(X)`.  AxiomMath:
`DCAG.SheafOfModules.DerivedTensorProduct.isLE_tensor_general` (Stacks 06YU) at
`T = smallEtaleDerivedTensorProduct B S hS X`.

The two instance arguments are passed explicitly.  AxiomMath states the theorem on the derived
category of `(smallEtaleRingedSite B S hS X).Modules`, while `D B S hS X` is the derived category
of `SheafOfModules (ringedToposStructureRingSheaf B S hS X)`: these two spellings of the modules on
the small étale site agree only after unfolding `smallEtaleRingedSite`, so instance search does not
find `DerivedCategory.IsLE E a` at the former type. -/
theorem isLE_tensorObj {X : AlgebraicSpaces B S hS} (E F : D B S hS X) (a b : ℤ) [E.IsLE a]
    [F.IsLE b] : (tensorObj E F).IsLE (a + b) :=
  @DCAG.SheafOfModules.DerivedTensorProduct.isLE_tensor_general _ _ _ _ _ _ _
    (smallEtaleDerivedTensorProduct B S hS X) E F a b ‹_› ‹_›

end DCAG.AlgebraicSpace

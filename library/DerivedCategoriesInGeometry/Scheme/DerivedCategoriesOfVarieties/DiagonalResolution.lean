/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.AlgebraicGeometry.ResolutionsAndBounds.DiagonalResolution
public import Preliminaries.Tags.Attribute

/-!
# Resolutions of the diagonal of a scheme with an ample invertible sheaf

Let `X` be a separated scheme of finite type over a field `k` that carries an ample invertible
sheaf. The structure sheaf of the diagonal of `X ×_k X` has a resolution
`⋯ → A_1 ⊠ B_1 → A_0 ⊠ B_0 → 𝒪_Δ → 0` with `A_i` and `B_i` finite locally free.

## Main results

* `AlgebraicGeometry.nonempty_diagonalResolution_of_isAmple`: the resolution.

## References

* [Bal09, Corollary 6.3]
* [Stacks Project, Tag 0FZ2](https://stacks.math.columbia.edu/tag/0FZ2)
* [Stacks Project, Tag 0F87](https://stacks.math.columbia.edu/tag/0F87)
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **[Bal09, Corollary 6.3].** The structure sheaf of the diagonal of a separated scheme `X` of
finite type over a field with an ample invertible sheaf has a resolution by the external tensor
products `A_i ⊠ B_i` of finite locally free `𝒪_X`-modules. The proof uses that `X` has the
resolution property ([Stacks, Tag 0F87]) and that then every coherent module on `X ×_k X` is a
quotient of such a product ([Stacks, Tag 0FZ0]).

Source statement: "On $X\times X$, there is a resolution of the structure sheaf of the diagonal
$\Delta_X$, $\cdots\to A_N\boxtimes B_N\to\cdots\to A_1\boxtimes B_1\to A_0\boxtimes B_0\to
\mathcal{O}_{\Delta_X}\to 0$, where $A_i$ and $B_i$ are locally-free coherent sheaves."  There `X`
is projective; Corollary 6.4 is the same statement for `X` quasi-projective. -/
@[paper Bal09 "6.3", paper Bal09 "6.4"]
theorem nonempty_diagonalResolution_of_isAmple {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] (hL : DCAG.Ample.IsAmple X L) :
    Nonempty (DiagonalResolution f) := by
  have := hasResolutionProperty_of_isAmple L hL
  exact nonempty_diagonalResolution_of_externalTensorCovers f
    fun M hM ↦ (nonempty_externalTensorCover k f M hM).some

end AlgebraicGeometry

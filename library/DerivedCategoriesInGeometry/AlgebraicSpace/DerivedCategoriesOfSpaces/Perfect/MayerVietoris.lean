/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris

/-!
# The morphisms of an elementary distinguished square of algebraic spaces

An elementary distinguished square `(U ⊆ W, V ⟶ W)` of algebraic spaces has the morphisms
`edsOpenHom : U ⟶ W` and `edsEtaleHom : V ⟶ W` of algebraic spaces, whose underlying morphisms of
sheaves are the given ones.

## Main results

* `AlgebraicGeometry.Space.edsOpenHom_hom`, `AlgebraicGeometry.Space.edsEtaleHom_hom`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The morphism of sheaves underlying `U ⟶ W` is the inclusion. -/
@[simp]
theorem edsOpenHom_hom : (edsOpenHom B S hS hsq).hom = Uo.ι :=
  rfl

/-- The morphism of sheaves underlying `V ⟶ W` is the étale morphism of the square. -/
@[simp]
theorem edsEtaleHom_hom : (edsEtaleHom B S hS hsq).hom = fV :=
  rfl

end AlgebraicGeometry.Space

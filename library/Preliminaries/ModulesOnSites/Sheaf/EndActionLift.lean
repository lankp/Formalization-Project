/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/EndActionLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Lifting an additive functor on abelian sheaves to sheaves of `Λ`-modules

Let `Λ` be a ring and let `G` be an additive functor from abelian sheaves on a site `(C₁, J₁)`
to abelian sheaves on a site `(C₂, J₂)`. This file lifts `G` to a functor on sheaves of
`Λ`-modules, together with the identification of the lift with `G` on underlying abelian
sheaves.

A sheaf of `Λ`-modules `F` carries, for every `a : Λ`, multiplication by `a` as an endomorphism
of its underlying abelian sheaf `A`, and `a ↦ (a • ·)` is a ring map `Λ → End A`. An additive
functor carries that to a ring map `Λ → End (G A)`, which is exactly a `Λ`-module structure on
the sections of `G A` compatible with the restriction maps; and `G A` is a sheaf, so the
resulting presheaf of `Λ`-modules is a sheaf as well.

## Implementation notes

The coefficient ring `Λ` is an arbitrary ring, not a commutative one. One might expect
commutativity to be needed in order for multiplication by `a : Λ` on a sheaf of `Λ`-modules to
be a morphism, but no morphism of `Λ`-modules is required here: multiplication by `a` is used
only as an endomorphism of the *underlying abelian sheaf*, which is Mathlib's
`ModuleCat.smulNatTrans`, a ring map `Λ →+* End (forget₂ (ModuleCat Λ) AddCommGrpCat)` for any
ring `Λ`.

The sheaf condition is transferred with `CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp` along
`forget₂ (ModuleCat Λ) AddCommGrpCat`, which reflects limits of every size by
`ModuleCat.forget₂AddCommGroup_reflectsLimitOfSize`. Unlike
`CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` this incurs no size condition relating the
module universe to the universes of the site, which matters for the small étale sites: there
the coefficient universe is pinned to a cutoff that has nothing to do with the universes of the
site itself.

The proofs below all reduce to the underlying abelian morphisms, which
`CategoryTheory.ObjectProperty.ι` and `forget₂ (ModuleCat Λ) AddCommGrpCat` do faithfully, and
are then `rfl`; the only one with content is `sheafScalarEnd_naturality`, which is
`ModuleCat.smul_naturality`, i.e. `Λ`-linearity of a morphism of sheaves of `Λ`-modules. In
particular the comparison of the lift with the original functor is an equality of functors, not
merely an isomorphism: the presheaf of abelian groups underlying `ofEndAction` is definitionally
the presheaf it was built from, and `CategoryTheory.Presheaf.IsSheaf` is a `Prop`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w r u₁ v₁ u₂ v₂ u₃ v₃

namespace DCAG.ModuleCatLift

/-- The map an additive functor induces on endomorphism rings. -/
public def mapEndRingHom {D₁ : Type u₁} [Category.{v₁} D₁] [Preadditive D₁] {D₂ : Type u₂}
    [Category.{v₂} D₂] [Preadditive D₂] (H : D₁ ⥤ D₂) [H.Additive] (Z : D₁) :
    End Z →+* End (H.obj Z) where
  toFun e := .of (H.map e.asHom)
  map_one' := End.ext (H.map_id Z)
  map_mul' _ _ := End.ext (H.map_comp _ _)
  map_zero' := End.ext (H.map_zero Z Z)
  map_add' _ _ := End.ext H.map_add

end DCAG.ModuleCatLift

end

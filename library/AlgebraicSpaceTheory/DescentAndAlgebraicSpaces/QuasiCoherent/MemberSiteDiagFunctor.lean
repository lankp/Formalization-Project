/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/MemberSiteDiagFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteDiagonal

/-!
# The charts of one member, as a functor to the site of the charts of the members

Let `X` be an algebraic space over a scheme `S` and let `(f i : Y i ⟶ X)` be a family of
algebraic spaces étale over `X`.  Reading a morphism of charts of one member as a morphism of the
site of the charts of the members,
`AlgebraicGeometry.Space.QuasiCoherentDescent.memberDiagHom`, is functorial; this file carries
that functor and the identifications a consumer of the sheaf condition on the charts of the
members needs on top of
`AlgebraicGeometry.Space.QuasiCoherentDescent.memberDatumAbFunctor_map_memberDiagHom_eq`.

All names below are in the namespace `AlgebraicGeometry.Space.QuasiCoherentDescent`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.memberDiagHom_comp_congr`: two morphisms of charts
  of one member with a common composite stay so when read as morphisms of the site.  This is the
  commutation a compatible family on a sieve of the site is read at.

## Implementation notes

`AlgebraicGeometry.Space.QuasiCoherentDescent.opComp_map` states the restriction map of a presheaf
read along a functor with **every datum a variable**.  It is `rfl`, and it is stated because the
instantiation of a variable is a first-order assignment while the same reduction performed on the
presheaf of a descent datum is a timeout: the presheaf's restriction map carries the transition of
the datum, and reducing a composite functor's restriction map down to it unfolds that transition.

`.memberDiagSect_type` is a **theorem** and not a coercion carried by a `def`.  The same
identification in the type of a `def` whose body is the section itself is a kernel timeout, while
the identification as an equation of types is affordable; so a consumer transports along it rather
than relying on the two spellings to be recognized.

## References

* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
* [Stacks Project, Tag 04W3](https://stacks.math.columbia.edu/tag/04W3)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

/-! ### The charts of one member as a functor -/

/-- **Two morphisms of charts of one member with a common composite have a common composite when
read as morphisms of the site of the charts of the members.**  This is the commutation a
compatible family on a sieve of the site is read at, so that the compatibility of such a family
restricted to the arrows inside one member is the compatibility of the original family at the
morphisms of the site those arrows produce. -/
theorem memberDiagHom_comp_congr {i : I} {Z Y₁ Y₂ V : SmallEtale B S hS (Yi i).1}
    (g₁ : Z ⟶ Y₁) (g₂ : Z ⟶ Y₂) (a₁ : Y₁ ⟶ V) (a₂ : Y₂ ⟶ V) (h : g₁ ≫ a₁ = g₂ ≫ a₂) :
    memberDiagHom B S hS Yi f hf g₁ ≫ memberDiagHom B S hS Yi f hf a₁ =
      memberDiagHom B S hS Yi f hf g₂ ≫ memberDiagHom B S hS Yi f hf a₂ :=
  ((memberDiagHom_comp B S hS Yi f hf g₁ a₁).symm.trans
      (congrArg (fun k : Z ⟶ V => memberDiagHom B S hS Yi f hf k) h)).trans
    (memberDiagHom_comp B S hS Yi f hf g₂ a₂)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end

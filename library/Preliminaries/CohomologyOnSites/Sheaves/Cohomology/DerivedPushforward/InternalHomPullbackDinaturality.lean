/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackDinaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# Dinaturality of the tensor–internal-hom bijection on a ringed space

Let `(Z, 𝒪_Z)` be a ringed space.  The derived tensor product and the derived internal hom on
`D(𝒪_Z)` are related by the bijection

`Hom(A, R𝓗om_{𝒪_Z}(B, C)) ≃ Hom(A ⊗^L_{𝒪_Z} B, C)`

([Stacks, Tag 08DI]), which is `DCAG.SheafOfModules.derivedSheafHomTensorEquiv`.  It is functorial
in the three objects ([Stacks, Tag 08J8]).  Its naturality in `A` is
`DCAG.Cohomology.DerivedInternalHomPullback.tensorHomEquivNaturalLeft_ringedSpace` of
`Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility`. This file
treats the variable `B`, which is contravariant on the left of the bijection and covariant on the
right, so that the statement is a *dinaturality* identity: postcomposing `ψ : A ⟶ R𝓗om(B, C)` with
the map induced by `φ : B' ⟶ B` corresponds to precomposing the transpose of `ψ` with `1 ⊗ φ`.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.TensorHomEquivDinatural`: dinaturality
  of a tensor–internal-hom bijection in its internal-hom variable, for a category with an internal
  hom, a tensor product on pairs and a bijection between them.  The corresponding notion for the
  source variable is
  `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.TensorHomEquivNaturalLeft`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.uncurry_map_id_mkHom`: the uncurrying of a
  bifunctor at an identity paired with a morphism.
* `DCAG.Cohomology.DerivedInternalHomPullback.derivedCurryHomEquiv_dinaturality_uncurried` and
  `…_toEquiv`: the dinaturality for the derived tensor product as a functor on pairs, with the
  bijection read as an additive equivalence and as a bijection.
* `DCAG.Cohomology.DerivedInternalHomPullback.tensorHomEquivDinatural_ringedSpace`: the bijection
  is dinatural in its internal-hom variable.

## Implementation notes

The bijection is written as `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv` of
`DCAG.SheafOfModules.ringedSite Z.sheaf`, for which dinaturality is proved on every ringed site.  It
is the same family of additive equivalences as
`DCAG.SheafOfModules.derivedSheafHomTensorEquiv Z.sheaf`, but the elaborator does not identify the
two once they are applied.

The dinaturality is proved in three declarations, since a single one exceeds `maxRecDepth`: the
first passes from the curried tensor product to the uncurried one, the second from the additive
equivalence to the bijection, the third to the form of `Transpose.TensorHomEquivDinatural`.

## References

* [Stacks Project, Tag 08DI](https://stacks.math.columbia.edu/tag/08DI)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

-- The derived pullback and the derived internal hom name the structure sheaf of a ringed space
-- differently, by `structureSheafRing` and by
-- `DCAG.SheafOfModules.Tensor.ringSheaf`; the two are the same sheaf of rings by `rfl`, and
-- the statements below mix them.  `structureSheafRing` is `@[instance_reducible]`, so it is
-- already unfolded both by instance search and at `implicit` transparency, but its reduct stops
-- at an explicit-constructor projection while `Tensor.ringSheaf Z.sheaf` reduces to
-- `(sheafCompose _ _).obj Z.sheaf`; the last two Mathlib definitions are the gap between them,
-- and they are the list
-- `Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackInvertibility`
-- carries for the statements this file applies.
--
-- The list is set per section rather than once for the file, because the two groups of
-- declarations below need the crossing at two *different* transparencies, and a name can carry
-- only one reducibility setting at a time.  `implicit` transparency is strictly above
-- `instances`, so `implicit_reducible` is the setting that keeps a definition opaque to type
-- class *search* while unfolding it for implicit-argument unification, and `instance_reducible`
-- is the one that does both.  See each section.

namespace Transpose

/-- **Dinaturality of a tensor–internal-hom bijection in its internal-hom variable:** the
transpose of a morphism postcomposed with the map induced by `φ : B' ⟶ B` is the transpose
precomposed with `1 ⊗ φ`.

The variable occurs contravariantly on the left of the bijection and covariantly on the right, so
this is a dinaturality identity and not a naturality square.  It is the companion of
`TensorHomEquivNaturalLeft`, the clause in the source variable. -/
def TensorHomEquivDinatural {D : Type*} [Category D] (H : Dᵒᵖ ⥤ D ⥤ D) (T : D × D ⥤ D)
    (e : ∀ A B C : D, (A ⟶ (H.obj (op B)).obj C) ≃ (T.obj (A, B) ⟶ C)) : Prop :=
  ∀ (A B B' C : D) (φ : B' ⟶ B) (ψ : A ⟶ (H.obj (op B)).obj C),
    e A B' C (ψ ≫ (H.map φ.op).app C) = T.map (𝟙 A ×ₘ φ) ≫ e A B C ψ

end Transpose

/-! ### Dinaturality on a ringed space -/

section Dinaturality

/-- **The uncurrying of a bifunctor at an identity paired with a morphism.**  For a bifunctor `F`
and `φ : B' ⟶ B` the functor on pairs `Functor.uncurry.obj F` sends `𝟙 A ×ₘ φ` to
`(F.obj A).map φ`. -/
theorem uncurry_map_id_mkHom {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D ⥤ E) (A : C) {B B' : D} (φ : B' ⟶ B) :
    (Functor.uncurry.obj F).map ((𝟙 A) ×ₘ φ) = (F.obj A).map φ := by
  simp [Functor.uncurry]

variable (Z : RingedSpace.{u, u})

section Crossing

-- The two identities of this section meet the crossing only in implicit and instance-implicit
-- arguments, where `implicit` transparency is what is used, and they are the largest terms in
-- the file: unfolding these three for instance search as well sends the congruence `convert`
-- builds for `derivedCurryHomEquiv_dinaturality_uncurried` past `maxRecDepth`.
attribute [local implicit_reducible] structureSheafRing CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

/-- **Dinaturality of the tensor–internal-hom bijection on a ringed space** ([Stacks, Tag 08J8]).
Postcomposing `ψ : A ⟶ R𝓗om(B, C)` with the map `R𝓗om(B, C) ⟶ R𝓗om(B', C)` induced by `φ : B' ⟶ B`
corresponds to precomposing the transpose of `ψ` with `1 ⊗ φ`.

This is `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_dinaturality` at
`DCAG.SheafOfModules.ringedSite Z.sheaf`, with the curried form of the derived tensor product
replaced by the uncurried one through `uncurry_map_id_mkHom`. -/
theorem derivedCurryHomEquiv_dinaturality_uncurried
    (A B B' C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    (φ : B' ⟶ B)
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    RingedSite.derivedCurryHomEquiv (DCAG.SheafOfModules.ringedSite Z.sheaf) A B' C
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).map φ.op).app C) =
      (internalHomTensorUncurried Z).map ((𝟙 A) ×ₘ φ) ≫
        RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C ψ := by
  convert (RingedSite.derivedCurryHomEquiv_dinaturality
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A C φ ψ).trans
      (congrArg (· ≫ RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C ψ)
        (uncurry_map_id_mkHom (internalHomTensorProduct Z).tensor A φ)).symm using 2
  -- What `using 2` leaves is the induced map written at the two spellings of the derived
  -- internal hom, `DCAG.SheafOfModules.derivedSheafHom Z.sheaf` against the
  -- `derivedSheafHomBifunctor` of the same ringed site, which is the abbreviation for it.  The
  -- congruence `convert` builds closes its leaves at `reducible` transparency, and the two
  -- differ in instance arguments carrying the sheaf of rings, so settling them needs `implicit`
  -- transparency — which is what this file's reducibility list is for, and what `rfl` uses.
  rfl

/-- `derivedCurryHomEquiv_dinaturality_uncurried` with the additive equivalence read as a bijection,
as in `Transpose.TensorHomEquivDinatural`. -/
theorem derivedCurryHomEquiv_dinaturality_uncurried_toEquiv
    (A B B' C : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z))
    (φ : B' ⟶ B)
    (ψ : A ⟶ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).obj (op B)).obj C) :
    (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B' C).toEquiv
        (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).map φ.op).app C) =
      (internalHomTensorUncurried Z).map ((𝟙 A) ×ₘ φ) ≫
        (RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv ψ :=
  (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B' C))
      (ψ ≫ ((DCAG.SheafOfModules.derivedSheafHom Z.sheaf).map φ.op).app C)).trans
    ((derivedCurryHomEquiv_dinaturality_uncurried Z A B B' C φ ψ).trans
      (congrArg ((internalHomTensorUncurried Z).map ((𝟙 A) ×ₘ φ) ≫ ·)
        (congrFun (AddEquiv.coe_toEquiv (RingedSite.derivedCurryHomEquiv
          (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C)) ψ).symm))

end Crossing

section Predicate

-- The predicate below takes its category from the derived internal hom, so its three objects are
-- modules over `Tensor.ringSheaf`.  The tensor–internal-hom bijection is an `AddEquiv`, and
-- instance search finds the additive structure on its groups of morphisms only with
-- `Tensor.ringSheaf` and `SheafedSpace.sheaf` unfolded at `instances` transparency.
-- `structureSheafRing` stays `@[instance_reducible]`: as `implicit_reducible`, as in the section
-- above, instance search would no longer see it.
attribute [local implicit_reducible] CategoryTheory.sheafCompose
attribute [local instance_reducible] DCAG.SheafOfModules.Tensor.ringSheaf
  AlgebraicGeometry.SheafedSpace.sheaf

/-- **The tensor–internal-hom bijection on a ringed space is dinatural in its internal-hom
variable** ([Stacks, Tag 08J8]).  This is `Transpose.TensorHomEquivDinatural` for the bijection
`Hom(A, R𝓗om(B, C)) ≃ Hom(A ⊗^L B, C)`; the naturality in `A` is
`tensorHomEquivNaturalLeft_ringedSpace`.

The bijection is written as `RingedSite.derivedCurryHomEquiv` of
`DCAG.SheafOfModules.ringedSite Z.sheaf`, the same family of additive equivalences as
`DCAG.SheafOfModules.derivedSheafHomTensorEquiv Z.sheaf`. -/
@[stacks 08J8 "dinaturality of the bijection of morphism groups of Tag 08DI in its internal-hom \
variable, read on a ringed space at the uncurried spelling of the derived tensor product; the \
companion clause in the source variable is tensorHomEquivNaturalLeft_ringedSpace"]
theorem tensorHomEquivDinatural_ringedSpace :
    Transpose.TensorHomEquivDinatural (DCAG.SheafOfModules.derivedSheafHom Z.sheaf)
      (internalHomTensorUncurried Z)
      (fun A B C => (RingedSite.derivedCurryHomEquiv
        (DCAG.SheafOfModules.ringedSite Z.sheaf) A B C).toEquiv) := by
  intro A B B' C φ ψ
  convert derivedCurryHomEquiv_dinaturality_uncurried_toEquiv Z A B B' C φ ψ using 1

end Predicate

end Dinaturality

end DCAG.Cohomology.DerivedInternalHomPullback

end

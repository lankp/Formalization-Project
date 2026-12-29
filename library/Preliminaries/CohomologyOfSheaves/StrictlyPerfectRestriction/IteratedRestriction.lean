/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/IteratedRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs

/-!
# Iterated restriction of modules on a ringed space

Restricting a ringed space to an open `U` and then restricting the result to an open `V` of
`X.restrict U` lands in a *different* category of modules from restricting `X` directly to the
image of `V` in `X`, even though the two ringed spaces are canonically isomorphic. This file
provides the transport between the two.

## Main definitions

* `AlgebraicGeometry.RingedSpace.PseudoCoherence.overFunctorIsoRestrictModules` identifies
  restriction to the slice sheaf of rings
  over `U`, followed by
    `AlgebraicGeometry.RingedSpace.PseudoCoherence.sheafOfModulesEquivRestrict`, with
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.restrictModules`.

## Implementation notes

Mathlib has the corresponding transport only for schemes (`AlgebraicGeometry.Scheme.Hom.isoImage`);
for presheafed, sheafed and ringed spaces only the `⊤` case (`restrictTopIso`) exists.

The equivalence is built with `SheafOfModules.pushforwardPushforwardEquivalence` from the
equivalence of sites `Opens ↥V ≌ Opens ↥(U.ι ''ᵁ V)` induced by the evident homeomorphism. The
structure sheaf of an open restriction is, by construction, the structure sheaf of `X` composed
with the open-image functor on opens, so both comparison maps of sheaves of rings are values of
`X.presheaf` on morphisms of `Opens X`. Since `Opens X` is a partial order its morphisms are
unique, so every coherence condition -- naturality of the two comparison maps and the two
compatibilities demanded by `pushforwardPushforwardEquivalence` -- reduces to the statement that
`X.presheaf` takes parallel morphisms to equal morphisms.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u

section Carrier

variable {X : RingedSpace.{u, u}} {U : Opens X.carrier}
  {V : Opens (X.restrict U.isOpenEmbedding).carrier}

/-- The inclusion of the twice-restricted carrier into `X`. -/
def dblIncl (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier) :
    ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding).carrier ⟶ X.carrier :=
  Opens.inclusion' V ≫ Opens.inclusion' U

/-- A point of the twice-restricted carrier lies in the image of `V` in `X`. -/
theorem dblIncl_mem (p : ((X.restrict U.isOpenEmbedding).restrict V.isOpenEmbedding).carrier) :
    dblIncl X U V p ∈ U.isOpenEmbedding.functor.obj V := by
  obtain ⟨⟨y, hy⟩, hp⟩ := p
  exact ⟨⟨y, hy⟩, hp, rfl⟩

/-- A point of the image of `V` in `X` lies in `U`. -/
theorem mem_of_mem_image (q : ↥(U.isOpenEmbedding.functor.obj V)) : (q.1 : X.carrier) ∈ U := by
  obtain ⟨a, -, ha⟩ := q.2
  exact ha ▸ a.2

/-- A point of the image of `V` in `X`, viewed in `U`, lies in `V`. -/
theorem mem_of_mem_image' (q : ↥(U.isOpenEmbedding.functor.obj V)) :
    (⟨q.1, mem_of_mem_image q⟩ : ↥U) ∈ V := by
  obtain ⟨a, haV, ha⟩ := q.2
  have h : (⟨q.1, mem_of_mem_image q⟩ : ↥U) = a := Subtype.ext ha.symm
  rwa [h]

end Carrier

section Rings

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)
  (V : Opens (X.restrict U.isOpenEmbedding).carrier)

/-- **Restriction to the slice is restriction to the open subspace.** The ringed-space analogue
of Mathlib's `AlgebraicGeometry.Scheme.Modules.overFunctorEquiv`: the slice sheaf of rings over
`U` and the structure sheaf of `X.restrict U` are two presentations of the same thing, and
`AlgebraicGeometry.RingedSpace.PseudoCoherence.sheafOfModulesEquivRestrict` turns one into the
other. -/
def overFunctorIsoRestrictModules (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    SheafOfModules.overFunctor.{u} (structureSheafOfRings X) U ⋙
        (sheafOfModulesEquivRestrict.{u} X U).functor ≅
      restrictModules.{u} X U :=
  Iso.refl _

end Rings

section StrictlyPerfect

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- Restriction of modules to an open subspace is additive. -/
instance : (restrictModules.{u} X U).Additive := ⟨by intros; ext W x; rfl⟩

/-- Restriction to an open subspace is a left adjoint, because restriction to the slice sheaf of
rings is (`SheafOfModules.overFunctor` is a pushforward along an identity) and
`AlgebraicGeometry.RingedSpace.PseudoCoherence.sheafOfModulesEquivRestrict` is an equivalence. -/
instance : (restrictModules.{u} X U).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso (overFunctorIsoRestrictModules X U)

/-- **Restriction preserves finite free modules.** Restriction preserves the structure sheaf as a
module over itself on the nose, and preserves biproducts because it preserves coproducts. -/
def restrictModulesFiniteFreeIso (n : ℕ) :
    (restrictModules.{u} X U).obj (finiteFree X n) ≅
      finiteFree (X.restrict U.isOpenEmbedding) n :=
  letI : PreservesBiproduct (fun _ : Fin n => structureModule X) (restrictModules.{u} X U) :=
    preservesBiproduct_of_preservesCoproduct _
  (Functor.mapBiproduct (restrictModules.{u} X U) (fun _ : Fin n => structureModule X)).trans
    (biproduct.whiskerEquiv (Equiv.refl (Fin n)) (fun _ => Iso.refl _))

/-- **Restriction preserves direct summands of finite free modules.** -/
theorem isDirectSummandOfFiniteFree_restrictModules (E : OXMod.{u} X)
    (hE : IsDirectSummandOfFiniteFree E) :
    IsDirectSummandOfFiniteFree ((restrictModules.{u} X U).obj E) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract E).mp hE
  exact (isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨n, ⟨(ρ.map (restrictModules.{u} X U)).trans (restrictModulesFiniteFreeIso X U n).retract⟩⟩

/-- **The restriction of a strictly perfect complex is strictly perfect.** Restriction preserves
zero morphisms, so it cannot create a nonzero term, and it preserves direct summands of finite
free modules by
  `AlgebraicGeometry.RingedSpace.PseudoCoherence.isDirectSummandOfFiniteFree_restrictModules`. -/
theorem isStrictlyPerfect_restrictComplex (X : RingedSpace.{u, u}) (U : Opens X.carrier)
    {P : CochainComplex (OXMod.{u} X) ℤ} (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect (restrictComplex P U) :=
  ⟨hP.bounded.subset fun _ hi h => hi ((restrictModules.{u} X U).map_isZero h),
    fun i => isDirectSummandOfFiniteFree_restrictModules X U _ (hP.directSummand i)⟩

end StrictlyPerfect

end AlgebraicGeometry.RingedSpace.PseudoCoherence

end

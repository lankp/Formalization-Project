/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleStalkAsPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CommonBigSites
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence

/-!
# The stalk functor at a geometric point is a pullback functor

Let `X` be an algebraic space over `S` and let `x` be a geometric point of `X`, that is a
morphism `Spec(k) ⟶ X` with `k` an algebraically closed field. The geometric point is in
particular a morphism of algebraic spaces from the space represented by `Spec(k)`, so it
induces a morphism of small étale topoi; this file identifies the stalk functor at `x` with
the inverse image along that morphism, followed by global sections. Global sections on the
source is an equivalence onto sets, so the stalk functor loses nothing.

This is [Stacks, Tag 04K3], the analogue for algebraic spaces of [Stacks, Tag 04JN].

## Main definitions

* `AlgebraicGeometry.Space.idChart`: the identity chart of a representable presheaf, the
  terminal object of its small étale site.

## Main results

* `AlgebraicGeometry.Space.isTerminal_idChart` and
  `AlgebraicGeometry.Space.isInitial_idNeighborhood`: the identity chart is terminal in the
  small étale site of a representable presheaf, and carries the initial étale neighbourhood
  of the tautological geometric point.

## References

* [Stacks Project, Tag 04K3](https://stacks.math.columbia.edu/tag/04K3)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 03QT](https://stacks.math.columbia.edu/tag/03QT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The identity chart of a representable presheaf -/

/-- The identity of `yoneda.obj T` is an étale chart of `yoneda.obj T`. -/
theorem isEtaleChart_id (T : BigFppfOver B S hS) :
    IsEtaleChart B S hS (yoneda.obj T) (CostructuredArrow.mk (𝟙 (yoneda.obj T))) :=
  presheaf_etale_id B S hS T

/-- The identity chart of a representable presheaf: the object of the small étale site of
`yoneda.obj T` given by the identity of `yoneda.obj T`. -/
def idChart (T : BigFppfOver B S hS) : SmallEtale B S hS (yoneda.obj T) :=
  ⟨CostructuredArrow.mk (𝟙 (yoneda.obj T)), isEtaleChart_id B S hS T⟩

/-- The identity chart is the terminal object of the small étale site of a representable
presheaf. -/
def isTerminal_idChart (T : BigFppfOver B S hS) : IsTerminal (idChart B S hS T) := by
  have hmap (V : SmallEtale B S hS (yoneda.obj T)) (g : V.obj.left ⟶ T) :
      yoneda.map g ≫ (idChart B S hS T).obj.hom = V.obj.hom ↔ g = yonedaEquiv V.obj.hom := by
    rw [show (idChart B S hS T).obj.hom = 𝟙 (yoneda.obj T) from rfl, Category.comp_id]
    exact ⟨fun h => by rw [← h, yonedaEquiv_yoneda_map],
      fun h => h ▸ yonedaEquiv.injective (yonedaEquiv_yoneda_map _)⟩
  refine IsTerminal.ofUniqueHom
    (fun V => ObjectProperty.homMk
      (CostructuredArrow.homMk (yonedaEquiv V.obj.hom) ((hmap V _).2 rfl))) ?_
  exact fun V m => ObjectProperty.hom_ext _
    (CostructuredArrow.hom_ext _ _ ((hmap V m.hom.left).1 (CostructuredArrow.w m.hom)))

/-- The small étale site of a representable presheaf has a terminal object. -/
instance hasTerminal_smallEtale_yoneda (T : BigFppfOver B S hS) :
    HasTerminal (SmallEtale B S hS (yoneda.obj T)) :=
  (isTerminal_idChart B S hS T).hasTerminal

end AlgebraicGeometry.Space

end

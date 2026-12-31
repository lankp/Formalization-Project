/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
ClosedEmbeddingPushforwardColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ExactPushforwardCounit
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed

/-!
# Pushforward along a closed embedding preserves colimits and total complexes

Let `f : X ⟶ Y` be a morphism of ringed spaces that is a homeomorphism onto a closed subset of `Y`.
The pushforward `f_*` of sheaves of modules preserves colimits. Hence it commutes with total
complexes, and the derived pushforward `Rf_*` is computed by `f_*` on every complex.

## Main results

* `DCAG.Cohomology.ClosedEmbeddingPushforward.preservesColimitsOfSize_modulePushforward`: the
  pushforward preserves small colimits.
* `DCAG.Cohomology.ClosedEmbeddingPushforward.isIso_derivedPushforwardUnit_app`: the comparison
  `f_* K ⟶ Rf_* K` is an isomorphism.
* `DCAG.Cohomology.ClosedEmbeddingPushforward.isIso_totalMap_modulePushforward`: the pushforward
  commutes with total complexes.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.Cohomology.ClosedEmbeddingPushforward

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local implicit_reducible] structureSheafRing TopCat.Sheaf

/-! ### Colimits -/

/-- Pushforward of sheaves of abelian groups along a homeomorphism of base spaces is an
equivalence of categories: it is the equivalence of presheaf categories of
`TopCat.Presheaf.presheafEquivOfIso`, which carries sheaves to sheaves. -/
private def sheafEquivOfIso {X Y : TopCat.{u}} (e : X ≅ Y) :
    X.Sheaf AddCommGrpCat.{u} ≌ Y.Sheaf AddCommGrpCat.{u} :=
  let E := TopCat.Presheaf.presheafEquivOfIso AddCommGrpCat.{u} e
  { functor := TopCat.Sheaf.pushforward _ e.hom
    inverse := TopCat.Sheaf.pushforward _ e.inv
    unitIso := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (E.unitIso.app F.obj))
      (fun g ↦ ObjectProperty.hom_ext _ (E.unitIso.hom.naturality g.hom))
    counitIso := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (E.counitIso.app F.obj))
      (fun g ↦ ObjectProperty.hom_ext _ (E.counitIso.hom.naturality g.hom))
    functor_unitIso_comp F := ObjectProperty.hom_ext _ (E.functor_unitIso_comp F.obj) }

/-- The pushforward of sheaves of abelian groups along a closed embedding preserves colimits. -/
theorem preservesColimits_sheafPushforward {X Y : TopCat.{u}}
    (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f.hom) :
    PreservesColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f) := by
  let e : X ≅ TopCat.of (Set.range f) := TopCat.isoOfHomeo hf.isEmbedding.toHomeomorph
  let i : TopCat.of (Set.range f) ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : PreservesColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} e.hom) :=
    (sheafEquivOfIso e).functor.asEquivalence.toAdjunction.leftAdjoint_preservesColimits
  let : PreservesColimits (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i) :=
    ClosedImmersionSheaves.closedInclusionPushforward_preservesColimits _ hf.isClosed_range
  exact inferInstanceAs (PreservesColimits
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} e.hom ⋙
      TopCat.Sheaf.pushforward AddCommGrpCat.{u} i))

variable {X Y : RingedSpace.{u, u}}
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The pushforward of sheaves of modules along a morphism of ringed spaces that is a homeomorphism
onto a closed subset preserves small colimits. -/
@[stacks 0B55 "direct sums"]
theorem preservesColimitsOfSize_modulePushforward
    (f : X ⟶ Y) (hf : Topology.IsClosedEmbedding f.hom.base) :
    PreservesColimitsOfSize.{0, 0} (modulePushforward f) := by
  let hpush : PreservesColimitsOfSize.{0, 0}
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.hom.base) := by
    let := preservesColimits_sheafPushforward f.hom.base hf
    exact preservesColimitsOfSize_shrink _
  let hforget :
      PreservesColimitsOfSize.{0, 0} (SheafOfModules.toSheaf.{u} (structureSheafRing X)) :=
    preservesColimitsOfSize_shrink _
  let : PreservesColimitsOfSize.{0, 0}
      (modulePushforward f ⋙ SheafOfModules.toSheaf.{u} (structureSheafRing Y)) :=
    @comp_preservesColimits _ _ _ _ _ _ (SheafOfModules.toSheaf.{u} (structureSheafRing X))
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.hom.base) hforget hpush
  let : PreservesColimitsOfSize.{0, 0} (SheafOfModules.toSheaf.{u} (structureSheafRing Y)) :=
    preservesColimitsOfSize_shrink _
  let : ReflectsColimitsOfSize.{0, 0} (SheafOfModules.toSheaf.{u} (structureSheafRing Y)) :=
    reflectsColimits_of_reflectsIsomorphisms
  exact preservesColimits_of_reflects_of_preserves _
    (SheafOfModules.toSheaf.{u} (structureSheafRing Y))

/-! ### The derived pushforward is computed termwise -/

/-- For a morphism of ringed spaces that is a homeomorphism onto a closed subset, the comparison
`f_* K ⟶ Rf_* K` is an isomorphism for every complex `K`. -/
@[stacks 0B55 "the derived pushforward is the pushforward"]
theorem isIso_derivedPushforwardUnit_app (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f.hom.base)
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    IsIso ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardUnit f).app K) :=
  let := DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward f hf
  DCAG.Cohomology.ExactPushforwardAdjunction.isIso_derivedPushforwardUnit_app f K

/-! ### Totalization -/

/-- For a morphism of ringed spaces that is a homeomorphism onto a closed subset, the canonical
morphism `Tot(f_* K) ⟶ f_* Tot(K)` is an isomorphism for every double complex `K`. -/
@[stacks 0B55 "total complexes"]
theorem isIso_totalMap_modulePushforward (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f.hom.base)
    (K : HomologicalComplex₂ (SheafOfModules.{u} (structureSheafRing X))
      (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)]
    [HomologicalComplex₂.HasTotal
      (HomologicalComplex₂.TotalMap.mapBicomplex (modulePushforward f) K)
      (ComplexShape.up ℤ)] :
    IsIso (HomologicalComplex₂.TotalMap.totalMap (c₁₂ := ComplexShape.up ℤ)
      (modulePushforward f) K) := by
  let := preservesColimitsOfSize_modulePushforward f hf
  rw [← HomologicalComplex₂.TotalMap.totalIso_hom_eq_totalMap (c₁₂ := ComplexShape.up ℤ)]
  exact (HomologicalComplex₂.TotalMap.totalIso (c₁₂ := ComplexShape.up ℤ)
    (modulePushforward f) K).isIso_hom

end DCAG.Cohomology.ClosedEmbeddingPushforward

end

end

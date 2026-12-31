/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/CutOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.LimitApproxFunctor.Stage

/-!
# A diagram cut out by the images of a natural transformation

If `ν : E ⟶ D` has open immersions as components and their images form a compatible family of opens
of `D`, the subdiagram they cut out is isomorphic to `E`. This is applied to the two legs of a glued
diagram and their intersection.

## Main definitions

* `AlgebraicGeometry.compatibleOpensDiagramIso`: the natural isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.gluePair_opensRange_inf`: inside a glueing, the images of the two legs
  meet in the image of the common open subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v w u

namespace AlgebraicGeometry

/-- The isomorphism of `E` with the subdiagram of `D` cut out by a compatible family of opens equal
to the images of the components of `ν : E ⟶ D`. -/
noncomputable def compatibleOpensDiagramIso {J : Type w} [Category.{v} J]
    {D E : J ⥤ Scheme.{u}} (ν : E ⟶ D) [∀ j, IsOpenImmersion (ν.app j)]
    (V : ∀ j, (D.obj j).Opens) (hV : ∀ ⦃j k : J⦄ (u : j ⟶ k), D.map u ⁻¹ᵁ V k = V j)
    (hνV : ∀ j, (ν.app j).opensRange = V j) :
    E ≅ compatibleOpensDiagram D V hV :=
  NatIso.ofComponents
    (fun j ↦ IsOpenImmersion.isoOfRangeEq (ν.app j) (V j).ι (by
      rw [Scheme.Opens.range_ι, ← hνV j, Scheme.Hom.coe_opensRange]))
    fun {j k} u ↦ by
      refine (cancel_mono (Scheme.Opens.ι (V k))).mp ?_
      rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc,
        Scheme.Hom.resLE_comp_ι, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
        ν.naturality u]

/-- The components of `AlgebraicGeometry.compatibleOpensDiagramIso` followed by the inclusions are
the components of `ν`. -/
@[simp]
lemma compatibleOpensDiagramIso_hom_app_ι {J : Type w} [Category.{v} J]
    {D E : J ⥤ Scheme.{u}} (ν : E ⟶ D) [∀ j, IsOpenImmersion (ν.app j)]
    (V : ∀ j, (D.obj j).Opens) (hV : ∀ ⦃j k : J⦄ (u : j ⟶ k), D.map u ⁻¹ᵁ V k = V j)
    (hνV : ∀ j, (ν.app j).opensRange = V j) (j : J) :
    (compatibleOpensDiagramIso ν V hV hνV).hom.app j ≫ (V j).ι = ν.app j :=
  IsOpenImmersion.isoOfRangeEq_hom_fac (ν.app j) ((V j).ι)
    (by rw [Scheme.Opens.range_ι, ← hνV j, Scheme.Hom.coe_opensRange])

namespace Scheme

variable {W X Y : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

/-- Inside a glueing the two legs meet exactly in the image of the common open subscheme. -/
lemma gluePair_opensRange_inf :
    (gluePairInl f g).opensRange ⊓ (gluePairInr f g).opensRange =
      (f ≫ gluePairInl f g).opensRange := by
  refine le_antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨p, hp⟩ := ht.1
    obtain ⟨q, hq⟩ := ht.2
    obtain ⟨z, hzp, -⟩ := (gluePairInl_eq_gluePairInr_iff f g).mp (hp.trans hq.symm)
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hzp, hp]⟩
  · obtain ⟨z, rfl⟩ := ht
    refine ⟨⟨f z, (Scheme.Hom.comp_apply _ _ _).symm⟩, ⟨g z, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, ← gluePair_condition f g, Scheme.Hom.comp_apply]

end Scheme

section Functor

variable {J : Type w} [Category.{v} J] {Dw Dx Dy : J ⥤ Scheme.{u}} (α : Dw ⟶ Dx) (β : Dw ⟶ Dy)
  [∀ j, IsOpenImmersion (α.app j)] [∀ j, IsOpenImmersion (β.app j)]
  (hα : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dx.map u ⁻¹ᵁ (α.app k).opensRange = (α.app j).opensRange)
  (hβ : ∀ ⦃j k : J⦄ (u : j ⟶ k), Dy.map u ⁻¹ᵁ (β.app k).opensRange = (β.app j).opensRange)

include hβ in
/-- The images of the first leg of the glued stages are a compatible family of opens. -/
lemma compatibleOpens_gluePairFunctorInl ⦃j k : J⦄ (u : j ⟶ k) :
    (gluePairFunctor α β).map u ⁻¹ᵁ ((gluePairFunctorInl α β).app k).opensRange =
      ((gluePairFunctorInl α β).app j).opensRange :=
  preimage_opensRange_of_isPullback (isPullback_gluePairFunctorInl_app α β hβ u).flip

include hα in
/-- The images of the second leg of the glued stages are a compatible family of opens. -/
lemma compatibleOpens_gluePairFunctorInr ⦃j k : J⦄ (u : j ⟶ k) :
    (gluePairFunctor α β).map u ⁻¹ᵁ ((gluePairFunctorInr α β).app k).opensRange =
      ((gluePairFunctorInr α β).app j).opensRange :=
  preimage_opensRange_of_isPullback (isPullback_gluePairFunctorInr_app α β hα u).flip

include hα hβ in
/-- The intersections of the images of the two legs are a compatible family of opens. -/
lemma compatibleOpens_gluePairFunctorInter ⦃j k : J⦄ (u : j ⟶ k) :
    (gluePairFunctor α β).map u ⁻¹ᵁ
        (((gluePairFunctorInl α β).app k).opensRange ⊓
          ((gluePairFunctorInr α β).app k).opensRange) =
      ((gluePairFunctorInl α β).app j).opensRange ⊓
        ((gluePairFunctorInr α β).app j).opensRange :=
  CompatibleOpensPair.preimage_inf_compatible (compatibleOpens_gluePairFunctorInl α β hβ)
    (compatibleOpens_gluePairFunctorInr α β hα) u

/-- Each component of the composite of `α` with the first leg of the glued diagram is an open
immersion. -/
instance isOpenImmersion_comp_gluePairFunctorInl_app (j : J) :
    IsOpenImmersion ((α ≫ gluePairFunctorInl α β).app j) :=
  inferInstanceAs (IsOpenImmersion (α.app j ≫ (gluePairFunctorInl α β).app j))

end Functor

end AlgebraicGeometry

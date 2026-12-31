/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/StrictlyPerfectRestriction/IteratedRestriction.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BoundedApproximation.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TriangleLemmas.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of modules to an open subspace

Let `U` be an open subspace of a ringed space `X`. Restriction of `O_X`-modules to `U` is
restriction to the slice of the site of opens over `U`, followed by an equivalence. It is exact and
preserves finite free modules, their direct summands and strictly perfect complexes.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictModulesIsoOverComp`: the comparison with restriction to
  the slice.
* `AlgebraicGeometry.RingedSpace.restrictModulesFiniteFreeIso`: the restriction of `O_X^{⊕ n}` is
  `O_U^{⊕ n}`.
* `SheafOfModules.pushforwardUnitIso`: the pushforward along an isomorphism of sheaves of rings
  preserves the unit module.

## Main results

* `AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits` and
  `AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits`: restriction is exact.
* `AlgebraicGeometry.RingedSpace.isStrictlyPerfect_restrictComplex`: restriction preserves strictly
  perfect complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StrictlyPerfect TopologicalSpace

universe u w

namespace SheafOfModules

variable {C D : Type*} [Category* C] [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K] {S : Sheaf J RingCat.{u}}
  {R : Sheaf K RingCat.{u}} (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R) [IsIso φ]

/-- The canonical morphism from the unit module to its pushforward along an isomorphism of sheaves
of rings is an isomorphism. -/
theorem isIso_unitToPushforwardObjUnit : IsIso (SheafOfModules.unitToPushforwardObjUnit φ) :=
  have : IsIso ((SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj).map
      (SheafOfModules.unitToPushforwardObjUnit φ)) :=
    inferInstanceAs (IsIso (Functor.whiskerRight φ.hom (forget₂ RingCat AddCommGrpCat)))
  isIso_of_reflects_iso _ (SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf S.obj)

/-- The pushforward of the unit module along an isomorphism of sheaves of rings is the unit
module. -/
def pushforwardUnitIso :
    (SheafOfModules.pushforward.{u} φ).obj (SheafOfModules.unit R) ≅ SheafOfModules.unit S :=
  have := isIso_unitToPushforwardObjUnit φ
  (asIso (SheafOfModules.unitToPushforwardObjUnit φ)).symm

end SheafOfModules

namespace AlgebraicGeometry.RingedSpace

/-- The functor taking an open of the open subspace `U` to its image in `X`. -/
def restrictOpensInclusion (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    Opens (X.restrict U.isOpenEmbedding).carrier ⥤ Opens X.carrier :=
  U.isOpenEmbedding.functor

/-- The functor taking an open of the open subspace `U` to its image in `X` is continuous. -/
@[sga "4 III 1.9.2" "special case"]
instance isContinuous_restrictOpensInclusion (X : RingedSpace.{u, u}) (U : Opens X.carrier) :
    (restrictOpensInclusion X U).IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier) :=
  U.isOpenEmbedding.functor_isContinuous

section Exact

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The equivalence between modules on the slice over `U` and modules on the ringed space `U` is
additive. -/
instance sheafOfModulesEquivRestrict_functor_additive :
    (sheafOfModulesEquivRestrict X U).functor.Additive where
  map_add := by
    intros
    apply (SheafOfModules.fullyFaithfulForget
      (U.sheafRestrict.obj (structureSheafOfRings X))).map_injective
    ext
    rfl

/-- Restriction to `U` is restriction to the slice over `U`, followed by the equivalence with the
modules on the ringed space `U`. -/
def restrictModulesIsoOverComp :
    SheafOfModules.overFunctor (structureSheafOfRings X) U ⋙
      (sheafOfModulesEquivRestrict X U).functor ≅ restrictModules X U :=
  Iso.refl _

/-- Restriction to an open subspace is a left adjoint. -/
instance restrictModules_isLeftAdjoint : (restrictModules.{u, u, u} X U).IsLeftAdjoint :=
  have : (SheafOfModules.overFunctor.{u} (structureSheafOfRings X) U).IsLeftAdjoint :=
    inferInstanceAs (SheafOfModules.pushforward.{u}
      (𝟙 ((structureSheafOfRings X).over U))).IsLeftAdjoint
  Functor.isLeftAdjoint_of_iso (restrictModulesIsoOverComp X U)

/-- Restriction to an open subspace preserves finite colimits. -/
instance restrictModules_preservesFiniteColimits :
    PreservesFiniteColimits (restrictModules.{u, u, u} X U) :=
  inferInstance

/-- Restriction to an open subspace preserves finite limits. -/
instance restrictModules_preservesFiniteLimits :
    PreservesFiniteLimits (restrictModules.{u, u, w} X U) where
  preservesFiniteLimits _ _ _ := ⟨⟨fun hc ↦ ⟨isLimitOfReflects (SheafOfModules.forget _)
    (PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun V ↦
      isLimitOfPreserves (SheafOfModules.evaluation (structureSheafOfRings X)
        (Opposite.op (U.isOpenEmbedding.functor.obj V.unop))) hc)⟩⟩⟩

/-- The restriction of `O_X^{⊕ n}` to `U` is `O_U^{⊕ n}`. -/
def restrictModulesFiniteFreeIso (n : ℕ) :
    (restrictModules X U).obj (finiteFree X n) ≅ finiteFree (X.restrict U.isOpenEmbedding) n :=
  letI : PreservesBiproduct (fun _ : Fin n ↦ structureModule X) (restrictModules X U) :=
    preservesBiproduct_of_preservesCoproduct _
  (Functor.mapBiproduct (restrictModules X U) (fun _ : Fin n ↦ structureModule X)).trans
    (biproduct.whiskerEquiv (Equiv.refl (Fin n)) (fun _ ↦ Iso.refl _))

end Exact

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- Restriction to an open subspace preserves direct summands of finite free modules. -/
theorem isDirectSummandOfFiniteFree_restrictModules {A : OXMod.{u, u} X}
    (h : IsDirectSummandOfFiniteFree A) :
    IsDirectSummandOfFiniteFree ((restrictModules X U).obj A) :=
  isDirectSummandOfFiniteFree_map (restrictModules X U) (Iso.refl _) h

/-- The restriction of a strictly perfect complex to an open subspace is strictly perfect. -/
theorem isStrictlyPerfect_restrictComplex {E : CochainComplex (OXMod.{u, u} X) ℤ}
    (h : IsStrictlyPerfect E) (U : Opens X.carrier) : IsStrictlyPerfect (restrictComplex E U) :=
  isStrictlyPerfect_map (restrictModules X U) (Iso.refl _) h

/-- If `G ∘ F ≅ H`, then a morphism of complexes which becomes null homotopic under `F` is null
homotopic under `H`. -/
private theorem nonempty_homotopy_zero_of_compIso {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [Preadditive C] [Preadditive D] [Preadditive E] {F : C ⥤ D} {G : D ⥤ E}
    {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive] (e : F ⋙ G ≅ H)
    {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (h : Homotopy ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0) :
    Nonempty (Homotopy ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f) 0) := by
  let eC := Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)
  refine ⟨(Homotopy.ofEq ?_).trans
    ((((G.mapHomotopy h).compLeft (eC.inv.app A)).compRight (eC.hom.app B)).trans
      (Homotopy.ofEq (by simp)))⟩
  rw [← Functor.comp_map, Category.assoc, eC.hom.naturality, eC.inv_hom_id_app_assoc]

/-- A morphism of complexes which is null homotopic on the slice over `U` is null homotopic on the
open subspace `U`. -/
theorem nonempty_homotopy_zero_restrictModules {A B : CochainComplex (OXMod.{u, u} X) ℤ}
    (f : A ⟶ B)
    (h : Nonempty (Homotopy
      (((SheafOfModules.overFunctor (structureSheafOfRings X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f) 0)) :
    Nonempty (Homotopy (((restrictModules X U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f) 0) := by
  obtain ⟨h⟩ := h
  exact nonempty_homotopy_zero_of_compIso (restrictModulesIsoOverComp X U) f h

end AlgebraicGeometry.RingedSpace

end

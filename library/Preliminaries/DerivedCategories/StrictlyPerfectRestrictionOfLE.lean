/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StrictlyPerfectRestrictionOfLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs

/-!
# Restriction of sheaves of modules to an open subspace is exact

## Main definitions

* `DCAG.SheafOfModules.pushforwardSheafOfRingsHom`: the morphism of sheaves of rings `R ⟶ f_*(R|_Z)`
  for an open embedding `f : Z ⟶ Y`.
* `DCAG.SheafOfModules.restrictSheafOfModulesAdj`: the restriction along `f` is left adjoint to the
  pushforward.

## Main results

* `DCAG.SheafOfModules.preservesFiniteLimits_pushforward`: the pushforward of sheaves of modules
  along a continuous functor of sites preserves finite limits.
* `DCAG.SheafOfModules.preservesFiniteLimits_restrictSheafOfModules`,
  `DCAG.SheafOfModules.preservesFiniteColimits_restrictSheafOfModules`: the restriction along an
  open embedding is exact.
* `StrictlyPerfect.isZero_homology_restrictComplex`: if a cohomology sheaf of a complex is zero,
  then so is the one of its restriction.

## References

* [Stacks Project, Tag 08C3](https://stacks.math.columbia.edu/tag/08C3)
* [Stacks Project, Tag 08C6](https://stacks.math.columbia.edu/tag/08C6)
* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Topology Opposite

universe w r t v₁ v₂ u₁ u₂

namespace DCAG.SheafOfModules

section LeftExact

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {Fun : C ⥤ D}
  {S : Sheaf J RingCat.{r}} {Rg : Sheaf K RingCat.{r}} [Functor.IsContinuous Fun J K]
  (φ : S ⟶ (Fun.sheafPushforwardContinuous RingCat.{r} J K).obj Rg)

/-- The pushforward of presheaves of modules along a functor of sites preserves finite limits. -/
instance preservesFiniteLimits_presheafPushforward :
    PreservesFiniteLimits (PresheafOfModules.pushforward.{w} φ.hom) := by
  have : PreservesFiniteLimits (PresheafOfModules.toPresheaf.{w}
      ((sheafToPresheaf K RingCat.{r}).obj Rg) ⋙
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ _).obj Fun.op) :=
    Limits.comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (PresheafOfModules.pushforward.{w} φ.hom ⋙ PresheafOfModules.toPresheaf S.obj) :=
    Limits.preservesFiniteLimits_of_natIso
      (PresheafOfModules.pushforwardCompToPresheaf φ.hom).symm
  exact ⟨fun _ _ _ ↦ Limits.preservesLimitsOfShape_of_reflects_of_preserves _
    (PresheafOfModules.toPresheaf S.obj)⟩

/-- The pushforward of sheaves of modules along a continuous functor of sites preserves finite
limits. -/
instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (_root_.SheafOfModules.pushforward.{w} φ) := by
  have h0 : PreservesFiniteLimits (PresheafOfModules.pushforward.{w} φ.hom) :=
    preservesFiniteLimits_presheafPushforward φ
  have : PreservesFiniteLimits (_root_.SheafOfModules.forget.{w} Rg ⋙
      PresheafOfModules.pushforward.{w} φ.hom) :=
    Limits.comp_preservesFiniteLimits _ _
  have : PreservesFiniteLimits
      (_root_.SheafOfModules.pushforward.{w} φ ⋙ _root_.SheafOfModules.forget.{w} S) :=
    Limits.preservesFiniteLimits_of_natIso
      (Iso.refl (_root_.SheafOfModules.forget.{w} Rg ⋙
        PresheafOfModules.pushforward.{w} φ.hom))
  exact ⟨fun _ _ _ ↦ Limits.preservesLimitsOfShape_of_reflects_of_preserves _
    (_root_.SheafOfModules.forget.{w} S)⟩

end LeftExact

section RightExact

variable {Y Z : TopCat.{t}} {f : Z ⟶ Y} (hf : IsOpenEmbedding f)
  (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{r})

/-- The morphism of sheaves of rings `R ⟶ f_*(R|_Z)` for an open embedding `f : Z ⟶ Y`. -/
def pushforwardSheafOfRingsHom :
    letI : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z) := inferInstance
    R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{r}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)).obj
      (restrictSheafOfRings hf R) :=
  ObjectProperty.homMk
    (Functor.whiskerRight (NatTrans.op hf.isOpenMap.adjunction.counit) R.obj)

/-- The restriction of sheaves of modules along an open embedding is left adjoint to the
pushforward. -/
def restrictSheafOfModulesAdj :
    letI : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z) := inferInstance
    letI := hf.functor_isContinuous
    restrictSheafOfModules.{w} hf R ⊣
      _root_.SheafOfModules.pushforward.{w} (pushforwardSheafOfRingsHom hf R) := by
  letI i1 : Functor.IsContinuous (Opens.map f) (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology Z) := inferInstance
  letI i2 : Functor.IsContinuous hf.functor (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) := hf.functor_isContinuous
  refine _root_.SheafOfModules.pushforwardPushforwardAdj hf.isOpenMap.adjunction
    (𝟙 (restrictSheafOfRings hf R)) (pushforwardSheafOfRingsHom hf R) ?_ ?_
  · exact NatTrans.ext (funext fun _ ↦ (Category.comp_id _).symm)
  · refine NatTrans.ext (funext fun W ↦ ?_)
    change 𝟙 _ ≫ R.obj.map _ ≫ R.obj.map _ = 𝟙 _
    rw [Category.id_comp, ← Functor.map_comp]
    convert R.obj.map_id (hf.functor.op.obj W) using 2

/-- The restriction of sheaves of modules along an open embedding preserves finite limits. -/
lemma preservesFiniteLimits_restrictSheafOfModules :
    PreservesFiniteLimits (restrictSheafOfModules.{w} hf R) := by
  let i2 : Functor.IsContinuous hf.functor (Opens.grothendieckTopology Z)
      (Opens.grothendieckTopology Y) := hf.functor_isContinuous
  exact preservesFiniteLimits_pushforward (𝟙 (restrictSheafOfRings hf R))

/-- The restriction of sheaves of modules along an open embedding preserves finite colimits. -/
lemma preservesFiniteColimits_restrictSheafOfModules :
    PreservesFiniteColimits (restrictSheafOfModules.{w} hf R) :=
  ⟨fun _ _ _ ↦
    (restrictSheafOfModulesAdj.{w} hf R).leftAdjoint_preservesColimits.preservesColimitsOfShape⟩

end RightExact

end DCAG.SheafOfModules

namespace StrictlyPerfect

open DCAG.SheafOfModules AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{r, t}} {V U : Opens X.carrier}

/-- The restriction of `𝒪_X`-modules to an open subset preserves finite limits. -/
lemma preservesFiniteLimits_restrictModules (U : Opens X.carrier) :
    PreservesFiniteLimits (restrictModules.{r, t, w} X U) :=
  preservesFiniteLimits_restrictSheafOfModules U.isOpenEmbedding (structureSheafOfRings X)

/-- The restriction of `𝒪_X`-modules to an open subset preserves finite colimits. -/
lemma preservesFiniteColimits_restrictModules (U : Opens X.carrier) :
    PreservesFiniteColimits (restrictModules.{r, t, w} X U) :=
  preservesFiniteColimits_restrictSheafOfModules U.isOpenEmbedding (structureSheafOfRings X)

/-- If a cohomology sheaf of a complex of `𝒪_X`-modules is zero, then so is the one of its
restriction to an open subset. -/
lemma isZero_homology_restrictComplex [CategoryWithHomology (OXMod.{r, w, t} X)]
    [CategoryWithHomology (OXMod.{r, w, t} (X.restrict U.isOpenEmbedding))]
    (E : CochainComplex (OXMod.{r, w, t} X) ℤ) (i : ℤ) (hE : IsZero (E.homology i)) :
    IsZero ((restrictComplex.{r, t, w} E U).homology i) := by
  have h1 := preservesFiniteLimits_restrictModules.{w} (X := X) U
  have h2 := preservesFiniteColimits_restrictModules.{w} (X := X) U
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((HomologicalComplex.exactAt_iff_isZero_homology E i).2 hE).map
    (restrictModules.{r, t, w} X U)

end StrictlyPerfect

end

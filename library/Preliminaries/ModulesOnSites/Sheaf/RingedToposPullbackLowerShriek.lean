/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposPullbackLowerShriek.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LowerShriek
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget

/-!
# A left adjoint of the inverse image of sheaves of modules

Let `v` be a continuous functor from an essentially small site.

## Main results

* `DCAG.Sheaves.ToposPullback.isRightAdjoint_pullbackModuleFunctor_restriction`: the inverse image
  of sheaves of modules along the morphism of topoi whose inverse image is restriction along `v` has
  a left adjoint.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 0788](https://stacks.math.columbia.edu/tag/0788)
* [Stacks Project, Tag 0789](https://stacks.math.columbia.edu/tag/0789)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules (inverseImageRing)
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.RingedToposModules

namespace SheafOfModules

universe uw uv uu

variable {C : Type uu} [Category.{uv} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{uw}}

/-- Restriction of scalars along an isomorphism of sheaves of rings is an equivalence of the
categories of sheaves of modules. -/
instance isEquivalence_restrictScalars (α : R ⟶ R') [IsIso α] :
    (restrictScalars.{uw} α).IsEquivalence :=
  (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso
    (asIso α).symm).isEquivalence_functor

end SheafOfModules

namespace DCAG.Sheaves.ToposPullback

universe ww vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [K.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget AddCommGrpCat.{ww})]
  (G : C ⥤ D) [G.IsContinuous J K] (O : Sheaf K RingCat.{ww})
  [EssentiallySmall.{ww} C] [LocallySmall.{ww} D]
  [HasWeakSheafify K AddCommGrpCat.{ww}] [K.WEqualsLocallyBijective AddCommGrpCat.{ww}]

/-- The restriction of sheaves of modules along a continuous functor from an essentially small site
has a left adjoint. -/
instance isRightAdjoint_restrictionModules : (restrictionModules J K G O).IsRightAdjoint :=
  have _ : (PresheafOfModules.pushforward.{ww} (F := G) (R := O.obj)
      (S := (inverseImageRing J K G O).obj)
      (𝟙 (inverseImageRing J K G O) :
        inverseImageRing J K G O ⟶ inverseImageRing J K G O).hom).IsRightAdjoint :=
    PresheafOfModules.isRightAdjoint_pushforward_of_essentiallySmall.{ww} _
  (SheafOfModules.PullbackConstruction.adjunction.{ww}
    (𝟙 (inverseImageRing J K G O) :
      inverseImageRing J K G O ⟶ inverseImageRing J K G O)).isRightAdjoint

section

variable [J.HasSheafCompose (forget RingCat.{ww})] [J.HasSheafCompose (forget AddCommGrpCat.{ww})]

/-- If the inverse image of a morphism of topoi is restriction along a continuous functor from an
essentially small site, then the inverse image of sheaves of modules has a left adjoint. -/
instance isRightAdjoint_pullbackModuleFunctor_restriction :
    (pullbackModuleFunctor J (G.sheafPushforwardContinuous (Type ww) J K) O).IsRightAdjoint :=
  have _ : (restrictionModules J K G O ⋙
      SheafOfModules.restrictScalars (restrictionRingIso J K G O).hom).IsRightAdjoint :=
    inferInstance
  Functor.isRightAdjoint_of_iso (restrictionModuleIso J K G O).symm

end

end DCAG.Sheaves.ToposPullback

namespace AlgebraicGeometry.RingedToposHom

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  (f : RingedToposHom X Y)

/-- The two forms of the inverse-image structure map agree on underlying sheaves of sets. -/
theorem forgetRing_map_fSharpInverseImage :
    X.forgetRing.map f.fSharpInverseImage =
      (sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImageRing := by
  refine (fSharpInverseImage_forget_homEquiv f).trans ?_
  exact (congrArg (f.toToposHom.adj.homEquiv _ _).symm (fSharpInverseImageRing_adjunct f)).trans
    (Equiv.symm_apply_apply _ _)

/-- If `f⁻¹O_D ⟶ O_C` is an isomorphism of sheaves of commutative rings, then it is an isomorphism
of sheaves of rings. -/
instance isIso_fSharpInverseImageRing [IsIso f.fSharpInverseImage] :
    IsIso f.fSharpInverseImageRing := by
  have _ : IsIso ((sheafCompose X.J (forget RingCat.{w})).map f.fSharpInverseImageRing) := by
    rw [← forgetRing_map_fSharpInverseImage]
    exact (X.forgetRing.mapIso (asIso f.fSharpInverseImage)).isIso_hom
  exact isIso_of_reflects_iso _ (sheafCompose X.J (forget RingCat.{w}))

end AlgebraicGeometry.RingedToposHom

end

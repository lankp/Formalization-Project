/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatteningBlowupEtaleCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ModuleSupportProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.ModulesOnSites.Stacks.CoherentLocallyNoetherian
public import SchemeTheory.TopologiesOnSchemes.FinitePresentationOnSite

/-!
# Étale descent of properties of modules

## Main results

* `isFinitePresentationOnSite_of_modulePullback_of_isEtale`: finite presentation descends along
  surjective étale morphisms.
* `isFlatOver_of_modulePullback_of_isEtale`: so does flatness over a base.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `c : Q ⟶ P` be étale and surjective.  If the pullback of a module `M` to `Q` is of finite
presentation, then so is `M`. -/
theorem isFinitePresentationOnSite_of_modulePullback_of_isEtale {P Q : AlgebraicSpaces B S hS}
    (c : Q ⟶ P) (hc : IsEtale B S hS c.hom) (hs : IsSurjective B S hS c.hom)
    (M : Modules.{u, u} B S hS P.1 P.2)
    (h : ((modulePullback B S hS c).obj M).IsFinitePresentationOnSite) :
    M.IsFinitePresentationOnSite := by
  obtain ⟨V, a, has, hae⟩ := Q.2.exists_atlas
  let W : SmallEtale B S hS P.1 := ⟨CostructuredArrow.mk (a ≫ c.hom), hc _ _ hae⟩
  have hW : IsSurjective B S hS W.1.hom := isSurjective_comp B S hS
    ((presheafSurjective_iff_isSurjective_yoneda B S hS Q.1 Q.2 V a).1 has) hs
  let k : chartSpace B S hS P W ⟶ Q := ObjectProperty.homMk a
  have h₁ : ((etaleModulePullback B S hS (chartToSpace B S hS P W)
      (isEtale_chartToSpace B S hS P W)).obj M).IsFinitePresentationOnSite :=
    .of_iso ((modulePullbackIsoEtaleModulePullback B S hS _
        (isEtale_chartToSpace B S hS P W)).app M)
      (.of_iso ((modulePullbackCompIso B S hS k c).app M)
        (isFinitePresentationOnSite_modulePullback B S hS k _ h))
  let (W : SmallEtale B S hS P.1) : HasSheafify ((SmallEtale.topology B S hS P.1).over W)
      AddCommGrpCat.{u} := AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  let M' : SheafOfModules.{u} (structureRingSheaf B S hS P) := M
  exact SheafOfModules.isFinitePresentationOnSite_of_isFinitePresentation M'
    (h := (DCAG.SheafOfModules.isFinitePresentation_iff_exists_cover_isFinitePresentation M').2
      ⟨PUnit, fun _ ↦ W, SmallEtale.coversTop_of_isSurjective B S hS P.1 P.2 W hW, fun _ ↦
        (isFinitePresentation_chartSmallEtaleRestriction_iff B S hS P M' W).1
          (SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite _ h₁)⟩)

/-- Let `c : Q ⟶ P` be étale and surjective and `M` a quasi-coherent module on `P`.  If the pullback
of `M` to `Q` is flat over `Z`, then so is `M`. -/
theorem isFlatOver_of_modulePullback_of_isEtale {P Q Z : AlgebraicSpaces B S hS} (c : Q ⟶ P)
    (hc : IsEtale B S hS c.hom) (hs : IsSurjective B S hS c.hom) (g : P ⟶ Z)
    (M : Modules.{u, u} B S hS P.1 P.2) (hM : M.IsQuasicoherentOnSite)
    (h : IsFlatOver B S hS Q.2 (c ≫ g).hom ((modulePullback B S hS c).obj M)) :
    IsFlatOver B S hS P.2 g.hom M :=
  have := hM
  (isFlatOver_modulePullback_iff_of_isSurjective_of_isFlat B S hS c g M hs
    (isFlat_of_isEtale B S hS hc)).2 h

end AlgebraicGeometry.Space

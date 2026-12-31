/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/LocallyRingedSites/MorphismsGeneral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms of ringed sites in independent universes

## References

* [Stacks Project, Tag 00XC](https://stacks.math.columbia.edu/tag/00XC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

universe w v₁ u₁ v₂ u₂ uX vX uY vY u

section MorphismOfSitesGeneral

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}

/-- The direct image of a morphism of sites is a right adjoint. -/
theorem IsMorphismOfSites.isRightAdjoint_sheafPushforwardContinuous
    (h : IsMorphismOfSites.{w} F J K) :
    (F.sheafPushforwardContinuous (Type w) J K).IsRightAdjoint := by
  obtain ⟨L, hL, -⟩ := h.hasExactLeftAdjoint
  exact ⟨L, hL⟩

/-- The inverse image of a morphism of sites is left exact. -/
theorem IsMorphismOfSites.preservesFiniteLimits_sheafPullback
    (h : IsMorphismOfSites.{w} F J K) :
    haveI := h.isRightAdjoint_sheafPushforwardContinuous
    PreservesFiniteLimits (F.sheafPullback (Type w) J K) := by
  have := h.isRightAdjoint_sheafPushforwardContinuous
  obtain ⟨L, ⟨adj⟩, hL⟩ := h.hasExactLeftAdjoint
  have := hL
  exact preservesFiniteLimits_of_natIso
    (Adjunction.leftAdjointUniq adj (F.sheafAdjunctionContinuous (Type w) J K))

/-- The morphism of topoi of a morphism of sites. -/
@[sga "4 IV 4.9.1"]
noncomputable def IsMorphismOfSites.morphismOfTopoi (h : IsMorphismOfSites.{w} F J K) :
    MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
  haveI := h.isRightAdjoint_sheafPushforwardContinuous
  { pushforward := F.sheafPushforwardContinuous (Type w) J K
    inverseImage := F.sheafPullback (Type w) J K
    adj := F.sheafAdjunctionContinuous (Type w) J K
    preservesFiniteLimits := h.preservesFiniteLimits_sheafPullback }

/-- The direct image of `h.morphismOfTopoi` is that of the functor of sites. -/
@[simp]
theorem IsMorphismOfSites.morphismOfTopoi_pushforward (h : IsMorphismOfSites.{w} F J K) :
    h.morphismOfTopoi.pushforward = F.sheafPushforwardContinuous (Type w) J K := rfl

/-- The inverse image of `h.morphismOfTopoi` is that of the functor of sites. -/
@[simp]
theorem IsMorphismOfSites.morphismOfTopoi_inverseImage (h : IsMorphismOfSites.{w} F J K) :
    haveI := h.isRightAdjoint_sheafPushforwardContinuous
    h.morphismOfTopoi.inverseImage = F.sheafPullback (Type w) J K := rfl

/-- The two notions of a morphism of sites agree if objects and morphisms are in one universe. -/
theorem CategoryTheory.Functor.IsMorphismOfSites.toIsMorphismOfSites
    {C' : Type w} [SmallCategory C'] {D' : Type w} [SmallCategory D'] {F' : C' ⥤ D'}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    (h : F'.IsMorphismOfSites J' K') : _root_.IsMorphismOfSites.{w} F' J' K' :=
  have := h.isContinuous
  { __ := h.isContinuous
    hasExactLeftAdjoint :=
      ⟨F'.sheafPullback (Type w) J' K', ⟨F'.sheafAdjunctionContinuous (Type w) J' K'⟩,
        h.preservesFiniteLimits⟩ }

end MorphismOfSitesGeneral

namespace AlgebraicGeometry

namespace RingedSite

/-- A morphism of ringed sites, in independent universes. -/
structure HomGeneral.{w', uX', vX', uY', vY'}
    (X : RingedSite.{uX', vX', w'}) (Y : RingedSite.{uY', vY', w'}) where
  /-- The functor, in the direction opposite to the represented morphism of sites. -/
  u : Y.C ⥤ X.C
  /-- The assertion that `u` defines a morphism of sites. -/
  isMorphismOfSites : IsMorphismOfSites.{w'} u Y.J X.J
  /-- The structure map `O_Y ⟶ f_* O_X`. -/
  fsharp :
    letI : u.IsContinuous Y.J X.J := isMorphismOfSites.toIsContinuous
    Y.O ⟶ (u.sheafPushforwardContinuous CommRingCat.{w'} Y.J X.J).obj X.O

namespace HomGeneral

variable {X : RingedSite.{uX, vX, w}} {Y : RingedSite.{uY, vY, w}}

/-- The functor of a morphism of ringed sites is continuous. -/
instance isContinuous (f : HomGeneral X Y) : f.u.IsContinuous Y.J X.J :=
  f.isMorphismOfSites.toIsContinuous

/-- The morphism of topoi of a morphism of ringed sites. -/
noncomputable abbrev toposHom (f : HomGeneral X Y) :
    MorphismOfTopoi (Sheaf X.J (Type w)) (Sheaf Y.J (Type w)) :=
  f.isMorphismOfSites.morphismOfTopoi

/-- The direct image of `f.toposHom` is that of the functor of sites. -/
@[simp]
theorem toposHom_pushforward (f : HomGeneral X Y) :
    f.toposHom.pushforward = f.u.sheafPushforwardContinuous (Type w) Y.J X.J := rfl

end HomGeneral

end RingedSite

end AlgebraicGeometry

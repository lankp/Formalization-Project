/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/MorphismOfTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Morphisms of topoi

A morphism of topoi `f : E → F` is a pair of adjoint functors `f⁻¹ ⊣ f_*` with `f_* : E ⥤ F` and
`f⁻¹` left exact. The definition is for all categories.

## Main definitions

* `MorphismOfTopoi`: a morphism of topoi.
* `MorphismOfTopoi.comp`: the composite of morphisms of topoi.
* `CategoryTheory.Functor.IsMorphismOfSites.morphismOfTopoi`: the morphism of topoi that a
  morphism of sites induces.

## References

* [Stacks Project, Tag 00XA](https://stacks.math.columbia.edu/tag/00XA)
* [Stacks Project, Tag 00XC](https://stacks.math.columbia.edu/tag/00XC)
-/

@[expose] public section

open CategoryTheory Limits

/-- A morphism of topoi `f : E → F`: a direct image `f_* : E ⥤ F` and an inverse image
`f⁻¹ : F ⥤ E` that is left exact and left adjoint to `f_*`. -/
structure MorphismOfTopoi.{v, u, v', u'} (E : Type u) [Category.{v} E]
    (F : Type u') [Category.{v'} F] where
  /-- The direct image (pushforward) `f_* : E ⥤ F`. -/
  pushforward : E ⥤ F
  /-- The inverse image `f⁻¹ : F ⥤ E`. -/
  inverseImage : F ⥤ E
  /-- The inverse image is left adjoint to the pushforward. -/
  adj : inverseImage ⊣ pushforward
  /-- The inverse image is left exact: it commutes with finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits inverseImage

namespace MorphismOfTopoi

universe v u v' u' v'' u''

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]
  {G : Type u''} [Category.{v''} G]

/-- The composite of morphisms of topoi. -/
@[simps, sga "4 IV 3.3.1"]
def comp (g : MorphismOfTopoi F G) (f : MorphismOfTopoi E F) : MorphismOfTopoi E G where
  pushforward := f.pushforward ⋙ g.pushforward
  inverseImage := g.inverseImage ⋙ f.inverseImage
  adj := g.adj.comp f.adj
  preservesFiniteLimits :=
    have := g.preservesFiniteLimits
    have := f.preservesFiniteLimits
    comp_preservesFiniteLimits _ _

end MorphismOfTopoi

universe w

/-- The morphism of topoi `Sh(D) → Sh(C)` that a morphism of sites `u : C ⥤ D` induces: its direct
image is the restriction of sheaves along `u`. -/
@[stacks 00XC]
noncomputable def CategoryTheory.Functor.IsMorphismOfSites.morphismOfTopoi
    {C : Type w} [SmallCategory C] {D : Type w} [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {u : C ⥤ D}
    (h : u.IsMorphismOfSites J K) :
    MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
  haveI := h.isContinuous
  { pushforward := u.sheafPushforwardContinuous (Type w) J K
    inverseImage := u.sheafPullback (Type w) J K
    adj := u.sheafAdjunctionContinuous (Type w) J K
    preservesFiniteLimits := h.preservesFiniteLimits }

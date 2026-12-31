/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Pullback of sheaves of modules along a square of ringed sites

## Main definitions

* `SheafOfModules.pushforwardSquareIso`: the two composite pushforwards of a commutative square of
  ringed sites are isomorphic.
* `SheafOfModules.pullbackSquareIso`: the two composite pullbacks are isomorphic.

## References

* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
-/

@[expose] public section

open CategoryTheory

universe v u u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

namespace SheafOfModules

section Comparison

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {L : GrothendieckTopology E}
  {F : C ⥤ D} {G : D ⥤ E} [F.IsContinuous J K] [G.IsContinuous K L] [(F ⋙ G).IsContinuous J L]
  {R : Sheaf J RingCat.{u}} {R' : Sheaf K RingCat.{u}} {R'' : Sheaf L RingCat.{u}}

/-- The morphism of sheaves of rings of a composite of two morphisms of ringed sites. -/
abbrev comparisonComp (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R')
    (ψ : R' ⟶ (G.sheafPushforwardContinuous RingCat.{u} K L).obj R'') :
    R ⟶ ((F ⋙ G).sheafPushforwardContinuous RingCat.{u} J L).obj R'' :=
  φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map ψ

end Comparison

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
  {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
  {a : C ⥤ C'} {b : C' ⥤ D'} {c : C ⥤ D} {d : D ⥤ D'}
  [a.IsContinuous J J'] [b.IsContinuous J' K'] [c.IsContinuous J K] [d.IsContinuous K K']
  [(a ⋙ b).IsContinuous J K'] [(c ⋙ d).IsContinuous J K']
  {RC : Sheaf J RingCat.{u}} {RC' : Sheaf J' RingCat.{u}}
  {RD : Sheaf K RingCat.{u}} {RD' : Sheaf K' RingCat.{u}}
  (φa : RC ⟶ (a.sheafPushforwardContinuous RingCat.{u} J J').obj RC')
  (φb : RC' ⟶ (b.sheafPushforwardContinuous RingCat.{u} J' K').obj RD')
  (φc : RC ⟶ (c.sheafPushforwardContinuous RingCat.{u} J K).obj RD)
  (φd : RD ⟶ (d.sheafPushforwardContinuous RingCat.{u} K K').obj RD')
  [(pushforward.{v} φa).IsRightAdjoint] [(pushforward.{v} φb).IsRightAdjoint]
  [(pushforward.{v} φc).IsRightAdjoint] [(pushforward.{v} φd).IsRightAdjoint]

/-- The isomorphism of the two composite pushforwards of sheaves of modules for a square of ringed
sites that commutes up to the isomorphism `e`. -/
noncomputable def pushforwardSquareIso (e : a ⋙ b ≅ c ⋙ d)
    (he : comparisonComp φc φd ≫
        (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat.{u} J K').app RD' =
      comparisonComp φa φb) :
    pushforward.{v} φd ⋙ pushforward.{v} φc ≅ pushforward.{v} φb ⋙ pushforward.{v} φa :=
  pushforwardComp.{v} φc φd ≪≫ pushforwardCongr₂.{v} _ e he ≪≫
    (pushforwardComp.{v} φa φb).symm

/-- The isomorphism of the two composite pullbacks of sheaves of modules for a square of ringed
sites that commutes up to the isomorphism `e`. -/
noncomputable def pullbackSquareIso (e : a ⋙ b ≅ c ⋙ d)
    (he : comparisonComp φc φd ≫
        (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat.{u} J K').app RD' =
      comparisonComp φa φb) :
    pullback.{v} φa ⋙ pullback.{v} φb ≅ pullback.{v} φc ⋙ pullback.{v} φd :=
  Adjunction.leftAdjointUniq
    ((pullbackPushforwardAdjunction.{v} φa).comp (pullbackPushforwardAdjunction.{v} φb))
    (((pullbackPushforwardAdjunction.{v} φc).comp
        (pullbackPushforwardAdjunction.{v} φd)).ofNatIsoRight
      (pushforwardSquareIso.{v} φa φb φc φd e he))

end SheafOfModules

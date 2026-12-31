/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/MorphismCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs

/-!
# Examples of morphisms of sites

## Main results

* `rootMorphismOfSites_of_small`: a morphism of small sites is one in the sense of
  `IsMorphismOfSites`.
* `rootMorphismOfSites_of_equivalence`, `rootMorphismOfSites_of_equivalence_inverse`: the two
  functors of an equivalence of sites are morphisms of sites.
* `rootMorphismOfSites_of_iso`: a functor isomorphic to a morphism of sites is one.
-/

@[expose] public section

open CategoryTheory

universe w u₁ u₂ v₁ v₂

/-- A continuous functor is a morphism of sites if the restriction of sheaves along it has a left
exact left adjoint. -/
private lemma rootMorphismOfSites_of_adjunction
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D) [F.IsContinuous J K]
    {L : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    (adj : L ⊣ F.sheafPushforwardContinuous (Type w) J K) [Limits.PreservesFiniteLimits L] :
    _root_.IsMorphismOfSites.{w} F J K :=
  { hasExactLeftAdjoint := ⟨L, ⟨adj⟩, inferInstance⟩ }

/-- A morphism of small sites is one in the sense of `IsMorphismOfSites`. -/
lemma rootMorphismOfSites_of_small
    {C D : Type w} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (h : F.IsMorphismOfSites J K) : _root_.IsMorphismOfSites.{w} F J K := by
  have := h.isContinuous
  have := h.preservesFiniteLimits
  exact rootMorphismOfSites_of_adjunction F J K (F.sheafAdjunctionContinuous (Type w) J K)

/-- The functor of an equivalence of sites is a morphism of sites. -/
lemma rootMorphismOfSites_of_equivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [e.inverse.IsDenseSubsite K J] : _root_.IsMorphismOfSites.{w} e.functor J K := by
  let E := e.sheafCongr J K (Type w)
  exact rootMorphismOfSites_of_adjunction e.functor J K (E.toAdjunction.ofNatIsoRight (Iso.refl _))

/-- The inverse of an equivalence of sites is a morphism of sites. -/
lemma rootMorphismOfSites_of_equivalence_inverse
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (e : C ≌ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [e.inverse.IsDenseSubsite K J] [e.inverse.IsContinuous K J] :
    _root_.IsMorphismOfSites.{w} e.inverse K J := by
  let E := e.sheafCongr J K (Type w)
  exact rootMorphismOfSites_of_adjunction e.inverse K J
    (E.symm.toAdjunction.ofNatIsoRight (Iso.refl _))

/-- A functor isomorphic to a morphism of sites is a morphism of sites. -/
lemma rootMorphismOfSites_of_iso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F G : C ⥤ D} (e : F ≅ G) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [G.IsContinuous J K] (hG : _root_.IsMorphismOfSites.{w} G J K) :
    _root_.IsMorphismOfSites.{w} F J K := by
  have : F.IsContinuous J K := Functor.isContinuous_of_iso e.symm J K
  obtain ⟨L, ⟨adj⟩, hL⟩ := hG.hasExactLeftAdjoint
  let ePush := Functor.sheafPushforwardContinuousIso e (Type w) J K
  exact rootMorphismOfSites_of_adjunction F J K (adj.ofNatIsoRight ePush.symm)

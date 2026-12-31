/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/ModuleExtensionByZeroExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# Extension by zero of modules is exact

Let $(X, \mathcal O)$ be a ringed space and $j : U \to X$ the inclusion of an open subset. The
functors $j_!$ and $j^*$ between the categories of modules are exact, and $j_*$ is additive.

## Main results

* `ExtensionByZeroModules.jShriek_preservesFiniteLimits`,
  `ExtensionByZeroModules.jShriek_preservesColimitsOfSize`: $j_!$ is exact.
* `ExtensionByZeroModules.jStar_preservesFiniteLimits`,
  `ExtensionByZeroModules.jStar_preservesFiniteColimits`: $j^*$ is exact.
* `SheafOfModules.mono_stalkFunctor_map_of_mono`: a monomorphism of sheaves of modules is a
  monomorphism on every stalk.
-/

@[expose] public section

open CategoryTheory DCAG.Topology TopologicalSpace Opposite Limits

universe u w

namespace TopCat.Presheaf

variable {X : TopCat.{u}} (U : Opens X)
variable {C : Type w} [Category.{u} C] [HasColimits C]

/-- A morphism of presheaves on $X$ is a monomorphism on the stalk at a point of $U$ if its
restriction to $U$ is one. -/
theorem mono_stalkFunctor_map_of_mono_whiskerLeft (P Q : TopCat.Presheaf C X) (φ : P ⟶ Q)
    (u : (Opens.toTopCat X).obj U)
    (h : Mono ((stalkFunctor C u).map (Functor.whiskerLeft (imF U).op φ))) :
    Mono ((stalkFunctor C (U.inclusion' u)).map φ) :=
  ((MorphismProperty.monomorphisms C).arrow_mk_iso_iff
    (Arrow.isoMk (stalkRestrictIso U P u) (stalkRestrictIso U Q u)
      (stalkRestrictIso_naturality U P Q φ u).symm)).mp h

end TopCat.Presheaf

namespace SheafOfModules

/-- A monomorphism of sheaves of modules on a topological space is a monomorphism on every stalk. -/
theorem mono_stalkFunctor_map_of_mono {Y : TopCat.{u}}
    (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}) {M N : SheafOfModules.{u} R}
    (g : M ⟶ N) [Mono g] (y : Y) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map g)) := by
  have hmono : Mono ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map g) :=
    Functor.map_mono _ g
  refine ConcreteCategory.mono_of_injective _
    (TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective (fun V ↦ ?_) y)
  exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp
    ((NatTrans.mono_iff_mono_app _).mp hmono (op V))

end SheafOfModules

namespace ExtensionByZeroModules

attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

variable {X : TopCat.{u}} (U : Opens X)
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The functor $j_!$ preserves colimits. -/
instance jShriek_preservesColimitsOfSize :
    PreservesColimitsOfSize.{u, u} (jShriek U O) :=
  (jShriekAdjunction U O).leftAdjoint_preservesColimits

/-- The functor $j_!$ preserves colimits over categories of the lowest universe. -/
instance jShriek_preservesColimitsOfSizeZero :
    PreservesColimitsOfSize.{0, 0} (jShriek U O) :=
  (jShriekAdjunction U O).leftAdjoint_preservesColimits

/-- The functor $j^* j_!$ preserves monomorphisms. -/
private theorem mono_jStar_jShriek_map {M N : SheafOfModules.{u} (resRing U O)} (g : M ⟶ N)
    [Mono g] :
    Mono ((jStar U O).map ((jShriek U O).map g)) := by
  have := isIso_jShriekAdjunction_unit U O
  have e : Arrow.mk g ≅ Arrow.mk ((jStar U O).map ((jShriek U O).map g)) :=
    Arrow.isoMk (asIso ((jShriekAdjunction U O).unit.app M))
      (asIso ((jShriekAdjunction U O).unit.app N))
      (by rw [asIso_hom, asIso_hom]
          exact ((jShriekAdjunction U O).unit.naturality g).symm)
  exact ((MorphismProperty.monomorphisms
    (SheafOfModules.{u} (resRing U O))).arrow_mk_iso_iff e).mp ‹Mono g›

/-- For a monomorphism $g$, $j_!(g)$ is a monomorphism on every stalk. -/
private theorem mono_stalk_jShriek_map {M N : SheafOfModules.{u} (resRing U O)} (g : M ⟶ N)
    [Mono g] (x : X) :
    Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((toAb O).map ((jShriek U O).map g))) := by
  by_cases hx : x ∈ U
  · have := mono_jStar_jShriek_map U O g
    have h1 : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u}
        (⟨x, hx⟩ : openSubspace U)).map (Functor.whiskerLeft (TopCat.Presheaf.imF U).op
          ((toAb O).map ((jShriek U O).map g)))) := by
      rw [← toAb_jStar_map U O ((jShriek U O).map g)]
      exact SheafOfModules.mono_stalkFunctor_map_of_mono (resRing U O)
        ((jStar U O).map ((jShriek U O).map g)) ⟨x, hx⟩
    simpa using TopCat.Presheaf.mono_stalkFunctor_map_of_mono_whiskerLeft U _ _ _ _ h1
  · refine ⟨fun g₁ g₂ _ ↦ ?_⟩
    exact (isZero_stalk_jShriek U O M x hx).eq_of_tgt g₁ g₂

/-- The functor $j_!$ preserves monomorphisms. -/
@[sga "4 IV 11.3.1" "partial"]
instance jShriek_preservesMonomorphisms : (jShriek U O).PreservesMonomorphisms where
  preserves {M N} g _ := by
    have : ∀ x : X, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (((SheafOfModules.toSheaf O).map ((jShriek U O).map g)).hom)) :=
      fun x ↦ mono_stalk_jShriek_map U O g x
    exact (SheafOfModules.toSheaf O).mono_of_mono_map
      (TopCat.Presheaf.mono_of_stalk_mono ((SheafOfModules.toSheaf O).map ((jShriek U O).map g)))

/-! ### Exactness -/

/-- The functor $j^*$ is additive. -/
noncomputable instance jStar_additive : (jStar U O).Additive := by
  constructor
  intro M N f g
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  ext : 1
  rfl

/-- The functor $j_!$ is additive. -/
noncomputable instance jShriek_additive : (jShriek U O).Additive :=
  Adjunction.left_adjoint_additive (jShriekAdjunction U O)

/-- The functor $j^*$ is left exact. -/
noncomputable instance jStar_preservesFiniteLimits : PreservesFiniteLimits (jStar U O) :=
  have : PreservesLimitsOfSize.{u, u} (jStar U O) :=
    (jShriekAdjunction U O).rightAdjoint_preservesLimits
  inferInstance

/-- The functor $j^*$ is right exact. -/
noncomputable instance jStar_preservesFiniteColimits : PreservesFiniteColimits (jStar U O) :=
  have : PreservesColimitsOfSize.{u, u} (jStar U O) :=
    (jStarAdjunction U O).leftAdjoint_preservesColimits
  inferInstance

/-- The functor $j_*$ is additive. -/
noncomputable instance jPush_additive : (jPush U O).Additive :=
  have : (jPush U O).IsRightAdjoint := (jStarAdjunction U O).isRightAdjoint
  Functor.additive_of_preserves_binary_products _

/-- The functor $j_!$ preserves homology. -/
noncomputable instance jShriek_preservesHomology : (jShriek U O).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels (jShriek U O)

/-- The functor $j_!$ is left exact. -/
noncomputable instance jShriek_preservesFiniteLimits : PreservesFiniteLimits (jShriek U O) :=
  (jShriek U O).preservesFiniteLimits_of_preservesHomology

end ExtensionByZeroModules

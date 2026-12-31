/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/KunnethLowDegree/Edge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedDeltaOne
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic

/-!
# The Leray sequence in low degree of a flat morphism

For a flat morphism `p : W ⟶ X` of schemes and a module `G` on `W` the sequence
`0 ⟶ H¹(X, p_* G) ⟶ H¹(W, G) ⟶ Γ(X, R¹p_* G)` is exact.

## Main definitions

* `leray₁`, `leray₂`: the two homomorphisms.

## Main results

* `mono_leray₁`, `exact_leray₁_leray₂`: the exactness.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01F2, 02N5
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.KunnethLowDegree

variable {W X : Scheme.{u}} (p : W ⟶ X)

/-- The inverse image of modules along a flat morphism is exact. -/
theorem preservesFiniteLimits_pullback [Flat p] :
    PreservesFiniteLimits (Scheme.Modules.pullback p) :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (DCAG.ProjectiveBundleQuotients.pullbackIso p).symm
    (DCAG.AlgebraicGeometry.FlatBaseChangeDerived.preservesFiniteLimits_pullback p)

/-- The direct image of an injective module along a flat morphism is injective. -/
theorem preservesInjectiveObjects_pushforward [Flat p] :
    (Scheme.Modules.pushforward p).PreservesInjectiveObjects :=
  have := preservesFiniteLimits_pullback p
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Scheme.Modules.pullbackPushforwardAdjunction p)

/-- The global sections of a direct image are those of the module. -/
def pushforwardCompGlobalSectionsIso :
    moduleGlobalSections W ⋙ ModuleCat.restrictScalars p.appTop.hom ≅
      Scheme.Modules.pushforward p ⋙ moduleGlobalSections X :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The derived functors of the global sections of a direct image are the cohomology of the module.
-/
def rightDerivedPushforwardCompIso (n : ℕ) :
    (moduleGlobalSections W).rightDerived n ⋙ ModuleCat.restrictScalars p.appTop.hom ≅
      (Scheme.Modules.pushforward p ⋙ moduleGlobalSections X).rightDerived n :=
  haveI : (ModuleCat.restrictScalars p.appTop.hom).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  (Functor.rightDerivedCompIso (moduleGlobalSections W)
      (ModuleCat.restrictScalars p.appTop.hom) n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso (pushforwardCompGlobalSectionsIso p) n

/-- The direct image of modules is left exact. -/
theorem preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (Scheme.Modules.pushforward p) :=
  have := (Scheme.Modules.pullbackPushforwardAdjunction p).rightAdjoint_preservesLimits.{0, 0}
  PreservesLimitsOfSize.preservesFiniteLimits _

variable [Flat p]

/-- The homomorphism `H¹(X, p_* G) ⟶ H¹(W, G)`. -/
def leray₁ (G : W.Modules) :
    ((moduleGlobalSections X).rightDerived 1).obj ((Scheme.Modules.pushforward p).obj G) ⟶
      (ModuleCat.restrictScalars p.appTop.hom).obj
        (((moduleGlobalSections W).rightDerived 1).obj G) :=
  have := preservesInjectiveObjects_pushforward p
  (DCAG.Cohomology.RightDerivedEdge.edge (Scheme.Modules.pushforward p)
      (moduleGlobalSections X) 1).app G ≫ (rightDerivedPushforwardCompIso p 1).inv.app G

/-- The homomorphism `H¹(W, G) ⟶ Γ(X, R¹p_* G)`. -/
def leray₂ (G : W.Modules) :
    (ModuleCat.restrictScalars p.appTop.hom).obj
        (((moduleGlobalSections W).rightDerived 1).obj G) ⟶
      (moduleGlobalSections X).obj (((Scheme.Modules.pushforward p).rightDerived 1).obj G) :=
  have := preservesInjectiveObjects_pushforward p
  (rightDerivedPushforwardCompIso p 1).hom.app G ≫
    (DCAG.Cohomology.RightDerivedCoEdge.secondEdge (Scheme.Modules.pushforward p)
      (moduleGlobalSections X) 1).app G

/-- The homomorphism `H¹(X, p_* G) ⟶ H¹(W, G)` is natural in `G`. -/
@[reassoc]
theorem leray₁_naturality {G G' : W.Modules} (φ : G ⟶ G') :
    ((moduleGlobalSections X).rightDerived 1).map ((Scheme.Modules.pushforward p).map φ) ≫
        leray₁ p G' =
      leray₁ p G ≫ (ModuleCat.restrictScalars p.appTop.hom).map
        (((moduleGlobalSections W).rightDerived 1).map φ) := by
  have := preservesInjectiveObjects_pushforward p
  have h1 := (DCAG.Cohomology.RightDerivedEdge.edge (Scheme.Modules.pushforward p)
      (moduleGlobalSections X) 1).naturality φ
  have h2 := (rightDerivedPushforwardCompIso p 1).inv.naturality φ
  dsimp only [Functor.comp_map] at h1 h2
  simp only [leray₁, ← Category.assoc, h1]
  simp only [Category.assoc, h2]

/-- The homomorphism `H¹(X, p_* G) ⟶ H¹(W, G)` is injective. -/
theorem mono_leray₁ (G : W.Modules) : Mono (leray₁ p G) := by
  have := preservesInjectiveObjects_pushforward p
  have := preservesFiniteLimits_pushforward p
  have h := DCAG.Cohomology.RightDerivedCoEdge.mono_edge_app_one
      (Scheme.Modules.pushforward p) (moduleGlobalSections X) G
  have h2 : Mono ((rightDerivedPushforwardCompIso p 1).inv.app G) :=
    inferInstanceAs (Mono ((rightDerivedPushforwardCompIso p 1).app G).symm.hom)
  exact @mono_comp _ _ _ _ _ _ h _ h2

/-- The composite `H¹(X, p_* G) ⟶ H¹(W, G) ⟶ Γ(X, R¹p_* G)` is zero. -/
theorem leray₁_comp_leray₂ (G : W.Modules) : leray₁ p G ≫ leray₂ p G = 0 := by
  have := preservesInjectiveObjects_pushforward p
  have h := DCAG.Cohomology.RightDerivedCoEdge.edge_comp_secondEdge
    (Scheme.Modules.pushforward p) (moduleGlobalSections X) 0 G
  rw [leray₁, leray₂, Category.assoc,
    ← Category.assoc ((rightDerivedPushforwardCompIso p 1).inv.app G),
    Iso.inv_hom_id_app, Category.id_comp]
  exact h

/-- The sequence `H¹(X, p_* G) ⟶ H¹(W, G) ⟶ Γ(X, R¹p_* G)` is exact. -/
theorem exact_leray₁_leray₂ (G : W.Modules) :
    (ShortComplex.mk (leray₁ p G) (leray₂ p G) (leray₁_comp_leray₂ p G)).Exact := by
  have := preservesInjectiveObjects_pushforward p
  have := preservesFiniteLimits_pushforward p
  have h := DCAG.Cohomology.RightDerivedDeltaOne.exact_edge_secondEdge
    (Scheme.Modules.pushforward p) (moduleGlobalSections X) G
  refine ShortComplex.exact_of_iso ?_ h
  refine ShortComplex.isoMk (Iso.refl _) ((rightDerivedPushforwardCompIso p 1).app G).symm
    (Iso.refl _) ?_ ?_
  · exact (Category.id_comp (leray₁ p G)).symm
  · change (rightDerivedPushforwardCompIso p 1).inv.app G ≫ leray₂ p G = _ ≫ 𝟙 _
    rw [Category.comp_id, leray₂, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

end DCAG.KunnethLowDegree

/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingEquivalenceAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteTraceDerivedInternalHomIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Trace
public import Preliminaries.DerivedCategories.Modules.LowestCohomology

/-!
# Duality for a finite morphism on the lowest cohomology sheaf

Let $g \colon X \to Y$ be a finite morphism of Noetherian schemes and $g^\times$ the right adjoint
of $\mathbf{R}g_*$ on the complexes with quasi-coherent cohomology.  If $K$ is such a complex on
$Y$ without cohomology in the degrees below $n$, then $g^\times K$ has no cohomology in the degrees
below $n$, and $g_*H^n(g^\times K) \cong \mathcal{H}om_{\mathcal{O}_Y}(g_*\mathcal{O}_X, H^n(K))$.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isGE_obj_of_isFinite`: the vanishing below $n$.
* `AlgebraicGeometry.Scheme.Hom.nonempty_pushforward_homology_iso_homSheaf`: the isomorphism of
  $g_*H^n(g^\times K)$ with $\mathcal{H}om_{\mathcal{O}_Y}(g_*\mathcal{O}_X, H^n(K))$.

## References

* [Stacks Project, Tag 0AX2](https://stacks.math.columbia.edu/tag/0AX2)
-/

@[expose] public noncomputable section

open CategoryTheory Limits DCAG.Duality DCAG.AlgebraicGeometry.AffineQcohPushforward
  DCAG.AlgebraicGeometry.AffineQcohEquivalence
  DCAG.AlgebraicGeometry.DerivedAffinePushforward

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [IsFinite g] [IsLocallyNoetherian Y]
  {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
  (adj : affineHomQuasiCoherentDerivedPushforward g ⊣ a)

include adj in
/-- The complex of $g_*\mathcal{O}_X$-modules $\mathbf{R}g_*g^\times K$ is
$\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_X, K)$, for $K$ bounded below ([Stacks, Tag 0AX2]). -/
private theorem nonempty_iso_derivedHomSheaf (K : quasiCoherentDerivedCategory Y) (n : ℤ)
    [hK : K.obj.IsGE n] :
    Nonempty ((derivedPushforwardOverRing g).obj (a.obj K).obj ≅
      (derivedHomSheaf g).obj K.obj) := by
  have := isIso_pushforwardTraceTranspose g adj
    ((pseudoCoherent_iff_locallyOfFiniteType g).2 inferInstance) K
    ⟨n, fun i hi ↦ DerivedCategory.isZero_of_isGE _ n i hi⟩
  exact ⟨asIso (pushforwardTraceTranspose g adj K)⟩

/-- The adjunction between the restriction of scalars to $\mathcal{O}_Y$ and
$\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_X, -)$ ([Stacks, Tag 0BV0]). -/
private abbrev scalarRestrictionAdj {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (scalarRestriction g).mapDerivedCategory ⊣ derivedHomSheaf g :=
  derivedRestrictionHomSheafAdjunction g

/-- For a complex $K$ of $\mathcal{O}_Y$-modules without cohomology in the degrees below $n$, the
sheaf $H^n(\mathbf{R}\mathcal{H}om(g_*\mathcal{O}_X, K))$ is
$\mathcal{H}om(g_*\mathcal{O}_X, H^n(K))$. -/
private theorem nonempty_homology_derivedHomSheaf_iso {X Y : Scheme.{u}} (g : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf)) (n : ℤ) [K.IsGE n] :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj ((derivedHomSheaf g).obj K) ≅
      (RingedSpaceModuleAdjunction.homSheaf g.toRingCatSheafHom).obj
        ((DerivedCategory.homologyFunctor _ n).obj K)) :=
  DerivedCategory.nonempty_homologyFunctor_obj_iso_of_adjunction (scalarRestrictionAdj g)
    (RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction g.toRingCatSheafHom) K n

/-- For a complex $L$ of $\mathcal{O}_X$-modules without cohomology in the degrees below $n$, the
sheaf $H^n(\mathbf{R}g_*L)$ is $g_*H^n(L)$, as a $g_*\mathcal{O}_X$-module. -/
private theorem nonempty_homology_derivedPushforwardOverRing_iso {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsAffineHom g] (L : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) (n : ℤ) [L.IsGE n] :
    Nonempty ((DerivedCategory.homologyFunctor _ n).obj ((derivedPushforwardOverRing g).obj L) ≅
      (pushforwardModules g.base X.ringCatSheaf).obj
        ((DerivedCategory.homologyFunctor _ n).obj L)) :=
  DerivedCategory.nonempty_homologyFunctor_obj_iso_of_adjunction (F := pullbackModules g)
    (mapDerivedCategoryPullbackModulesAdjunction g)
    (DCAG.AlgebraicGeometry.AffineQcohEquivalence.pullbackPushforwardAdjunction g) L n

include adj in
/-- If $K$ has no cohomology in the degrees below $n$, then neither has $g^\times K$. -/
theorem isGE_obj_of_isFinite (K : quasiCoherentDerivedCategory Y) (n : ℤ) [hK : K.obj.IsGE n] :
    (a.obj K).obj.IsGE n := by
  obtain ⟨e⟩ := nonempty_iso_derivedHomSheaf g adj K n
  let K' : DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) := K.obj
  have : K'.IsGE n := hK
  have := DerivedCategory.isGE_obj_of_adjunction (scalarRestrictionAdj g) K' n
  refine (DerivedCategory.isGE_iff _ n).2 fun i hi ↦ ?_
  exact (isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom g _
    (a.obj K).property i).1 (((DerivedCategory.homologyFunctor _ i).mapIso e).isZero_iff.2
      (DerivedCategory.isZero_of_isGE _ n i hi))

include adj in
/-- **Duality for a finite morphism on the lowest cohomology sheaf** ([Stacks, Tag 0AX2]).
Let $g \colon X \to Y$ be a finite morphism, $Y$ locally Noetherian and $K$ a complex with
quasi-coherent cohomology which vanishes in the degrees below $n$.  Then $g_*H^n(g^\times K)$ is
isomorphic to the sheaf of homomorphisms from $g_*\mathcal{O}_X$ to $H^n(K)$, as a
$g_*\mathcal{O}_X$-module. -/
theorem nonempty_pushforward_homology_iso_homSheaf (K : quasiCoherentDerivedCategory Y) (n : ℤ)
    [hK : K.obj.IsGE n] :
    Nonempty ((pushforwardModules g.base X.ringCatSheaf).obj
        ((DerivedCategory.homologyFunctor X.Modules n).obj (a.obj K).obj) ≅
      (RingedSpaceModuleAdjunction.homSheaf g.toRingCatSheafHom).obj
        ((DerivedCategory.homologyFunctor Y.Modules n).obj K.obj)) := by
  let L : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) := (a.obj K).obj
  have : L.IsGE n := isGE_obj_of_isFinite g adj K n
  let K' : DerivedCategory (SheafOfModules.{u} Y.ringCatSheaf) := K.obj
  have : K'.IsGE n := hK
  obtain ⟨e⟩ := nonempty_iso_derivedHomSheaf g adj K n
  obtain ⟨e₁⟩ := nonempty_homology_derivedHomSheaf_iso g K' n
  obtain ⟨e₂⟩ := nonempty_homology_derivedPushforwardOverRing_iso g L n
  exact ⟨e₂.symm ≪≫ (DerivedCategory.homologyFunctor _ n).mapIso e ≪≫ e₁⟩

end AlgebraicGeometry.Scheme.Hom

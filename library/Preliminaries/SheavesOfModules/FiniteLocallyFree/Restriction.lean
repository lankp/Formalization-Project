/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge

/-!
# Finite locally free modules are a local notion

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.restrictFreeIso`: the restriction of a free sheaf of modules
  along an open immersion is free on the same index type.
* `AlgebraicGeometry.Scheme.Modules.pushforwardIsoRestrict`: the direct image along an isomorphism
  of schemes is the restriction along its inverse.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree.of_iso`: a module isomorphic to a finite
  locally free one is finite locally free.
* `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree.restrict`: the restriction of a finite
  locally free module along an open immersion is finite locally free.
* `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_of_iSup_eq_top`: a module is finite locally
  free if its restriction to every member of an open covering is.
* `AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree.pushforward_of_iso`: the direct image of a
  finite locally free module along an isomorphism of schemes is finite locally free.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The restriction of a free sheaf of modules along an open immersion is free on the same index
type. -/
noncomputable def restrictFreeIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    (I : Type u) :
    SheafOfModules.free.{u} I ≅ (restrictFunctor g).obj (SheafOfModules.free.{u} I) :=
  haveI hdisc : PreservesColimitsOfShape (Discrete I) (restrictFunctor g) := inferInstance
  @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ (restrictFunctor g) I hdisc
    (restrictUnitIso g).symm

/-- A module isomorphic to a finite locally free one is finite locally free. -/
theorem IsFiniteLocallyFree.of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (h : IsFiniteLocallyFree M) : IsFiniteLocallyFree N := by
  intro x
  obtain ⟨U, hU, I, hIfin, ⟨ε⟩⟩ := h x
  exact ⟨U, hU, I, hIfin, ⟨((restrictFunctor U.ι).mapIso e).symm ≪≫ ε⟩⟩

/-- The restriction of a finite locally free module along an open immersion is finite locally free.
-/
theorem IsFiniteLocallyFree.restrict {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g]
    {M : Y.Modules} (h : IsFiniteLocallyFree M) : IsFiniteLocallyFree (M.restrict g) := by
  intro x
  obtain ⟨U, hU, I, hIfin, ⟨ε⟩⟩ := h (g.base x)
  refine ⟨g ⁻¹ᵁ U, hU, I, hIfin, ⟨?_⟩⟩
  exact ((restrictFunctorComp (g ⁻¹ᵁ U).ι g).app M).symm ≪≫
    ((restrictFunctorCongr (morphismRestrict_ι g U)).app M).symm ≪≫
    (restrictFunctorComp (g ∣_ U) U.ι).app M ≪≫
    (restrictFunctor (g ∣_ U)).mapIso ε ≪≫ (restrictFreeIso (g ∣_ U) I).symm

/-- If two open immersions have the same range, then the restriction along the first is that along
the second followed by that along the isomorphism between them. -/
private noncomputable def restrictIsoRestrictOfRangeEq {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : Set.range f.base = Set.range g.base)
    (M : X.Modules) :
    M.restrict f ≅ (M.restrict g).restrict (IsOpenImmersion.isoOfRangeEq f g h).hom :=
  (restrictFunctorCongr (IsOpenImmersion.isoOfRangeEq_hom_fac f g h).symm).app M ≪≫
    (restrictFunctorComp (IsOpenImmersion.isoOfRangeEq f g h).hom g).app M

/-- A module is finite locally free if its restriction to every member of an open covering is. -/
theorem isFiniteLocallyFree_of_iSup_eq_top {X : Scheme.{u}} {M : X.Modules} {ι : Type*}
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    (h : ∀ i, IsFiniteLocallyFree (M.restrict (U i).ι)) : IsFiniteLocallyFree M := by
  intro x
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hU ▸ trivial : x ∈ (⨆ i, U i : X.Opens))
  obtain ⟨V, hV, I, hIfin, ⟨ε⟩⟩ := h i ⟨x, hi⟩
  refine ⟨(U i).ι ''ᵁ V, ⟨⟨x, hi⟩, hV, rfl⟩, I, hIfin, ⟨?_⟩⟩
  have hrange : Set.range ((U i).ι ''ᵁ V).ι = Set.range (V.ι ≫ (U i).ι) := by
    simp [Set.range_comp]
  exact restrictIsoRestrictOfRangeEq ((U i).ι ''ᵁ V).ι (V.ι ≫ (U i).ι) hrange M ≪≫
    (restrictFunctor
      (IsOpenImmersion.isoOfRangeEq ((U i).ι ''ᵁ V).ι (V.ι ≫ (U i).ι) hrange).hom).mapIso
      ((restrictFunctorComp V.ι (U i).ι).app M ≪≫ ε) ≪≫
    (restrictFreeIso _ I).symm

/-- The direct image along an isomorphism of schemes is the restriction along its inverse. -/
noncomputable def pushforwardIsoRestrict {S S' : Scheme.{u}} (e : S ≅ S') (N : S.Modules) :
    (pushforward e.hom).obj N ≅ N.restrict e.inv :=
  ((restrictFunctorAdjCounitIso e.inv).app ((pushforward e.hom).obj N)).symm ≪≫
    (restrictFunctor e.inv).mapIso ((pushforwardComp e.hom e.inv).app N ≪≫
      (pushforwardCongr e.hom_inv_id).app N ≪≫ (pushforwardId S).app N)

/-- The direct image of a finite locally free module along an isomorphism of schemes is finite
locally free. -/
theorem IsFiniteLocallyFree.pushforward_of_iso {S S' : Scheme.{u}} (e : S ≅ S')
    {N : S.Modules} (h : IsFiniteLocallyFree N) :
    IsFiniteLocallyFree ((pushforward e.hom).obj N) :=
  .of_iso (pushforwardIsoRestrict e N).symm (h.restrict e.inv)

end AlgebraicGeometry.Scheme.Modules

end

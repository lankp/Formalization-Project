/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/UniformBoundRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel

/-!
# The cohomological dimension of derived pushforward over a quasi-compact open

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and `V` a quasi-compact
open of `S`. Then `E ↦ (Rf_*E)|_V` has finite cohomological dimension on objects with quasi-coherent
cohomology, because `(Rf_*E)|_V` is the derived pushforward along `f⁻¹(V) ⟶ V`.

## Main results

* `DCAG.Duality.exists_isLE_derivedPushforwardPullback_obj_locallySmall`

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
-/

-- The locally small derived categories of modules, of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence (mapDerivedCategoryCompHomologyFunctorIso)

universe u

namespace DCAG.Duality

attribute [local instance] AlgebraicGeometry.pullback_preservesFiniteLimits_of_isOpenImmersion

/-- The restriction of `Rf_*` to an open subscheme `V` of `S` is the derived direct image of the
restriction to `f ⁻¹(V)`. -/
private theorem nonempty_derivedPushforward_comp_pullback_iso {X S V : Scheme.{u}} (f : X ⟶ S)
    (j : V ⟶ S) [IsOpenImmersion j] :
    Nonempty (derivedPushforward f ⋙ (Scheme.Modules.pullback j).mapDerivedCategory ≅
      (Scheme.Modules.pullback (Limits.pullback.fst f j)).mapDerivedCategory ⋙
        derivedPushforward (Limits.pullback.snd f j)) := by
  let U := Limits.pullback f j
  let i : U ⟶ X := Limits.pullback.fst f j
  let g : U ⟶ V := Limits.pullback.snd f j
  let Fi := Scheme.Modules.pullback i
  let Fj := Scheme.Modules.pullback j
  let Ri := Fi.mapDerivedCategory
  let Rj := Fj.mapDerivedCategory
  let αi := Fi.mapDerivedCategoryFactorsh.inv
  let αj := Fj.mapDerivedCategoryFactorsh.inv
  have hiR : Ri.IsRightDerivedFunctor αi
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ Ri Fi.mapDerivedCategoryFactorsh
  have hjR : Rj.IsRightDerivedFunctor αj
      (HomotopyCategory.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ Rj Fj.mapDerivedCategoryFactorsh
  have hfR : (derivedPushforward f).IsRightDerivedFunctor (derivedPushforwardUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) := inferInstance
  have hgR : (derivedPushforward g).IsRightDerivedFunctor (derivedPushforwardUnit g)
      (HomotopyCategory.quasiIso U.Modules (ComplexShape.up ℤ)) := inferInstance
  exact ⟨@DCAG.Cohomology.derivedPushforwardRestrictIso _ _ _ _
      f.toLRSHom.toShHom i.toLRSHom.toShHom j.toLRSHom.toShHom g.toLRSHom.toShHom
      _ _ (isPullback_toShHom i g f j (IsPullback.of_hasPullback f j)) _ _ _ _
      (derivedPushforward f) (derivedPushforward g) Ri Rj
      (derivedPushforwardUnit f) (derivedPushforwardUnit g) αi αj hfR hgR hiR hjR⟩

/-- Let `f : X ⟶ S` be quasi-compact and quasi-separated and `j : V ⟶ S` an open immersion with `V`
quasi-compact. There is an integer `N` such that, for `E` with quasi-coherent cohomology in degrees
`≤ d`, `(Rf_*E)|_V` has cohomology only in degrees `≤ d + N - 1`. -/
theorem exists_isLE_derivedPushforwardPullback_obj_locallySmall
    {X S V : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (j : V ⟶ S) [IsOpenImmersion j] [CompactSpace V] :
    ∃ N : ℤ, ∀ (E : DerivedCategory X.Modules) (d : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      E.IsLE d →
      ((derivedPushforward f ⋙ (Scheme.Modules.pullback j).mapDerivedCategory).obj E).IsLE
        (d + N - 1) := by
  let U := Limits.pullback f j
  let Fi := Scheme.Modules.pullback (Limits.pullback.fst f j)
  let g : U ⟶ V := Limits.pullback.snd f j
  let Ri := Fi.mapDerivedCategory
  obtain ⟨e⟩ := nonempty_derivedPushforward_comp_pullback_iso f j
  obtain ⟨N, hN⟩ := exists_isLE_derivedPushforward_obj_anyModel g
  refine ⟨N + 1, fun E d hqc hE ↦ ?_⟩
  rw [show d + (N + 1) - 1 = d + N by lia]
  have hqc' : ∀ n : ℤ,
      ((DerivedCategory.homologyFunctor U.Modules n).obj (Ri.obj E)).IsQuasicoherent := by
    intro n
    have := hqc n
    exact (SheafOfModules.isQuasicoherent U.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback (Limits.pullback.fst f j)).app _ ≪≫
        ((mapDerivedCategoryCompHomologyFunctorIso Fi n).app E).symm)
      (inferInstance : ((Scheme.Modules.restrictFunctor
        (Limits.pullback.fst f j)).obj _).IsQuasicoherent)
  have hE' : (Ri.obj E).IsLE d := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    have : E.IsLE d := hE
    exact (Fi.map_isZero (E.isZero_of_isLE d n hn)).of_iso
      ((mapDerivedCategoryCompHomologyFunctorIso Fi n).app E)
  have hbound : ((Ri ⋙ derivedPushforward g).obj E).IsLE (d + N) := hN _ hqc' d hE'
  exact DerivedCategory.TStructure.t.isLE_of_iso (e.app E).symm (d + N)

end DCAG.Duality

end

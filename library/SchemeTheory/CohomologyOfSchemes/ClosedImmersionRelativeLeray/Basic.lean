/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionRelativeLeray/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.ClosedImmersionCohomology.DerivedCollapse
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.DerivedPushforward.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Higher direct images along a composite with a closed immersion

Let `i : Z ⟶ X` be a closed immersion and `f : X ⟶ S` a morphism of schemes.  Then
`Rⁿ (i ≫ f)_* G ≅ Rⁿ f_* (i_* G)` for every module `G` on `Z`, since `i_*` is exact and takes
injective modules to acyclic ones.

## Main definitions

* `rightDerivedPushforwardCompIso`, `rightDerivedPushforwardObjIso`: the isomorphism.

## Main results

* `rightAcyclic_pushforward_pushforward_obj_of_injective`: direct images of injective modules are
  acyclic.
* `isCoherent_rightDerived_pushforward_iff`, `isZero_rightDerived_pushforward_iff`: coherence and
  vanishing along `i ≫ f` and `f`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01F6, 02O5
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ClosedImmersionRelativeLeray

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Direct images of injective modules -/

/-- The direct image of an injective module along a morphism of ringed spaces is flasque. -/
theorem isFlasque_toSheaf_modulePushforward
    {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)
    (I : SheafOfModules.{u} (structureSheafRing X)) (hI : Injective I) :
    TopCat.Sheaf.IsFlasque
      ((SheafOfModules.toSheaf (structureSheafRing Y)).obj
        ((RingedSpaceModuleAdjunction.modulePushforward f).obj I)) := by
  constructor
  intro U V m
  apply (AddCommGrpCat.epi_iff_surjective _).2
  intro s
  have hY : V.unop ≤ U.unop := leOfHom m.unop
  have hX : ((RingedSpaceModuleAdjunction.opensMap f).obj V.unop) ≤
      ((RingedSpaceModuleAdjunction.opensMap f).obj U.unop) := fun x hx ↦ hY hx
  obtain ⟨t, ht⟩ := (@DCAG.Cohomology.InjectiveRestriction.injective_restriction_surjective
    _ _ (structureSheafRing X) I hI _ _ hX) s
  refine ⟨t, ?_⟩
  change (I.val.presheaf.map
    (((RingedSpaceModuleAdjunction.opensMap f).map (homOfLE hY)).op)) t = s
  simpa [RingedSpaceModuleAdjunction.modulePushforward,
    RingedSpaceModuleAdjunction.structureSheafHom] using ht

/-- Let `i : Z ⟶ X` and `f : X ⟶ S` be morphisms of schemes.  If `I` is an injective module on `Z`,
then `i_* I` is acyclic for `f_*`. -/
theorem rightAcyclic_pushforward_pushforward_obj_of_injective {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) (I : Z.Modules) (hI : Injective I) :
    (AlgebraicGeometry.Scheme.Modules.pushforward f).rightAcyclic
      ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj I) := by
  rw [DCAG.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  refine (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff _ n _).2 ?_
  exact
    @DCAG.Cohomology.FlasquePushforward.isZero_rightDerivedPlus_modulePushforward_of_isFlasque
      _ _ (DCAG.Cohomology.AffineBase.asRingedSpaceHom f) _
      (isFlasque_toSheaf_modulePushforward
        (DCAG.Cohomology.AffineBase.asRingedSpaceHom i) I hI)
      (n : ℤ) (by exact_mod_cast hn)

/-! ### Higher direct images of the composite -/

/-- The isomorphism `Rⁿ (i ≫ f)_* ≅ Rⁿ f_* ∘ i_*` of functors, for a closed immersion `i`. -/
noncomputable def rightDerivedPushforwardCompIso {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion i] (n : ℕ) :
    (AlgebraicGeometry.Scheme.Modules.pushforward (i ≫ f)).rightDerived n ≅
      AlgebraicGeometry.Scheme.Modules.pushforward i ⋙
        (AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived n :=
  (DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
      (AlgebraicGeometry.Scheme.Modules.pushforwardComp i f) n).symm ≪≫
    DCAG.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfAcyclic
      (AlgebraicGeometry.Scheme.Modules.pushforward i)
      (AlgebraicGeometry.Scheme.Modules.pushforward f)
      (fun I hI ↦ rightAcyclic_pushforward_pushforward_obj_of_injective i f I hI) n

/-- The isomorphism `Rⁿ (i ≫ f)_* G ≅ Rⁿ f_* (i_* G)`, for a closed immersion `i`. -/
noncomputable def rightDerivedPushforwardObjIso {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion i] (G : Z.Modules) (n : ℕ) :
    ((AlgebraicGeometry.Scheme.Modules.pushforward (i ≫ f)).rightDerived n).obj G ≅
      ((AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G) :=
  (rightDerivedPushforwardCompIso i f n).app G

/-- Isomorphic modules are coherent at the same time. -/
private theorem isCoherent_iff_of_iso {S : AlgebraicGeometry.Scheme.{u}} {M N : S.Modules}
    (e : M ≅ N) : M.IsCoherent ↔ N.IsCoherent :=
  ⟨fun h ↦ have := h
    DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf) e.symm,
   fun h ↦ have := h
    DCAG.AlgebraicGeometry.CoherentDevissage.isCoherent_of_iso (R := S.ringCatSheaf) e⟩

/-- The module `Rⁿ f_* (i_* G)` is coherent if and only if `Rⁿ (i ≫ f)_* G` is. -/
theorem isCoherent_rightDerived_pushforward_iff {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion i] (G : Z.Modules) (n : ℕ) :
    (((AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)).IsCoherent ↔
      (((AlgebraicGeometry.Scheme.Modules.pushforward (i ≫ f)).rightDerived n).obj
        G).IsCoherent :=
  isCoherent_iff_of_iso (rightDerivedPushforwardObjIso i f G n).symm

/-- The module `Rⁿ f_* (i_* G)` is zero if and only if `Rⁿ (i ≫ f)_* G` is. -/
theorem isZero_rightDerived_pushforward_iff {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion i] (G : Z.Modules) (n : ℕ) :
    IsZero (((AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)) ↔
      IsZero (((AlgebraicGeometry.Scheme.Modules.pushforward (i ≫ f)).rightDerived n).obj G) :=
  ⟨fun h ↦ h.of_iso (rightDerivedPushforwardObjIso i f G n),
   fun h ↦ h.of_iso (rightDerivedPushforwardObjIso i f G n).symm⟩

/-! ### Coherence and vanishing -/

/-- All `Rⁿ f_* (i_* G)` are coherent if and only if all `Rⁿ (i ≫ f)_* G` are. -/
theorem forall_isCoherent_rightDerived_pushforward_iff {Z X S : AlgebraicGeometry.Scheme.{u}}
    (i : Z ⟶ X) (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion i] (G : Z.Modules) :
    (∀ n : ℕ, (((AlgebraicGeometry.Scheme.Modules.pushforward f).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G)).IsCoherent) ↔
      (∀ n : ℕ, (((AlgebraicGeometry.Scheme.Modules.pushforward (i ≫ f)).rightDerived n).obj
        G).IsCoherent) :=
  ⟨fun h n ↦ (isCoherent_rightDerived_pushforward_iff i f G n).1 (h n),
   fun h n ↦ (isCoherent_rightDerived_pushforward_iff i f G n).2 (h n)⟩

end DCAG.AlgebraicGeometry.ClosedImmersionRelativeLeray

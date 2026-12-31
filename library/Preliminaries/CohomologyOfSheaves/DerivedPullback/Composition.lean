/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp

/-!
# Composition of derived pullbacks

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. Write `Lf^*`, `Lg^*` and `L(f ≫ g)^*`
for left derived functors of the degreewise pullbacks. The universal property of `L(f ≫ g)^*` gives
a canonical comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`. It is an isomorphism if there are classes of
complexes on `Z` and on `Y` that resolve every complex, on which the comparisons for `Lg^*` and
`Lf^*` are isomorphisms, and that `g^*` carries into each other. The K-flat complexes are such
classes.

## Main definitions

* `DCAG.DerivedPullback.Composition.modulePullbackComp`: the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` for
  sheaves of modules.
* `DCAG.DerivedPullback.Composition.derivedPullbackCompComparison`: the comparison
  `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`.
* `DCAG.DerivedPullback.Composition.derivedPullbackCompIso`: the resulting isomorphism.

## Main results

* `DCAG.DerivedPullback.Composition.isLeftDerivedFunctor_comp`: the composite `Lg^* ⋙ Lf^*` is a
  left derived functor of `(f ≫ g)^*`.
* `DCAG.DerivedPullback.Composition.isIso_derivedPullbackCompComparison`: the comparison is an
  isomorphism.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

namespace DCAG.DerivedPullback.Composition

universe w₁ w₂ w₃ u

/-- The canonical isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` for sheaves of modules. It corresponds to the
isomorphism `(f ≫ g)_* ≅ f_* ⋙ g_*` under the adjunctions of pullback and pushforward. -/
noncomputable def modulePullbackComp {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback g ⋙ modulePullback f ≅ modulePullback (f ≫ g) :=
  Adjunction.leftAdjointCompIso (modulePullbackPushforwardAdjunction g)
    (modulePullbackPushforwardAdjunction f) (modulePullbackPushforwardAdjunction (f ≫ g))
    (RingedSpaceModuleAdjunction.modulePushforwardComp f g)

/-- The isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` on the unbounded homotopy categories. -/
noncomputable def pullbackOnHomotopyCompIso {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (modulePullback (f ≫ g)).mapHomotopyCategory (ComplexShape.up ℤ) :=
  Functor.mapHomotopyCategoryCompIso (modulePullbackComp f g) (ComplexShape.up ℤ)

/-- The isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` on the homotopy categories commutes with the shift. -/
instance commShift_pullbackOnHomotopyCompIso_hom {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    NatTrans.CommShift (pullbackOnHomotopyCompIso f g).hom ℤ :=
  commShift_mapHomotopyCategoryCompIso (modulePullbackComp f g)

section

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
  [HasDerivedCategory.{w₃} (ModuleSheaves Z)]
  (Lf : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves X))
  (Lg : DerivedCategory (ModuleSheaves Z) ⥤ DerivedCategory (ModuleSheaves Y))
  (εf : DerivedCategory.Qh ⋙ Lf ⟶
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f)
  (εg : DerivedCategory.Qh ⋙ Lg ⟶
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy g)

/-- The comparison from the composite of the derived pullbacks along `g` and `f` to degreewise
pullback along `f ≫ g`: the comparison for `Lg^*`, then the one for `Lf^*`, then the isomorphism
`g^* ⋙ f^* ≅ (f ≫ g)^*`. -/
noncomputable def derivedPullbackCompCounit :
    DerivedCategory.Qh ⋙ (Lg ⋙ Lf) ⟶
      DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy (f ≫ g) :=
  Functor.whiskerRight εg Lf ≫
    Functor.whiskerLeft ((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)) εf ≫
    Functor.whiskerRight (pullbackOnHomotopyCompIso f g).hom DerivedCategory.Qh

/-- The value of `derivedPullbackCompCounit` at an object of the homotopy category. -/
theorem derivedPullbackCompCounit_app
    (K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ)) :
    (derivedPullbackCompCounit f g Lf Lg εf εg).app K =
      Lf.map (εg.app K) ≫
        εf.app (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map ((pullbackOnHomotopyCompIso f g).hom.app K) :=
  rfl

end

section

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)
  [HasDerivedCategory.{w₁} (ModuleSheaves X)] [HasDerivedCategory.{w₂} (ModuleSheaves Y)]
  [HasDerivedCategory.{w₃} (ModuleSheaves Z)]
  (Lf : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves X))
  (Lg : DerivedCategory (ModuleSheaves Z) ⥤ DerivedCategory (ModuleSheaves Y))
  (Lgf : DerivedCategory (ModuleSheaves Z) ⥤ DerivedCategory (ModuleSheaves X))
  (εf : DerivedCategory.Qh ⋙ Lf ⟶
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f)
  (εg : DerivedCategory.Qh ⋙ Lg ⟶
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy g)
  (εgf : DerivedCategory.Qh ⋙ Lgf ⟶
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy (f ≫ g))
  (P : ObjectProperty (HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ)))
  (Q : ObjectProperty (HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ)))

/-- The comparison of a derived pullback is an isomorphism at each complex of a class that resolves
every complex and whose quasi-isomorphisms degreewise pullback inverts. -/
theorem isIso_app_of_resolving
    [Lf.IsLeftDerivedFunctor εf
      (HomotopyCategory.quasiIso (ModuleSheaves Y) (ComplexShape.up ℤ))]
    (hQ : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.HasResolutions Q)
    (hinv : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.PullbackInvertsQuasiIso f Q)
    (M : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ)) (hM : Q M) :
    IsIso (εf.app M) :=
  LeftDerivedByResolutions.isIso_app_of_resolutions
    (HomotopyCategory.quasiIso (ModuleSheaves Y) (ComplexShape.up ℤ)) Q
    hQ (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy f) hinv
    DerivedCategory.Qh Lf εf M hM

/-- The comparison from the composite of the two derived pullbacks to degreewise pullback along
`f ≫ g` is an isomorphism at each complex of the resolving class. -/
theorem isIso_derivedPullbackCompCounit_app
    (hstab : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      Q (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K))
    (hεg : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      IsIso (εg.app K))
    (hεf : ∀ M : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ), Q M →
      IsIso (εf.app M))
    (K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ)) (hK : P K) :
    IsIso ((derivedPullbackCompCounit f g Lf Lg εf εg).app K) := by
  rw [derivedPullbackCompCounit_app]
  have h₁ := hεg K hK
  have h₂ := hεf _ (hstab K hK)
  infer_instance

/-- The composite `Lg^* ⋙ Lf^*`, with the comparison `derivedPullbackCompCounit`, is a left derived
functor of degreewise pullback along `f ≫ g`. -/
theorem isLeftDerivedFunctor_comp
    (hP : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.HasResolutions P)
    (hinvgf : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.PullbackInvertsQuasiIso (f ≫ g) P)
    (hstab : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      Q (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K))
    (hεg : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      IsIso (εg.app K))
    (hεf : ∀ M : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ), Q M →
      IsIso (εf.app M)) :
    (Lg ⋙ Lf).IsLeftDerivedFunctor (derivedPullbackCompCounit f g Lf Lg εf εg)
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) P
    hP (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackOnHomotopy (f ≫ g)) hinvgf
    DerivedCategory.Qh (Lg ⋙ Lf) (derivedPullbackCompCounit f g Lf Lg εf εg)
    (fun K hK ↦ isIso_derivedPullbackCompCounit_app f g Lf Lg εf εg P Q hstab hεg hεf K hK)

/-- The canonical comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*`, given by the universal property of
`L(f ≫ g)^*`. -/
noncomputable def derivedPullbackCompComparison
    [Lgf.IsLeftDerivedFunctor εgf
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ))] :
    Lg ⋙ Lf ⟶ Lgf :=
  Lgf.leftDerivedLift εgf
    (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) _
    (derivedPullbackCompCounit f g Lf Lg εf εg)

/-- The canonical comparison `Lg^* ⋙ Lf^* ⟶ L(f ≫ g)^*` is an isomorphism. See
[Stacks, Tag 0D5S]. -/
theorem isIso_derivedPullbackCompComparison
    [Lgf.IsLeftDerivedFunctor εgf
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ))]
    (hP : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.HasResolutions P)
    (hinvgf : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.PullbackInvertsQuasiIso (f ≫ g) P)
    (hstab : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      Q (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K))
    (hεg : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      IsIso (εg.app K))
    (hεf : ∀ M : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ), Q M →
      IsIso (εf.app M)) :
    IsIso (derivedPullbackCompComparison f g Lf Lg Lgf εf εg εgf) :=
  (Lgf.isLeftDerivedFunctor_iff_isIso_leftDerivedLift εgf
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ)) (Lg ⋙ Lf)
      (derivedPullbackCompCounit f g Lf Lg εf εg)).1
    (isLeftDerivedFunctor_comp f g Lf Lg εf εg P Q hP hinvgf hstab hεg hεf)

/-- The isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` given by the canonical comparison. -/
noncomputable def derivedPullbackCompIso
    [Lgf.IsLeftDerivedFunctor εgf
      (HomotopyCategory.quasiIso (ModuleSheaves Z) (ComplexShape.up ℤ))]
    (hP : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.HasResolutions P)
    (hinvgf : DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.PullbackInvertsQuasiIso (f ≫ g) P)
    (hstab : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      Q (((modulePullback g).mapHomotopyCategory (ComplexShape.up ℤ)).obj K))
    (hεg : ∀ K : HomotopyCategory (ModuleSheaves Z) (ComplexShape.up ℤ), P K →
      IsIso (εg.app K))
    (hεf : ∀ M : HomotopyCategory (ModuleSheaves Y) (ComplexShape.up ℤ), Q M →
      IsIso (εf.app M)) :
    Lg ⋙ Lf ≅ Lgf :=
  haveI := isIso_derivedPullbackCompComparison f g Lf Lg Lgf εf εg εgf P Q hP hinvgf hstab hεg
    hεf
  asIso (derivedPullbackCompComparison f g Lf Lg Lgf εf εg εgf)

end

end DCAG.DerivedPullback.Composition

end

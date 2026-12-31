/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/
ModuleHigherDirectImageSheafification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.CohomologyOnSites.DerivedLimit.OlssonLaszloSituation
public import Preliminaries.CohomologyOnSites.HigherDirectImage.LocalVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCoarsening
import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images for a coarser topology

Let `J' ≤ J` be two topologies on a category `C` and `R` a sheaf of rings for `J`. The identity of
`C` defines a morphism of ringed sites `ε : (C_J, R) ⟶ (C_J', R)`. Its direct image `ε_*` does not
change the underlying presheaf of modules. The sheaf `R^p ε_* M` is associated to the presheaf
`U ↦ H^p_J(U, M)` for the topology `J'`. So it vanishes if `H^p_J(U, M)` vanishes for the members
`U` of a `J'`-covering of each object.

The presheaves of modules are over the ring `R.ofLE h`, which is `R` as a sheaf for `J'`.

## Main definitions

* `DCAG.Cohomology.ModuleHigherDirectImage.forgetOfLE`: the underlying presheaf of modules.
* `DCAG.Cohomology.ModuleHigherDirectImage.sheafificationOfLE`: the associated sheaf for `J'`.
* `DCAG.Cohomology.ModuleHigherDirectImage.moduleCohomologyIso`: the value of the derived presheaf
  at `U` is `H^p_J(U, M)`.
* `DCAG.Cohomology.ModuleHigherDirectImage.rightDerivedOfLEIso`: the sheaf `R^p ε_* M` as an
  associated sheaf.

## Main results

* `DCAG.Cohomology.ModuleHigherDirectImage.isZero_rightDerived_ofLE_obj`: the vanishing of
  `R^p ε_* M`.
* `DCAG.Cohomology.ModuleHigherDirectImage.isZero_homology_derivedPushforward_singleFunctor_obj`:
  the vanishing for a right derived functor of `ε_*` on the unbounded derived category.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 07A8](https://stacks.math.columbia.edu/tag/07A8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Cohomology.ModuleHigherDirectImage

universe u v r m w dJ dJ'

variable {C : Type u} [Category.{v} C] {J J' : GrothendieckTopology C}
  (h : J' ≤ J) (R : Sheaf J RingCat.{r})

/-- A faithful functor that preserves zero morphisms reflects zero objects. -/
private theorem isZero_of_isZero_map {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] (F : A ⥤ B) [F.Faithful]
    [F.PreservesZeroMorphisms] {X : A} (hX : IsZero (F.obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  refine F.map_injective ?_
  rw [F.map_id, F.map_zero]
  exact (IsZero.iff_id_eq_zero _).1 hX

/-- The underlying presheaf of modules of a sheaf of modules for `J`, over the sheaf of rings for
`J'`. -/
abbrev forgetOfLE : SheafOfModules.{m} R ⥤ PresheafOfModules.{m} (R.ofLE h).obj :=
  SheafOfModules.forget R

/-- The functor `forgetOfLE` is additive. -/
instance additive_forgetOfLE : (forgetOfLE.{u, v, r, m} h R).Additive where
  map_add := rfl

/-- The direct image `ε_*` is additive. -/
instance additive_ofLE : (SheafOfModules.ofLE.{u, v, r, m} h R).Additive where
  map_add := rfl

section Sheafification

variable [HasSheafify J' AddCommGrpCat.{m}] [J'.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- The sheaf for `J'` associated to a presheaf of `R`-modules. -/
abbrev sheafificationOfLE :
    PresheafOfModules.{m} (R.ofLE h).obj ⥤ SheafOfModules.{m} (R.ofLE h) :=
  PresheafOfModules.sheafification (𝟙 (R.ofLE h).obj)

/-- The functor `sheafificationOfLE` is additive. -/
instance additive_sheafificationOfLE : (sheafificationOfLE.{u, v, r, m} h R).Additive :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 (R.ofLE h).obj)).left_adjoint_additive

/-- The functor `sheafificationOfLE` is right exact. -/
instance preservesFiniteColimits_sheafificationOfLE :
    PreservesFiniteColimits (sheafificationOfLE.{u, v, r, m} h R) :=
  have : PreservesColimitsOfSize.{0, 0} (sheafificationOfLE.{u, v, r, m} h R) :=
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (R.ofLE h).obj)).leftAdjoint_preservesColimits
  inferInstance

/-- The functor `sheafificationOfLE` is exact. -/
instance preservesHomology_sheafificationOfLE :
    (sheafificationOfLE.{u, v, r, m} h R).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The direct image `ε_* M` is the sheaf for `J'` associated to the presheaf `M`. -/
def forgetCompSheafificationOfLEIso :
    forgetOfLE.{u, v, r, m} h R ⋙ sheafificationOfLE.{u, v, r, m} h R ≅
      SheafOfModules.ofLE.{u, v, r, m} h R :=
  Functor.isoWhiskerLeft (SheafOfModules.ofLE.{u, v, r, m} h R)
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 (R.ofLE h).obj)).counit) ≪≫
    (SheafOfModules.ofLE.{u, v, r, m} h R).rightUnitor

end Sheafification

section Derived

variable [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
  [EnoughInjectives (SheafOfModules.{m} R)]

/-- The value of presheaves of modules at an object is an exact functor. -/
instance preservesHomology_evaluation (U : Cᵒᵖ) :
    (PresheafOfModules.evaluation.{m} (R.ofLE h).obj U).PreservesHomology :=
  Functor.preservesHomologyOfExact _

/-- The value at `U` of the `p`-th right derived functor of `forgetOfLE` is `H^p_J(U, M)`. -/
def moduleCohomologyIso (p : ℕ) (M : SheafOfModules.{m} R) (U : C) :
    moduleCohomology R U p M ≅
      (PresheafOfModules.evaluation.{m} (R.ofLE h).obj (op U)).obj
        (((forgetOfLE.{u, v, r, m} h R).rightDerived p).obj M) :=
  (Functor.rightDerivedCompIso (forgetOfLE.{u, v, r, m} h R)
    (PresheafOfModules.evaluation.{m} (R.ofLE h).obj (op U)) p).app M

/-- If `H^p_J(U, M) = 0`, then the derived presheaf of abelian groups vanishes at `U`. -/
theorem isZero_cohomologyPresheaf_obj (p : ℕ) (M : SheafOfModules.{m} R) (U : C)
    (hU : IsZero (moduleCohomology R U p M)) :
    IsZero (((PresheafOfModules.toPresheaf.{m} (R.ofLE h).obj).obj
      (((forgetOfLE.{u, v, r, m} h R).rightDerived p).obj M)).obj (op U)) :=
  (forget₂ (ModuleCat.{m} ((R.ofLE h).obj.obj (op U))) AddCommGrpCat.{m}).map_isZero
    (IsZero.of_iso hU (moduleCohomologyIso.{u, v, r, m} h R p M U).symm)

variable [HasSheafify J' AddCommGrpCat.{m}] [J'.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-- The sheaf `R^p ε_* M` is associated to the presheaf `U ↦ H^p_J(U, M)`, the `p`-th right derived
functor of `forgetOfLE`. -/
@[stacks 072W "sheaves of modules, for a topology and a coarser one"]
def rightDerivedOfLEIso (p : ℕ) :
    (SheafOfModules.ofLE.{u, v, r, m} h R).rightDerived p ≅
      (forgetOfLE.{u, v, r, m} h R).rightDerived p ⋙ sheafificationOfLE.{u, v, r, m} h R :=
  (Functor.rightDerivedIsoOfNatIso (forgetCompSheafificationOfLEIso.{u, v, r, m} h R) p).symm ≪≫
    Functor.rightDerivedCompIso (forgetOfLE.{u, v, r, m} h R)
      (sheafificationOfLE.{u, v, r, m} h R) p

variable [J'.HasSheafCompose (forget AddCommGrpCat.{m})]

/-- If every object of `C` has a `J'`-covering by objects `U` with a property `B` and
`H^p_J(U, M) = 0` for these `U`, then `R^p ε_* M = 0`. -/
theorem isZero_rightDerived_ofLE_obj (p : ℕ) (M : SheafOfModules.{m} R) (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ U : C, B U → IsZero (moduleCohomology R U p M)) :
    IsZero (((SheafOfModules.ofLE.{u, v, r, m} h R).rightDerived p).obj M) := by
  have hloc : ∀ (U : C) (x : ToType (((PresheafOfModules.toPresheaf.{m} (R.ofLE h).obj).obj
      (((forgetOfLE.{u, v, r, m} h R).rightDerived p).obj M)).obj (op U))),
      Presheaf.equalizerSieve (X := op U) x 0 ∈ J' U := by
    intro U x
    obtain ⟨𝒰, hcov, hmem⟩ := hB U
    refine J'.superset_covering ?_ hcov
    rw [Sieve.generate_le_iff]
    rintro V g ⟨i⟩
    have hz := isZero_cohomologyPresheaf_obj.{u, v, r, m} h R p M (𝒰.X i) (hvan _ (hmem i))
    exact (AddCommGrpCat.subsingleton_of_isZero hz).elim _ _
  refine IsZero.of_iso ?_ ((rightDerivedOfLEIso.{u, v, r, m} h R p).app M)
  refine isZero_of_isZero_map (SheafOfModules.toSheaf.{m} (R.ofLE h)) ?_
  refine IsZero.of_iso
    (SheafifiedHigherDirectImage.isZero_presheafToSheaf_of_locallyZero J' _ hloc) ?_
  exact (PresheafOfModules.sheafificationCompToSheaf (𝟙 (R.ofLE h).obj)).app
    (((forgetOfLE.{u, v, r, m} h R).rightDerived p).obj M)

/-- If every object of `C` has a `J'`-covering by objects with a property `B`, and `H^p_J(U, F) = 0`
for `p > 0`, for `U` with `B` and for `F` with a property `A`, then `R^p ε_* F = 0` for `p > 0` and
`F` with `A`. -/
theorem isZero_rightDerived_ofLE_obj_of_weakSerre
    (A : ObjectProperty (SheafOfModules.{m} R)) (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ U : C, B U → ∀ p : ℕ, 0 < p → ∀ F : SheafOfModules.{m} R, A F →
      IsZero (moduleCohomology R U p F))
    (p : ℕ) (hp : 0 < p) (F : SheafOfModules.{m} R) (hF : A F) :
    IsZero (((SheafOfModules.ofLE.{u, v, r, m} h R).rightDerived p).obj F) :=
  isZero_rightDerived_ofLE_obj.{u, v, r, m} h R p F B hB fun U hU ↦ hvan U hU p hp F hF

section DerivedCategory

variable [IsGrothendieckAbelian.{w} (SheafOfModules.{m} R)]
  [HasDerivedCategory.{dJ} (SheafOfModules.{m} R)]
  [HasDerivedCategory.{dJ'} (SheafOfModules.{m} (R.ofLE h))]
  (Rε : DerivedCategory (SheafOfModules.{m} R) ⥤
    DerivedCategory (SheafOfModules.{m} (R.ofLE h)))
  (ε : (SheafOfModules.ofLE.{u, v, r, m} h R).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rε)
  [Rε.IsRightDerivedFunctor ε
    (HomotopyCategory.quasiIso (SheafOfModules.{m} R) (ComplexShape.up ℤ))]

include ε in
/-- Under the assumptions of `isZero_rightDerived_ofLE_obj`, the cohomology in degree `p` of
`Rε_* M` vanishes, for every right derived functor `Rε_*` of `ε_*` on the unbounded derived
category. -/
theorem isZero_homology_derivedPushforward_singleFunctor_obj (p : ℕ) (M : SheafOfModules.{m} R)
    (B : Set C)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{max u v} U, 𝒰.sieve₀ ∈ J' U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ U : C, B U → IsZero (moduleCohomology R U p M)) :
    IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{m} (R.ofLE h)) (p : ℤ)).obj
      (Rε.obj ((DerivedCategory.singleFunctor (SheafOfModules.{m} R) 0).obj M))) :=
  IsZero.of_iso (isZero_rightDerived_ofLE_obj.{u, v, r, m} h R p M B hB hvan)
    ((DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived
      (SheafOfModules.ofLE.{u, v, r, m} h R) Rε ε
      (fun K ↦ ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion _).app K,
        inferInstance, inferInstance⟩) p).app M)

end DerivedCategory

end Derived

end DCAG.Cohomology.ModuleHigherDirectImage

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/DirectSumQuasiCompactSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoproductCartesian
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
import Preliminaries.CommutativeAlgebra.Flat.BaseChange
import Preliminaries.CommutativeAlgebra.Flat.BaseChangeAlongFlatAlgebra
import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Converse
import Preliminaries.ModulesOnSites.Sheaf.SheafificationUnitSections
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
import Preliminaries.SheavesOfModules.Exactness
import Preliminaries.SheavesOfModules.SectionsColimit.Basic
import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent

/-!
# Sections of direct sums over a quasi-compact object

## References

* [Stacks Project, Tag 01AI](https://stacks.math.columbia.edu/tag/01AI)
* [Stacks Project, Tag 0935](https://stacks.math.columbia.edu/tag/0935)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules

universe v u w

namespace DCAG.DirectSumSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {ι : Type} [DecidableEq ι] (N : ι → SheafOfModules.{w} R)

omit [DecidableEq ι] in
/-- The unit of sheafification of a sheaf of modules is bijective on sections. -/
theorem bijective_sheafifyUnit_val_app (i : ι) (W : Cᵒᵖ) :
    Function.Bijective (Hom.app (sheafifyUnit (𝟙 R.obj) (N i).val) W) :=
  (DCAG.PresheafOfModules.bijective_sheafifyUnit_app_iff (𝟙 R.obj) (N i)
      (𝟙 ((N i).val)) (Presheaf.isLocallyInjective_of_injective J _ fun _ ↦ fun _ _ h ↦ h)
      (Presheaf.isLocallySurjective_of_surjective J _ fun _ ↦ fun y ↦ ⟨y, rfl⟩) W).2
    ⟨fun _ _ h ↦ h, fun y ↦ ⟨y, rfl⟩⟩

/-- The inclusions of the sheafifications of the `N i` in that of the direct sum. -/
abbrev sheafifiedCofan :
    Cofan fun i ↦ (PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val :=
  Cofan.mk ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (directSum fun i ↦ (N i).val))
    fun i ↦ (PresheafOfModules.sheafification (𝟙 R.obj)).map (inclHom (fun i ↦ (N i).val) i)

/-- The sheafification of the direct sum of the `N i` is their coproduct. -/
def isColimitSheafifiedCofan : IsColimit (sheafifiedCofan N) :=
  Cofan.isColimitMapCoconeEquiv (PresheafOfModules.sheafification (𝟙 R.obj))
    (fun i ↦ (N i).val) (directSumCofan fun i ↦ (N i).val)
    (isColimitOfPreserves (PresheafOfModules.sheafification (𝟙 R.obj))
      (directSumIsColimit fun i ↦ (N i).val))

/-- The sections of `N i` are those of its sheafification. -/
def unitEquiv (i : ι) (W : Cᵒᵖ) : ((N i).val.obj W : Type w) ≃
    (((PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val).val.obj W : Type w) :=
  Equiv.ofBijective _ (bijective_sheafifyUnit_val_app N i W)

omit [DecidableEq ι] in
/-- The inverse of `unitEquiv` is additive. -/
theorem unitEquiv_symm_add (i : ι) (W : Cᵒᵖ)
    (a b : ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val).val.obj W) :
    (unitEquiv N i W).symm (a + b) =
      (unitEquiv N i W).symm a + (unitEquiv N i W).symm b :=
  (unitEquiv N i W).injective
    (((unitEquiv N i W).apply_symm_apply (a + b)).trans
      ((congrArg₂ (· + ·) ((unitEquiv N i W).apply_symm_apply a).symm
          ((unitEquiv N i W).apply_symm_apply b).symm).trans
        (map_add ((sheafifyUnit (𝟙 R.obj) (N i).val).app W).hom _ _).symm))

/-- The direct sum of the units of sheafification on sections. -/
def unitDirectSum (W : Cᵒᵖ) :
    DirectSumType (fun i ↦ (N i).val) W →+
      DirectSumType
        (fun i ↦ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val).val) W :=
  DirectSum.toAddMonoid fun i ↦
    (DirectSum.of _ i).comp
      (AddMonoidHom.mk' (fun x ↦ ((sheafifyUnit (𝟙 R.obj) (N i).val).app W).hom x)
        fun x y ↦ map_add ((sheafifyUnit (𝟙 R.obj) (N i).val).app W).hom x y)

/-- `unitDirectSum` on a section of one summand. -/
@[simp]
theorem unitDirectSum_of (W : Cᵒᵖ) (i : ι) (x : (N i).val.obj W) :
    unitDirectSum N W (DirectSum.of _ i x) =
      DirectSum.of _ i (Hom.app (sheafifyUnit (𝟙 R.obj) (N i).val) W x) :=
  DirectSum.toAddMonoid_of _ _ _

/-- The inverse of `unitDirectSum`. -/
def unitDirectSumInv (W : Cᵒᵖ) :
    DirectSumType
        (fun i ↦ ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val).val) W →+
      DirectSumType (fun i ↦ (N i).val) W :=
  DirectSum.toAddMonoid fun i ↦
    (DirectSum.of _ i).comp
      (AddMonoidHom.mk' (fun y ↦ (unitEquiv N i W).symm y) (unitEquiv_symm_add N i W))

/-- `unitDirectSumInv` on a section of one summand. -/
@[simp]
theorem unitDirectSumInv_of (W : Cᵒᵖ) (i : ι)
    (y : ((PresheafOfModules.sheafification (𝟙 R.obj)).obj (N i).val).val.obj W) :
    unitDirectSumInv N W (DirectSum.of _ i y) =
      DirectSum.of _ i ((unitEquiv N i W).symm y) :=
  DirectSum.toAddMonoid_of _ _ _

/-- `unitDirectSum` is bijective. -/
theorem bijective_unitDirectSum (W : Cᵒᵖ) : Function.Bijective (unitDirectSum N W) := by
  have h₁ : (unitDirectSumInv N W).comp (unitDirectSum N W) = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun i x ↦
      (congrArg (unitDirectSumInv N W) (unitDirectSum_of N W i x)).trans
        ((unitDirectSumInv_of N W i _).trans
          (congrArg (DirectSum.of _ i) ((unitEquiv N i W).symm_apply_apply x)))
  have h₂ : (unitDirectSum N W).comp (unitDirectSumInv N W) = AddMonoidHom.id _ :=
    DirectSum.addHom_ext fun i y ↦
      (congrArg (unitDirectSum N W) (unitDirectSumInv_of N W i y)).trans
        ((unitDirectSum_of N W i _).trans
          (congrArg (DirectSum.of _ i) ((unitEquiv N i W).apply_symm_apply y)))
  exact Function.bijective_iff_has_inverse.2
    ⟨unitDirectSumInv N W, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

/-- The map from the direct sum of sections to the sections of the coproduct is the unit of
sheafification. -/
theorem coproductSectionsMap_unitDirectSum (W : C)
    (z : DirectSumType (fun i ↦ (N i).val) (op W)) :
    DCAG.Sites.coproductSectionsMap (sheafifiedCofan N) (op W) (unitDirectSum N (op W) z) =
      Hom.app (sheafifyUnit (𝟙 R.obj) (directSum fun i ↦ (N i).val)) (op W) z := by
  induction z using DirectSum.induction_on with
  | zero =>
      rw [map_zero, map_zero]
      exact (map_zero ((sheafifyUnit (𝟙 R.obj)
        (directSum fun i ↦ (N i).val)).app (op W)).hom).symm
  | of i x =>
      rw [unitDirectSum_of]
      refine Eq.trans ?_ (PresheafOfModules.unit_naturality_apply
        (inclHom (fun k ↦ (N k).val) i) (op W) x)
      exact DCAG.Sites.coproductSectionsMap_lof (sheafifiedCofan N) (op W) i
        (Hom.app (sheafifyUnit (𝟙 R.obj) (N i).val) (op W) x)
  | add z z' hz hz' =>
      rw [map_add, map_add, hz, hz']
      exact (map_add ((sheafifyUnit (𝟙 R.obj)
        (directSum fun i ↦ (N i).val)).app (op W)).hom _ _).symm

/-- The sections of a direct sum of sheaves of modules over a quasi-compact object are the direct
sum of the sections. -/
theorem bijective_sheafifyUnit_directSum_app (W : C) (hW : J.IsQuasiCompactObject W) :
    Function.Bijective (Hom.app
      (sheafifyUnit (𝟙 R.obj) (directSum fun i ↦ (N i).val)) (op W)) := by
  have hcop := DCAG.Sites.bijective_coproductSectionsMap (sheafifiedCofan N)
    (isColimitSheafifiedCofan N) W hW
  have hcomp : Function.Bijective
      (fun z ↦ DCAG.Sites.coproductSectionsMap (sheafifiedCofan N) (op W)
        (unitDirectSum N (op W) z)) :=
    hcop.comp (bijective_unitDirectSum N (op W))
  exact (funext fun z ↦ coproductSectionsMap_unitDirectSum N W z) ▸ hcomp

end DCAG.DirectSumSections

namespace DCAG.RelativeSpec

open _root_.AlgebraicGeometry TopologicalSpace

universe u'

variable (X : Scheme.{u'}) (A : SheafOfModules.GradedAlgebra.{u', u'} X.ringCatSheaf)
  (hc : ∀ (i j : ℤ) (W : (Opens ↥X)ᵒᵖ) (a : (A.piece i).val.obj W) (b : (A.piece j).val.obj W),
    HEq ((A.mul i j).app W a b) ((A.mul j i).app W b a))
  {V : X.Opens} (hV : IsAffineOpen V)

include hc hV in
/-- The sections over an affine open of the sheaf of rings of a sheaf of graded algebras are the
direct sum of the sections of its pieces. -/
theorem bijective_totalUnit_of_isAffineOpen :
    Function.Bijective (A.toPresheafGradedAlgebra.totalUnit
      (Opens.grothendieckTopology (X : TopCat)) (op V)) :=
  (DCAG.PresheafOfModules.bijective_sheafifyUnit_app_iff (𝟙 X.ringCatSheaf.obj)
      (AlgebraSheaf.underlyingModule (gradedAlgebraSheaf X A hc))
      (gradedDirectSumHom X A hc)
      (DCAG.GradedAlgebra.isLocallyInjective_toPresheaf_map_directSumHom _ _ _ _
        (isLocallyInjective_toTotalSheaf X A))
      (DCAG.GradedAlgebra.isLocallySurjective_toPresheaf_map_directSumHom _ _ _ _
        (isLocallySurjective_toTotalSheaf X A))
      (op V)).1
    (DCAG.DirectSumSections.bijective_sheafifyUnit_directSum_app (fun n : ℤ ↦ A.piece n) V
      (DCAG.SheafOfModules.isQuasiCompactObject_of_isCompact V hV.isCompact))

include hc hV in
/-- The ring isomorphism of `bijective_totalUnit_of_isAffineOpen`. -/
def totalSectionsRingEquiv :
    A.toPresheafGradedAlgebra.Total (op V) ≃+*
      ((A.toPresheafGradedAlgebra.totalSheaf
        (Opens.grothendieckTopology (X : TopCat))).obj.obj (op V)) :=
  RingEquiv.ofBijective
    (A.toPresheafGradedAlgebra.totalUnit (Opens.grothendieckTopology (X : TopCat)) (op V))
    (bijective_totalUnit_of_isAffineOpen X A hc hV)

end DCAG.RelativeSpec

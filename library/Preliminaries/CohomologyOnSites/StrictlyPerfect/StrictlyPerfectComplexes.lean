/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/ConeOfAMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; module docstring; docstrings;
shorter proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Preliminaries.Tags.StacksAttribute

/-!
# Strictly perfect complexes

Let `R` be a sheaf of rings on a site. A complex of `R`-modules is strictly perfect if it is bounded
and if its terms are direct summands of finite free `R`-modules. The mapping cone of a morphism of
strictly perfect complexes is strictly perfect.

## Main definitions

* `IsDirectSummandOfFiniteFree`: a direct summand of `R^n`.
* `IsStrictlyPerfect`: a strictly perfect complex.

## Main results

* `isDirectSummandOfFiniteFree_iff_free`: the definition for modules in the universe of `R`.
* `IsDirectSummandOfFiniteFree.biprod`: the sum of two direct summands of finite free modules.
* `mappingCone_isStrictlyPerfect`: the mapping cone.

## Implementation notes

The sections of `R` lie in `Type w` and those of the modules in `Type m`. A free module exists only
in `SheafOfModules.{w} R`, so a module is compared with `R^n` in `SheafOfModules.{max m w} R`, after
the fully faithful functor `DCAG.SheafOfModules.moduleULift`.

## References

* [Stacks Project, Tag 08FK](https://stacks.math.columbia.edu/tag/08FK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules (moduleULift moduleULiftFullyFaithful)

universe u v w m

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The module `F` is a direct summand of a finite free module: there are morphisms `i : F ⟶ R^n`
and `r : R^n ⟶ F` with `r ∘ i = 1`. -/
def IsDirectSummandOfFiniteFree (F : SheafOfModules.{m} R) : Prop :=
  ∃ (n : ℕ)
      (i : (moduleULift.{w, m} R).obj F ⟶
        (moduleULift.{m, w} R).obj (SheafOfModules.free (ULift.{w} (Fin n))))
      (r : (moduleULift.{m, w} R).obj (SheafOfModules.free (ULift.{w} (Fin n))) ⟶
        (moduleULift.{w, m} R).obj F),
    i ≫ r = 𝟙 _

/-- For modules in the universe of `R` the retraction exists before the change of universe. -/
lemma isDirectSummandOfFiniteFree_iff_free (F : SheafOfModules.{w} R) :
    IsDirectSummandOfFiniteFree R F ↔
      ∃ (n : ℕ) (i : F ⟶ SheafOfModules.free (ULift.{w} (Fin n)))
        (r : SheafOfModules.free (ULift.{w} (Fin n)) ⟶ F), i ≫ r = 𝟙 F := by
  have L := moduleULiftFullyFaithful.{w, w} R
  exact ⟨fun ⟨n, i, r, hir⟩ ↦
    ⟨n, L.preimage i, L.preimage r, L.map_injective (by simp [hir])⟩,
    fun ⟨n, i, r, hir⟩ ↦ ⟨n, (moduleULift.{w, w} R).map i, (moduleULift.{w, w} R).map r, by
      rw [← Functor.map_comp, hir, CategoryTheory.Functor.map_id]⟩⟩

/-- A module that is isomorphic to a direct summand of a finite free module is one. -/
lemma IsDirectSummandOfFiniteFree.of_iso {F F' : SheafOfModules.{m} R}
    (e : F ≅ F') (h : IsDirectSummandOfFiniteFree R F') : IsDirectSummandOfFiniteFree R F := by
  obtain ⟨n, i, r, hir⟩ := h
  exact ⟨n, (moduleULift.{w, m} R).map e.hom ≫ i, r ≫ (moduleULift.{w, m} R).map e.inv, by
    simp [reassoc_of% hir]⟩

/-- The sum of two direct summands of finite free modules is a direct summand of a finite free
module. -/
lemma IsDirectSummandOfFiniteFree.biprod {F G : SheafOfModules.{m} R} [HasBinaryBiproduct F G]
    (hF : IsDirectSummandOfFiniteFree R F) (hG : IsDirectSummandOfFiniteFree R G) :
    IsDirectSummandOfFiniteFree R (F ⊞ G) := by
  obtain ⟨a, iF, rF, hF⟩ := hF
  obtain ⟨b, iG, rG, hG⟩ := hG
  have : HasBinaryBiproduct (SheafOfModules.free (R := R) (ULift.{w} (Fin a)))
      (SheafOfModules.free (R := R) (ULift.{w} (Fin b))) :=
    HasBinaryBiproduct.of_hasBinaryProduct _ _
  let e : SheafOfModules.free (R := R) (ULift.{w} (Fin a)) ⊞
      SheafOfModules.free (R := R) (ULift.{w} (Fin b)) ≅
        SheafOfModules.free (R := R) (ULift.{w} (Fin (a + b))) :=
    biprod.isoCoprod _ _ ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
      (SheafOfModules.freeFunctor (R := R)).mapIso
        ((Equiv.ulift.sumCongr Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)).toIso
  let L := moduleULift.{w, m} R
  let L' := moduleULift.{m, w} R
  have : PreservesBinaryBiproducts L := preservesBinaryBiproducts_of_preservesBiproducts L
  have : PreservesBinaryBiproducts L' := preservesBinaryBiproducts_of_preservesBiproducts L'
  have h : biprod.map iF iG ≫ biprod.map rF rG = 𝟙 _ := by
    refine biprod.hom_ext _ _ ?_ ?_ <;> simp [hF, hG]
  refine ⟨a + b,
    (L.mapBiprod F G).hom ≫ biprod.map iF iG ≫ (L'.mapBiprod _ _).inv ≫ (L'.mapIso e).hom,
    (L'.mapIso e).inv ≫ (L'.mapBiprod _ _).hom ≫ biprod.map rF rG ≫ (L.mapBiprod F G).inv, ?_⟩
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, Iso.hom_inv_id]

/-- A complex `E` of `R`-modules is strictly perfect if `E^i = 0` for all but finitely many `i` and
every `E^i` is a direct summand of a finite free module. -/
@[stacks 08FL "a complex of `O`-modules is strictly perfect"]
structure IsStrictlyPerfect (E : CochainComplex (SheafOfModules.{m} R) ℤ) : Prop where
  /-- Only finitely many terms are not zero. -/
  bounded : {i : ℤ | ¬ IsZero (E.X i)}.Finite
  /-- Every term is a direct summand of a finite free module. -/
  termDirectSummand : ∀ i, IsDirectSummandOfFiniteFree R (E.X i)

/-- **Tag 08FM.** The mapping cone of a morphism of strictly perfect complexes is strictly perfect.
-/
@[stacks 08FM]
theorem mappingCone_isStrictlyPerfect {A B : CochainComplex (SheafOfModules.{m} R) ℤ} (f : A ⟶ B)
    [HomologicalComplex.HasHomotopyCofiber f]
    (hA : IsStrictlyPerfect R A) (hB : IsStrictlyPerfect R B) :
    IsStrictlyPerfect R (CochainComplex.mappingCone f) where
  bounded := by
    refine ((hA.bounded.preimage (add_left_injective 1).injOn).union hB.bounded).subset
      fun i hi ↦ ?_
    simpa using not_and_or.1 ((CochainComplex.mappingCone.isZero_X_iff f i).not.1 hi)
  termDirectSummand i :=
    have : HasBinaryBiproduct (A.X (i + 1)) (B.X i) := HasBinaryBiproduct.of_hasBinaryProduct _ _
    .of_iso R (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp))
      (.biprod R (hA.termDirectSummand (i + 1)) (hB.termDirectSummand i))

end

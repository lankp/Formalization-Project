/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedLocallyFreeComplexes/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# Zero modules and biproducts of finite locally free modules

A zero module on a scheme is finite locally free, and so is the biproduct of two finite locally free
modules on a ringed space: over the intersections of two trivializing opens the union of the two
bases is a basis.

## Main results

* `DCAG.Perfect.BoundedLocallyFreeComplexes.isFiniteLocallyFree_of_isZero`: a zero module is finite
  locally free.
* `DCAG.Perfect.BoundedLocallyFreeComplexes.isFiniteLocallyFree_biprod`: a biproduct of two finite
  locally free modules is finite locally free.

## References

* [Stacks, Tag 0F8I](https://stacks.math.columbia.edu/tag/0F8I)
* [Stacks, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect
open DCAG.FiniteLocallyFree

universe u

namespace DCAG.Perfect.BoundedLocallyFreeComplexes

/-! ### Finite local freeness of zero modules and of biproducts -/

/-- The free module on an empty index type is zero. The free-module functor is a left
adjoint, hence preserves the initial object, and an initial object of a category with zero
morphisms is a zero object. -/
theorem free_empty_isZero {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] :
    IsZero (SheafOfModules.free (R := R) (ULift.{u} (Fin 0))) := by
  have hI : IsInitial (ULift.{u} (Fin 0)) :=
    Classical.choice ((Types.initial_iff_empty _).2 ⟨fun x ↦ Fin.elim0 x.down⟩)
  exact (IsInitial.isInitialObj (SheafOfModules.freeFunctor (R := R)) _ hI).isZero

/-- A family of opens covers the top object iff every point lies in one of them. -/
private theorem coversTop_iff_forall_exists_mem {Y : Type u} [TopologicalSpace Y] {ι : Type*}
    (U : ι → Opens Y) :
    (Opens.grothendieckTopology Y).CoversTop U ↔ ∀ x, ∃ i, x ∈ U i := by
  simp [Opens.coversTop_iff, IsOpenCover, eq_top_iff, IsConcreteLE.le_iff, Opens.mem_iSup]

/-- A zero module on a scheme is finite locally free. -/
theorem isFiniteLocallyFree_of_isZero (X : Scheme.{u}) (M : X.Modules)
    (hM : IsZero M) : IsFiniteLocallyFree (R := X.ringCatSheaf) M :=
  IsFiniteLocallyFree.of_iso (R := X.ringCatSheaf)
    (M := SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 0)))
    (free_empty_isZero.iso hM)

/-- The free module on a sum type is the biproduct of the two free modules. The free-module
functor turns the sum into a coproduct, and a binary coproduct in a category with biproducts is
the biproduct. -/
def freeSumBiprodIso
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (I K : Type u) :
    SheafOfModules.free (R := R) (Sum I K) ≅
      SheafOfModules.free (R := R) I ⊞ SheafOfModules.free (R := R) K :=
  (SheafOfModules.freeSumIso (R := R) I K).symm ≪≫
    (biprod.isoCoprod (SheafOfModules.free (R := R) I)
      (SheafOfModules.free (R := R) K)).symm

/-- A local free basis restricts to a smaller open. Restriction along `V ≤ q.X i` is a left
adjoint, so it carries the free module on the generating family of `M` over `q.X i` to the free
module on the same family over `V`, and the basis isomorphism along with it. -/
def locallyFreeIsoRestrict
    {Y : RingedSpace.{u, u}} (M : OXMod.{u} Y)
    [∀ U : Opens Y.carrier,
      HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over U) AddCommGrpCat.{u}]
    [∀ U : Opens Y.carrier,
      ((Opens.grothendieckTopology Y.carrier).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u}]
    (q : M.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData)
    (V : Opens Y.carrier) (i : q.I) (hV : V ≤ q.X i) :
    SheafOfModules.free (R := (structureSheafOfRings Y).over V)
      (q.generators i).I ≅ M.over V := by
  let R := structureSheafOfRings Y
  let f : V ⟶ q.X i := homOfLE hV
  let F := SheafOfModules.overMap R f
  let eπ : SheafOfModules.free (R := R.over (q.X i)) (q.generators i).I ≅
      M.over (q.X i) := asIso (q.generators i).π
  let : PreservesColimitsOfShape (Discrete (q.generators i).I) F := inferInstance
  let eFree : SheafOfModules.free (R := R.over V) (q.generators i).I ≅
      F.obj (SheafOfModules.free (R := R.over (q.X i)) (q.generators i).I) :=
    SheafOfModules.mapFreeIso F (q.generators i).I
      (SheafOfModules.overMapUnitIso f).symm
  exact eFree ≪≫ F.mapIso eπ ≪≫ (SheafOfModules.overFunctorMap R f).app M

/-- Transporting the canonical generating family of a free module along an isomorphism keeps
an isomorphic projection. The transported projection is the canonical one composed with the
isomorphism, and the canonical one is the identity. -/
theorem freeGeneratingSectionsEquivOfIso_isIso
    {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (I : Type u)
    {N : SheafOfModules.{u} R} (e : SheafOfModules.free I ≅ N) :
    IsIso ((SheafOfModules.free.generatingSections I).equivOfIso e).π := by
  change IsIso (((SheafOfModules.free.generatingSections I).ofEpi e.hom).π)
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  change IsIso (𝟙 (SheafOfModules.free I) ≫ e.hom)
  simpa only [Category.id_comp] using e.isIso_hom

/-- Let `M` and `N` have local free bases over the opens `U_i` and `V_j`. Over `U_i ∩ V_j` their
disjoint union is a free basis of `M ⊕ N`. -/
def freeSumIsoBiprodOver
    {Y : RingedSpace.{u, u}} (M N : OXMod.{u} Y)
    [HasWeakSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ U : Opens Y.carrier,
      HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over U) AddCommGrpCat.{u}]
    [∀ U : Opens Y.carrier,
      ((Opens.grothendieckTopology Y.carrier).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u}]
    (q : M.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData)
    (r : N.LocalGeneratorsData.{u}) (hr : r.IsLocallyFreeData) (i : q.I) (j : r.I) :
    SheafOfModules.free (R := (structureSheafOfRings Y).over (q.X i ⊓ r.X j))
      (Sum (q.generators i).I (r.generators j).I) ≅ (M ⊞ N).over (q.X i ⊓ r.X j) := by
  let F := SheafOfModules.pushforward (𝟙 ((structureSheafOfRings Y).over (q.X i ⊓ r.X j)))
  have : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have : PreservesBinaryBiproduct M N F := preservesBinaryBiproduct_of_preservesBinaryCoproduct F
  exact freeSumBiprodIso _ _ _ ≪≫
    biprod.mapIso (locallyFreeIsoRestrict M q hq _ i inf_le_left)
      (locallyFreeIsoRestrict N r hr _ j inf_le_right) ≪≫ (F.mapBiprod M N).symm

/-- A biproduct of two finite locally free modules is finite locally free. -/
theorem isFiniteLocallyFree_biprod
    {Y : RingedSpace.{u, u}} (M N : OXMod.{u} Y)
    [HasWeakSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ U : Opens Y.carrier,
      HasWeakSheafify ((Opens.grothendieckTopology Y.carrier).over U) AddCommGrpCat.{u}]
    [∀ U : Opens Y.carrier,
      ((Opens.grothendieckTopology Y.carrier).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u}]
    [hM : IsFiniteLocallyFree (R := structureSheafOfRings Y) M]
    [hN : IsFiniteLocallyFree (R := structureSheafOfRings Y) N] :
    IsFiniteLocallyFree (R := structureSheafOfRings Y) (M ⊞ N) := by
  obtain ⟨q, hq, hqf⟩ := hM.exists_isFiniteLocallyFreeData
  obtain ⟨r, hr, hrf⟩ := hN.exists_isFiniteLocallyFreeData
  let e (ij : q.I × r.I) := freeSumIsoBiprodOver M N q hq r hr ij.1 ij.2
  refine ⟨{
    I := q.I × r.I
    X := fun ij ↦ q.X ij.1 ⊓ r.X ij.2
    coversTop := (coversTop_iff_forall_exists_mem _).2 fun x ↦ ?_
    generators := fun ij ↦ (SheafOfModules.free.generatingSections _).equivOfIso (e ij) },
    ⟨fun ij ↦ freeGeneratingSectionsEquivOfIso_isIso _ (e ij)⟩, ⟨fun ij ↦ ⟨?_⟩⟩⟩
  · obtain ⟨i, hi⟩ := (coversTop_iff_forall_exists_mem _).1 q.coversTop x
    obtain ⟨j, hj⟩ := (coversTop_iff_forall_exists_mem _).1 r.coversTop x
    exact ⟨(i, j), hi, hj⟩
  · have := (hqf.isFiniteType ij.1).finite
    have := (hrf.isFiniteType ij.2).finite
    exact inferInstanceAs (Finite (Sum (q.generators ij.1).I (r.generators ij.2).I))

end DCAG.Perfect.BoundedLocallyFreeComplexes

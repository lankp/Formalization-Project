/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FiniteLocallyFreeDescent/FlatFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Finite locally free is flat of finite presentation

## Main results

* `AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation`: a
  module on a scheme is finite locally free if and only if it is flat and of finite presentation;
  (1) ⇔ (4) of [Stacks, Tag 05P2].
* `AlgebraicGeometry.SheafOfModules.free_stalk_of_isFlat`: the stalks of a flat module of finite
  presentation are free.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v₁ u₁

namespace AlgebraicGeometry.SheafOfModules

section Site

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The images of the basis of a free module under an isomorphism `e` generate freely. -/
theorem isIso_free_generatingSections_ofEpi_π {N : _root_.SheafOfModules.{u} R} (I : Type u)
    (e : _root_.SheafOfModules.free (R := R) I ≅ N) :
    IsIso ((_root_.SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom).π := by
  have h : ((_root_.SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom).π
      = e.hom := by
    rw [_root_.SheafOfModules.GeneratingSections.ofEpi_π,
      _root_.SheafOfModules.free.generatingSections_π]
    exact Category.id_comp _
  rw [h]
  exact e.isIso_hom

/-- The images of the basis of a finite free module under an isomorphism are finitely many. -/
theorem isFiniteType_free_generatingSections_ofEpi {N : _root_.SheafOfModules.{u} R} (I : Type u)
    [Finite I] (e : _root_.SheafOfModules.free (R := R) I ≅ N) :
    ((_root_.SheafOfModules.free.generatingSections (R := R) I).ofEpi e.hom).IsFiniteType :=
  ⟨inferInstanceAs (Finite I)⟩

end Site

/-- A module on a scheme that is finite free on the slice site over a neighbourhood of every point
is finite locally free. -/
theorem isFiniteLocallyFree_of_forall_exists_iso_free_over {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (I : Type u) (_ : Finite I),
      Nonempty (_root_.SheafOfModules.free (R := X.ringCatSheaf.over U) I ≅
        (F : _root_.SheafOfModules.{u} X.ringCatSheaf).over U)) :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F := by
  choose U hU I hI e using h
  constructor
  refine ⟨{ I := (X : Type u)
            X := U
            coversTop := by
              rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover, eq_top_iff]
              intro x _
              simp only [TopologicalSpace.Opens.mem_iSup]
              exact ⟨x, hU x⟩
            generators := fun x ↦ (_root_.SheafOfModules.free.generatingSections
              (R := X.ringCatSheaf.over (U x)) (I x)).ofEpi (e x).some.hom }, ?_, ?_⟩
  · constructor
    intro x
    exact isIso_free_generatingSections_ofEpi_π (I x) (e x).some
  · constructor
    intro x
    have : Finite (I x) := hI x
    exact isFiniteType_free_generatingSections_ofEpi (I x) (e x).some

/-- The stalks of a flat module of finite presentation on a scheme are free. -/
theorem free_stalk_of_isFlat {X : Scheme.{u}} (F : X.Modules) [F.IsFinitePresentation]
    (hflat : IsFlat.{u, u, u, u} (O := X.sheaf) F) (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have : _root_.SheafOfModules.IsFiniteType.{u, u, u} F :=
    _root_.SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  have : Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    _root_.SheafOfModules.finite_stalk X.sheaf F x
  have : Module.Flat (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    (isFlat_iff_stalk_flat X.sheaf F).mp hflat x
  exact Module.free_of_flat_of_isLocalRing

/-- A stalk of a module that is finite free over the local ring is so over the stalk of the
structure sheaf in `RingCat`. -/
theorem nonempty_stalk_linearEquiv_finsupp {X : Scheme.{u}} (F : X.Modules) (x : X) :
    letI : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val x
    Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x) →
      Module.Finite (X.presheaf.stalk x) (F.presheaf.stalk x) →
      ∃ r : ℕ, Nonempty
        (ToType (TopCat.Presheaf.stalk F.val.presheaf x)
          ≃ₗ[ToType (X.ringCatSheaf.presheaf.stalk x)]
          (ULift.{u} (Fin r) →₀ ToType (X.ringCatSheaf.presheaf.stalk x))) := by
  classical
  intro hfree hfin
  let A := ToType (X.presheaf.stalk x)
  let B := ToType (X.ringCatSheaf.presheaf.stalk x)
  let M := ToType (TopCat.Presheaf.stalk F.val.presheaf x)
  let eR : B ≃+* A := SemilinearStalk.commStalkRingEquiv X.presheaf x
  have hsmul : ∀ (s : B) (m : M), eR s • m = s • m := fun s m ↦
    SemilinearStalk.comm_smul_eq X.presheaf x
      (F.val : PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})) s m
  let : Module A M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have : Module.Free A M := hfree
  have : Module.Finite A M := hfin
  let ι := Module.Free.ChooseBasisIndex A M
  let : Fintype ι := Fintype.ofFinite _
  let e : ι ≃ ULift.{u} (Fin (Fintype.card ι)) := (Fintype.equivFin ι).trans Equiv.ulift.symm
  let b' : Module.Basis (ULift.{u} (Fin (Fintype.card ι))) A M :=
    (Module.Free.chooseBasis A M).reindex e
  exact ⟨Fintype.card ι, ⟨(b'.mapCoeffs eR.symm fun c m ↦
    (hsmul (eR.symm c) m).symm.trans (by rw [RingEquiv.apply_symm_apply])).repr⟩⟩

/-- A flat module of finite presentation on a scheme is finite locally free. -/
@[ega "IV 2.1.12" "(a) ⇒ (b), special case"]
theorem isFiniteLocallyFree_of_isFlat {X : Scheme.{u}} (F : X.Modules) [F.IsFinitePresentation]
    (hflat : IsFlat.{u, u, u, u} (O := X.sheaf) F) :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F := by
  refine isFiniteLocallyFree_of_forall_exists_iso_free_over F fun x ↦ ?_
  let : Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  have hft : _root_.SheafOfModules.IsFiniteType.{u, u, u} F :=
    _root_.SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  obtain ⟨r, hr⟩ := nonempty_stalk_linearEquiv_finsupp F x
    (free_stalk_of_isFlat F hflat x) (_root_.SheafOfModules.finite_stalk X.sheaf F x)
  obtain ⟨U, hxU, hiso⟩ :=
    DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free F ‹_› x r hr
  exact ⟨U, hxU, ULift.{u} (Fin r), inferInstance, ⟨hiso.some.symm⟩⟩

/-- The trivialization of `F` over a member of a cover with free generators. -/
noncomputable def trivializationOfIsLocallyFreeData {X : Scheme.{u}} (F : X.Modules)
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u, u, u, u} (R := X.ringCatSheaf) F)
    (hq : q.IsLocallyFreeData) (i : q.I) :
    LocallyFreeRank.Trivialization (X : TopCat.{u})
      (LocallyFreeRank.toRingSheaf (X : TopCat.{u}) X.sheaf) F (q.X i) := by
  let U := q.X i
  let R := LocallyFreeRank.toRingSheaf (X : TopCat.{u}) X.sheaf
  let E := U.sheafOfModulesEquivOver R
  have hπ : IsIso (q.generators i).π := hq.isIso i
  let e : _root_.SheafOfModules.free (q.generators i).I ≅
      (F : _root_.SheafOfModules.{u} X.ringCatSheaf).over U := asIso (q.generators i).π
  let eFree : _root_.SheafOfModules.free (q.generators i).I ≅
      E.functor.obj (_root_.SheafOfModules.free (q.generators i).I) :=
    _root_.SheafOfModules.mapFreeIso E.functor (q.generators i).I
      (U.sheafOfModulesEquivOverUnit R)
  exact ⟨(q.generators i).I, (eFree ≪≫ E.functor.mapIso e ≪≫
    (show E.functor.obj ((F : _root_.SheafOfModules.{u} X.ringCatSheaf).over U) ≅
      LocallyFreeRank.restrictMod (X : TopCat.{u}) U R F from Iso.refl _)).symm⟩

/-- The stalks of a module with a cover with free generators are free. -/
theorem free_stalk_of_isLocallyFreeData {X : Scheme.{u}} (F : X.Modules)
    (q : _root_.SheafOfModules.LocalGeneratorsData.{u, u, u, u} (R := X.ringCatSheaf) F)
    (hq : q.IsLocallyFreeData) (x : X) :
    letI : Module (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
        (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :=
      LocallyFreeRank.instModuleStalkF (X : TopCat.{u}) X.sheaf F x
    Module.Free (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) := by
  let : Module (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :=
    LocallyFreeRank.instModuleStalkF (X : TopCat.{u}) X.sheaf F x
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x
  obtain ⟨e⟩ := LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp
    (X : TopCat.{u}) X.sheaf F x hxi (trivializationOfIsLocallyFreeData F q hq i)
  exact Module.Free.of_equiv e.symm

/-- A finite locally free module on a scheme is flat. -/
theorem isFlat_of_isFiniteLocallyFree {X : Scheme.{u}} (F : X.Modules)
    (h : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F) :
    IsFlat.{u, u, u, u} (O := X.sheaf) F := by
  obtain ⟨q, hq, -⟩ := h.exists_isFiniteLocallyFreeData
  apply (isFlat_iff_stalk_flat X.sheaf F).mpr
  intro x
  let : Module (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) :=
    LocallyFreeRank.instModuleStalkF (X : TopCat.{u}) X.sheaf F x
  have : Module.Free (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
      (ToType (TopCat.Presheaf.stalk F.val.presheaf x)) := free_stalk_of_isLocallyFreeData F q hq x
  change Module.Flat (ToType (TopCat.Presheaf.stalk X.sheaf.obj x))
    (ToType (TopCat.Presheaf.stalk F.val.presheaf x))
  exact Module.Flat.of_free

/-- A finite locally free module on a scheme is of finite presentation. -/
theorem isFinitePresentation_of_isFiniteLocallyFree {X : Scheme.{u}} (F : X.Modules)
    (h : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F) :
    _root_.SheafOfModules.IsFinitePresentation.{u, u, u} F := by
  have : DCAG.FiniteLocallyFree.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.mk.{u, u, u} (R := X.ringCatSheaf) (M := F)
      h.exists_isFiniteLocallyFreeData
  exact DCAG.FiniteLocallyFree.isFinitePresentation
    (F : _root_.SheafOfModules.{u} X.ringCatSheaf)

/-- A module on a scheme is finite locally free if and only if it is flat and of finite
presentation. -/
@[ega "IV 2.1.12" "special case"]
theorem isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation {X : Scheme.{u}}
    (F : X.Modules) :
    IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F ↔
      IsFlat.{u, u, u, u} (O := X.sheaf) F ∧
        _root_.SheafOfModules.IsFinitePresentation.{u, u, u} F :=
  ⟨fun h ↦ ⟨isFlat_of_isFiniteLocallyFree F h, isFinitePresentation_of_isFiniteLocallyFree F h⟩,
    fun ⟨hflat, _⟩ ↦ isFiniteLocallyFree_of_isFlat F hflat⟩

end AlgebraicGeometry.SheafOfModules

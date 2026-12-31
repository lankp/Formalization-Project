/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiberRank/FlatFibreFiniteFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.MoreOnMorphisms.Morphisms.Flat.FibrewiseFiber
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Modules that are flat over the base with flat fibre are locally free

Let `f : X ⟶ S` be of finite presentation, `F` a finitely presented `𝒪_X`-module, and `x` a point of
`X`.  If `F` is flat over `S` at `x` and the restriction of `F` to the fibre through `x` is flat at
`x`, then `F` is free of finite rank on a neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.flat_stalk_of_isFlatOverAt_of_flat_fiber_stalk`: the stalk of
  `F` at `x` is flat over `𝒪_{X, x}`.
* `AlgebraicGeometry.Scheme.Modules.exists_iso_free_over_of_flat_over_at_of_flat_fiber_stalk`: `F`
  is free of finite rank on a neighbourhood of `x`.

## References

* [Stacks Project, Tag 080Q](https://stacks.math.columbia.edu/tag/080Q)
* [Stacks Project, Tag 039C](https://stacks.math.columbia.edu/tag/039C)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.SheafOfModules (stalkModule)
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- A module on a ringed space is flat over the identity at `x` if and only if its stalk at `x` is
flat over the local ring. -/
theorem isFlatOverAt_id_iff {X : RingedSpace.{u}} (F : SheafOfModules.{u} (structureSheafRing X))
    (x : X) :
    AlgebraicGeometry.IsFlatOverAt (𝟙 X) F x ↔
      letI := DCAG.SheafOfModules.stalkModule F x
      Module.Flat (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) := by
  let : Module (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) :=
    DCAG.SheafOfModules.stalkModule F x
  have hstalk : ((𝟙 X : X ⟶ X).hom.stalkMap x).hom = RingHom.id _ := by simp; rfl
  change
      (let := Module.compHom
          (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x))
          ((𝟙 X : X ⟶ X).hom.stalkMap x).hom
       Module.Flat (ToType (X.presheaf.stalk ((𝟙 X : X ⟶ X).hom.base x)))
         (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x))) ↔ _
  rw [hstalk]
  exact Iff.rfl

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- The morphism from the fibre of `𝟙 X ≫ f` to the fibre of `f` commutes with the inclusions into
`X`. -/
private lemma fiberHom_id_comp_fiberι {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    DCAG.Flatness.fiberHom (𝟙 X) f s ≫ f.fiberι s = (𝟙 X ≫ f).fiberι s :=
  (Limits.pullback.lift_fst ..).trans (Category.comp_id _)

/-- The morphism from the fibre of `𝟙 X ≫ f` to the fibre of `f` maps `x` to `x`. -/
private lemma fiberHom_id_asFiber {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    DCAG.Flatness.fiberHom (𝟙 X) f (f x) ((𝟙 X ≫ f).asFiber x) = f.asFiber x := by
  apply (f.fiberι (f x)).isEmbedding.injective
  exact (congrArg (fun k : (𝟙 X ≫ f).fiber (f x) ⟶ X ↦ k ((𝟙 X ≫ f).asFiber x))
    (fiberHom_id_comp_fiberι f (f x))).trans
      (((𝟙 X ≫ f).fiberι_asFiber x).trans (f.fiberι_asFiber x).symm)

/-- The morphism from the fibre of `𝟙 X ≫ f` to the fibre of `f` is an isomorphism. -/
theorem isIso_fiberHom_id {X S : Scheme.{u}} (f : X ⟶ S) (s : S) :
    IsIso (DCAG.Flatness.fiberHom (𝟙 X) f s) := by
  have h : IsPullback (DCAG.Flatness.fiberHom (𝟙 X) f s) ((𝟙 X ≫ f).fiberι s)
      (f.fiberι s) (𝟙 X) := by
    refine IsPullback.of_right ?_ (Limits.pullback.lift_fst ..)
      (IsPullback.of_hasPullback f (S.fromSpecResidueField s)).flip
    have h : DCAG.Flatness.fiberHom (𝟙 X) f s ≫ f.fiberToSpecResidueField s =
        (𝟙 X ≫ f).fiberToSpecResidueField s := Limits.pullback.lift_snd ..
    change IsPullback (DCAG.Flatness.fiberHom (𝟙 X) f s ≫ f.fiberToSpecResidueField s)
      ((𝟙 X ≫ f).fiberι s) (S.fromSpecResidueField s) (𝟙 X ≫ f)
    rw [h]
    exact (IsPullback.of_hasPullback (𝟙 X ≫ f) (S.fromSpecResidueField s)).flip
  exact h.isIso_fst_of_isIso

/-- If the restriction of `F` to the fibre of `f` through `x` is flat at `x`, then the restriction
of `F` to the fibre of `𝟙 X ≫ f` is flat at `x` over the fibre of `f`. -/
private lemma isFlatOverAt_fiberHom_id {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    (hfiber :
      letI := DCAG.SheafOfModules.stalkModule
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x)
      Module.Flat (ToType ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).val.presheaf (f.asFiber x)))) :
    AlgebraicGeometry.IsFlatOverAt
      (Scheme.Hom.toLRSHom (DCAG.Flatness.fiberHom (𝟙 X) f (f x))).toShHom
      ((modulePullback (Scheme.Hom.toLRSHom ((𝟙 X ≫ f).fiberι (f x))).toShHom).obj F)
      ((𝟙 X ≫ f).asFiber x) := by
  let q := DCAG.Flatness.fiberHom (𝟙 X) f (f x)
  have : IsIso q := isIso_fiberHom_id f (f x)
  let e : (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) ≅
      (Scheme.Modules.pullback ((𝟙 X ≫ f).fiberι (f x))).obj F :=
    ((Scheme.Modules.pullbackComp q (f.fiberι (f x))).app F) ≪≫
      ((Scheme.Modules.pullbackCongr (fiberHom_id_comp_fiberι f (f x))).app F)
  have key := AlgebraicGeometry.isFlatOverAt_iff_modulePullback_isFlatOverAt
    q (𝟙 (f.fiber (f x))) ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) ((𝟙 X ≫ f).asFiber x)
    ((Flat.iff_flat_stalkMap q).mp inferInstance ((𝟙 X ≫ f).asFiber x))
  have h : AlgebraicGeometry.IsFlatOverAt (Scheme.Hom.toLRSHom (𝟙 (f.fiber (f x)))).toShHom
      ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (q.base ((𝟙 X ≫ f).asFiber x)) := by
    rw [fiberHom_id_asFiber]
    exact (AlgebraicGeometry.isFlatOverAt_id_iff
      ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x)).mpr hfiber
  have h' := key.mp h
  rw [Category.comp_id] at h'
  exact (AlgebraicGeometry.isFlatOverAt_iff_of_moduleIso _ e ((𝟙 X ≫ f).asFiber x)).mp h'

/-- Let `F` be a finitely presented module that is flat over `S` at `x`, with nonzero stalk at `x`,
and let the restriction of `F` to the fibre of `f` through `x` be flat at `x`.  Then the stalk of
`F` at `x` is flat over `𝒪_{X, x}` ([Stacks, Tag 039C] for the identity of `X`). -/
theorem flat_stalk_of_isFlatOverAt_of_flat_fiber_stalk {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (F : X.Modules) [F.IsFinitePresentation] (x : X)
    (hx : ∃ a : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x, a ≠ 0)
    (hflat : AlgebraicGeometry.IsFlatOverAt (Scheme.Hom.toLRSHom f).toShHom F x)
    (hfiber :
      letI := DCAG.SheafOfModules.stalkModule
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x)
      Module.Flat (ToType ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).val.presheaf (f.asFiber x)))) :
    letI := DCAG.SheafOfModules.stalkModule F x
    Module.Flat (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) := by
  have hbase : DCAG.Flatness.IsFlatOverBaseAndFiberAt (𝟙 X) f F x := by
    refine ⟨?_, isFlatOverAt_fiberHom_id f F x hfiber⟩
    rwa [Category.id_comp]
  have hfpRS : _root_.SheafOfModules.IsFinitePresentation
      (R := structureSheafRing X.toRingedSpace) F := ‹F.IsFinitePresentation›
  exact (AlgebraicGeometry.isFlatOverAt_id_iff F x).mp
    ((DCAG.Flatness.isFlatOverBaseAndFiberAt_iff (𝟙 X) f F x hx).mp hbase).2

/-- Let `f` be of finite presentation and `F` a finitely presented module that is flat over `S` at
`x`.  If the restriction of `F` to the fibre of `f` through `x` is flat at `x`, then `F` is free of
finite rank on a neighbourhood of `x`. -/
@[stacks 080Q]
theorem exists_iso_free_over_of_flat_over_at_of_flat_fiber_stalk {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : AlgebraicGeometry.FinitePresentation f) (F : X.Modules) [F.IsFinitePresentation]
    (x : X)
    (hflat : AlgebraicGeometry.IsFlatOverAt (Scheme.Hom.toLRSHom f).toShHom F x)
    (hfiber :
      letI := DCAG.SheafOfModules.stalkModule
        ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x)
      Module.Flat (ToType ((f.fiber (f x)).presheaf.stalk (f.asFiber x)))
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
          ((Scheme.Modules.pullback (f.fiberι (f x))).obj F).val.presheaf (f.asFiber x)))) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ,
      Nonempty (F.over U ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
  have hfp : _root_.SheafOfModules.IsFinitePresentation.{u, u, u} F := ‹_›
  have : LocallyOfFinitePresentation f := hf.locallyOfFinitePresentation
  let : Module (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) :=
    DCAG.SheafOfModules.stalkModule F x
  have : _root_.SheafOfModules.IsFiniteType.{u, u, u} F :=
    _root_.SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  have hfin : Module.Finite (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) :=
    _root_.SheafOfModules.finite_stalk X.sheaf F x
  have : IsLocalRing (ToType (X.presheaf.stalk x)) := X.isLocalRing x
  have hfree : Module.Free (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) := by
    by_cases hzero : Subsingleton
        (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x))
    · exact Module.Free.of_subsingleton _ _
    · have := not_subsingleton_iff_nontrivial.mp hzero
      have hx := exists_ne
        (0 : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x))
      have : Module.Flat (ToType (X.presheaf.stalk x))
          (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf x)) :=
        flat_stalk_of_isFlatOverAt_of_flat_fiber_stalk f F x hx hflat hfiber
      exact Module.free_of_flat_of_isLocalRing
  obtain ⟨n, hn⟩ :=
    AlgebraicGeometry.SheafOfModules.nonempty_stalk_linearEquiv_finsupp F x hfree hfin
  obtain ⟨U, hxU, hiso⟩ :=
    DCAG.SheafOfModules.exists_iso_free_over_of_stalk_iso_free F hfp x n hn
  exact ⟨U, hxU, n, hiso⟩

end AlgebraicGeometry.Scheme.Modules

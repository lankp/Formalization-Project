/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CartesianOfGlobalPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.Finite
public import Preliminaries.ModulesOnSites.Presheaf.CartesianRestriction
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite

/-!
# Sheaves of modules with a global presentation are cartesian

A presheaf of modules is cartesian if its restriction maps become isomorphisms after base change.
The structure sheaf is cartesian, and so is every colimit of cartesian presheaves. On a site on
which cartesian presheaves are sheaves, a sheaf of modules with a global presentation is therefore
cartesian.

## Main results

* `DCAG.PresheafOfModules.isIso_restrictionBaseChange_sheafColimit`: a colimit of cartesian sheaves
  of modules is cartesian.
* `DCAG.PresheafOfModules.isIso_restrictionBaseChange_of_hasGlobalPresentation`: a sheaf of modules
  with a global presentation is cartesian.
* `DCAG.SheafOfModules.exists_finite_globalPresentation_cover`: on a site with finite coverings
  every object has a finite covering on which a given quasi-coherent sheaf has global presentations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m t w

namespace DCAG.SheafOfModules

/-- A sheaf of modules in the universe of global presentations is isomorphic to its lift to that
universe. -/
noncomputable def uliftForPresentationIsoSelf
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{r}} (M : SheafOfModules.{max u v r m} R) :
    M ≅ SheafOfModules.uliftForPresentation.{u, v, r, max u v r m, max u v r} M :=
  (SheafOfModules.fullyFaithfulForget R).preimageIso
    (PresheafOfModules.isoMk
      (fun X ↦ (ULift.moduleEquiv.symm : M.val.obj X ≃ₗ[R.obj.obj X]
        ULift.{max u v r} (M.val.obj X)).toModuleIso)
      (by intro X Y f; ext x; rfl))

end DCAG.SheafOfModules

namespace DCAG.PresheafOfModules

/-- If cartesian presheaves of modules are sheaves, a colimit of cartesian sheaves is cartesian. -/
theorem isIso_restrictionBaseChange_sheafColimit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Cᵒᵖ ⥤ CommRingCat.{r})
    (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
    (hSheaf : ∀ M : PresheafOfModules.{max r m} (R ⋙ forget₂ CommRingCat RingCat),
      (∀ {X Y} (f : X ⟶ Y), IsIso (restrictionBaseChange M f)) →
        Presheaf.IsSheaf J M.presheaf)
    {D : Type t} [Category.{w} D]
    [HasColimitsOfShape D AddCommGrpCat.{max r m}]
    (K : D ⥤ SheafOfModules.{max r m} ⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩)
    (c : Cocone K) (hc : IsColimit c)
    (hK : ∀ i {X Y} (f : X ⟶ Y),
      IsIso (restrictionBaseChange (K.obj i).val f))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    IsIso (restrictionBaseChange c.pt.val f) := by
  let S : Sheaf J RingCat.{r} := ⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩
  let H := SheafOfModules.forget.{max r m} S
  let _ : H.Full := (SheafOfModules.fullyFaithfulForget S).full
  let _ : H.Faithful := (SheafOfModules.fullyFaithfulForget S).faithful
  let N : SheafOfModules.{max r m} S := ⟨colimit (K ⋙ H), hSheaf _ fun g ↦
    isIso_restrictionBaseChange_colimit.{u, v, r, m, t, w} R (K ⋙ H) _ (colimit.isColimit _) g
      (fun i ↦ hK i g)⟩
  let _ : CreatesColimit K H := createsColimitOfFullyFaithfulOfIso N (Iso.refl _)
  exact isIso_restrictionBaseChange_colimit.{u, v, r, m, t, w} R (K ⋙ H) _
    (isColimitOfPreserves H hc) f (fun i ↦ hK i f)

/-- If cartesian presheaves of modules are sheaves, a sheaf with a global presentation is
cartesian. -/
theorem isIso_restrictionBaseChange_of_hasGlobalPresentation
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Cᵒᵖ ⥤ CommRingCat.{r})
    (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
    (hSheaf : ∀ M : PresheafOfModules.{max u v r m} (R ⋙ forget₂ CommRingCat RingCat),
      (∀ {X Y} (f : X ⟶ Y), IsIso (restrictionBaseChange.{u, v, r, max u v r m} M f)) →
        Presheaf.IsSheaf J M.presheaf)
    (M : SheafOfModules.{max u v r m} ⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩)
    (hM : M.HasGlobalPresentation) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    IsIso (restrictionBaseChange.{u, v, r, max u v r m} M.val f) := by
  obtain ⟨I, K, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hc⟩⟩ := hM
  have hfree {I : Type (max u v r m)}
      {N : SheafOfModules.{max u v r m} ⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩}
      {ι : ∀ _ : I, SheafOfModules.uliftForPresentation.{u, v, r, r, max u v r m}
        (SheafOfModules.unit ⟨R ⋙ forget₂ CommRingCat RingCat, hR⟩) ⟶ N}
      (hN : IsColimit (Cofan.mk N ι)) {X Y : Cᵒᵖ} (f : X ⟶ Y) :
      IsIso (restrictionBaseChange.{u, v, r, max u v r m} N.val f) :=
    isIso_restrictionBaseChange_sheafColimit.{u, v, r, max u v r m} R hR hSheaf _ _ hN
      (fun _ {_ _} g ↦ isIso_restrictionBaseChange_largeUnit R g) f
  have hL : IsIso (restrictionBaseChange.{u, v, r, max u v r m}
      (SheafOfModules.uliftForPresentation.{u, v, r, max u v r m, max u v r} M).val f) :=
    isIso_restrictionBaseChange_sheafColimit.{u, v, r, max u v r m} R hR hSheaf _ _ hc
      (by rintro ⟨⟩ X Y g; exacts [hfree hQ g, hfree hP g]) f
  exact @isIso_restrictionBaseChange_of_iso.{u, v, r, max u v r m} C _ R _ _
    ((SheafOfModules.forget _).mapIso
      (DCAG.SheafOfModules.uliftForPresentationIsoSelf.{u, v, r, m} M).symm) X Y f hL

end DCAG.PresheafOfModules

namespace DCAG.Sites

/-- In a topology generated by finite coverings every covering sieve contains a finite covering. -/
theorem exists_finite_cover_of_mem_generated
    {C : Type u} [Category.{v} C] [HasPullbacks C]
    (P : Precoverage C)
    (hP : ∀ {U : C} (R : Presieve U), R ∈ P U → R.uncurry.Finite)
    {U : C} (S : Sieve U) (hS : S ∈ P.toGrothendieck U) :
    ∃ (I : Type (max u v)) (_ : Finite I) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ P.toGrothendieck U ∧ ∀ i, S (f i) := by
  let J := P.toGrothendieck
  let K : Pretopology C := Pretopology.finite C ⊓ J.toPretopology
  have hle : J ≤ K.toGrothendieck := Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    fun _ R hR ↦ ⟨R, ⟨hP R hR, Precoverage.generate_mem_toGrothendieck hR⟩, Sieve.le_generate R⟩
  obtain ⟨R, hR, hRS⟩ := (Pretopology.mem_toGrothendieck K U S).mp (hle U hS)
  refine ⟨R.uncurry, hR.1.to_subtype, R.preZeroHypercover.X, R.preZeroHypercover.f, ?_,
    fun i ↦ hRS _ _ i.2⟩
  change Sieve.generate R.preZeroHypercover.presieve₀ ∈ J U
  exact R.presieve₀_preZeroHypercover.symm ▸ hR.2

end DCAG.Sites

namespace DCAG.SheafOfModules

/-- On a site with finite coverings, every object `U` has a finite covering on whose members a given
quasi-coherent sheaf of modules has global presentations. -/
theorem exists_finite_globalPresentation_cover
    {C : Type u} [Category.{v} C] [HasPullbacks C]
    (P : Precoverage C)
    (hP : ∀ {U : C} (R : Presieve U), R ∈ P U → R.uncurry.Finite)
    {R : Sheaf P.toGrothendieck RingCat.{r}}
    (M : SheafOfModules.{max u v r m} R) (hM : M.IsQuasicoherentOnSite) (U : C) :
    ∃ (I : Type (max u v)) (_ : Finite I) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ P.toGrothendieck U ∧ ∀ i, (M.over (V i)).HasGlobalPresentation := by
  obtain ⟨I, V, f, hcover, hpres⟩ := hM.locally_hasGlobalPresentation U
  obtain ⟨K, hK, W, g, hcov, hg⟩ := DCAG.Sites.exists_finite_cover_of_mem_generated
    P hP (Sieve.ofArrows V f) hcover
  refine ⟨K, hK, W, g, hcov, fun k ↦ ?_⟩
  obtain ⟨Z, a, b, ⟨i⟩, hab⟩ := hg k
  exact hasGlobalPresentation_overMap.{u, v, r, max u v r m} M a (hpres i)

end DCAG.SheafOfModules

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentTFAE/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness

/-!
# Finiteness conditions for modules on a scheme

## Main definitions

* `DCAG.AlgebraicGeometry.CoherentTFAE.IsFiniteTildeOn`: on an affine open `U`, the module `F` is
  the sheaf associated with a finite `Γ(X, U)`-module.

## Main results

For a module on a scheme, the implications between the five conditions of Stacks 01XZ that hold
without a Noetherian hypothesis:

* `DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent`,
  `DCAG.AlgebraicGeometry.CoherentTFAE.isFinitePresentation_of_isCoherent'`: a coherent module is
  quasi-coherent, of finite type and of finite presentation.
* `DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation`: a
  module of finite presentation is quasi-coherent and of finite type.
* `AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn`: a module
  that is associated with a finite module on every member of an affine open covering is
  quasi-coherent and of finite type.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01BW](https://stacks.math.columbia.edu/tag/01BW)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentTFAE

variable {X : Scheme.{u}}

/-! ### Finiteness and open subschemes -/

/-- The restriction of a module of finite presentation along an open immersion is of finite
presentation. -/
theorem isFinitePresentation_restrict {Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) [M.IsFinitePresentation] : (M.restrict f).IsFinitePresentation :=
  have h : ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
    @DCAG.SheafOfModules.modulePullback_isFinitePresentation _ _ f.toLRSHom.toShHom M
      ‹M.IsFinitePresentation›
  (SheafOfModules.isFinitePresentation.{u, u, u} _).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app M).symm h

/-- The module over the slice site at `U` of a module of finite type on the open subscheme `U` is of
finite type. -/
theorem isFiniteType_overEquiv_inverse (U : X.Opens) (M : U.toScheme.Modules)
    [h : M.IsFiniteType] : ((Scheme.Modules.overEquiv U).inverse.obj M).IsFiniteType :=
  @DCAG.SheafOfModules.isFiniteType_pushforward _ _ _ _ _ _ _ _ _ _ _ _ _ _
    U.overEquivalence.functor _ _ _ _ (U.sheafRestrictSheafEquivOver.app X.ringCatSheaf).inv
    (Iso.isIso_inv _) (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf) _ h

/-- The module on the open subscheme `U` of a module of finite type over the slice site at `U` is of
finite type. -/
theorem isFiniteType_overEquiv_functor (U : X.Opens)
    (N : SheafOfModules.{u} (X.ringCatSheaf.over U)) [h : N.IsFiniteType] :
    ((Scheme.Modules.overEquiv U).functor.obj N).IsFiniteType :=
  @DCAG.SheafOfModules.isFiniteType_pushforward _ _ _ _ _ _ _ _ _ _ _ _ _ _
    U.overEquivalence.inverse _ _ _ _ (U.overPullbackSheafEquivOver.app X.ringCatSheaf).inv
    (Iso.isIso_inv _) (Iso.refl _) _ h

/-! ### Modules associated with finite modules -/

/-- On the affine open `U`, the module `F` is the sheaf associated with a finite `Γ(X, U)`-module,
under the isomorphism `U ≅ Spec Γ(X, U)`. -/
def IsFiniteTildeOn (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U) : Prop :=
  ∃ M : ModuleCat.{u} (CommRingCat.of Γ(X, U)),
    Module.Finite Γ(X, U) M ∧
      Nonempty (F.restrict U.ι ≅ (Scheme.Modules.pullback hU.isoSpec.hom).obj (tilde M))

/-- A quasi-coherent module with finite module of sections over an affine open `U` is associated
with a finite module on `U`. -/
theorem isFiniteTildeOn_of_finite_specModule (F : X.Modules) (U : X.Opens)
    (hU : IsAffineOpen U) [F.IsQuasicoherent]
    (h : Module.Finite Γ(X, U) (specModule F hU)) : IsFiniteTildeOn F U hU :=
  ⟨specModule F hU, h, ⟨restrictIsoSpecTilde F hU⟩⟩

/-! ### Coherent and finitely presented modules -/

/-- A coherent module is quasi-coherent and of finite type. -/
theorem isQuasicoherent_isFiniteType_of_isCoherent (F : X.Modules) [F.IsCoherent] :
    F.IsQuasicoherent ∧ F.IsFiniteType :=
  ⟨SheafOfModules.isQuasicoherent_of_isCoherent F, _root_.SheafOfModules.IsCoherent.isFiniteType⟩

/-- A coherent module is of finite presentation. -/
theorem isFinitePresentation_of_isCoherent' (F : X.Modules) [F.IsCoherent] :
    F.IsFinitePresentation :=
  SheafOfModules.isFinitePresentation_of_isCoherent F

/-- A module of finite presentation is quasi-coherent and of finite type. -/
theorem isQuasicoherent_isFiniteType_of_isFinitePresentation (F : X.Modules)
    (h : F.IsFinitePresentation) : F.IsQuasicoherent ∧ F.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := h.exists_quasicoherentData
  have hfp : σ.IsFinitePresentation := hσ
  have h1 : F.IsQuasicoherent := by constructor; exact ⟨σ⟩
  have hd : σ.localGeneratorsData.IsFiniteType := by
    constructor
    intro i
    exact (hfp.isFinite_presentation i).isFiniteType_generators
  have h2 : F.IsFiniteType := by
    constructor
    exact ⟨σ.localGeneratorsData, hd⟩
  exact ⟨h1, h2⟩

/-- A module that is associated with a finite module on every affine open is so on the members of an
affine open covering. -/
theorem exists_affineOpenCover_isFiniteTildeOn (F : X.Modules)
    (h : ∀ (U : X.Opens) (hU : IsAffineOpen U), IsFiniteTildeOn F U hU) :
    ∃ (ι : Type u) (U : ι → X.Opens),
      IsOpenCover U ∧ ∀ i, ∃ hU : IsAffineOpen (U i), IsFiniteTildeOn F (U i) hU :=
  ⟨X.affineOpens, fun V => (V : X.Opens), IsOpenCover.mk (iSup_affineOpens_eq_top X),
    fun V => ⟨V.2, h _ V.2⟩⟩

/-! ### Affine open coverings -/

section Cover

variable {R : CommRingCat.{u}}

/-- The sheaf associated with a finite module is generated by finitely many global sections. -/
theorem exists_finite_generatingSections_tilde (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ σ : (tilde M).GeneratingSections, Finite σ.I := by
  obtain ⟨s, hsfin, hs⟩ := Submodule.fg_def.mp (Module.finite_def.mp ‹Module.Finite R ↥M›)
  have hfin : Finite ↥s := hsfin
  have hspan : Submodule.span R (Set.range ((↑) : ↥s → M)) = ⊤ := by rwa [Subtype.range_coe]
  exact ⟨tildeGeneratingSections M ((↑) : ↥s → M) hspan, hfin⟩

/-- A presentation of the inverse image of `M^~` along an open immersion into `Spec R`. -/
noncomputable def presentationPullbackTilde {Y : Scheme.{u}} (f : Y ⟶ Spec R)
    [IsOpenImmersion f] (M : ModuleCat.{u} R) :
    ((Scheme.Modules.pullback f).obj (tilde M)).Presentation :=
  AffinePushforward.presentationOfIso
    ((Scheme.Modules.restrictFunctorIsoPullback f).app (tilde M))
    (Scheme.Modules.presentationRestrict f
      (presentationTilde.{u} M Set.univ (by simp) _ (Submodule.span_eq _)))

/-- The generating sections of the inverse image of `M^~` along an open immersion into `Spec R`
given by generating sections of `M^~`. -/
noncomputable def generatingSectionsPullbackTilde {Y : Scheme.{u}} (f : Y ⟶ Spec R)
    [IsOpenImmersion f] (M : ModuleCat.{u} R) (σ : (tilde M).GeneratingSections) :
    ((Scheme.Modules.pullback f).obj (tilde M)).GeneratingSections :=
  GeneratingSections.equivOfIso ((Scheme.Modules.restrictFunctorIsoPullback f).app (tilde M))
    (generatingSectionsRestrict f σ)

/-- The index type of `generatingSectionsPullbackTilde f M σ` is that of `σ`. -/
@[simp]
theorem generatingSectionsPullbackTilde_I {Y : Scheme.{u}} (f : Y ⟶ Spec R)
    [IsOpenImmersion f] (M : ModuleCat.{u} R) (σ : (tilde M).GeneratingSections) :
    (generatingSectionsPullbackTilde f M σ).I = σ.I :=
  rfl

end Cover

/-- A module that is associated with a finite module on every member of an affine open covering is
quasi-coherent. -/
theorem isQuasicoherent_of_cover_isFiniteTildeOn (F : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, IsFiniteTildeOn F (U i) (hU i)) : F.IsQuasicoherent := by
  have hP : ∀ i, Nonempty (F.restrict (U i).ι).Presentation := by
    intro i
    obtain ⟨M, -, ⟨e⟩⟩ := h i
    exact ⟨AffinePushforward.presentationOfIso e.symm
      (presentationPullbackTilde (hU i).isoSpec.hom M)⟩
  exact AffinePushforward.isQuasicoherent_of_presentations F U hcov (fun i => (hP i).some)

/-- A module that is associated with a finite module on every member of an affine open covering is
of finite type. -/
theorem isFiniteType_of_cover_isFiniteTildeOn (F : X.Modules) {ι : Type u} (U : ι → X.Opens)
    (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, IsFiniteTildeOn F (U i) (hU i)) : F.IsFiniteType := by
  choose M hMfin he using h
  have e : ∀ i, F.restrict (U i).ι ≅
      (Scheme.Modules.pullback (hU i).isoSpec.hom).obj (tilde (M i)) := fun i => (he i).some
  have hσ : ∀ i, ∃ σ : (F.restrict (U i).ι).GeneratingSections, Finite σ.I := by
    intro i
    obtain ⟨τ, hτ⟩ := @exists_finite_generatingSections_tilde _ (M i) (hMfin i)
    exact ⟨GeneratingSections.equivOfIso (e i).symm
      (generatingSectionsPullbackTilde (hU i).isoSpec.hom (M i) τ), hτ⟩
  choose σ hσfin using hσ
  exact isFiniteType_of_restrict_generatingSections F U hcov σ hσfin

/-- A module that is associated with a finite module on every member of an affine open covering is
quasi-coherent and of finite type. -/
theorem isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn (F : X.Modules)
    (h : ∃ (ι : Type u) (U : ι → X.Opens),
      IsOpenCover U ∧ ∀ i, ∃ hU : IsAffineOpen (U i), IsFiniteTildeOn F (U i) hU) :
    F.IsQuasicoherent ∧ F.IsFiniteType := by
  obtain ⟨ι, U, hcov, hi⟩ := h
  choose hU hV using hi
  exact ⟨isQuasicoherent_of_cover_isFiniteTildeOn F U hcov hU hV,
    isFiniteType_of_cover_isFiniteTildeOn F U hcov hU hV⟩

/-- The global sections of a quasi-coherent module of finite type on `Spec A` form a finite module.
-/
theorem finite_moduleSpecΓ {A : CommRingCat.{u}} (N : (Spec A).Modules) [N.IsQuasicoherent]
    [N.IsFiniteType] : Module.Finite A (moduleSpecΓFunctor.obj N) :=
  have : IsIso N.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ N).mp ‹_›
  have h : (tilde (moduleSpecΓFunctor.obj N)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (asIso N.fromTildeΓ).symm
  (tilde_isFiniteType_iff _).mp h

end DCAG.AlgebraicGeometry.CoherentTFAE

end

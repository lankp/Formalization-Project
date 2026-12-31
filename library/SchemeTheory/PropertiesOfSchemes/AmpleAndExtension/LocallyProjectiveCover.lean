/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/AmpleAndExtension/LocallyProjectiveCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveLocal
public import Preliminaries.CommutativeAlgebra.MittagLeffler.TensorProductPi
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.PropertiesOfSchemes.LocallyProjective
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.Affine.StandardRefinement

/-!
# Locally projective modules and affine covers


## Main results

* `AlgebraicGeometry.isLocallyProjective_iff_exists_affineOpen_cover`: a quasi-coherent module is
  locally projective if and only if its sections over the members of some affine open cover are
  projective.

## References

* [Stacks Project, Tag 05JQ](https://stacks.math.columbia.edu/tag/05JQ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry

/-- A module is projective if its localizations at finitely many elements that generate the unit
ideal are. -/
private lemma projective_of_projective_localizations {R : Type*} [CommRing R] {n : ℕ}
    (f : Fin n → R) (hf : Ideal.span (Set.range f) = ⊤) (M : Type*) [AddCommGroup M] [Module R M]
    (h : ∀ i, Module.Projective (Localization.Away (f i)) (LocalizedModule.Away (f i) M)) :
    Module.Projective R M :=
  Module.projective_of_localizationAway_span f hf M fun i ↦
    .of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers (f i)) M)

/-- If the sections of a quasi-coherent module over an affine open are projective, then so are those
over the basic open of a function. -/
private lemma projective_sections_basicOpen {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U))
    (hM : Module.Projective Γ(X, U) Γ(M, U)) :
    Module.Projective Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) := by
  let : IsLocalization.Away f Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  let : Module Γ(X, U) Γ(M, X.basicOpen f) :=
    Module.compHom Γ(M, X.basicOpen f)
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
  let : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f) Γ(M, X.basicOpen f) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let q := Scheme.Modules.restrictionLinearMap M
    (homOfLE (X.basicOpen_le f))
  let : IsLocalizedModule (Submonoid.powers f) q :=
    isLocalizedModule_restriction_basicOpen_of_qcqs M hU.isCompact
      hU.isQuasiSeparated f
  exact Module.projective_of_isLocalizedModule (Submonoid.powers f) q

/-- Projectivity is invariant under semilinear isomorphisms. -/
private lemma projective_iff_of_ringEquiv {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (e : R ≃+* S) (g : M ≃+ N)
    (h : ∀ (r : R) (x : M), g (r • x) = e r • g x) :
    Module.Projective R M ↔ Module.Projective S N := by
  let : RingHomInvPair e.toRingHom e.symm.toRingHom := ⟨by ext x; simp, by ext x; simp⟩
  let : RingHomInvPair e.symm.toRingHom e.toRingHom := ⟨by ext x; simp, by ext x; simp⟩
  let q : M ≃ₛₗ[e.toRingHom] N := { g with map_smul' := h }
  exact ⟨fun _ ↦ Module.Projective.of_equiv q, fun _ ↦ Module.Projective.of_equiv q.symm⟩

/-- If the sections of a quasi-coherent module over the basic open of `f` are projective, then so is
the localization at `f` of the sections over the affine open. -/
private lemma projective_localizedModule_of_projective_sections {X : Scheme.{u}}
    (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (f : Γ(X, U)) (hW :
      Module.Projective Γ(X, X.basicOpen f) Γ(M, X.basicOpen f)) :
    Module.Projective (Localization.Away f) (LocalizedModule.Away f Γ(M, U)) := by
  let R := Γ(X, U)
  let N := Γ(M, U)
  let W := X.basicOpen f
  let B := Γ(X, W)
  let P := Γ(M, W)
  let : IsLocalization.Away f B := hU.isLocalization_basicOpen f
  let : Module R P := Module.compHom P (algebraMap R B)
  let e : Localization.Away f ≃ₐ[R] B :=
    IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) B
  let : Algebra (Localization.Away f) B := e.toAlgHom.toAlgebra
  let : Module (Localization.Away f) P := Module.compHom P (algebraMap _ B)
  let : IsScalarTower R (Localization.Away f) P :=
    IsScalarTower.of_algebraMap_smul fun r m ↦ by
      change e (algebraMap R (Localization.Away f) r) • m = algebraMap R B r • m
      rw [e.commutes r]
  let q : N →ₗ[R] P := Scheme.Modules.restrictionLinearMap M
    (homOfLE (X.basicOpen_le f))
  let : IsLocalizedModule.Away f q :=
    isLocalizedModule_restriction_basicOpen_of_qcqs M hU.isCompact
      hU.isQuasiSeparated f
  have hbase : IsBaseChange (Localization.Away f) q :=
    IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f) q
  let eM : LocalizedModule.Away f N ≃ₗ[Localization.Away f] P :=
    (LocalizedModule.equivTensorProduct (Submonoid.powers f) N).trans hbase.equiv
  have hP : Module.Projective (Localization.Away f) P := by
    refine (projective_iff_of_ringEquiv e.symm.toRingEquiv (AddEquiv.refl P) fun b x ↦ ?_).1 hW
    change b • x = e (e.symm b) • x
    simp
  exact Module.Projective.of_equiv' eM.symm

/-- A quasi-coherent module is locally projective if and only if its sections over the members of
some affine open cover are projective. -/
@[stacks 05JQ "affine open cover characterization", sga "3 VIB 11.9.1" "(i) <=> (ii)"]
theorem isLocallyProjective_iff_exists_affineOpen_cover {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] :
    Scheme.Modules.IsLocallyProjective M ↔
      ∃ (ι : Type u) (U : ι → X.Opens),
        IsOpenCover U ∧
          (∀ i, IsAffineOpen (U i)) ∧
          ∀ i, Module.Projective Γ(X, U i) Γ(M, U i) := by
  classical
  refine ⟨fun h ↦ ⟨X.affineOpens, fun U ↦ U.1, IsOpenCover.mk (iSup_affineOpens_eq_top X),
    fun U ↦ U.2, fun U ↦ h U.1 U.2⟩, ?_⟩
  rintro ⟨ι, U, hcover, hUaff, hUproj⟩ V hV
  have htop : ⨆ i, U i = ⊤ := hcover
  obtain ⟨n, f, a, g, hstandard, hcoverV, heq⟩ :=
    Scheme.exists_isStandardOpenCover_basicOpen_eq_of_iSup_eq_top
      X U hUaff htop V hV
  have hspan : Ideal.span (Set.range f) = (⊤ : Ideal Γ(X, V)) := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp
    simpa [PrimeSpectrum.IsStandardOpenCoverOfSpectrum,
      PrimeSpectrum.IsStandardOpenCover, PrimeSpectrum.basicOpen_one] using hstandard
  have hloc (j : Fin n) :
      Module.Projective (Localization.Away (f j))
        (LocalizedModule.Away (f j) Γ(M, V)) := by
    apply projective_localizedModule_of_projective_sections M hV
    rw [heq j]
    exact projective_sections_basicOpen M (hUaff (a j)) (g j) (hUproj (a j))
  exact projective_of_projective_localizations f hspan Γ(M, V) hloc

end AlgebraicGeometry

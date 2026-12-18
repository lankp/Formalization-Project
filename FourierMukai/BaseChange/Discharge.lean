/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.BaseChange.Cube
import FourierMukaiSpaces
import FourierMukai.AlgebraicSpace.DqcFunctors
import
    StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
import StacksFrontier.AlgebraicGeometry.Spaces.IdentityMorphismProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.CohomologyBaseChangeIso
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ProperFlatSingleDegreeRankLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso
import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependenceComp
import StacksFrontier.AlgebraicGeometry.Stacks.QuasiSeparatedDiagonal

/-!
# GL26 Lemmas 6.11 and 10.1 over algebraic spaces

The base change and projection formula statements of AxiomMath (Stacks 0D6D:
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`; 0A1K, 08IR:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`; 08IN:
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`) are used by name.

Consequences:

* **GL26 Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`) over algebraic spaces:
  `isIso_beta_app_of_isFlat`, and `isIso_beta_app_of_qcqs` as stated.  The flat base change it
  needs for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T` (Stacks 08IR for a flat *pulled* morphism `f'₂`, the
  hypothesis `h` of `Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc`) is
  `flatBaseChangeLeftQc_of_isFlat`, from AxiomMath's
  `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (08IR) and the Tor-independence of a
  square with a flat side (`torIndependent_of_isFlat_left`, `TorIndependent.symm`), which are
  outside the `FourierMukaiSpaces` import list (`flatBaseChangePulled`).

GL26 Lemma 6.11 is `Spaces.BaseChange.isIso_alpha_app_of_isFlat` (`Cube.lean`).
Setup 2.20 (`setup:fm_cube_pullback`) is `IsFMCubeSetup`; the statements of Lemmas 6.11 and 10.1
are those of `FourierMukai/BaseChange/Cube.lean`.  The instance context is that of
`FourierMukai/BaseChange/ComparisonMaps.lean`.

## Main results

* `flatBaseChangePulled`: Stacks 08IR, flat base change with the pulled morphism flat.
* `flatBaseChangeLeftQc_of_isFlat`: Flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`.
* `IsFMCubeSetup`: Setup 2.20 (`setup:fm_cube_pullback`).
* `isIso_beta_app_of_isFlat`: `β^K` is invertible on `D_qc` for `f'₂` flat.
* `isIso_beta_app_of_qcqs`: `β^K` is invertible on `D_qc` (the general form of GL26 Lemma 10.1).
* `isIso_beta_app_of_isFlat_nonVacuity`: Non-vacuity of
  `isIso_beta_app_of_isFlat`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  RelativeFM.FMCube

namespace RelativeFM.SpacesVerified

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open RelativeFM.Spaces.BaseChange

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 08IR, flat base change with the pulled morphism flat**, proved: for a cartesian
square `g' ≫ f = f' ≫ g` with `f` quasi-compact and quasi-separated and `g` flat, the base change
map `Lg^* Rf_* E ⟶ Rf'_* Lg'^* E` is invertible for `E ∈ D_qc(X)`.  The statement is that of
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` with the flatness moved
from `f` to `g`.  AxiomMath: `isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent` (08IR), with
the square Tor-independent by `torIndependent_of_isFlat_left` (for `g`) and `TorIndependent.symm`.
-/
theorem flatBaseChangePulled {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgfl : IsFlat B S hS g.hom) (E : Spaces.D B S hS X) (hE : Spaces.Dqc X E) :
    IsIso (Stacks.CategoryTheory.BaseChange.map (Spaces.pullPushAdj f) (Spaces.pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ Spaces.pull f) sq.w))
      E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS (sq := sq) (hfqc := hfqc)
    (hfqs := hfqs) (hTor := (torIndependent_of_isFlat_left g f hgfl).symm) (E := E) (hE := hE)

variable {B S hS}

/-- **Flat base change on `D_qc` for the face `Y₁₂T = Y₁₂ ×_{Y₁} Y₁T`**, proved: if
`f'₂ : Y₁₂ ⟶ Y₁` is flat and `t₁ : Y₁T ⟶ Y₁` is quasi-compact and quasi-separated, then
`θ₁ : L(f'₂)^* R(t₁)_* E ⟶ R t'_* L(g'₂)^* E` is invertible for every `E ∈ D_qc(Y₁T)`
(`flatBaseChangePulled` with `theta_app_eq_baseChangeMap`).  This is the hypothesis `h` of
`Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc`. -/
theorem flatBaseChangeLeftQc_of_isFlat (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (hqc : IsQuasiCompact B S hS C.t₁.hom)
    (hqs : IsQuasiSeparated B S hS C.t₁.hom) :
    ∀ E : Spaces.D B S hS C.Y₁T, Spaces.Dqc C.Y₁T E →
      IsIso (((tensorPullPushData B S hS).theta C.sq₁).app E) := fun E hE =>
  (congrArg IsIso (theta_app_eq_baseChangeMap C.sq₁ C.isPullback₁.flip.w
    E)).mpr (flatBaseChangePulled B S hS C.isPullback₁.flip hqc hqs hfl E hE)

/-- **Setup 2.20** (`setup:fm_cube_pullback`) for algebraic spaces: a cube `C` of fibre products
of algebraic spaces (`FMCube`, the diagram `diag:fm_cube_pullback`) in which `t : T ⟶ S` is a
morphism of Noetherian algebraic spaces and `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` are proper and flat.
The results stated in this setup take the properties of the cube that their proofs use (for
instance `Spaces.BaseChange.isIso_alpha_app_of_isFlat`: `f'₁` flat, quasi-compact and
quasi-separated), which follow from these by base change. -/
@[paper GL26 "setup:fm_cube_pullback"]
structure IsFMCubeSetup (hZ : B.Contains (⊤_ Scheme.{u})) (C : FMCube (AlgebraicSpaces B S hS)) :
    Prop where
  /-- `T` is Noetherian. -/
  isNoetherianSpace_T : Spaces.Statements.IsNoetherianSpace hZ C.T
  /-- `S` is Noetherian. -/
  isNoetherianSpace_S₀ : Spaces.Statements.IsNoetherianSpace hZ C.S₀
  /-- `f₁` is proper. -/
  isProperHom_f₁ : Spaces.Statements.IsProperHom C.f₁
  /-- `f₁` is flat. -/
  isFlatHom_f₁ : Spaces.Statements.IsFlatHom C.f₁
  /-- `f₂` is proper. -/
  isProperHom_f₂ : Spaces.Statements.IsProperHom C.f₂
  /-- `f₂` is flat. -/
  isFlatHom_f₂ : Spaces.Statements.IsFlatHom C.f₂

/-- **`β^K` is invertible on `D_qc`** (the general form of GL26 Lemma 10.1), unconditional: in a
cube of algebraic spaces (`FMCube`) with `f'₂ : Y₁ ×_S Y₂ ⟶ Y₁` flat, `t₁ : Y₁ ×_S T ⟶ Y₁` and
`t' : Y₁ ×_S Y₂ ×_S T ⟶ Y₁ ×_S Y₂` quasi-compact and quasi-separated, for `K ∈ D_qc(Y₁ ×_S Y₂)`
the natural transformation
`β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` is invertible at every object of `D_qc(Y₁ ×_S T)`.
`Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc` with its hypothesis proved
(`flatBaseChangeLeftQc_of_isFlat`).
The functors are defined on the whole derived categories, so only `f'₂` flat and `t₁`, `t'`
quasi-compact and quasi-separated are needed. -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"
  "p₂, q₂, t₂ not assumed quasi-compact quasi-separated"]
theorem isIso_beta_app_of_isFlat (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (ht₁qc : IsQuasiCompact B S hS C.t₁.hom)
    (ht₁qs : IsQuasiSeparated B S hS C.t₁.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : Spaces.D B S hS C.Y₁₂}
    (hK : Spaces.Dqc C.Y₁₂ K) :
    ∀ E : Spaces.D B S hS C.Y₁T, Spaces.Dqc C.Y₁T E →
      IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc C
    (flatBaseChangeLeftQc_of_isFlat C hfl ht₁qc ht₁qs) hqc hqs hK

/-- **GL26 Lemma 10.1** (`lem:fm_cube_pullback_natural_isomorphism`), unconditional: let
`t : T ⟶ S`, `f₁ : Y₁ ⟶ S`, `f₂ : Y₂ ⟶ S` be morphisms of algebraic spaces and `C` the commutative
diagram obtained by base change along `t` (`FMCube`), with `p₁ = f'₂` flat and `p₂ = f'₁`,
`q₂ = g'₁`, `t₁`, `t₂`, `t'` quasi-compact and quasi-separated.  For `K ∈ D_qc(Y₁ ×_S Y₂)` there
is a natural isomorphism `β^K : Φ_K ∘ R(t₁)_* ⟶ R(t₂)_* ∘ Φ_{L(t')^*K}` on `D_qc`: `β^K` is
invertible at every object of `D_qc(Y₁ ×_S T)`.  The case of
`isIso_beta_app_of_isFlat`. -/
@[paper GL26 "lem:fm_cube_pullback_natural_isomorphism"]
theorem isIso_beta_app_of_qcqs (C : FMCube (AlgebraicSpaces B S hS))
    (hfl : IsFlat B S hS C.f'₂.hom) (_hp₂qc : IsQuasiCompact B S hS C.f'₁.hom)
    (_hp₂qs : IsQuasiSeparated B S hS C.f'₁.hom) (_hq₂qc : IsQuasiCompact B S hS C.g'₁.hom)
    (_hq₂qs : IsQuasiSeparated B S hS C.g'₁.hom) (ht₁qc : IsQuasiCompact B S hS C.t₁.hom)
    (ht₁qs : IsQuasiSeparated B S hS C.t₁.hom) (_ht₂qc : IsQuasiCompact B S hS C.t₂.hom)
    (_ht₂qs : IsQuasiSeparated B S hS C.t₂.hom) (hqc : IsQuasiCompact B S hS C.t'.hom)
    (hqs : IsQuasiSeparated B S hS C.t'.hom) {K : Spaces.D B S hS C.Y₁₂}
    (hK : Spaces.Dqc C.Y₁₂ K) :
    ∀ E : Spaces.D B S hS C.Y₁T, Spaces.Dqc C.Y₁T E →
      IsIso ((C.beta (tensorPullPushData B S hS) K).app E) :=
  isIso_beta_app_of_isFlat C hfl ht₁qc ht₁qs hqc hqs hK

/-- **Non-vacuity of `isIso_beta_app_of_isFlat`**: the identity cube on any algebraic
space, with a
zero kernel, satisfies all its hypotheses (identities are flat, quasi-compact and
quasi-separated: AxiomMath's `isFlat_id`, `isQuasiCompact_of_isIso`, `isQuasiSeparated_of_mono`). -/
theorem isIso_beta_app_of_isFlat_nonVacuity (X : AlgebraicSpaces B S hS) :
    IsFlat B S hS (constFMCube (AlgebraicSpaces B S hS) X).f'₂.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t₁.hom ∧
      IsQuasiCompact B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      IsQuasiSeparated B S hS (constFMCube (AlgebraicSpaces B S hS) X).t'.hom ∧
      Spaces.Dqc X (zeroObj X) :=
  ⟨isFlat_id B S hS X.2, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, isQuasiCompact_of_isIso B S hS (𝟙 X.1),
    isQuasiSeparated_of_mono B S hS (𝟙 X.1) inferInstance, Spaces.Dqc_of_isZero (isZero_zeroObj X)⟩

end RelativeFM.SpacesVerified

#print axioms RelativeFM.Spaces.BaseChange.isIso_alpha_app_of_isFlat
#print axioms RelativeFM.Spaces.BaseChange.isIso_beta_app_of_flatBaseChangeLeftQc
#print axioms RelativeFM.SpacesVerified.flatBaseChangePulled
#print axioms RelativeFM.SpacesVerified.flatBaseChangeLeftQc_of_isFlat
#print axioms RelativeFM.SpacesVerified.isIso_beta_app_of_isFlat
#print axioms RelativeFM.SpacesVerified.isIso_beta_app_of_qcqs
#print axioms RelativeFM.SpacesVerified.isIso_beta_app_of_isFlat_nonVacuity

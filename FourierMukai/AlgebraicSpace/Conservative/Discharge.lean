/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukaiSpaces
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.BaseChange.BoundedCoherent.NonVacuity
import FourierMukai.AlgebraicSpace.DqcFunctors
import FourierMukai.WeakApproximability.AlgebraicSpace.InputsDischarge
import FourierMukai.AlgebraicSpace.Supported.Discharge
import StacksFrontier.AlgebraicGeometry.Spaces.DescendingProperties.Separated
import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageSpecFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatExact
import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatReflection
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiAffineCanonicalFactorization
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardAffineConservative
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedVariants
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat

/-!
# Conservativity over algebraic spaces, unconditional: GL26 Lemmas 2.14, 2.15, 2.18, 3.2

Guisado Villalgordo–Lank (GL26).  The results of `FourierMukai/AlgebraicSpace/Conservative/` use
AxiomMath's theorems directly (in `AlgebraicGeometry.Space`:
`preservesFiniteLimits_modulePullback_of_isFlat_hom`, Stacks 05VQ, 03LU;
`supportOfSheaf_modulePullback_eq_of_isFlat`, 07TZ (3), 03MK; `isFlat_of_isSmooth`, 04TA;
`isZero_of_isZero_derivedModulePushforward_of_isAffineHom`, GL26 cites 0E4R).  Here are their
headline results with the remaining inputs proved:

* **Lemma 2.14** (`lem:faithfully_flat_is_conservative`):
  `isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional`,
  `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional`;
* **Lemma 2.15** (`lem:zero_object_via_covers`): `tfae_isZero_pull_unconditional`,
  `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional`;
* **Lemma 3.2** (`lem:quasi-affine_is_conservative`) **as stated in GL26**, for every
  quasi-affine morphism with `Y` quasi-compact quasi-separated and `X` quasi-separated:
  `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`.
  `FourierMukai/AlgebraicSpace/Conservative/QuasiAffine.lean` proves it only for a
  morphism given with a factorization; here the factorization is GL26's: the canonical
  factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` of Stacks 081X (AxiomMath's
  `toDirectImageSpec`, `directImageSpec`), whose first map is an open immersion by Stacks 086S
  (`isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec`) and quasi-compact by Stacks 03KS
  (`isQuasiCompact_of_comp_of_isQuasiSeparated`, the second map being affine, hence separated,
  `isSeparated_of_isAffineHom`, 03KK), and whose second map is affine.  `f` is quasi-compact and
  quasi-separated by Stacks 073B (`tag073B`, `tag073BTwo`).

Lemma 3.2: the quasi-compactness of `X` is not a hypothesis (recorded at
`RelativeFM.SpacesVerified.isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`); the statement
is otherwise GL26's.

Non-vacuity: `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity` (the identity of an affine
space, which is
quasi-compact and quasi-separated); for Lemmas 2.14 and 2.15,
`Spaces.Conservative.nonVacuity_faithfullyFlat`.

## Main results

* `isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`).
* `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional`: Lemma 2.15,
  last clause (`lem:zero_object_via_covers`).
* `tfae_isZero_pull_unconditional`: Lemma 2.15 (`lem:zero_object_via_covers`).
* `isZero_of_isZero_push_of_factorization_unconditional`: Lemma 3.2 for a given factorization.
* `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional`: Lemma 3.2
  (`lem:quasi-affine_is_conservative`).
* `isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity`: Non-vacuity of Lemma 3.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces ZeroObject

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Lemmas 2.14 and 2.15 -/

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`), unconditional: for `f : Y ⟶ X`
flat and surjective and `E ∈ D_qc(X)`, `Lf^*E ≅ 0` implies `E ≅ 0`
(`Spaces.Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective` with its inputs proved). -/
@[paper GL26 "lem:faithfully_flat_is_conservative" "zero-object form"]
theorem isZero_of_isZero_pull_of_isFlat_of_isSurjective_unconditional {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X)
    (hE : Spaces.Dqc X E) (h : IsZero ((pull f).obj E)) : IsZero E :=
  Conservative.isZero_of_isZero_pull_of_isFlat_of_isSurjective
    (supportEmpty B S hS) f hf hs E hE h

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`), as reflection of isomorphisms,
unconditional (`Spaces.Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective` with its
inputs proved). -/
@[paper GL26 "lem:faithfully_flat_is_conservative"]
theorem isIso_of_isIso_pull_map_of_isFlat_of_isSurjective_unconditional {X Y : AlgebraicSpaces B S
    hS} (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) {E F : D B S hS X}
    (φ : E ⟶ F) (hE : Spaces.Dqc X E) (hF : Spaces.Dqc X F) (h : IsIso ((pull f).map φ)) :
    IsIso φ :=
  Conservative.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective
    (supportEmpty B S hS) f hf hs φ hE hF h

/-- **Lemma 2.15, last clause** (`lem:zero_object_via_covers`), unconditional: for `f` flat and
surjective and `Hʲ(E)` quasi-coherent, `Hʲ(Lf^*E) ≅ 0` implies `Hʲ(E) ≅ 0`
(`Spaces.Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective` with its
inputs proved). -/
@[paper GL26 "lem:zero_object_via_covers" "(last claim)"]
theorem isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective_unconditional {X Y :
    AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : Statements.IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (j : ℤ)
    (hE : qcoh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E) :=
  Conservative.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective
    (supportEmpty B S hS) f hf hs E j hE h

/-- **Lemma 2.15** (`lem:zero_object_via_covers`), unconditional: for `E ∈ D_qc(X)`, `E ≅ 0`
iff `Lf^*E ≅ 0` for every flat `f`, iff for some smooth surjective `f`, iff for some flat
surjective `f` (`Spaces.Conservative.tfae_isZero_pull` with its inputs proved). -/
@[paper GL26 "lem:zero_object_via_covers" "(1)-(4)"]
theorem tfae_isZero_pull_unconditional {X : AlgebraicSpaces B S hS} (E : D B S hS X)
    (hE : Spaces.Dqc X E) :
    List.TFAE
      [IsZero E,
        ∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X), Statements.IsFlatHom f →
          IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsSmooth B S hS f.hom ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          Statements.IsFlatHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E)] :=
  Conservative.tfae_isZero_pull
    (supportEmpty B S hS) E hE

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2 for a given factorization**, unconditional: `f = j ≫ p` with `j` a quasi-compact
open immersion and `p` affine (`Spaces.Conservative.isZero_of_isZero_push_of_factorization` with its
inputs
proved). -/
theorem isZero_of_isZero_push_of_factorization_unconditional {Y P X : AlgebraicSpaces B S hS}
    (j : Y ⟶ P) (p : P ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    (hjqc : IsQuasiCompact B S hS j.hom) (hp : IsAffineHom B S hS p.hom) (E : D B S hS Y)
    (hE : Spaces.Dqc Y E) (h : IsZero ((push (j ≫ p)).obj E)) : IsZero E :=
  Conservative.isZero_of_isZero_push_of_factorization (openImmersionCounit B S hS)
    j p hj hjqc hp E hE h

/-- **Lemma 3.2** (`lem:quasi-affine_is_conservative`): let `f : Y ⟶ X` be a quasi-affine
morphism of algebraic spaces with `Y` quasi-compact quasi-separated and `X` quasi-separated.  Then
`Rf_*` is conservative on
`D_qc(Y)`: for `E ∈ D_qc(Y)`, `Rf_*E ≅ 0` implies `E ≅ 0`.

GL26's proof: the canonical factorization `Y ⟶ \underline{Spec}_X(f_*𝒪_Y) ⟶ X` (Stacks 081X),
whose first map is an open immersion (Stacks 086S) and quasi-compact (Stacks 03KS), and whose
second map is affine; then `isZero_of_isZero_push_of_factorization_unconditional`. -/
@[paper GL26 "lem:quasi-affine_is_conservative"]
theorem isZero_of_isZero_push_of_isQuasiAffineHom_unconditional (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : Statements.IsQuasiAffineHom f)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (E : D B S hS Y) (hE : Spaces.Dqc Y E)
    (h : IsZero ((push f).obj E)) : IsZero E := by
  have hfqc : IsQuasiCompact B S hS f.hom := tag073B B S hS hZ X.2 hXqs hYqc f.hom
  have hfqs : IsQuasiSeparated B S hS f.hom := tag073BTwo B S hS hZ Y.2 hYqs f.hom
  -- the canonical factorization of Stacks 081X
  let P := directImageSpec B S hS f hfqc hfqs
  let j : Y ⟶ P.obj.left := (toDirectImageSpec B S hS f hfqc hfqs).left
  have hw : j ≫ P.obj.hom = f := Over.w (toDirectImageSpec B S hS f hfqc hfqs)
  have hp : IsAffineHom B S hS P.obj.hom.hom := P.property
  -- Stacks 086S
  have hj : IsOpenImmersion B S hS j.hom :=
    (isQuasiAffineHom_iff_isOpenImmersion_toDirectImageSpec B S hS f hfqc hfqs).1 hf
  -- Stacks 03KS, the affine `p` being separated
  have hpqs : IsQuasiSeparated B S hS P.obj.hom.hom :=
    isQuasiSeparated_of_isSeparated B S hS
      (isSeparated_of_isAffineHom B S hS P.obj.hom.hom P.obj.left.2 X.2 hp)
  have hcomp : IsQuasiCompact B S hS (j.hom ≫ P.obj.hom.hom) := by
    change IsQuasiCompact B S hS (j ≫ P.obj.hom).hom
    rw [hw]
    exact hfqc
  have hjqc : IsQuasiCompact B S hS j.hom :=
    isQuasiCompact_of_comp_of_isQuasiSeparated B S hS j.hom P.obj.hom.hom Y.2 X.2 hcomp hpqs
  have h' : IsZero ((push (j ≫ P.obj.hom)).obj E) := by
    rw [hw]
    exact h
  exact isZero_of_isZero_push_of_factorization_unconditional j P.obj.hom hj hjqc hp E hE h'

/-! ### Non-vacuity -/

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.2**, unconditional: for an affine object `T₀` of the site, the
represented algebraic space is quasi-compact and quasi-separated, its identity is quasi-affine,
and `D_qc` contains `0`; so `isZero_of_isZero_push_of_isQuasiAffineHom_unconditional` applies to
`𝟙`. -/
theorem isZero_of_isZero_push_of_isQuasiAffineHom_nonVacuity (T₀ : BigFppfOver B S hS)
    (hT₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀)) :
    Statements.IsQuasiAffineHom (𝟙 (Supported.representedSpace T₀)) ∧
      IsQuasiCompactSpace B S hS (Supported.representedSpace T₀).1 ∧
      IsAbsolutelyQuasiSeparated B S hS (containsTerminal B) (Supported.representedSpace T₀).1 ∧
      Spaces.Dqc (Supported.representedSpace T₀) (0 : D B S hS (Supported.representedSpace T₀)) :=
  have h := Supported.nonVacuity_affine_univ (affineQuasiSeparatedYoneda B S hS)
    (containsTerminal B) T₀ hT₀
  ⟨Statements.isQuasiAffineHom_id _, h.1, h.2.1, Dqc_of_isZero (isZero_zero _)⟩

end RelativeFM.SpacesVerified

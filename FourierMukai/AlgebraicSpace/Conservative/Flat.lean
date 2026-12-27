/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulePullbackFaithfullyFlat
public import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
public import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
public import FourierMukai.Statements.Notions
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatExact
public import StacksFrontier.AlgebraicGeometry.Spaces.ModulePullbackFlatReflection
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeNormalization
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat
public import FourierMukai.AlgebraicSpace.Supported.Basic

/-!
# Faithfully flat pullback is conservative on `D_qc`

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26):

* **Lemma 2.14** (`lem:faithfully_flat_is_conservative`): for a faithfully flat morphism `f : Y ⟶ X`
  of algebraic spaces, `Lf^* : D_qc(X) → D_qc(Y)` is conservative
  (`isZero_of_isZero_pull_of_isFlat_of_isSurjective`: an object of `D_qc(X)` killed by `Lf^*` is
  zero; `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`: `Lf^*` reflects isomorphisms between
  objects of `D_qc(X)`).
* **Lemma 2.15** (`lem:zero_object_via_covers`): for `E ∈ D_qc(X)` the four conditions (1) `E ≅ 0`,
  (2) `Lf^*E ≅ 0` for all flat `f`, (3) `Lf^*E ≅ 0` for some smooth surjective `f`, (4) `Lf^*E ≅ 0`
  for some flat surjective `f`, are equivalent (`tfae_isZero_pull`), and `Hʲ(Lf^*E) ≅ 0` implies
  `Hʲ(E) ≅ 0` for faithfully flat `f`
  (`isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`).

## Main definitions

* `FourierMukai.AlgebraicSpace.homologyPullIsoOfIsFlat`: `Hⁱ(Lf^*M) ≅ f^*Hⁱ(M)` for flat `f`
  (AxiomMath's `homologyDerivedPullbackIsoOfIsFlat`,
  `Spaces/Perfect/DerivedFibreBettiFieldSpaceInputs.lean`; here from
  `AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`).

## Main results

* `FourierMukai.AlgebraicSpace.isZero_of_isZero_homology`: an object of `D(𝒪_X)` all of whose
  cohomology sheaves vanish is zero (Mathlib's `DerivedCategory.isIso_iff`; the argument of
  AxiomMath's `Stacks.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj`).
* `FourierMukai.AlgebraicSpace.isZero_of_isZero_modulePullback`: faithfully flat pullback of
  quasi-coherent modules detects zero: for `f : Y ⟶ X` flat and surjective and `F` quasi-coherent,
  `f^*F ≅ 0` implies `F ≅ 0`.
* `FourierMukai.AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`:
  Lemma 2.15, last clause (`lem:zero_object_via_covers`): for `f : Y ⟶ X` faithfully flat (flat
  and surjective) and `E ∈ D(𝒪_X)` with `Hʲ(E)` quasi-coherent, `Hʲ(Lf^*E) ≅ 0` implies `Hʲ(E) ≅
  0`.
* `FourierMukai.AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`): for a faithfully flat (flat and surjective) morphism `f
  : Y ⟶ X` of algebraic spaces, `Lf^*` is conservative on `D_qc(X)`, in the form "an object `E ∈
  D_qc(X)` with `Lf^*E ≅ 0` is zero" (the meaning of "conservative" in GL26 Lemma 3.2).
* `FourierMukai.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`: Lemma 2.14
  (`lem:faithfully_flat_is_conservative`): as reflection of isomorphisms: for `f : Y ⟶ X`
  faithfully flat and `φ : E ⟶ F` a morphism of `D_qc(X)`, if `Lf^*φ` is an isomorphism then so is
  `φ`.
* `FourierMukai.AlgebraicSpace.tfae_isZero_pull`: Lemma 2.15 (`lem:zero_object_via_covers`): for `E
  ∈ D_qc(X)` the conditions `E ≅ 0`, `Lf^*E ≅ 0` for all flat `f`, for some smooth surjective `f`,
  and for some flat surjective `f` are equivalent.

## Implementation notes

### Proof

For flat `f`, `f^*` on modules is exact
(`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`), so `Lf^*` is the
functor `f^*` induces on derived categories (the argument of AxiomMath's
`smallEtaleDerivedModulePullbackIsoEtale`, at a flat `f`) and `Hʲ(Lf^*E) ≅ f^*Hʲ(E)`
(`homologyPullIsoOfIsFlat`; this is AxiomMath's `homologyDerivedPullbackIsoOfIsFlat`, reproduced
here).  It remains to see that `f^*F ≅ 0` implies `F ≅ 0` for `F` quasi-coherent
(`isZero_of_isZero_modulePullback`).  Étale presentations of `X` and of `Y ×_X U` reduce this to a
faithfully flat morphism of schemes
(`FourierMukai/ForStacks/AlgebraicGeometry/Spaces/ModulePullbackFaithfullyFlat.lean`), where it is
[GW20, Proposition 14.11].  An object of `D(𝒪_X)` with vanishing cohomology is zero.

Here "faithfully flat" is "flat and surjective" (Stacks 03ME, 03MK, AxiomMath's `IsFlat` and
`IsSurjective`), so (4) ⇒ (1) of Lemma 2.15 is Lemma 2.14 itself.  (1) ⇒ (2) is trivial;
(2) ⇒ (3) takes `f = 𝟙 X`, smooth by AxiomMath's `isSmooth_id` and surjective since `|𝟙 X| = id`
(`isSurjective_id`); (3) ⇒ (4) is "smooth ⇒ flat"
(`AlgebraicGeometry.Space.isFlat_of_isSmooth`).

### Formal statements

* `Lf^*` is `AlgebraicSpace.pull f` on all of `D(𝒪_X)`; "conservative on `D_qc(X)`" is stated
  without the (true, Stacks 08F4) fact that `Lf^*` lands in `D_qc(Y)`, which is not needed.
* "Faithfully flat" is `IsFlatHom f ∧ IsSurjective B S hS f.hom`.
* `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective` takes `D_qc(X)` triangulated
  (`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`) to put the cone of a
  morphism of `D_qc(X)` in `D_qc(X)`.

The proofs use AxiomMath's
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.isFlat_of_isSmooth` and, for
`isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`.

## References

* [GW20] Proposition 14.11.
* [GL26] Lemmas 2.14, 2.15 and 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03ME, 03MK, 06UQ, 07TY, 08F4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The cohomology of a flat pullback -/

section FlatHomology

variable {X Y : AlgebraicSpaces B S hS}

/-- `f^*` on modules is additive (a left adjoint), for every morphism `f`. -/
instance additive_modulePullback (f : X ⟶ Y) : (modulePullback B S hS f).Additive :=
  haveI : (modulePullback B S hS f).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS f).isLeftAdjoint
  haveI : (modulePullback B S hS f).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  haveI : PreservesBinaryBiproducts (modulePullback B S hS f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  Functor.additive_of_preservesBinaryBiproducts _

/-- For a flat morphism `f`, the functor `Lf^*` is the one that the exact functor `f^*` induces on
the derived categories (AxiomMath's argument for `smallEtaleDerivedModulePullbackIsoEtale`, at a
flat morphism).  The exactness of `f^*` is
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`. -/
def pullIsoMapDerivedCategory (f : X ⟶ Y) [PreservesFiniteLimits (modulePullback B S hS f)]
    [PreservesFiniteColimits (modulePullback B S hS f)] :
    pull f ≅ (modulePullback B S hS f).mapDerivedCategory :=
  let F := Stacks.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toModulesHom
  let G : type_of% F := modulePullback B S hS f
  haveI : G.Additive := additive_modulePullback f
  haveI : PreservesFiniteLimits G := ‹PreservesFiniteLimits (modulePullback B S hS f)›
  haveI : PreservesFiniteColimits G := ‹PreservesFiniteColimits (modulePullback B S hS f)›
  Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso F G
    (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedModulePullbackComparison B S hS f)
    (pullbackModulesIsoModulePullback B S hS f)

/-- **`Hⁱ(Lf^*M) ≅ f^*Hⁱ(M)` for flat `f`** (AxiomMath's `homologyDerivedPullbackIsoOfIsFlat`,
`Spaces/Perfect/DerivedFibreBettiFieldSpaceInputs.lean`): `Lf^*` is the functor that the exact
functor `f^*` induces on derived categories (`pullIsoMapDerivedCategory`), and that functor commutes
with cohomology. -/
def homologyPullIsoOfIsFlat (f : X ⟶ Y) (hf : IsFlat B S hS f.hom) (i : ℤ) (M : D B S hS Y) :
    (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
        ((pull f).obj M) ≅
      (modulePullback B S hS f).obj
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) i).obj M) :=
  haveI : PreservesFiniteLimits (modulePullback B S hS f) :=
    preservesFiniteLimits_modulePullback_of_isFlat_hom B S hS f hf
  haveI : (modulePullback B S hS f).IsLeftAdjoint :=
    (modulePullbackAdjunction B S hS f).isLeftAdjoint
  haveI : PreservesFiniteColimits (modulePullback B S hS f) := inferInstance
  (DerivedCategory.homologyFunctor _ i).mapIso ((pullIsoMapDerivedCategory f).app M) ≪≫
    ((modulePullback B S hS f).mapDerivedCategoryHomologyIso i).app M

end FlatHomology

/-! ### Faithfully flat pullback detects zero -/

/-- An object of `D(𝒪_X)` all of whose cohomology sheaves vanish is zero (Mathlib's
`DerivedCategory.isIso_iff`; the argument of AxiomMath's
`Stacks.SmallDerivedCategory.isZero_of_isZero_homologyFunctor_obj`). -/
theorem isZero_of_isZero_homology {X : AlgebraicSpaces B S hS} (E : D B S hS X)
    (h : ∀ n : ℤ,
      IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) :
    IsZero E := by
  have hiso : IsIso (0 : E ⟶ E) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rw [Functor.map_zero]
    exact ⟨⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : E ⟶ E), comp_zero]

/-- **Faithfully flat pullback of quasi-coherent modules detects zero**: for `f : Y ⟶ X` flat and
surjective and `F` quasi-coherent, `f^*F ≅ 0` implies `F ≅ 0`.

Let `s : U ⟶ X` be an étale presentation from a scheme, `f'` and `s'` the projections of `Y ×_X U`
to `U` and `Y`, and `t : W ⟶ Y ×_X U` an étale presentation from a scheme.  Then
`t^*(f')^*s^*F ≅ t^*(s')^*f^*F = 0`, and `f' ∘ t` is a faithfully flat morphism of schemes, so
`s^*F = 0` ([GW20, Proposition 14.11],
`Scheme.Modules.isZero_of_isZero_pullback_of_flat_of_surjective`).  As `s` is an étale presentation,
`F = 0` (Stacks 07TY, `isZero_restrictToChart_iff`). -/
theorem isZero_of_isZero_modulePullback {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (F : Space.Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (h : IsZero ((modulePullback B S hS f).obj F)) : IsZero F := by
  obtain ⟨U, W, g, hU, hW, hgf, hgs, hg⟩ :=
    exists_smallEtale_charts_of_isFlat_of_isSurjective f hf hs
  refine (isZero_restrictToChart_iff X U hU F hF).1
    (Scheme.Modules.isZero_of_isZero_pullback_of_flat_of_surjective
      ((BigFppfOver.toScheme B S hS).map g) _ ?_)
  exact ((isZero_restrictToChart_iff Y W hW _
    (isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS f F hF)).2 h).of_iso
    (restrictToChartBaseChangeIso B S hS f F hF U W g hg)

/-- **Lemma 2.15, last clause** (`lem:zero_object_via_covers`): for `f : Y ⟶ X` faithfully
flat (flat and surjective) and `E ∈ D(𝒪_X)` with `Hʲ(E)` quasi-coherent, `Hʲ(Lf^*E) ≅ 0`
implies `Hʲ(E) ≅ 0`.

Source statement: Moreover, for any $E\in D(X)$, if $\mathcal{H}^j(E)$ is quasi-coherent and
$\mathcal{H}^j (\mathbf{L} f^\ast E)\cong 0$ for some $j$, then $\mathcal{H}^j (E)\cong 0$ whenever
$f\colon Y \to X$ is faithfully flat. -/
@[paper GL26 "lem:zero_object_via_covers" "(last claim)"]
theorem isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective {X Y : AlgebraicSpaces B S
    hS} (f : Y ⟶ X) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (j : ℤ)
    (hE : qcoh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E) :=
  isZero_of_isZero_modulePullback f hf hs _ hE
    (h.of_iso (homologyPullIsoOfIsFlat f hf j E).symm)

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`): for a faithfully flat (flat and
surjective) morphism `f : Y ⟶ X` of algebraic spaces, `Lf^*` is conservative on `D_qc(X)`, in the
form "an object `E ∈ D_qc(X)` with `Lf^*E ≅ 0` is zero" (the meaning of "conservative" in GL26 Lemma
3.2).  The reflection of isomorphisms is `isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`. -/
@[paper GL26 "lem:faithfully_flat_is_conservative" "zero-object form"]
theorem isZero_of_isZero_pull_of_isFlat_of_isSurjective {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E)
    (h : IsZero ((pull f).obj E)) : IsZero E :=
  isZero_of_isZero_homology E fun j ↦
    isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective f hf hs E j
        (hE j)
      ((DerivedCategory.homologyFunctor _ j).map_isZero h)

/-- **Lemma 2.14** (`lem:faithfully_flat_is_conservative`), as reflection of isomorphisms: for
`f : Y ⟶ X` faithfully flat and `φ : E ⟶ F` a morphism of `D_qc(X)`, if `Lf^*φ` is an isomorphism
then so is `φ`.  Uses that `D_qc(X)` is triangulated (Stacks 06UQ,
`AlgebraicGeometry.Space.isTriangulated_quasicoherentDerivedCategory`) and that `Lf^*` is a
triangulated functor (AxiomMath).

Source statement: Consider a faithfully flat morphism $f\colon Y \to X$ of algebraic spaces. Then
$\mathbf{L}f^\ast\colon D_{\operatorname{qc}}(X)\to D_{\operatorname{qc}}(Y)$ is conservative. -/
@[paper GL26 "lem:faithfully_flat_is_conservative"]
theorem isIso_of_isIso_pull_map_of_isFlat_of_isSurjective {X Y :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) {E F : D B S hS X}
    (φ : E ⟶ F) (hE : Dqc X E) (hF : Dqc X F) (h : IsIso ((pull f).map φ)) : IsIso φ := by
  obtain ⟨G, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have : (Dqc X).IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_dqc X
  have hG : Dqc X G := (Dqc X).ext_of_isTriangulatedClosed₃ _ hT hE hF
  have hT' := (pull f).map_distinguished _ hT
  have hzero : IsZero ((pull f).obj G) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT').2 h
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (isZero_of_isZero_pull_of_isFlat_of_isSurjective
      f hf hs G hG hzero)

/-- The identity of an algebraic space is surjective: AxiomMath's
`AlgebraicGeometry.Space.isSurjective_id` for the sheaf of `X`. -/
theorem isSurjective_id (X : AlgebraicSpaces B S hS) :
    IsSurjective B S hS (𝟙 X : X ⟶ X).hom :=
  AlgebraicGeometry.Space.isSurjective_id B S hS X.1

/-- **Lemma 2.15** (`lem:zero_object_via_covers`): for `E ∈ D_qc(X)` the following are
equivalent:
1. `E ≅ 0`;
2. `Lf^*E ≅ 0` for every flat morphism `f : Y ⟶ X` of algebraic spaces;
3. `Lf^*E ≅ 0` for some smooth surjective morphism `f : Y ⟶ X`;
4. `Lf^*E ≅ 0` for some flat surjective morphism `f : Y ⟶ X`.

The last clause of the lemma is `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective`.
As in GL26, (4) ⇒ (1) is Lemma 2.14 (`lem:faithfully_flat_is_conservative`), "faithfully flat" being
"flat and surjective".

Source statement: Let $X$ be an algebraic space. For any $E\in D_{\operatorname{qc}}(X)$, the
following are equivalent: (1) $E\cong 0$ (2) $\mathbf{L}f^\ast E\cong 0$ for all flat morphisms
$f\colon Y\to X$ of algebraic spaces (3) $\mathbf{L}f^\ast E\cong 0$ for some smooth surjective
morphism $f\colon Y\to X$ of algebraic spaces (4) there exists a flat surjective morphism $f\colon
Y\to X$ of algebraic spaces such that $\mathbf{L}f^\ast E\cong 0$. -/
@[paper GL26 "lem:zero_object_via_covers" "(1)-(4)"]
theorem tfae_isZero_pull {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E) :
    List.TFAE
      [IsZero E,
        ∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X), IsFlatHom f → IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsSmooth B S hS f.hom ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsFlatHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E)] := by
  have hid : IsSmooth B S hS (𝟙 X : X ⟶ X).hom := isSmooth_id B S hS X.2
  tfae_have 1 → 2 := fun h Y f _ ↦ isZero_pull_obj f h
  tfae_have 2 → 3 := fun h ↦ ⟨X, 𝟙 X, hid, isSurjective_id X, h X (𝟙 X)
    (AlgebraicGeometry.Space.isFlat_of_isSmooth B S hS _ hid)⟩
  tfae_have 3 → 4 := fun ⟨Y, f, hf, hs, h⟩ ↦ ⟨Y, f, AlgebraicGeometry.Space.isFlat_of_isSmooth B S
    hS _ hf, hs, h⟩
  tfae_have 4 → 1 := fun ⟨Y, f, hf, hs, h⟩ ↦ isZero_of_isZero_pull_of_isFlat_of_isSurjective
      f hf hs E hE h
  tfae_finish

end FourierMukai.AlgebraicSpace

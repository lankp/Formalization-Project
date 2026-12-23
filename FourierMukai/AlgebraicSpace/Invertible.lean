/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.InvertibleDerivedDescent
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.SurjectiveEtaleCharts
import FourierMukai.Mates.MonoidalPull
import FourierMukai.RelativelyPerfect.Locality
import FourierMukai.Statements.Discharge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
import StacksFrontier.CategoryTheory.Monoidal.InvertibleObjectDual

/-!
# Invertible objects of `D(X)` and étale presentations

An object `E` of the derived category `D(X)` of a quasi-compact quasi-separated algebraic space is
invertible for the derived tensor product exactly when `Ls^*E` is invertible for some étale
presentation `s : U ⟶ X` ([GL26b, Lemma 3.1]).

## Main results

* `RelativeFM.Spaces.isInvertible_pull`: derived pullback preserves invertible objects.
* `RelativeFM.Spaces.isInvertible_of_isInvertible_pull`: an object whose derived pullback along an
  étale surjection is invertible is invertible.
* `RelativeFM.Spaces.exists_isFinitePresentation_isEtale_isSurjective_chart`: a quasi-compact
  quasi-separated algebraic space has an étale presentation by an affine scheme.
* `RelativeFM.Spaces.isInvertible_iff_exists_isInvertible_pull`: **Lemma 3.1**
  (`lem:invertible_via_etale_presentation`).

## Implementation notes

Invertibility is AxiomMath's `CategoryTheory.MonoidalCategory.IsInvertible` ([Stacks, Tag 0FFN])
for the monoidal structure `RelativeFM.Spaces.Mates.monoidalD` of `D(X)` ([Stacks, Tag 0FPT]).

## References

* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
* [Stacks Project, Tag 04M4](https://stacks.math.columbia.edu/tag/04M4)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Space hiding yonedaSpace

namespace RelativeFM.Spaces

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] Mates.monoidalD Mates.pullMonoidal

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : AlgebraicSpaces B S hS}

/-- Derived pullback preserves invertible objects: `Lf^*` is monoidal ([Stacks, Tag 07A4]). -/
theorem isInvertible_pull (f : Y ⟶ X) {E : D B S hS X} (hE : IsInvertible E) :
    IsInvertible ((pull f).obj E) :=
  IsInvertible.map (pull f) hE

/-- The structure sheaf `𝒪_X` is an invertible object of `D(X)`: it is the unit of `⊗^L`. -/
theorem isInvertible_structureObj (X : AlgebraicSpaces B S hS) :
    IsInvertible (Kernels.structureObj X) :=
  isInvertible_unit

/-- An object `E` of `D(X)` whose derived pullback along an étale surjection `s : U ⟶ X` is
invertible is invertible.  For an étale chart `t : V ⟶ X`, an étale surjection `h : W ⟶ V ×_X U`
from a scheme gives an étale covering of `V` by a scheme over `U`, on which `E` is invertible; by
[Stacks, Tag 0FPY] on `W`, the chart `V` is covered by charts on which `E` is a shift of an
invertible module, and [Stacks, Tag 0FPY] on `X` applies. -/
theorem isInvertible_of_isInvertible_pull {U : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : IsSurjective B S hS s.hom) {E : D B S hS X}
    (hE : IsInvertible ((pull s).obj E)) : IsInvertible E := by
  refine (isInvertible_iff_invertibleModuleShiftSieve_mem E).2 fun V ↦ ?_
  let t := chartToSpace B S hS X V
  have sq := IsPullback.of_hasPullback t s
  obtain ⟨W, hW⟩ := exists_surjective_smallEtale_chart B S hS (pullback t s).1 (pullback t s).2
  let h := chartToSpace B S hS (pullback t s) W
  have hh : IsEtale B S hS h.hom := isEtale_chartToSpace B S hS _ W
  have ht' : IsEtale B S hS (pullback.snd t s).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sq (isEtale_chartToSpace B S hS X V)
  have hw : IsEtale B S hS ((h ≫ pullback.snd t s) ≫ s).hom :=
    isEtale_comp B S hS (isEtale_comp B S hS hh ht') hs
  have hEW : IsInvertible ((pull ((h ≫ pullback.snd t s) ≫ s)).obj E) :=
    isInvertible_of_iso
      ((smallEtaleDerivedModulePullbackCompIso B S hS (h ≫ pullback.snd t s) s).app E)
      (isInvertible_pull (h ≫ pullback.snd t s) hE)
  have hcov := invertibleModuleShiftSieve_smallEtalePostcomp_mem _ hw hEW
    (idEtaleChart B S hS W.obj.left)
  let q := yoneda.preimage (h ≫ pullback.fst t s).hom
  have hq : yoneda.map q = (h ≫ pullback.fst t s).hom := yoneda.map_preimage _
  have hqV : yoneda.map q ≫ V.obj.hom = 𝟙 _ ≫ ((h ≫ pullback.snd t s) ≫ s).hom := by
    rw [Category.id_comp, Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ V.obj.hom) hq
  let a : (smallEtalePostcomp B S hS _ hw).obj (idEtaleChart B S hS W.obj.left) ⟶ V :=
    ObjectProperty.homMk (CostructuredArrow.homMk q hqV)
  have ha : IsSurjective B S hS (yoneda.map q) := by
    rw [hq]
    exact isSurjective_comp B S hS hW (isSurjective_of_isPullback B S hS sq.flip hsurj)
  refine (SmallEtale.topology B S hS X.1).transitive
    (SmallEtale.generate_singleton_mem_topology a ha) _ ?_
  rintro V' _ ⟨_, k, _, ⟨⟩, rfl⟩
  exact (SmallEtale.topology B S hS X.1).pullback_stable k hcov

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- A quasi-compact and quasi-separated algebraic space has an étale presentation: a finitely
presented, étale, surjective morphism from an affine scheme ([Stacks, Tag 03H6]). -/
theorem exists_isFinitePresentation_isEtale_isSurjective_chart (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) :
    ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
      IsFinitePresentation B S hS s.hom ∧ IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom := by
  obtain ⟨U, s, hU, hs, hsurj⟩ := RelPerfect.exists_affine_etale_chart X hXqc
  have hUqc : IsQuasiCompactSpace B S hS (yonedaSpace B S hS U).1 :=
    isQuasiCompactSpace_yoneda B S hS U inferInstance
  have hUqs : IsAbsolutelyQuasiSeparated B S hS hZ (yonedaSpace B S hS U).1 :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS hZ U).2 inferInstance
  exact ⟨U, s, ⟨isLocallyOfFinitePresentation_of_isEtale B S hS hs,
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hXqs hUqc s.hom,
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ (yonedaSpace B S hS U).2 hUqs
      s.hom⟩, hs, hsurj⟩

/-- The derived tensor product on the derived category of the algebraic space of a scheme `U`:
`Mates.monoidalD` at `yonedaSpace B S hS U`, which instance search does not find by unification. -/
local instance instMonoidalCategoryDYonedaSpace (U : BigFppfOver B S hS) :
    MonoidalCategory (D B S hS (yonedaSpace B S hS U)) :=
  Mates.monoidalD (X := yonedaSpace B S hS U)

/-- **Lemma 3.1** (`lem:invertible_via_etale_presentation`).  Let `X` be a quasi-compact
quasi-separated algebraic space and `E ∈ D(X)`.  Then `E` is invertible if and only if there is an
étale presentation `s : U ⟶ X`, a finitely presented, étale, surjective morphism from a scheme,
with `Ls^*E` invertible.

The proof rests on: derived pullback is monoidal ([Stacks, Tag 07A4], AxiomMath's
`smallEtaleDerivedPullbackTensorIso`); the small étale site is locally ringed ([Stacks, Tag 04KH],
AxiomMath's `smallEtaleModelRingedSite_isLocallyRinged`); derived pullback along an étale morphism
is restriction on the small étale sites ([Stacks, Tags 04M4 and 0D6D], AxiomMath's
`smallEtaleDerivedModulePullbackIsoEtale`); and an object is invertible if and only if it is locally
a shift of an invertible module ([Stacks, Tag 0FPY], AxiomMath's
`RingedSite.InvertibleDerived.isInvertibleObject_tfae`).

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Let $E\in D(X)$.
Then $E$ is invertible if, and only if, there exists an étale presentation $s\colon U \to X$ such
that $\mathbf{L}s^\ast E$ is invertible. -/
@[paper GL26b "lem:invertible_via_etale_presentation"]
theorem isInvertible_iff_exists_isInvertible_pull {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1)
    (E : D B S hS X) :
    IsInvertible E ↔ ∃ (U : BigFppfOver B S hS) (s : yonedaSpace B S hS U ⟶ X),
      IsFinitePresentation B S hS s.hom ∧ IsEtale B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
        IsInvertible ((pull s).obj E) := by
  refine ⟨fun hE ↦ ?_, fun ⟨_, s, _, hs, hsurj, h⟩ ↦
    isInvertible_of_isInvertible_pull s hs hsurj h⟩
  obtain ⟨U, s, hfp, hs, hsurj⟩ :=
    exists_isFinitePresentation_isEtale_isSurjective_chart hZ X hXqc hXqs
  exact ⟨U, s, hfp, hs, hsurj, isInvertible_pull s hE⟩

/-- **Non-vacuity of Lemma 3.1** (`lem:invertible_via_etale_presentation`): the space of an affine
locally Noetherian scheme `S` is quasi-compact and quasi-separated; the structure sheaf is an
invertible object on every algebraic space (`isInvertible_structureObj`). -/
theorem isInvertible_iff_exists_isInvertible_pull_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) (hZ : B.Contains (⊤_ Scheme.{u})) [IsAffine S]
    [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (baseSpace B S hS).1 ∧
      IsAbsolutelyQuasiSeparated B S hS hZ (baseSpace B S hS).1 :=
  have hN := Statements.isNoetherianSpace_baseSpace B S hS
    (SpacesVerified.affineQuasiSeparated B S hS) hZ
  ⟨hN.1, hN.2.1⟩

end RelativeFM.Spaces

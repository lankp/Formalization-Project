/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/PowerTorsionAffineOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Comparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PowerTorsionQcqs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineDerivedPresentation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RestrictionOfPerfectObjects
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.MoreOnAlgebra.Perfect.ModelIndependence
public import SchemeTheory.Schemes.Smooth.TildeTransport
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms out of a perfect object into an object supported on `V(f)` are `f`-power torsion

Let `X` be a quasi-compact quasi-separated scheme, let `f ∈ Γ(X, 𝒪_X)` and let `E`, `E'` be
objects of `D_QCoh(𝒪_X)` with `E` perfect and `E'` cohomologically supported on the zero locus
`T = V(f)`. Then every morphism `α : E ⟶ E'` is annihilated by a power of `f`. This file proves the
affine case on an affine scheme and on an affine open, and deduces the statement on `X`.

## Main results

* `DCAG.DerivedQCoh.homPowerTorsion_of_isAffine`: the statement on an affine scheme.
* `DCAG.DerivedQCoh.homPowerTorsionOn_of_isAffineOpen`: the statement on an affine open of an
  arbitrary scheme.
* `DCAG.DerivedQCoh.exists_pow_smul_eq_zero_of_isPerfect_of_cohomologySupportedOn`: the
  statement on a quasi-compact quasi-separated scheme.
* `DCAG.DerivedQCoh.cohomologySupportedOn_derivedRestrict_of_notMem`: restriction along an
  arbitrary open immersion of schemes pulls a cohomological support back.

## Implementation notes

The affine case is transported from `Spec R` along `AlgebraicGeometry.Scheme.isoSpec` of an
affine scheme `W`, so that the ring of scalars is `Γ(W, ⊤)` and no
`AlgebraicGeometry.Scheme.Opens.topIso` appears.

The two spellings `X.Modules` and `SheafOfModules` of the category of `𝒪_X`-modules are
definitionally equal, but instance search does not cross them. The perfectness statements are
written at `IsPerfect.{u, u, u + 1}` with every universe explicit: otherwise the hom universe of
the derived category is left a metavariable and elaboration runs out of heartbeats. For the same
reason shifts are written `(shiftFunctor (DerivedCategory Y.Modules) n).obj K` rather than `K⟦n⟧`.

The `CommRing` instance on `GlobalSectionRing` is scoped: without `open scoped IsMulCommutative`
the statements below elaborate with `sorryAx` inside them rather than failing.

## References

* [Stacks Project, Lemma 36.13.9 (Tag 08EJ)](https://stacks.math.columbia.edu/tag/08EJ)
* [Stacks Project, Lemma 36.3.5 (Tag 06Z0)](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Lemma 20.46.14 (Tag 09UA)](https://stacks.math.columbia.edu/tag/09UA)
* [Stacks Project, Section 36.6 (Tag 08DA)](https://stacks.math.columbia.edu/tag/08DA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.SiteModules
open DCAG.ExtensionByZero
open DCAG.Duality.OpenImmersion (derivedRestrict)
open scoped IsMulCommutative

universe u

namespace DCAG.DerivedQCoh

open DCAG.Koszul.PowerLift

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] preservesFiniteLimits_restrictFunctor
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-! ### Restriction and the cohomological support, at a general open immersion -/

/-- If every cohomology sheaf of `E` has vanishing stalks outside `T`, then every cohomology
sheaf of the restriction of `E` along `g` has vanishing stalks outside any set `S` whose
complement `g` maps into the complement of `T`. -/
public theorem cohomologySupportedOn_derivedRestrict_of_notMem {A B : Scheme.{u}} (g : A ⟶ B)
    [IsOpenImmersion g] (T : Set B) (S : Set A) (hS : ∀ x : A, x ∉ S → g.base x ∉ T)
    (E : DerivedCategory B.Modules)
    (hE : AlgebraicGeometry.CohomologySupportedOn B.ringCatSheaf T E) :
    AlgebraicGeometry.CohomologySupportedOn A.ringCatSheaf S ((derivedRestrict g).obj E) :=
  fun n x hx ↦ (hE n (g.base x) (hS x hx)).of_iso <|
    ((Scheme.Modules.toPresheaf A ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      (((Scheme.Modules.restrictFunctor g).mapDerivedCategoryHomologyIso n).app E)) ≪≫
    (Scheme.Modules.restrictStalkNatIso g x).app
      ((DerivedCategory.homologyFunctor B.Modules n).obj E)

/-- A point outside the zero locus of the pullback of a section lies over a point outside the
zero locus of the section. -/
public theorem notMem_zeroLocus_of_notMem_zeroLocus_appTop {A B : Scheme.{u}} (g : A ⟶ B)
    (f : Γ(B, ⊤)) (x : A) (hx : x ∉ A.zeroLocus {g.appTop f}) : g.base x ∉ B.zeroLocus {f} := by
  rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not] at hx ⊢
  exact (Scheme.preimage_basicOpen_top g f).ge hx

/-! ### Perfectness, in the `X.Modules` spelling -/

/-- A shift of a perfect object is perfect, in the `X.Modules` spelling. -/
public theorem isPerfect_shift_modules {Y : Scheme.{u}} (K : DerivedCategory Y.Modules) (n : ℤ)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := Y.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := Y.toRingedSpace)
      ((shiftFunctor (DerivedCategory Y.Modules) n).obj K) :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift.{u, u + 1} hK n

/-- Restriction along an isomorphism of schemes preserves perfectness, in the `X.Modules`
spelling. -/
public theorem isPerfect_derivedRestrict_of_isIso {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g]
    (K : DerivedCategory B.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := B.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := A.toRingedSpace)
      ((derivedRestrict g).obj K) :=
  Scheme.Modules.isPerfect_restrictFunctor_mapDerivedCategory_of_isIso.{u} g K hK

/-- Restriction to an open subscheme preserves perfectness, in the `X.Modules` spelling. -/
public theorem isPerfect_derivedRestrict_opens {X : Scheme.{u}} (V : X.Opens)
    (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1} (X := X.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect.{u, u, u + 1}
      (X := V.toScheme.toRingedSpace) ((derivedRestrict V.ι).obj K) :=
  Scheme.Modules.isPerfect_restrictFunctor_mapDerivedCategory.{u} X V K hK

/-! ### The tag on an affine scheme -/

/-- Let `W` be an affine scheme, let
`f ∈ Γ(W, 𝒪_W)` and let `E`, `F` be objects of `D(𝒪_W)` with `E` perfect, the cohomology of `F`
quasi-coherent and `F` cohomologically supported on the zero locus of `f`. Then every morphism
`E⟦n⟧ ⟶ F` is annihilated by a power of `f`. -/
public theorem homPowerTorsion_of_isAffine {W : Scheme.{u}} [IsAffine W] (f : Γ(W, ⊤))
    (E F : DerivedCategory W.Modules)
    (hFqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor W.Modules i).obj F).IsQuasicoherent)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := W.toRingedSpace) E)
    (hF : AlgebraicGeometry.CohomologySupportedOn W.ringCatSheaf (W.zeroLocus {f}) F)
    (n : ℤ) :
    HomPowerTorsion (globalScalar W.ringCatSheaf f) (E⟦n⟧) F := by
  refine homPowerTorsion_of_derivedRestrict W.isoSpec f E F n ?_
  have hEs := isPerfect_shift_modules ((derivedRestrict W.isoSpec.inv).obj E) n
    (isPerfect_derivedRestrict_of_isIso W.isoSpec.inv E hE)
  have hFs : AlgebraicGeometry.CohomologySupportedOn (Spec Γ(W, ⊤)).ringCatSheaf
      (PrimeSpectrum.zeroLocus {f}) ((derivedRestrict W.isoSpec.inv).obj F) :=
    cohomologySupportedOn_derivedRestrict_of_notMem W.isoSpec.inv (W.zeroLocus {f})
      (PrimeSpectrum.zeroLocus {f})
      (fun x hx hmem => hx (by rwa [← W.isoSpec_inv_preimage_zeroLocus ({f} : Set Γ(W, ⊤))]))
      F hF
  rw [show globalScalar (Spec Γ(W, ⊤)).ringCatSheaf (W.isoSpec.inv.appTop f) =
      globalScalar (Spec Γ(W, ⊤)).ringCatSheaf ((Scheme.ΓSpecIso Γ(W, ⊤)).inv f) from
    congrArg (fun φ : Γ(W, ⊤) ⟶ Γ(Spec Γ(W, ⊤), ⊤) =>
      globalScalar (Spec Γ(W, ⊤)).ringCatSheaf (φ f)) (_root_.DCAG.Modules.isoSpec_inv_appTop)]
  intro α
  exact DCAG.AffineTilde.exists_pow_smul_eq_zero_of_isPerfect_of_cohomologySupportedOn f
    (fun i =>
      AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_of_isPerfect _ _ hEs i)
    (fun i => AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      W.isoSpec.inv hFqc i)
    hEs hFs α

/-! ### The affine open case, and the tag on a quasi-compact quasi-separated scheme -/

/-- On an affine open `V` of a scheme `X`, every morphism from each shift of `E|_V` into `F|_V` is
annihilated by a power of `f|_V`. -/
public theorem homPowerTorsionOn_of_isAffineOpen {X : Scheme.{u}} (f : Γ(X, ⊤))
    (E F : DerivedCategory X.Modules)
    (hFqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hF : AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf (X.zeroLocus {f}) F)
    (V : X.Opens) (hV : IsAffineOpen V) : HomPowerTorsionOn f E F V := by
  have : IsAffine V.toScheme := hV
  intro n
  exact homPowerTorsion_of_isAffine (V.ι.appTop f) ((derivedRestrict V.ι).obj E)
    ((derivedRestrict V.ι).obj F)
    (fun i => AlgebraicGeometry.isQuasicoherent_homology_restrictFunctor_mapDerivedCategory
      V.ι hFqc i)
    (isPerfect_derivedRestrict_opens V E hE)
    (cohomologySupportedOn_derivedRestrict_of_notMem V.ι (X.zeroLocus {f})
      (V.toScheme.zeroLocus {V.ι.appTop f})
      (notMem_zeroLocus_of_notMem_zeroLocus_appTop V.ι f) F hF) n

/-- On a quasi-compact quasi-separated scheme, every morphism from each shift of `E` into `F` is
annihilated by a power of `f`. -/
public theorem homPowerTorsion_of_compactSpace {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (f : Γ(X, ⊤))
    (E F : DerivedCategory X.Modules)
    (hFqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hF : AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf (X.zeroLocus {f}) F)
    (n : ℤ) : HomPowerTorsion (globalScalar X.ringCatSheaf f) (E⟦n⟧) F :=
  homPowerTorsion_of_compact_of_affine f E F
    (fun V hV => homPowerTorsionOn_of_isAffineOpen f E F hFqc hE hF V hV) n

/-- Let `X` be a quasi-compact quasi-separated scheme and let
`f ∈ Γ(X, 𝒪_X)`. Let `E` and `E'` be objects of `D_QCoh(𝒪_X)` with `E` perfect and `E'`
cohomologically supported on `T = V(f)`. Then for every `α : E ⟶ E'` there is an `n ≥ 0` with
`f ^ n · α = 0`. -/
@[stacks 08EJ "on a quasi-compact quasi-separated scheme, the statement in full"]
public theorem exists_pow_smul_eq_zero_of_isPerfect_of_cohomologySupportedOn {X : Scheme.{u}}
    [CompactSpace X] [QuasiSeparatedSpace X] (f : Γ(X, ⊤))
    (E F : DerivedCategory X.Modules)
    (hFqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent)
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) E)
    (hF : AlgebraicGeometry.CohomologySupportedOn X.ringCatSheaf (X.zeroLocus {f}) F)
    (α : E ⟶ F) :
    ∃ n : ℕ, globalScalar X.ringCatSheaf f ^ n • α = 0 :=
  HomPowerTorsion.of_iso ((shiftFunctorZero (DerivedCategory X.Modules) ℤ).app E)
    (homPowerTorsion_of_compactSpace f E F hFqc hE hF 0) α

/-! ### Non-vacuity

The statement at `X = Spec ℤ`, with the nonzero scalar named by `2 ∈ ℤ`, `E` the derived
sheafification of the Koszul complex on `(2)` and `F` that of `ℤ/2` in degree zero. -/

end DCAG.DerivedQCoh

end

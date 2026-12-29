/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FiniteTypeII/ModuleFlatLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.WeaklyAssociatedPointsFinite
public import SchemeTheory.MoreOnFlatness.Flat.FlatLocusFiniteModuleOpenness
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import SchemeTheory.PropertiesOfSchemes.Cohomology.Coherent.FiniteTilde
public import SchemeTheory.PropertiesOfSchemes.Stalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative flat locus of a module of finite type

Let `f : X ⟶ S` be a morphism of schemes locally of finite presentation and let `F` be a
quasi-coherent `𝒪_X`-module of finite type. If the weakly associated points of `S` are locally
finite, the locus `U` of points at which `F` is flat over `S` is open, and `F|_U` is of finite
presentation and flat over `S`. These are the three assertions of Stacks 05IK.

For a module of *finite presentation* openness holds with no hypothesis on `S`; that is
Stacks 0399, `AlgebraicGeometry.isOpen_setOf_flatOverAt`. For a morphism locally of finite
*type* the three assertions are Stacks 05IQ, in
`library/SchemeTheory/MoreOnFlatness/FiniteTypeII/ModuleFlatLocusFiniteType.lean`.

## Main results

* `AlgebraicGeometry.isOpen_flatLocus` is the openness assertion of Stacks 05IK.
* `AlgebraicGeometry.isFinitePresentation_flatLocus` is its finite-presentation assertion and
  `AlgebraicGeometry.isFlatOver_flatLocus` its flatness assertion. Both are read off from the
  stronger statements for an arbitrary open subscheme of the flat locus,
  `AlgebraicGeometry.isFinitePresentation_restrict_of_subset_flatLocus` proved here and
  `AlgebraicGeometry.isFlatOver_restrict_of_subset_flatLocus`, which needs no hypothesis at all.

## Implementation notes

Both results rest on `DCAG.Flatness.ExistsAwayFlatFinitePresentationOfFlatAtPrime`, the
affine content of Stacks 05IK, which is the theorem
`DCAG.Flatness.existsAwayFlatFinitePresentationOfFlatAtPrime`; it reaches them through
Stacks 05IL in `library/SchemeTheory/MoreOnFlatness/Flat/FlatLocusFiniteModuleOpenness.lean`.

The reduction to the affine case is the one Stacks 0399 goes through, and the chain of
comparisons is shared with it: an isomorphism of modules
(`AlgebraicGeometry.flatOverAt_iff_of_iso`), the identification of relative flatness with
flatness of the stalk over the sections of an affine open of the base
(`AlgebraicGeometry.flatOverAt_iff_flat_sectionsStalk` together with
`AlgebraicGeometry.germ_spec_comp_stalkMap`), and invariance under restriction along an open
immersion (`AlgebraicGeometry.isFlatOverAt_restrict_iff`). What differs is the ring-theoretic
input: instead of Stacks 00RC, which asks the module to be finitely presented, the finite type
case uses the two assertions of Stacks 05IL,
`DCAG.Flatness.isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes` and
`DCAG.Flatness.finitePresentation_localizedModule_away_of_basicOpen_subset_flatLocus`, whose
hypothesis on the base is supplied by `AlgebraicGeometry.weaklyAssociatedPrimes_sections_finite`
on an affine open of `S` contained in a witness of local finiteness. Because of that the affine
statement below carries, besides openness, the pointwise comparison of relative flatness with
flatness of the localizations of the module of sections; the finite-presentation half needs it
at every point, not just openness.

The finite-presentation assertion is Zariski-local on the open subscheme in the strong sense of
Stacks 05B0 (`AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover`), so it is enough to
produce finite presentation after pulling back to the spectrum of the sections of each affine
open of the subscheme lying over an affine open of the base inside a witness; those spectra
cover the subscheme. On such a chart the module of sections is finitely presented by Stacks 05IL
applied to the unit `g = 1`, since the flatness hypothesis holds at *every* prime there.

## References

* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
* [Stacks Project, Tag 05IL](https://stacks.math.columbia.edu/tag/05IL)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

noncomputable section

/-- **The affine case, for the sheaf associated to a module.** For a ring map `A → B` of finite
presentation whose source has finitely many weakly associated primes and a finite `B`-module `M`,
the locus of primes of `B` where the stalk of `M~` is flat over `A` is open, and at each prime it
agrees with flatness over `A` of the localization of `M` there. -/
@[sga "1 IV 6.10" "special case", sga "3 VIB 13.1" "(i), special case"]
private theorem isOpen_flat_tilde_stalk_of_finite_weakAss
    {A B : CommRingCat.{u}} (φ : A ⟶ B) (M : ModuleCat.{u} B) [Module.Finite B M]
    (hφ : RingHom.FinitePresentation φ.hom) (hA : (weaklyAssociatedPrimes A A).Finite) :
    IsOpen {q : PrimeSpectrum B |
      letI : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
      Module.Flat A ((tilde M).presheaf.stalk q)} ∧
    ∀ q : PrimeSpectrum B, letI : Algebra A B := φ.hom.toAlgebra
      letI : Module A M := Module.compHom M φ.hom
      letI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      letI : q.asIdeal.IsPrime := q.isPrime
      (letI : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
       Module.Flat A ((tilde M).presheaf.stalk q)) ↔
        Module.Flat A (LocalizedModule.AtPrime q.asIdeal M) := by
  algebraize [φ.hom]
  let _ : Module A M := Module.compHom M φ.hom
  let _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mpr hφ
  have hO : IsOpen {q : PrimeSpectrum B |
      Module.Flat A (LocalizedModule.AtPrime q.asIdeal M)} :=
    DCAG.Flatness.isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes
      hA
  have hEq (q : PrimeSpectrum B) :
      (let : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
       Module.Flat A ((tilde M).presheaf.stalk q)) ↔
        Module.Flat A (LocalizedModule.AtPrime q.asIdeal M) := by
    let _ : q.asIdeal.IsPrime := q.isPrime
    let _ : Module A ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
    let _ : IsScalarTower A B ((tilde M).presheaf.stalk q) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let e : LocalizedModule.AtPrime q.asIdeal M ≃ₗ[B] ((tilde M).presheaf.stalk q) :=
      IsLocalizedModule.linearEquiv q.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap _ M) (tilde.toStalk M q).hom
    exact (Module.Flat.equiv_iff (e.restrictScalars A)).symm
  exact ⟨Set.ext hEq ▸ hO, hEq⟩

/-- Relative flatness of `M~` at a point of `Spec B`, over an affine open `V` of the base through
`φ : Γ(S, V) ⟶ B`, is flatness of its stalk over `Γ(S, V)`. -/
private theorem isFlatOverAt_tilde_iff_flat_stalk
    {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat.{u}} (φ : Γ(S, V) ⟶ B) (M : ModuleCat.{u} B) (q : PrimeSpectrum B) :
    IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom (tilde M) q ↔
      (letI : Module Γ(S, V) ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
       Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q)) := by
  let _ : Module Γ(S, V) ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
  change IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom (tilde M) q ↔
    Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q)
  have hx : (Spec.map φ ≫ hV.fromSpec) q ∈ V := by
    change (Spec.map φ q) ∈ hV.fromSpec ⁻¹ᵁ V
    rw [hV.fromSpec_preimage_self]
    trivial
  rw [flatOverAt_iff_flat_sectionsStalk (Spec.map φ ≫ hV.fromSpec) (tilde M) hV q hx]
  let N := (tilde M).presheaf.stalk q
  let _ : Module ((Spec B).presheaf.stalk q) N := Scheme.Modules.moduleStalkPresheaf (tilde M) q
  let _ : Algebra B ((Spec B).presheaf.stalk q) := StructureSheaf.stalkAlgebra B q
  let _ : Module B N := Module.compHom N (algebraMap B ((Spec B).presheaf.stalk q))
  have hB (b : B) (m : N) : (algebraMap B ((Spec B).presheaf.stalk q) b) • m = b • m := rfl
  have hr : S.presheaf.germ V ((Spec.map φ ≫ hV.fromSpec) q) hx ≫
      (Spec.map φ ≫ hV.fromSpec).stalkMap q =
      φ ≫ CommRingCat.ofHom (algebraMap B ((Spec B).presheaf.stalk q)) := by
    calc
      _ = φ ≫ (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ q trivial :=
        germ_spec_comp_stalkMap hV φ q hx
      _ = _ := by
        ext a
        rfl
  let moduleS : Module (S.presheaf.stalk ((Spec.map φ ≫ hV.fromSpec) q)) N :=
    Module.compHom N ((Spec.map φ ≫ hV.fromSpec).stalkMap q).hom
  let moduleLeft : Module Γ(S, V) N :=
    let : Module (S.presheaf.stalk ((Spec.map φ ≫ hV.fromSpec) q)) N := moduleS
    Module.compHom N (S.presheaf.germ V _ hx).hom
  let moduleRight : Module Γ(S, V) N := Module.compHom N φ.hom
  have hmodule : moduleLeft = moduleRight := by
    apply Module.ext'
    intro a m
    change ((Spec.map φ ≫ hV.fromSpec).stalkMap q).hom
        ((S.presheaf.germ V _ hx).hom a) • m = (φ.hom a) • m
    have hval := congrArg (fun t : Γ(S, V) ⟶ (Spec B).presheaf.stalk q => t a) hr
    change ((Spec.map φ ≫ hV.fromSpec).stalkMap q).hom
        ((S.presheaf.germ V _ hx).hom a) =
      algebraMap B ((Spec B).presheaf.stalk q) (φ.hom a) at hval
    rw [hval, hB]
  change @Module.Flat Γ(S, V) N _ _ moduleLeft ↔ @Module.Flat Γ(S, V) N _ _ moduleRight
  rw [hmodule]

/-- **The affine case.** Openness of the relative flat locus for a module of finite type on the
spectrum of a finitely presented algebra over the sections of an affine open of the base, with
the pointwise comparison of relative flatness and flatness of the localized modules of
sections. -/
@[ega "IV 11.3.1" "special case"]
private theorem isOpen_flatOverAt_spec_of_finite_weakAss
    {S : Scheme.{u}} {V : S.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat.{u}} (φ : Γ(S, V) ⟶ B) (hφ : RingHom.FinitePresentation φ.hom)
    (F : (Spec B).Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hA : (weaklyAssociatedPrimes Γ(S, V) Γ(S, V)).Finite) :
    IsOpen {q : Spec B |
      IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q} ∧
    ∀ q : Spec B, letI : Algebra Γ(S, V) B := φ.hom.toAlgebra
      letI : Module Γ(S, V) (moduleSpecΓFunctor.obj F) :=
        Module.compHom (moduleSpecΓFunctor.obj F) φ.hom
      letI : IsScalarTower Γ(S, V) B (moduleSpecΓFunctor.obj F) :=
        IsScalarTower.of_algebraMap_smul fun _ _ => rfl
      letI : q.asIdeal.IsPrime := q.isPrime
      IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q ↔
        Module.Flat Γ(S, V)
          (LocalizedModule.AtPrime q.asIdeal (moduleSpecΓFunctor.obj F)) := by
  let M := moduleSpecΓFunctor.obj F
  have : Module.Finite B M := moduleFinite_of_isFiniteType_qc B F
  let _ : Algebra Γ(S, V) B := φ.hom.toAlgebra
  let _ : Module Γ(S, V) M := Module.compHom M φ.hom
  let _ : IsScalarTower Γ(S, V) B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e : F ≅ tilde M := (asIso F.fromTildeΓ).symm
  obtain ⟨hO, hM⟩ := isOpen_flat_tilde_stalk_of_finite_weakAss φ M hφ hA
  have heq : {q : PrimeSpectrum B |
        IsFlatOverAt (Spec.map φ ≫ hV.fromSpec).toLRSHom.toShHom F q} =
      {q : PrimeSpectrum B |
        let : Module Γ(S, V) ((tilde M).presheaf.stalk q) := Module.compHom _ φ.hom
        Module.Flat Γ(S, V) ((tilde M).presheaf.stalk q)} :=
    Set.ext fun q =>
      (flatOverAt_iff_of_iso _ e q).trans (isFlatOverAt_tilde_iff_flat_stalk hV φ M q)
  exact ⟨heq ▸ hO, fun q => (Set.ext_iff.mp heq q).trans (hM q)⟩

/-- Around any point of `Y` there are an affine open `V` lying over an affine open `W` of `S`
whose ring of sections has finitely many weakly associated primes. -/
private theorem exists_affine_chart_of_locally_finite_weakAss
    {Y S : Scheme.{u}} (g : Y ⟶ S)
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) (y : Y) :
    ∃ (W : S.Opens) (V : Y.Opens), IsAffineOpen W ∧
      (weaklyAssociatedPrimes (Γ(S, W) : Type u) (Γ(S, W) : Type u)).Finite ∧
      IsAffineOpen V ∧ V ≤ g ⁻¹ᵁ W ∧ y ∈ V := by
  obtain ⟨W₀, hgyW₀, hW₀fin⟩ := hS (g y)
  obtain ⟨_, ⟨W, hW, rfl⟩, hgyW, hWW₀⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hgyW₀ W₀.2
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hgyW (g ⁻¹ᵁ W).2
  exact ⟨W, V, hW, weaklyAssociatedPrimes_sections_finite (SheafOfModules.unit S.ringCatSheaf) hW
    hWW₀ hW₀fin, hV, hVW, hyV⟩

/-- **Stacks Project, Tag 05IK (openness).** The locus where a quasi-coherent module of finite
type is flat over the target of a morphism locally of finite presentation is open, provided the
weakly associated points of the target are locally finite. -/
@[stacks 05IK "openness of the relative flat locus",
  ega "IV 11.1.6" "case C = B",
  ega "IV 11.3.3" "wk assoc pts loc finite", sga "3 VIB 13.1" "(i) U open"]
theorem isOpen_flatLocus
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hS : ∀ s : S, ∃ W : S.Opens, s ∈ W ∧
      (schemeWeaklyAssociatedPoints S ∩ (W : Set S)).Finite) :
    IsOpen (flatLocus f F) := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨W, V, hW, hWA, hV, hVW, hxV⟩ := exists_affine_chart_of_locally_finite_weakAss f hS x
  let φ : Γ(S, W) ⟶ Γ(X, V) := f.appLE W V hVW
  let j : Spec Γ(X, V) ⟶ X := hV.fromSpec
  let _ : IsOpenImmersion j := hV.isOpenImmersion_fromSpec
  let G : (Spec Γ(X, V)).Modules := F.restrict j
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_restrictFunctor j F
  have : G.IsFiniteType := DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict j F
  have hjf : Spec.map φ ≫ hW.fromSpec = j ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f hW hV hVW
  have hO : IsOpen {q : Spec Γ(X, V) | IsFlatOverAt (j ≫ f).toLRSHom.toShHom G q} := by
    rw [← hjf]
    exact (isOpen_flatOverAt_spec_of_finite_weakAss hW φ
      (f.finitePresentation_appLE hW hV hVW) G hWA).1
  have heq : {q : Spec Γ(X, V) | IsFlatOverAt (j ≫ f).toLRSHom.toShHom G q} =
      j ⁻¹' flatLocus f F := Set.ext fun q => isFlatOverAt_restrict_iff j f F q
  refine ⟨j '' (j ⁻¹' flatLocus f F), Set.image_preimage_subset j _,
    j.isOpenEmbedding.isOpenMap _ (heq ▸ hO), ?_⟩
  obtain ⟨q, hq⟩ : x ∈ Set.range j := by
    rw [show Set.range j = _ from hV.range_fromSpec]
    exact hxV
  exact ⟨q, by simpa only [Set.mem_preimage, hq] using hx, hq⟩

end

end AlgebraicGeometry

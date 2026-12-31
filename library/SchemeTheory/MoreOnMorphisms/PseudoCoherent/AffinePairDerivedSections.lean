/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.DerivedSectionsUnbounded

/-!
# Relative pseudo-coherence of a complex on a pair of affine opens

## Main definitions

* `AlgebraicGeometry.pushforwardTildeMapDerivedCategoryIso`: for `Spec φ` a closed immersion,
  pushforward along `Spec φ` corresponds to restriction of scalars along `φ` on derived categories.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_mapDerivedCategory_tilde_iff`: an object of
  `D(R)` is `m`-pseudo-coherent if and only if the object of `D(𝒪_{Spec R})` that it gives is.
* `AlgebraicGeometry.affinePairDerivedTildeComparison`: if `E` on `U` is given by an object `K` of
  `D(Γ(X, U))`, then `E` is `m`-pseudo-coherent on `(U, V)` if and only if `K` is relative to `Γ(S,
  V)`.
* `AlgebraicGeometry.isPseudoCoherentFromOnAffinePair_iff_derivedSectionsPseudoCoherentOn'`: this
  for `K = RΓ(U, E)`.

## References

* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 065H](https://stacks.math.columbia.edu/tag/065H)
* [Stacks Project, Tag 065I](https://stacks.math.columbia.edu/tag/065I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Let `Spec φ` be a closed immersion, for `φ : R ⟶ S`.  On derived categories, the functor `N ↦ Ñ`
followed by pushforward along `Spec φ` is restriction of scalars along `φ` followed by `M ↦ M̃`. -/
public def pushforwardTildeMapDerivedCategoryIso (R S : CommRingCat.{u}) (φ : R ⟶ S)
    [IsClosedImmersion (Spec.map φ)] :
    (tilde.functor S).mapDerivedCategory ⋙
        (Scheme.Modules.pushforward (Spec.map φ)).mapDerivedCategory ≅
      (ModuleCat.restrictScalars φ.hom).mapDerivedCategory ⋙
        (tilde.functor R).mapDerivedCategory :=
  Dualizing.mapDerivedCategoryCompNatIso _ _ _
    (Iso.refl (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (pushforwardTildeIso R S φ) ≪≫
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _
      (Iso.refl (ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R))).symm

namespace RingedSpace

/-- An object of `D(R)` is `m`-pseudo-coherent if and only if the object of `D(𝒪_{Spec R})` that it
gives is. See also [SGA 6, I 2.13]. -/
public theorem isPseudoCoherentFrom_mapDerivedCategory_tilde_iff {R : CommRingCat.{u}}
    (K : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) :
    IsPseudoCoherentFrom (X := (Spec R).toRingedSpace)
        ((tilde.functor R).mapDerivedCategory.obj K) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom K m := by
  let M : CochainComplex (ModuleCat.{u} R) ℤ := DerivedCategory.Q.objPreimage K
  have e : DerivedCategory.Q.obj M ≅ K := DerivedCategory.Q.objObjPreimageIso K
  have e' : DerivedCategory.Q.obj (DCAG.AffineTilde.tildeComplex M) ≅
      (tilde.functor R).mapDerivedCategory.obj K :=
    ((tilde.functor R).mapDerivedCategoryFactors.app M).symm ≪≫
      (tilde.functor R).mapDerivedCategory.mapIso e
  exact ⟨fun h ↦
      (DCAG.AffineTilde.isPseudoCoherentFrom_of_isPseudoCoherentFrom_tildeComplex M m
        (h.of_iso e'.symm)).of_iso e,
    fun h ↦
      (DCAG.AffineTilde.isPseudoCoherentFrom_tildeComplex M m (h.of_iso e.symm)).of_iso e'⟩

end RingedSpace

namespace Scheme.Modules

/-- Let `Spec φ` be a closed immersion, for `φ : R ⟶ S`, and `K` in `D(S)`.  The pushforward along
`Spec φ` of the object of `D(𝒪_{Spec S})` given by `K` is `m`-pseudo-coherent if and only if `K` is
over `R`. -/
public theorem isPseudoCoherentFromAfterPushforward_specMap_derivedTilde_iff
    {R S : CommRingCat.{u}} (φ : R ⟶ S) [IsClosedImmersion (Spec.map φ)]
    (K : DerivedCategory (ModuleCat.{u} S)) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward (Spec.map φ)
        ((tilde.functor S).mapDerivedCategory.obj K) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.obj K) m := by
  rw [isPseudoCoherentFromAfterPushforward_iff,
    ← RingedSpace.isPseudoCoherentFrom_mapDerivedCategory_tilde_iff]
  exact ⟨fun h ↦ h.of_iso ((pushforwardTildeMapDerivedCategoryIso R S φ).app K),
    fun h ↦ h.of_iso ((pushforwardTildeMapDerivedCategoryIso R S φ).app K).symm⟩

/-- Let the closed immersion `U ⟶ 𝔸ⁿ_V` be given by `α : Γ(S, V)[x₁, …, xₙ] → Γ(X, U)`, and `K` in
`D(Γ(X, U))`.  The pushforward of the object of `D(𝒪_U)` given by `K` is `m`-pseudo-coherent if and
only if `K` is over `Γ(S, V)[x₁, …, xₙ]`. -/
public theorem isPseudoCoherentFromAfterPushforward_derivedTilde_iff {X S : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    {n : ℕ} (i : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion i]
    (α : CommRingCat.of (MvPolynomial (Fin n) Γ(S, V)) ⟶ Γ(X, U))
    (hα : Spec.map α = hU.isoSpec.inv ≫ i ≫ (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom)
    (K : DerivedCategory (ModuleCat.{u} Γ(X, U))) (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward i
        ((pushforward hU.isoSpec.inv).mapDerivedCategory.obj
          ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K)) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((ModuleCat.restrictScalars (CommRingCat.Hom.hom α)).mapDerivedCategory.obj K) m := by
  have : IsClosedImmersion (Spec.map α) := by rw [hα]; infer_instance
  have hα' : (hU.isoSpec.inv ≫ i) ≫ (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom =
      Spec.map α := (Category.assoc _ _ _).trans hα.symm
  refine (isPseudoCoherentFromAfterPushforward_precomp_isIso_iff hU.isoSpec.inv i
    ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K) m).symm.trans ?_
  refine (isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff (hU.isoSpec.inv ≫ i)
    (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom _ m).symm.trans ?_
  refine (isPseudoCoherentFromAfterPushforward_congr hα' _ m).trans ?_
  exact isPseudoCoherentFromAfterPushforward_specMap_derivedTilde_iff α K m

end Scheme.Modules

/-- A closed immersion `U ⟶ 𝔸ⁿ_V` over `V` is given by a surjection of `Γ(S, V)`-algebras `Γ(S,
V)[x₁, …, xₙ] → Γ(X, U)`, and for `K` in `D(Γ(X, U))` the pushforward of the object given by `K` is
`m`-pseudo-coherent if and only if `K` is over `Γ(S, V)[x₁, …, xₙ]`. -/
public theorem exists_algHom_isPseudoCoherentFromAfterPushforward_derivedTilde_iff
    {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens}
    (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) [Algebra Γ(S, V) Γ(X, U)]
    (halg : algebraMap Γ(S, V) Γ(X, U) = (f.appLE V U e).hom)
    {n : ℕ} (i : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion i]
    (hi : i ≫ (AffineSpace.over (ULift.{u} (Fin n)) V.toScheme).hom = f.resLE V U e)
    (K : DerivedCategory (ModuleCat.{u} Γ(X, U))) (m : ℤ) :
    ∃ α : MvPolynomial (Fin n) Γ(S, V) →ₐ[Γ(S, V)] Γ(X, U), Function.Surjective α ∧
      (Scheme.Modules.IsPseudoCoherentFromAfterPushforward i
          ((Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
            ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K)) m ↔
        DCAG.PseudoCoherence.IsPseudoCoherentFrom
          ((ModuleCat.restrictScalars α.toRingHom).mapDerivedCategory.obj K) m) := by
  obtain ⟨α, hsurj, hC, hspec⟩ :=
    exists_ringHom_of_isClosedImmersion_affineSpace_resLE f hU hV e i hi
  refine ⟨{ CommRingCat.Hom.hom α with commutes' := fun r ↦ ?_ }, hsurj,
    Scheme.Modules.isPseudoCoherentFromAfterPushforward_derivedTilde_iff hU hV i α hspec K m⟩
  rw [MvPolynomial.algebraMap_eq, halg]
  exact congrArg (fun g ↦ (CommRingCat.Hom.hom g) r) hC

/-- Let `E` on the affine open `U` be given by `K` in `D(Γ(X, U))`.  Then `E` is `m`-pseudo-coherent
on `(U, V)` if and only if `K` is `m`-pseudo-coherent relative to `Γ(S, V)`. -/
public theorem affinePairDerivedTildeComparison {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules) (m : ℤ) {U : X.Opens}
    (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V)
    (K : DerivedCategory (ModuleCat.{u} Γ(X, U)))
    (hEK : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E ≅
      (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
        ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K)) :
    f.IsPseudoCoherentFromOnAffinePair E m ⟨U, hU⟩ ⟨V, hV⟩ e ↔
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      letI : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
      PseudoCoherence.IsRelativelyPseudoCoherentFrom (R := Γ(S, V)) (A := Γ(X, U)) K m := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  have hpres := (PseudoCoherence.isPseudoCoherentFrom_polynomialPresentation_independent.{u, u, u}
    (R := Γ(S, V)) (A := Γ(X, U)) K m).1
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨N, j, hcj, hoverj, hpc⟩ := hL
    obtain ⟨α, hα, hiff⟩ := exists_algHom_isPseudoCoherentFromAfterPushforward_derivedTilde_iff
      f hU hV e rfl j hoverj K m
    exact hpres.mp ⟨N, α, hα, hiff.mp
      ((Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff_of_iso j hEK m).mp hpc)⟩
  · obtain ⟨N, j, hcj, hoverj⟩ := exists_isClosedImmersion_affineSpace_resLE f ⟨V, hV⟩ ⟨U, hU⟩ e
    obtain ⟨α, hα, hiff⟩ := exists_algHom_isPseudoCoherentFromAfterPushforward_derivedTilde_iff
      f hU hV e rfl j hoverj K m
    exact ⟨N, j, hcj, hoverj, (Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff_of_iso j
      hEK m).mpr (hiff.mpr (hR N α hα))⟩

/-- Let `E` on the affine open `U` be given by `K ≅ RΓ(U, E)`.  Then `E` is `m`-pseudo-coherent on
`(U, V)` if and only if `RΓ(U, E)` is `m`-pseudo-coherent relative to `Γ(S, V)`. -/
public theorem isPseudoCoherentFromOnAffinePair_iff_derivedSectionsPseudoCoherentOn'
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (m : ℤ) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) (K : DerivedCategory (ModuleCat.{u} Γ(X, U)))
    (hEK : (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj E ≅
      (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
        ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K))
    (hKΓ : K ≅ (derivedSectionsUnbounded X U).obj E) :
    f.IsPseudoCoherentFromOnAffinePair E m ⟨U, hU⟩ ⟨V, hV⟩ e ↔
      f.DerivedSectionsPseudoCoherentOn' E m hU hV e := by
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  exact (affinePairDerivedTildeComparison f E m hU hV e K hEK).trans
    ⟨PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso hKΓ m,
      PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso hKΓ.symm m⟩

end AlgebraicGeometry

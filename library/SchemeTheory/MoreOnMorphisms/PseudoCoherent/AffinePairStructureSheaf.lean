/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffinePairStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairs
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.SideCondition

/-!
# Relative pseudo-coherence of the structure sheaf on a pair of affine opens

## Main definitions

* `AlgebraicGeometry.AffineSpace.isoSpecFinOfIso`: affine `n`-space over `W ≅ Spec R` as the
  spectrum of `R[x₁, …, xₙ]`.

## Main results

* `AlgebraicGeometry.exists_ringHom_of_isClosedImmersion_affineSpace_resLE`: a closed immersion `U ⟶
  𝔸ⁿ_V` over an affine open `V` is given by a surjection `Γ(S, V)[x₁, …, xₙ] → Γ(X, U)`.
* `AlgebraicGeometry.affinePairStructureSheafComparison`: on a pair of affine opens, `𝒪_X` is
  `m`-pseudo-coherent relative to the base if and only if `Γ(X, U)` is relative to `Γ(S, V)`.

## References

* [Stacks Project, Tag 09VF](https://stacks.math.columbia.edu/tag/09VF)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 065H](https://stacks.math.columbia.edu/tag/065H)
* [Stacks Project, Tag 065I](https://stacks.math.columbia.edu/tag/065I)
* [Stacks Project, Tag 08E7](https://stacks.math.columbia.edu/tag/08E7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AffineSpace

/-- Affine `n`-space over `W ≅ Spec R` is the spectrum of `R[x₁, …, xₙ]`.  See also [EGA IV,
13.3.1], [EGA IV, 2.4.7]. -/
public def isoSpecFinOfIso (n : ℕ) {W : Scheme.{u}} {R : CommRingCat.{u}} (w : W ≅ Spec R) :
    AffineSpace (ULift.{u} (Fin n)) W ≅ Spec (CommRingCat.of (MvPolynomial (Fin n) R)) :=
  { hom := map (ULift.{u} (Fin n)) w.hom
    inv := map (ULift.{u} (Fin n)) w.inv
    hom_inv_id := by rw [← map_comp, w.hom_inv_id, map_id]
    inv_hom_id := by rw [← map_comp, w.inv_hom_id, map_id] } ≪≫
  SpecIso (ULift.{u} (Fin n)) R ≪≫
  { hom := Spec.map (mvPolynomialFinUliftIso n R).hom
    inv := Spec.map (mvPolynomialFinUliftIso n R).inv
    hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
    inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }

/-- The isomorphism `isoSpecFinOfIso` is compatible with the structure morphisms. -/
public theorem isoSpecFinOfIso_inv_over (n : ℕ) {W : Scheme.{u}} {R : CommRingCat.{u}}
    (w : W ≅ Spec R) :
    (isoSpecFinOfIso n w).inv ≫ (AffineSpace.over (ULift.{u} (Fin n)) W).hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := R))) ≫ w.inv := by
  have hC : CommRingCat.ofHom (MvPolynomial.C (σ := ULift.{u} (Fin n)) (R := R)) ≫
      (mvPolynomialFinUliftIso n R).inv =
      CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := R)) := by
    ext r
    simp [mvPolynomialFinUliftIso]
  rw [isoSpecFinOfIso, over_hom_eq]
  simp only [Iso.trans_inv, Category.assoc, map_over, SpecIso_inv_over_assoc,
    ← Spec.map_comp_assoc, hC]

end AffineSpace

/-- For affine opens `U ⊆ f⁻¹ V`, a closed immersion `U ⟶ 𝔸ⁿ_V` over `V` is given by a surjection
`Γ(S, V)[x₁, …, xₙ] → Γ(X, U)` over `Γ(S, V)`. -/
public theorem exists_ringHom_of_isClosedImmersion_affineSpace_resLE {X S : Scheme.{u}} (f : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V)
    {n : ℕ} (i : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion i]
    (hi : i ≫ (AffineSpace.over (ULift.{u} (Fin n)) V.toScheme).hom = f.resLE V U e) :
    ∃ α : CommRingCat.of (MvPolynomial (Fin n) Γ(S, V)) ⟶ Γ(X, U),
      Function.Surjective (CommRingCat.Hom.hom α) ∧
        CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(S, V))) ≫ α = f.appLE V U e ∧
        Spec.map α = hU.isoSpec.inv ≫ i ≫ (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom := by
  set g := hU.isoSpec.inv ≫ i ≫ (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom with hg
  have hmap := Spec.map_preimage g
  have hkey : g ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := Γ(S, V)))) =
      Spec.map (f.appLE V U e) := by
    rw [hg, ← cancel_mono hV.isoSpec.inv, Category.assoc,
      ← AffineSpace.isoSpecFinOfIso_inv_over n hV.isoSpec, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc, hi]
    have hnat : hU.isoSpec.hom ≫ Spec.map (f.appLE V U e) =
        f.resLE V U e ≫ hV.isoSpec.hom := by
      rw [hU.isoSpec_hom, hV.isoSpec_hom]
      exact Scheme.Opens.toSpecΓ_SpecMap_appLE f V U e
    rw [Iso.inv_comp_eq, ← Category.assoc, hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hsurj : Function.Surjective (CommRingCat.Hom.hom (Spec.preimage g)) := by
    have hnat := Scheme.ΓSpecIso_naturality (Spec.preimage g)
    rw [hmap] at hnat
    have hq : Function.Surjective (CommRingCat.Hom.hom g.appTop) :=
      Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top _)
    have heq := congrArg (fun g ↦ (CommRingCat.Hom.hom g : _ → _)) hnat
    simp only [CommRingCat.hom_comp, RingHom.coe_comp] at heq
    have hcomp : Function.Surjective
        ((CommRingCat.Hom.hom (Spec.preimage g)) ∘
          (CommRingCat.Hom.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) Γ(S, V)))).hom))) :=
      heq ▸ ((ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso Γ(X, U)).hom)).2.comp hq)
    exact hcomp.of_comp
  refine ⟨Spec.preimage g, hsurj, ?_, hmap⟩
  exact Spec.map_injective (by rwa [Spec.map_comp, hmap])

namespace Scheme.Modules

/-- Let the closed immersion `U ⟶ 𝔸ⁿ_V` be given by `α : Γ(S, V)[x₁, …, xₙ] → Γ(X, U)`.  The
pushforward of `𝒪_U` is `m`-pseudo-coherent if and only if `Γ(X, U)` is an `m`-pseudo-coherent
module over `Γ(S, V)[x₁, …, xₙ]`. -/
public theorem isPseudoCoherentFromAfterPushforward_restrictUnit_iff
    {X S : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    {n : ℕ} (i : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion i]
    (α : CommRingCat.of (MvPolynomial (Fin n) Γ(S, V)) ⟶ Γ(X, U))
    (hα : Spec.map α = hU.isoSpec.inv ≫ i ≫ (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom)
    (m : ℤ) :
    IsPseudoCoherentFromAfterPushforward i
        ((restrictFunctor U.ι).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj
            (SheafOfModules.unit X.ringCatSheaf))) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((ModuleCat.restrictScalars (CommRingCat.Hom.hom α)).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, U)) 0).obj
            (ModuleCat.of Γ(X, U) Γ(X, U)))) m := by
  have : IsClosedImmersion (Spec.map α) := by rw [hα]; infer_instance
  have eU := (Functor.mapDerivedCategorySingleFunctor (restrictFunctor U.ι) 0).app
      (SheafOfModules.unit X.ringCatSheaf) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (restrictUnitIso U.ι)
  refine (isPseudoCoherentFromAfterPushforward_iff_of_iso i eU m).trans ?_
  refine (isPseudoCoherentFromAfterPushforward_iff_of_iso i
    (((pushforward hU.isoSpec.inv).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (pushforwardUnitIso hU.isoSpec.inv)) m).symm.trans
        ?_
  refine (isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff i
    (AffineSpace.isoSpecFinOfIso n hV.isoSpec).hom _ m).symm.trans ?_
  refine (isPseudoCoherentFromAfterPushforward_precomp_isIso_iff hU.isoSpec.inv _ _ m).symm.trans ?_
  refine (isPseudoCoherentFromAfterPushforward_congr hα.symm _ m).trans ?_
  refine (AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_specMap_tilde_iff α
    (ModuleCat.of _ _) m).trans ?_
  have esc := (Functor.mapDerivedCategorySingleFunctor
    (ModuleCat.restrictScalars (CommRingCat.Hom.hom α)) 0).app (ModuleCat.of Γ(X, U) Γ(X, U))
  exact ⟨fun h ↦ h.of_iso esc.symm, fun h ↦ h.of_iso esc⟩

end Scheme.Modules

/-- A closed immersion `U ⟶ 𝔸ⁿ_V` over `V` is given by a surjection of `Γ(S, V)`-algebras `Γ(S,
V)[x₁, …, xₙ] → Γ(X, U)`, and the pushforward of `𝒪_U` is `m`-pseudo-coherent if and only if `Γ(X,
U)` is over `Γ(S, V)[x₁, …, xₙ]`. -/
public theorem exists_algHom_isPseudoCoherentFromAfterPushforward_iff {X S : Scheme.{u}}
    (f : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ f ⁻¹ᵁ V) [Algebra Γ(S, V) Γ(X, U)]
    (halg : algebraMap Γ(S, V) Γ(X, U) = (f.appLE V U e).hom)
    {n : ℕ} (i : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion i]
    (hi : i ≫ (AffineSpace.over (ULift.{u} (Fin n)) V.toScheme).hom = f.resLE V U e) (m : ℤ) :
    ∃ α : MvPolynomial (Fin n) Γ(S, V) →ₐ[Γ(S, V)] Γ(X, U), Function.Surjective α ∧
      (Scheme.Modules.IsPseudoCoherentFromAfterPushforward i
          ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj
              (SheafOfModules.unit X.ringCatSheaf))) m ↔
        DCAG.PseudoCoherence.IsPseudoCoherentFrom
          ((ModuleCat.restrictScalars α.toRingHom).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, U)) 0).obj
              (ModuleCat.of Γ(X, U) Γ(X, U)))) m) := by
  obtain ⟨α, hsurj, hC, hspec⟩ :=
    exists_ringHom_of_isClosedImmersion_affineSpace_resLE f hU hV e i hi
  refine ⟨{ CommRingCat.Hom.hom α with commutes' := fun r ↦ ?_ }, hsurj,
    Scheme.Modules.isPseudoCoherentFromAfterPushforward_restrictUnit_iff
      hU hV i α hspec m⟩
  rw [MvPolynomial.algebraMap_eq, halg]
  exact congrArg (fun g ↦ (CommRingCat.Hom.hom g) r) hC

/-- For affine opens `U ⊆ f⁻¹ V`, the pushforward of `𝒪_U` along some closed immersion into an
affine space over `V` is `m`-pseudo-coherent if and only if `Γ(X, U)`, as a module over itself, is
`m`-pseudo-coherent relative to `Γ(S, V)`. -/
public theorem affinePairStructureSheafComparison {X S : Scheme.{u}} (f : X ⟶ S) :
    AffinePairStructureSheafComparison f := by
  intro hft m U hU V hV e
  let _ : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
  have _ : Algebra.FiniteType Γ(S, V) Γ(X, U) := algebraFiniteType_appLE f U hU V hV e
  have hpres := (PseudoCoherence.isPseudoCoherentFrom_polynomialPresentation_independent.{u, u, u}
    (R := Γ(S, V)) (A := Γ(X, U))
    ((DerivedCategory.singleFunctor (ModuleCat.{u} Γ(X, U)) 0).obj
      (ModuleCat.of Γ(X, U) Γ(X, U))) m).1
  refine ⟨fun hL ↦ ?_, fun hR ↦ ?_⟩
  · obtain ⟨N, j, hcj, hoverj, hpc⟩ := hL
    obtain ⟨α, hα, hiff⟩ := exists_algHom_isPseudoCoherentFromAfterPushforward_iff f hU hV e rfl
      j hoverj m
    exact hpres.mp ⟨N, α, hα, hiff.mp hpc⟩
  · obtain ⟨N, j, hcj, hoverj⟩ := exists_isClosedImmersion_affineSpace_resLE f ⟨V, hV⟩ ⟨U, hU⟩ e
    obtain ⟨α, hα, hiff⟩ := exists_algHom_isPseudoCoherentFromAfterPushforward_iff f hU hV e rfl
      j hoverj m
    exact ⟨N, j, hcj, hoverj, hiff.mpr (hR N α hα)⟩

end AlgebraicGeometry

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Approximation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ElementaryDistinguishedSquareCover
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplementClauses
import Preliminaries.Tags.StacksAttribute

/-!
# Approximation across an elementary distinguished square

Let `(U ⊆ X, j : V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme
`S` and set `T₀ = |X| \ |U|`.

Approximation holds for a triple `(T, E, m)` if there is a morphism to `E` from a perfect object
supported on `T` that is an isomorphism on `Hⁱ` for `i > m` and surjective on `Hᵐ`
(`AlgebraicGeometry.Space.ApproximationHolds`, [Stacks, Tag 08HI]).

* If `E` is a perfect object of `D(𝒪_V)` supported on `j^{-1}T₀`, then `Rj_*E` is perfect ([Stacks,
  Tag 08HK]).
* If `T ⊆ T₀`, approximation holds for `(j^{-1}T, E|_V, m)` and `Hⁱ(E)` is supported on `T` for `i ≥
  m`, then approximation holds for `(T, E, m)` ([Stacks, Tag 08HL]).

## Implementation notes

`T` is an arbitrary subset of `|X| \ |U|`; in the source `T` is closed. The restriction `E|_V` is
the image of `E` under `AlgebraicGeometry.Space.quasicoherentDerivedEtalePullback`, the derived
pullback along an étale morphism on complexes with quasi-coherent cohomology.

## References

* [Stacks Project, Tag 08HK](https://stacks.math.columbia.edu/tag/08HK)
* [Stacks Project, Tag 08HL](https://stacks.math.columbia.edu/tag/08HL)
* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
* [Stacks Project, Tag 08GU](https://stacks.math.columbia.edu/tag/08GU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify smallEtaleRingedSite_wEqualsLocallyBijective

section Square

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- **The extension by zero of a perfect object supported on `j^{-1}T₀` is perfect.** -/
theorem isPerfect_lowerShriek_of_cohomologySupportedOn
    (P : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (hP : (smallEtaleRingedSite B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2).IsPerfect P)
    (hPs : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (edsEtalePreimageComplementPoints B S hS hsq) P) :
    (smallEtaleRingedSite B S hS W.1 W.2).IsPerfect
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj P) := by
  have hunit := isIso_unit_mapDerivedCategory_lowerShriek_of_cohomologySupportedOn B S hS hsq P hPs
  refine isPerfect_of_isPerfect_edsRestrict B S hS hsq _
    (RingedSite.isPerfect_of_isZero _
      (isZero_edsOpen_and_edsInter_of_cohomologySupportedOn B S hS hsq _
        (cohomologySupportedOn_lowerShriek_of_cohomologySupportedOn B S hS hsq P hPs)).1) ?_
  exact RingedSite.IsPerfect.of_iso _ hP (asIso ((etaleModuleLowerShriekAdjunction B S hS
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app P))

/-- The truncation `E ⟶ τ_{≥m}E` of an object of a derived category, with its two properties: it
is an isomorphism on `Hⁱ` for `i ≥ m`, and `τ_{≥m}E` has no cohomology below `m`. -/
theorem exists_truncGE {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (E : DerivedCategory C) (m : ℤ) :
    ∃ (τ : DerivedCategory C) (π : E ⟶ τ),
      (∀ i : ℤ, m ≤ i → IsIso ((DerivedCategory.homologyFunctor C i).map π)) ∧
        ∀ i : ℤ, i < m → IsZero ((DerivedCategory.homologyFunctor C i).obj τ) := by
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := DerivedCategory.Q.objObjPreimageIso E
  refine ⟨DerivedCategory.Q.obj (K.truncGE m), e.inv ≫ DerivedCategory.Q.map (K.πTruncGE m),
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 : IsIso ((DerivedCategory.homologyFunctor C i).map
        (DerivedCategory.Q.map (K.πTruncGE m))) := by
      rw [← Functor.comp_map, NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C i)]
      exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 (K.quasiIsoAt_πTruncGE m i hi)
    rw [Functor.map_comp]
    infer_instance
  · exact ((DerivedCategory.homologyFunctorFactors C i).app (K.truncGE m)).isZero_iff.2
      (CochainComplex.isZero_of_isGE (K.truncGE m) m i hi)

/-- **The counit of extension by zero is an isomorphism on cohomology from the degree on which the
support condition holds.**  If `Hⁱ(E)` is supported on `T₀ = |X| \ |U|` for every `i ≥ m`, then
the counit `j_!(E|_V) ⟶ E` is an isomorphism on `Hⁱ` for every `i ≥ m`. -/
theorem isIso_homology_counit_of_supportedFrom (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (m : ℤ)
    (hsupp : ∀ i : ℤ, m ≤ i →
      supportOfSheaf B S hS W.1
        ((SheafOfModules.toSheaf
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))).obj
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).obj E)) ⊆
        edsComplementPoints B S hS Uo)
    (i : ℤ) (hi : m ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).map
      ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.counit.app E)) := by
  let adj := (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  let sh := etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
  let r := etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)
  let H := fun k : ℤ ↦ DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) k
  obtain ⟨τ, π, hπ, hτ⟩ := exists_truncGE E m
  have hτs : CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo) τ := by
    intro k
    rcases lt_or_ge k m with hk | hk
    · have h0 := (supportOfSheaf_eq_empty_iff_isZero B S hS W _).2 (hτ k hk)
      exact fun x hx ↦ absurd (h0.le hx) (Set.notMem_empty x)
    · have := hπ k hk
      exact fun x hx ↦ hsupp k hk
        ((supportOfSheaf_eq_of_iso B S hS W (asIso ((H k).map π))).ge hx)
  have hcτ : IsIso (adj.mapDerivedCategory.counit.app τ) :=
    isIso_counit_derivedRestrict_of_cohomologySupportedOn B S hS hsq adj.mapDerivedCategory τ hτs
  have hπi := hπ i hi
  have h1 : IsIso ((DerivedCategory.homologyFunctor _ i).map (r.mapDerivedCategory.map π)) :=
    (r.isIso_homologyFunctor_map_mapDerivedCategory_map_iff π i).2 inferInstance
  have hrπ : IsIso ((H i).map (sh.mapDerivedCategory.map (r.mapDerivedCategory.map π))) :=
    (sh.isIso_homologyFunctor_map_mapDerivedCategory_map_iff _ i).2 inferInstance
  have hcomp := congrArg (H i).map (adj.mapDerivedCategory.counit.naturality π)
  simp only [Functor.comp_map, Functor.id_map, Functor.map_comp] at hcomp
  have : IsIso ((H i).map (adj.mapDerivedCategory.counit.app E) ≫ (H i).map π) := by
    rw [← hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((H i).map π)

/-- **Approximation from the étale part of an elementary distinguished square.**  Let `(U ⊆ X, j : V
⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme `S`, let `T ⊆ |X| \
|U|`, let `E` be an object of `D_QCoh(𝒪_X)` and `m` an integer.  If

1. approximation holds for `(j^{-1}T, E|_V, m)`, and
2. the sheaves `Hⁱ(E)` for `i ≥ m` are supported on `T`,

then approximation holds for `(T, E, m)`: there is a morphism to `E` from a perfect object supported
on `T` that is an isomorphism on `Hⁱ` for `i > m` and surjective on `Hᵐ` ([Stacks, Tag 08HL]). -/
@[stacks 08HL "for an elementary distinguished square (U ⊆ X, j : V ⟶ X), T ⊆ |X| \\ |U| and a
triple (T, E, m): approximation for (j^{-1}T, E|_V, m) with E|_V = quasicoherentDerivedEtalePullback
of E, together with H^i(E) supported on T for i ≥ m, gives approximation for (T, E, m); nothing
else is bound. T is any subset of |X| \\ |U|, closedness being unused"]
theorem approximationHolds_of_approximationHolds_edsEtale
    (T : Set (points B S hS W.1)) (hTU : T ⊆ edsComplementPoints B S hS Uo)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) (m : ℤ)
    (happrox : ApproximationHolds B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2
      (pointsMap B S hS (edsEtale B S hS hsq).1 (edsEtaleHom B S hS hsq).hom ⁻¹' T)
      ((quasicoherentDerivedEtalePullback B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).obj E) m)
    (hsupp : ∀ i : ℤ, m ≤ i →
      supportOfSheaf B S hS W.1
        ((SheafOfModules.toSheaf
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))).obj
          ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) i).obj E.obj)) ⊆ T) :
    ApproximationHolds B S hS W.1 W.2 T E m := by
  let adj := etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)
  let sh := etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
  obtain ⟨P, hPperf, hPsupp, α, hαiso, hαepi⟩ := happrox
  have hPsupp' : CohomologySupportedOn B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2 (edsEtalePreimageComplementPoints B S hS hsq) P :=
    CohomologySupportedOn.mono B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 hPsupp
      (Set.preimage_mono hTU)
  let c : sh.mapDerivedCategory.obj ((quasicoherentDerivedEtalePullback B S hS
      (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)).obj E).obj ⟶ E.obj :=
    adj.mapDerivedCategory.counit.app E.obj
  have hcounit := isIso_homology_counit_of_supportedFrom B S hS hsq E.obj m
    fun i hi ↦ (hsupp i hi).trans hTU
  refine ⟨sh.mapDerivedCategory.obj P,
    isPerfect_lowerShriek_of_cohomologySupportedOn B S hS hsq P hPperf hPsupp',
    cohomologySupportedOn_mapDerivedCategory_etaleModuleLowerShriek B S hS
      (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq) P T hPsupp,
    sh.mapDerivedCategory.map α ≫ c, ?_, ?_⟩
  · intro i hi
    have h₁ := sh.isIso_homologyFunctor_map_mapDerivedCategory_map α i (hαiso i hi)
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' h₁ (hcounit i hi.le)
  · have h₁ : Epi ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS W.1 W.2) m).map
        (sh.mapDerivedCategory.map α)) :=
      sh.epi_homologyFunctor_map_mapDerivedCategory_map α m hαepi
    rw [Functor.map_comp]
    exact epi_comp' h₁ (@IsIso.epi_of_iso _ _ _ _ _ (hcounit m le_rfl))

end Square

end AlgebraicGeometry.Space

end

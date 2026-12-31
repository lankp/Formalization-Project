/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/FiniteFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-finite morphisms of affine schemes

A quasi-finite morphism of affine schemes is an open immersion into an affine scheme followed by a
finite morphism.

## Main results

* `AlgebraicGeometry.isOpenImmersion_SpecMap_of_forall_exists_awayMap_bijective`,
  `AlgebraicGeometry.isOpenImmersion_SpecMap_of_isOpenEmbedding_comap`: criteria for a morphism of
  affine schemes to be an open immersion.
* `AlgebraicGeometry.exists_isOpenImmersion_isFinite_factorization`: the factorization.

## References

* [Stacks Project, Tag 03GU](https://stacks.math.columbia.edu/tag/03GU)
* [Stacks Project, Tag 00QB](https://stacks.math.columbia.edu/tag/00QB)
-/

@[expose] public section

open CategoryTheory Topology

universe u

namespace AlgebraicGeometry

/-- A morphism `Spec B ⟶ Spec A` is an open immersion if it is injective on points and every point
`q` of `Spec B` has an `a : A` with `φ a ∉ q` such that `A_a ⟶ B_{φ a}` is bijective. -/
public theorem isOpenImmersion_SpecMap_of_forall_exists_awayMap_bijective
    {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hinj : Function.Injective (PrimeSpectrum.comap φ.hom))
    (h : ∀ q : PrimeSpectrum B, ∃ a : A, φ.hom a ∉ q.asIdeal ∧
      Function.Bijective (Localization.awayMap φ.hom a)) :
    IsOpenImmersion (Spec.map φ) := by
  refine IsOpenImmersion.of_forall_source_exists _ (fun x y hxy => hinj hxy) fun q => ?_
  obtain ⟨a, haq, hbij⟩ := h q
  have hring : (Localization.awayMap φ.hom a).comp (algebraMap A (Localization.Away a))
      = (algebraMap B (Localization.Away (φ.hom a))).comp φ.hom := by
    unfold Localization.awayMap IsLocalization.Away.map
    exact IsLocalization.map_comp _
  have hcat : φ ≫ CommRingCat.ofHom (algebraMap B (Localization.Away (φ.hom a)))
      = CommRingCat.ofHom (algebraMap A (Localization.Away a)) ≫
        CommRingCat.ofHom (Localization.awayMap φ.hom a) :=
    CommRingCat.hom_ext (by simpa using hring.symm)
  refine ⟨Spec (.of (Localization.Away (φ.hom a))),
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (φ.hom a)))), inferInstance,
    ?_, ?_⟩
  · change q ∈ (Spec.map (CommRingCat.ofHom
      (algebraMap B (Localization.Away (φ.hom a))))).opensRange
    rw [Scheme.Hom.opensRange_localizationAway]
    exact haq
  · have : IsIso (CommRingCat.ofHom (Localization.awayMap φ.hom a)) :=
      (RingEquiv.ofBijective _ hbij).toCommRingCatIso.isIso_hom
    rw [← Spec.map_comp, hcat, Spec.map_comp]
    infer_instance

/-- A morphism `Spec B ⟶ Spec A` is an open immersion if it is an open embedding of topological
spaces and `A_a ⟶ B_{φ a}` is bijective for every `a : A` whose basic open lies in the image. -/
public theorem isOpenImmersion_SpecMap_of_isOpenEmbedding_comap
    {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hemb : IsOpenEmbedding (PrimeSpectrum.comap φ.hom))
    (h : ∀ a : A, (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
        ⊆ Set.range (PrimeSpectrum.comap φ.hom) →
      Function.Bijective (Localization.awayMap φ.hom a)) :
    IsOpenImmersion (Spec.map φ) := by
  refine isOpenImmersion_SpecMap_of_forall_exists_awayMap_bijective φ hemb.injective fun q => ?_
  obtain ⟨-, ⟨a, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (Set.mem_range_self (f := PrimeSpectrum.comap φ.hom) q) hemb.isOpen_range
  exact ⟨a, hmem, h a hsub⟩

/-- **Stacks 03GU.** A quasi-finite morphism `f : Y ⟶ X` of affine schemes is `j ≫ π` with an affine
scheme `Z`, an open immersion `j : Y ⟶ Z` and a finite morphism `π : Z ⟶ X`. Quasi-compactness of
`f` holds because `Y` is affine. -/
@[stacks 03GU,
  ega "IV 18.12.13" "affine case",
  ega "IV 8.12.6" "affine case",
  ega "III 4.4.3" "special case", sga "3 VIB 5.6.0" "(ii), special case"]
public theorem exists_isOpenImmersion_isFinite_factorization {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsAffine X] [IsAffine Y] [LocallyOfFiniteType f] [LocallyQuasiFinite f] :
    ∃ (Z : Scheme.{u}) (_ : IsAffine Z) (j : Y ⟶ Z) (π : Z ⟶ X),
      IsOpenImmersion j ∧ IsFinite π ∧ j ≫ π = f := by
  let _ : Algebra ↑Γ(X, ⊤) ↑Γ(Y, ⊤) := f.appTop.hom.toAlgebra
  have _ : Algebra.FiniteType ↑Γ(X, ⊤) ↑Γ(Y, ⊤) :=
    RingHom.finiteType_algebraMap.mp
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType).mp ‹_›)
  have _ : Algebra.QuasiFinite ↑Γ(X, ⊤) ↑Γ(Y, ⊤) :=
    RingHom.quasiFinite_algebraMap.mp
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyQuasiFinite).mp ‹_›)
  obtain ⟨T, -, hfin, hemb, hbij⟩ :=
    quasiFinite_exists_finite_subalgebra (R := ↑Γ(X, ⊤)) (S := ↑Γ(Y, ⊤))
  let ι : CommRingCat.of T ⟶ Γ(Y, ⊤) := CommRingCat.ofHom T.val.toRingHom
  let σ : Γ(X, ⊤) ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap ↑Γ(X, ⊤) T)
  have hστ : σ ≫ ι = f.appTop := by ext x; rfl
  have _ : IsOpenImmersion (Spec.map ι) :=
    isOpenImmersion_SpecMap_of_isOpenEmbedding_comap ι hemb hbij
  have _ : IsFinite (Spec.map σ) :=
    (IsFinite.SpecMap_iff σ).mpr (RingHom.finite_algebraMap.mpr hfin)
  refine ⟨Spec (CommRingCat.of T), inferInstance, Y.isoSpec.hom ≫ Spec.map ι,
    Spec.map σ ≫ X.isoSpec.inv, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc (Spec.map ι), ← Spec.map_comp, hστ,
    Scheme.isoSpec_inv_naturality, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end AlgebraicGeometry

end

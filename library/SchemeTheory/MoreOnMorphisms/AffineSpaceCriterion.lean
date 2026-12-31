/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/CohenMacaulay/AffineSpaceCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnMorphisms.FibreLocalRing
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ClosureRelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.ResidueField
public import SchemeTheory.Varieties.GeometricFieldChange.NoetherNormalization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohen–Macaulay morphisms and quasi-finite morphisms to affine space

## Main results

* `AlgebraicGeometry.exists_nat_topologicalKrullDimAt_fiber`: the local dimension of a fibre of a
  morphism locally of finite presentation is a natural number.
* `AlgebraicGeometry.isCohenMacaulayAt_tfae`: a flat morphism locally of finite presentation with
  fibre of dimension `n` at `x` is Cohen–Macaulay at `x` if and only if some, or every, morphism of
  a neighbourhood of `x` to affine `n`-space that is quasi-finite at `x` is flat at `x`.

## References

* [Stacks Project, Tag 0BUU](https://stacks.math.columbia.edu/tag/0BUU)
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- For a homomorphism of rings `P → A`, the morphism `Spec A ⟶ Spec P` is flat at a prime `q` if
and only if `A_q` is flat over `P`. -/
private theorem isFlatAt_specMap_iff {P A : Type u} [CommRing P] [CommRing A] [Algebra P A]
    (q : PrimeSpectrum A) :
    IsFlatAt (Spec.map (CommRingCat.ofHom (algebraMap P A))).toLRSHom.toShHom q ↔
      Module.Flat P (Localization.AtPrime q.asIdeal) := by
  let p := q.comap (algebraMap P A)
  have : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have h := RingHom.Flat.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap P A)) q)
  exact h.trans (Module.flat_iff_of_isLocalization (S := Localization.AtPrime p.asIdeal)
    p.asIdeal.primeCompl (Localization.AtPrime q.asIdeal))

/-- An open immersion `V ⟶ S` induces an open immersion of affine spaces. -/
private theorem isOpenImmersion_affineSpace_map (σ : Type u) {V S : Scheme.{u}} (j : V ⟶ S)
    [IsOpenImmersion j] : IsOpenImmersion (AffineSpace.map σ j) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (AffineSpace.isPullback_map (n := σ) j).flip inferInstance

/-- Let `i ≫ g = m ≫ j` with open immersions `i` and `j`, and let `g` be quasi-finite at the points
of the image of `i`.  Then `m` is locally quasi-finite. -/
private theorem locallyQuasiFinite_of_comp_eq {W X Y T : Scheme.{u}} (i : W ⟶ X) (g : X ⟶ T)
    (m : W ⟶ Y) (j : Y ⟶ T) [IsOpenImmersion i] [IsOpenImmersion j] [LocallyOfFiniteType g]
    (h : i ≫ g = m ≫ j) (hg : ∀ w, g.QuasiFiniteAt (i w)) : LocallyQuasiFinite m := by
  have : LocallyOfFiniteType (m ≫ j) := h ▸ inferInstance
  have : LocallyOfFiniteType m := locallyOfFiniteType_of_comp m j
  refine ((forall_quasiFiniteAt_iff m).mp fun w ↦
    ⟨finiteTypeAt_of_locallyOfFiniteType m w, ?_⟩).2
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff (g := j), ← h,
    Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion]
  exact hg w

/-- An `S`-morphism `g : X ⟶ 𝔸(σ; S)` is given on affine opens `U` of `X` and `V` of `S`, with `U`
over `V`, by a homomorphism `Γ(S, V)[σ] → Γ(X, U)` of algebras over `Γ(S, V)`. -/
private theorem exists_algHom_of_affineSpace {X S : Scheme.{u}} {σ : Type u} (f : X ⟶ S)
    (g : X ⟶ AffineSpace σ S) (hg : g ≫ (AffineSpace σ S ↘ S) = f) (V : S.affineOpens)
    (U : X.affineOpens) (hUV : U.1 ≤ f ⁻¹ᵁ V.1) :
    letI := (f.appLE V.1 U.1 hUV).hom.toAlgebra
    ∃ (φ : MvPolynomial σ Γ(S, V.1) →ₐ[Γ(S, V.1)] Γ(X, U.1))
      (j : Spec (.of (MvPolynomial σ Γ(S, V.1))) ⟶ AffineSpace σ S),
      IsOpenImmersion j ∧
        U.2.fromSpec ≫ g = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j := by
  let _ := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have := isOpenImmersion_affineSpace_map σ V.2.fromSpec
  let e := AffineSpace.SpecIso σ Γ(S, V.1)
  have H := AffineSpace.isPullback_map (n := σ) V.2.fromSpec
  let l := H.lift (U.2.fromSpec ≫ g) (Spec.map (f.appLE V.1 U.1 hUV)) <| by
    rw [Category.assoc, hg, IsAffineOpen.SpecMap_appLE_fromSpec f V.2 U.2 hUV]
  have hC : CommRingCat.ofHom MvPolynomial.C ≫ Spec.preimage (l ≫ e.hom) =
      f.appLE V.1 U.1 hUV := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← AffineSpace.SpecIso_inv_over, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact H.lift_snd _ _ _
  refine ⟨{ (Spec.preimage (l ≫ e.hom)).hom with
      commutes' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hC) },
    e.inv ≫ AffineSpace.map σ V.2.fromSpec, inferInstance, ?_⟩
  change _ = Spec.map (Spec.preimage (l ≫ e.hom)) ≫ _
  rw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]
  exact (H.lift_fst _ _ _).symm

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, with fibre of dimension `n` at a
point `x` of an affine open `U` over an affine open of `S`.  An `S`-morphism from `X` to affine
`n`-space that is quasi-finite at the points of `U` is flat at `x` if and only if the fibre of `f`
is Cohen–Macaulay at `x`. -/
private theorem isFlatAt_fromSpec_iff {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (V : S.affineOpens) (U : X.affineOpens)
    (hUV : U.1 ≤ f ⁻¹ᵁ V.1) (q : Spec Γ(X, U.1)) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f (U.2.fromSpec q))) (f.asFiber (U.2.fromSpec q)) =
      (n : WithBot ℕ∞))
    (g : X ⟶ AffineSpace (ULift.{u} (Fin n)) S) [LocallyOfFiniteType g]
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = f)
    (hq : ∀ z, g.QuasiFiniteAt (U.2.fromSpec z))
    [IsLocallyNoetherian (f.fiber (f (U.2.fromSpec q)))] :
    IsFlatAt g.toLRSHom.toShHom (U.2.fromSpec q) ↔
      IsCohenMacaulayLocalRing
        ((f.fiber (f (U.2.fromSpec q))).presheaf.stalk (f.asFiber (U.2.fromSpec q))) := by
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  let _ : Algebra Γ(S, V.1) Γ(X, U.1) := (f.appLE V.1 U.1 hUV).hom.toAlgebra
  have : Module.Flat Γ(S, V.1) Γ(X, U.1) := f.flat_appLE V.2 U.2 hUV
  have : Algebra.FinitePresentation Γ(S, V.1) Γ(X, U.1) :=
    f.finitePresentation_appLE V.2 U.2 hUV
  have h := (IsAffineOpen.SpecMap_appLE_fromSpec f V.2 U.2 hUV).symm
  obtain ⟨φ, j, _, hφ⟩ := exists_algHom_of_affineSpace f g hg V U hUV
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin n)) Γ(S, V.1)) Γ(X, U.1) := φ.toRingHom.toAlgebra
  have : IsScalarTower Γ(S, V.1) (MvPolynomial (ULift.{u} (Fin n)) Γ(S, V.1)) Γ(X, U.1) :=
    .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : Algebra.QuasiFinite (MvPolynomial (ULift.{u} (Fin n)) Γ(S, V.1)) Γ(X, U.1) :=
    RingHom.quasiFinite_algebraMap.mp <| (HasRingHomProperty.Spec_iff
      (P := @LocallyQuasiFinite)).mp (locallyQuasiFinite_of_comp_eq _ g _ j hφ hq)
  have hd : Algebra.relativeDimensionAt Γ(S, V.1) q.asIdeal = Nat.card (ULift.{u} (Fin n)) :=
    (fiberDimensionAt_specMap q).symm.trans <|
      (fiberDimensionAt_eq_of_open_square _ f _ _ h q).trans (hn.trans (by simp))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) Γ(X, U.1)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (f.finiteType_appLE V.2 U.2 hUV)
  have hf' := isLocallyNoetherian_fiber_of_locallyOfFiniteType
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V.1) Γ(X, U.1))))
  rw [isFlatAt_iff_of_comp_eq g _ _ j hφ q,
    isCohenMacaulayLocalRing_fiber_iff_of_comp_eq f _ _ _ h q]
  exact (isFlatAt_specMap_iff q).trans <| (flat_localization_iff q.asIdeal).trans <|
    (and_iff_left hd).trans <| (isMaximalCohenMacaulay_affineFiberPoint_iff hf' q).symm.trans
      (isCohenMacaulayLocalRing_fiber_iff_affineFiberPoint hf' q).symm

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, with fibre of dimension `n` at `x`.
An `S`-morphism from `X` to affine `n`-space that is quasi-finite at `x` is flat at `x` if and only
if the fibre of `f` is Cohen–Macaulay at `x`. -/
private theorem isFlatAt_affineSpace_iff {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (x : X) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞))
    (g : X ⟶ AffineSpace (ULift.{u} (Fin n)) S)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = f) (hq : g.QuasiFiniteAt x)
    [IsLocallyNoetherian (f.fiber (f x))] :
    IsFlatAt g.toLRSHom.toShHom x ↔
      IsCohenMacaulayLocalRing ((f.fiber (f x)).presheaf.stalk (f.asFiber x)) := by
  have : LocallyOfFiniteType (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S)) := by
    rw [hg]
    infer_instance
  have : LocallyOfFiniteType g :=
    locallyOfFiniteType_of_comp g (AffineSpace (ULift.{u} (Fin n)) S ↘ S)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ f ⁻¹ᵁ V ⊓ g.quasiFiniteLocus from ⟨hxV, hq⟩)
      (f ⁻¹ᵁ V ⊓ g.quasiFiniteLocus).isOpen
  have hr := IsAffineOpen.range_fromSpec hU
  obtain ⟨q, rfl⟩ : x ∈ Set.range (IsAffineOpen.fromSpec hU) := hr ▸ hxU
  exact isFlatAt_fromSpec_iff f ⟨V, hV⟩ ⟨U, hU⟩ (fun y hy ↦ (hUV hy).1) q n hn g hg
    fun z ↦ (hUV (hr ▸ Set.mem_range_self z)).2

/-- The local dimension of a fibre of a locally finitely presented morphism is finite. -/
@[stacks 0BUU "finiteness of the fibre dimension"]
public theorem exists_nat_topologicalKrullDimAt_fiber {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (x : X) :
    ∃ n : ℕ,
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞) := by
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    change LocallyOfFiniteType (Limits.pullback.snd f (S.fromSpecResidueField (f x)))
    infer_instance
  exact DCAG.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt
    (f.fiber (f x)) (S.residueField (f x)) (f.fiberToSpecResidueField (f x)) (f.asFiber x)

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, with fibre of dimension `n` at `x`.
An `S`-morphism from an open neighbourhood of `x` to affine `n`-space that is quasi-finite at `x` is
flat at `x` if and only if `f` is Cohen–Macaulay at `x`. -/
private theorem isFlatAt_affineSpace_iff_isCohenMacaulayAt {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (x : X) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞))
    (U : X.Opens) (hx : x ∈ U) (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f)
    (hq : g.QuasiFiniteAt ⟨x, hx⟩) :
    IsFlatAt g.toLRSHom.toShHom ⟨x, hx⟩ ↔
      Scheme.Hom.IsCohenMacaulayAt f (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f)
        x := by
  have := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f
  have := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (U.ι ≫ f)
  exact (isFlatAt_affineSpace_iff (U.ι ≫ f) ⟨x, hx⟩ n
    ((fiberDimensionAt_comp_openImmersion U.ι f ⟨x, hx⟩).trans hn) g hg hq).trans <|
      (isCohenMacaulayLocalRing_fiber_iff_of_comp_eq f (U.ι ≫ f) U.ι (𝟙 S)
        (Category.comp_id _).symm ⟨x, hx⟩).symm.trans (and_iff_right (Flat.stalkMap f x)).symm

/-- Let `f : X ⟶ S` be locally of finite type, with fibre of dimension `n` at `x`.  Then an open
neighbourhood of `x` has a locally quasi-finite `S`-morphism to affine `n`-space. -/
private theorem exists_locallyQuasiFinite_affineSpace {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞)) :
    ∃ (U : X.Opens) (_ : x ∈ U) (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S),
      g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f ∧
        LocallyOfFiniteType g ∧ LocallyQuasiFinite g := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨U, hxU, _, π, hπ, ⟨_, _⟩, _⟩ :=
    exists_affineOpen_quasiFinite_affineSpace_factorization f x ⟨V, hV⟩ hxV n hn
  have := isOpenImmersion_affineSpace_map (ULift.{u} (Fin n)) (Scheme.Opens.ι V)
  refine ⟨U.1, hxU, π ≫ AffineSpace.map _ (Scheme.Opens.ι V), ?_, inferInstance, inferInstance⟩
  rw [Category.assoc, AffineSpace.map_over]
  exact hπ

/-- Let `f : X ⟶ S` be flat and locally of finite presentation, with fibre of dimension `n` at `x`.
Then the following are equivalent: `f` is Cohen–Macaulay at `x`; an open neighbourhood of `x` has a
locally quasi-finite `S`-morphism to affine `n`-space that is flat at `x`; an open neighbourhood of
`x` has a flat locally quasi-finite `S`-morphism to affine `n`-space; every `S`-morphism from an
open neighbourhood of `x` to affine `n`-space that is quasi-finite at `x` is flat at `x`. -/
@[stacks 0BUU "the four equivalent conditions",
  ega "IV 15.4.3" "F = O_X, f flat",
  sga "4 XVIII 2.4"]
public theorem isCohenMacaulayAt_tfae {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] (x : X) (n : ℕ)
    (hn : topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = (n : WithBot ℕ∞)) :
    List.TFAE [
      Scheme.Hom.IsCohenMacaulayAt f
        (fun s ↦ isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f s) x,
      ∃ (U : X.Opens) (hx : x ∈ U.1)
          (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S),
        (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f) ∧
        (LocallyOfFiniteType g ∧ LocallyQuasiFinite g) ∧
        AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom ⟨x, hx⟩,
      ∃ (U : X.Opens) (_hx : x ∈ U.1)
          (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S),
        (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f) ∧
        (LocallyOfFiniteType g ∧ LocallyQuasiFinite g) ∧ Flat g,
      ∀ (U : X.Opens) (hx : x ∈ U.1)
          (g : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) S),
        (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S) = U.ι ≫ f) →
        (AlgebraicGeometry.quasiFiniteAt g ⟨x, hx⟩ →
          AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom ⟨x, hx⟩)] := by
  tfae_have 1 → 4 := fun h U hx g hg hq ↦
    (isFlatAt_affineSpace_iff_isCohenMacaulayAt f x n hn U hx g hg hq.2).mpr h
  tfae_have 4 → 2 := fun h ↦
    have ⟨U, hx, g, hg, hg'⟩ := exists_locallyQuasiFinite_affineSpace f x n hn
    ⟨U, hx, g, hg, hg', h U hx g hg ((forall_quasiFiniteAt_iff g).mpr hg' _)⟩
  tfae_have 2 → 3 := by
    rintro ⟨U, hx, g, hg, ⟨_, _⟩, h⟩
    have : LocallyOfFinitePresentation (g ≫ (AffineSpace (ULift.{u} (Fin n)) S ↘ S)) := by
      rw [hg]
      infer_instance
    have := locallyOfFinitePresentation_of_comp g (AffineSpace (ULift.{u} (Fin n)) S ↘ S)
    let W : U.toScheme.Opens := ⟨_, isOpen_setOf_isFlatAt g⟩
    have : Flat (W.ι ≫ g) := flat_of_subset_setOf_isFlatAt g W le_rfl
    refine ⟨U.ι ''ᵁ W, ⟨⟨x, hx⟩, h, rfl⟩, (U.ι.isoImage W).inv ≫ W.ι ≫ g, ?_,
      ⟨inferInstance, inferInstance⟩, inferInstance⟩
    simp only [Category.assoc, hg, Scheme.Hom.isoImage_inv_ι_assoc]
  tfae_have 3 → 1 := by
    rintro ⟨U, hx, g, hg, hg', _⟩
    exact (isFlatAt_affineSpace_iff_isCohenMacaulayAt f x n hn U hx g hg
      ((forall_quasiFiniteAt_iff g).mpr hg' ⟨x, hx⟩).2).mp (Flat.stalkMap g _)
  tfae_finish

end AlgebraicGeometry

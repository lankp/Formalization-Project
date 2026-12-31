/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/AffineQuotient/LocalInvariants.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import SchemeTheory.TopologiesOnSchemes.Fppf.PointsLocallySurjective
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.Representability
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.TensorPushout
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.PolynomialBaseChange
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.IdempotentRank
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Integral
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.AlgebraicGeometry.EffectiveEpi
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Preliminaries.CommutativeAlgebra.Flat.FiniteFreeResidueExtension
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Preliminaries.CommutativeAlgebra.Module.Free.Basis
public import SchemeTheory.GroupoidSchemes.FiniteFlatAffine.AffineQuotientPoints

/-!
# Finite flat equivalence relations over a local invariant ring

Let `G` be a groupoid scheme with affine object and arrow schemes and finite locally free source
and target, such that the arrows are an equivalence relation on the objects. If the ring `C` of
invariant functions is local with infinite residue field, then the object ring `A` is finite free
over `C` and the arrow ring is `A ⊗[C] A`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.tensorMap_surjective`: the map from the tensor square of the
  object ring to the arrow ring is surjective, over every invariant ring.
* `AlgebraicGeometry.GroupoidScheme.exists_basis_tensorEquiv_of_local_invariants`: the statement
  over a local invariant ring.

## References

* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Ranks and maximal ideals -/

/-- If the canonical map out of the tensor square of an algebra is surjective, the image of
the second factor spans the target over the first. -/
private theorem span_range_eq_top_of_lift_surjective {C A B : Type u} [CommRing C] [CommRing A]
    [CommRing B] [Algebra C A] [Algebra C B] (f g : A →ₐ[C] B)
    (hfg : Function.Surjective
      (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _)) :
    letI : Algebra A B := f.toRingHom.toAlgebra
    Submodule.span A (Set.range g) = ⊤ := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have hmem (x : A ⊗[C] A) : Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) x ∈
      Submodule.span A (Set.range g) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    | tmul a a' =>
        rw [Algebra.TensorProduct.lift_tmul]
        have hg : g a' ∈ Submodule.span A (Set.range g) :=
          Submodule.subset_span (Set.mem_range_self a')
        change algebraMap A B a * g a' ∈ Submodule.span A (Set.range g)
        simpa [Algebra.smul_def] using Submodule.smul_mem _ a hg
  refine top_unique fun b _ ↦ ?_
  obtain ⟨x, rfl⟩ := hfg b
  exact hmem x

/-- Over a local ring, the image of the maximal ideal under an integral ring map lies in the
Jacobson radical. -/
private theorem map_maximalIdeal_le_jacobson_of_local_integral
    {C A : Type u} [CommRing C] [CommRing A] [IsLocalRing C]
    (f : C →+* A) (hf : f.IsIntegral) :
    Ideal.map f (IsLocalRing.maximalIdeal C) ≤ Ring.jacobson A := by
  rw [← Ideal.jacobson_bot, Ideal.jacobson, le_sInf_iff]
  rintro P ⟨-, hP⟩
  rw [Ideal.map_le_iff_le_comap]
  exact (IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal f hf P)).ge

/-- If the maximal ideals of `A` are the images under `s` of primes in one fibre of the finite ring
map `t`, then `A` is semilocal. -/
private theorem finite_maximalSpectrum_of_comap_eq {A B : Type u} [CommRing A] [CommRing B]
    (t s : A →+* B) (ht : t.Finite) (p₀ : PrimeSpectrum A)
    (h : ∀ p : MaximalSpectrum A, ∃ q : PrimeSpectrum B,
      q.comap t = p₀ ∧ q.comap s = p.toPrimeSpectrum) :
    Finite (MaximalSpectrum A) := by
  let : Algebra A B := t.toAlgebra
  have : Module.Finite A B := ht
  have : Finite (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p₀}) :=
    (Algebra.QuasiFinite.finite_comap_preimage_singleton p₀).to_subtype
  choose q hq hs using h
  refine Finite.of_injective (β := PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p₀})
    (fun p ↦ ⟨q p, hq p⟩) fun p p' hp ↦ MaximalSpectrum.toPrimeSpectrum_injective ?_
  have hp' : q p = q p' := congrArg Subtype.val hp
  rw [← hs, ← hs, hp']

/-- The rank of a finite flat module at a maximal ideal is the dimension of its fibre. -/
private theorem finrank_quotient_tensor_eq_rankAtStalk
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Flat R M] (P : MaximalSpectrum R) :
    Module.finrank (R ⧸ P.asIdeal) ((R ⧸ P.asIdeal) ⊗[R] M) =
      Module.rankAtStalk M P.toPrimeSpectrum := by
  let : P.asIdeal.IsMaximal := P.isMaximal
  let : Field (R ⧸ P.asIdeal) := Ideal.Quotient.field P.asIdeal
  let q : PrimeSpectrum (R ⧸ P.asIdeal) := ⟨⊥, inferInstance⟩
  have hq : PrimeSpectrum.comap (algebraMap R (R ⧸ P.asIdeal)) q =
      P.toPrimeSpectrum :=
    PrimeSpectrum.ext (Ideal.ext fun _ ↦ Ideal.Quotient.eq_zero_iff_mem)
  have h := Module.rankAtStalk_baseChange (R := R) (M := M) q
  rwa [Module.rankAtStalk_eq_finrank_of_free, hq] at h

/-- The fibre rank of a finite flat morphism of affine schemes is that of its map on global
functions. -/
private theorem finrank_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [Flat f] [IsFinite f] (p : PrimeSpectrum Γ(Y, ⊤)) :
    f.appTop.hom.finrank p = f.finrank (Y.isoSpec.inv p) := by
  have hpb : IsPullback X.isoSpec.inv (Spec.map f.appTop) f Y.isoSpec.inv :=
    IsPullback.of_horiz_isIso ⟨by
      rw [← cancel_epi X.isoSpec.hom]
      simp only [Iso.hom_inv_id_assoc]
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg (fun k ↦ k ≫ Y.isoSpec.inv) (Scheme.isoSpec_hom_naturality f).symm⟩
  rw [← Scheme.Hom.finrank_SpecMap_eq_finrank f.finite_appTop f.flat_appTop]
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb p

/-! ### The arrow ring as a quotient of the tensor square -/

/-- Two morphisms to the arrow scheme of an equivalence relation agree as soon as they have the same
source and the same target. -/
theorem arrows_hom_ext {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsEquivalenceRelation G.target G.source] {T : Scheme.{u}}
    (f g : T ⟶ G.arrows.left)
    (ht : f ≫ G.target.left = g ≫ G.target.left)
    (hs : f ≫ G.source.left = g ≫ G.source.left) : f = g := by
  let T' := Over.mk (f ≫ G.arrows.hom)
  let f' : T' ⟶ G.arrows := Over.homMk f
  let g' : T' ⟶ G.arrows := Over.homMk g (by
    change g ≫ G.arrows.hom = f ≫ G.arrows.hom
    rw [← Over.w G.source, ← Category.assoc, ← hs, Category.assoc])
  let e : EquivalenceRelation G.target G.source :=
    Classical.choice IsEquivalenceRelation.nonempty_equivalenceRelation
  exact congrArg (fun k : T' ⟶ G.arrows ↦ k.left)
    (e.right_cancellation f' g' (Over.OverMorphism.ext ht) (Over.OverMorphism.ext hs))

/-- The canonical map out of the tensor square restricts to the source map on the left factor. -/
private theorem lift_tmul_one_eq_sourceMap {S : Scheme.{u}} (G : GroupoidScheme S)
    (a : Γ(G.objects.left, ⊤)) :
    letI := invariantRingAlgebraArrow G
    Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G) (fun _ _ ↦ Commute.all _ _)
      (a ⊗ₜ[invariantRing G] 1) = sourceMap G a := by
  let := invariantRingAlgebraArrow G
  exact DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft (sourceAlgHom G)
    (targetAlgHom G) fun _ _ ↦ Commute.all _ _) a

/-- The canonical map out of the tensor square restricts to the target map on the right factor. -/
private theorem lift_one_tmul_eq_targetMap {S : Scheme.{u}} (G : GroupoidScheme S)
    (a : Γ(G.objects.left, ⊤)) :
    letI := invariantRingAlgebraArrow G
    Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G) (fun _ _ ↦ Commute.all _ _)
      (1 ⊗ₜ[invariantRing G] a) = targetMap G a := by
  let := invariantRingAlgebraArrow G
  exact DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight (sourceAlgHom G)
    (targetAlgHom G) fun _ _ ↦ Commute.all _ _) a

/-- A ring map whose map of spectra is a closed immersion is surjective. -/
private theorem surjective_of_isClosedImmersion_specMap {R R' : CommRingCat.{u}} (f : R ⟶ R')
    [IsClosedImmersion (Spec.map f)] : Function.Surjective f.hom := by
  have hf : Function.Surjective (f ≫ (Scheme.ΓSpecIso R').inv) := by
    rw [Scheme.ΓSpecIso_inv_naturality]
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map f)).2.comp
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm.surjective
  exact Function.Surjective.of_comp_left
    (show Function.Surjective ((Scheme.ΓSpecIso R').inv ∘ f) from hf)
    (Scheme.ΓSpecIso R').commRingCatIsoToRingEquiv.symm.injective

/-- For an equivalence relation with affine object and arrow schemes and finite locally free
source, the canonical map from the tensor square of the object ring over the invariant ring to
the arrow ring is surjective. -/
theorem tensorMap_surjective {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsEquivalenceRelation G.target G.source] :
    letI := invariantRingAlgebraArrow G
    Function.Surjective (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
      fun _ _ ↦ Commute.all _ _) := by
  let := invariantRingAlgebraArrow G
  let φ := (Algebra.TensorProduct.lift (sourceAlgHom G) (targetAlgHom G)
    fun _ _ ↦ Commute.all _ _).toRingHom
  let k := Spec.map (CommRingCat.ofHom φ)
  let l := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
    Γ(G.objects.left, ⊤) →+* objectRingBaseChange G Γ(G.objects.left, ⊤)))
  let r := Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
    Γ(G.objects.left, ⊤) →ₐ[invariantRing G] objectRingBaseChange G
      Γ(G.objects.left, ⊤)).toRingHom)
  have hl : k ≫ l = Spec.map G.source.left.appTop :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext (lift_tmul_one_eq_sourceMap G))))
  have hr : k ≫ r = Spec.map G.target.left.appTop :=
    (Spec.map_comp _ _).symm.trans (congrArg Spec.map
      (CommRingCat.hom_ext (RingHom.ext (lift_one_tmul_eq_targetMap G))))
  have : Mono k := ⟨fun f g h ↦ by
    refine (cancel_mono G.arrows.left.isoSpec.inv).1 (arrows_hom_ext G _ _ ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← hr, Category.assoc,
        reassoc_of% h]
    · rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality, ← hl, Category.assoc,
        reassoc_of% h]⟩
  have : IsFinite G.source.left := IsFiniteLocallyFree.isFinite _
  have : IsFinite (k ≫ l) := by
    rw [hl, IsFinite.SpecMap_iff]
    exact G.source.left.finite_appTop
  have : IsFinite k := IsFinite.of_comp k l
  have : IsClosedImmersion k := (IsClosedImmersion.iff_isFinite_and_mono k).mpr ⟨‹_›, ‹_›⟩
  exact surjective_of_isClosedImmersion_specMap (CommRingCat.ofHom φ)

/-! ### The local case -/

/-- For an equivalence relation with finite locally free source, the fibre rank of the source
map is the same at the source and at the target of an arrow. -/
private theorem source_finrank_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsFiniteLocallyFree G.source.left] (r : G.arrows.left) :
    G.source.left.finrank (G.source.left r) =
      G.source.left.finrank (G.target.left r) := by
  have : IsFinite ((Over.forget S).map G.source) :=
    IsFiniteLocallyFree.isFinite G.source.left
  have : Flat ((Over.forget S).map G.source) := IsFiniteLocallyFree.flat G.source.left
  exact (Scheme.Hom.finrank_of_isPullback _ _ _ _
      ((G.comp_source_isPullback).map (Over.forget S)) r).symm.trans
    (Scheme.Hom.finrank_of_isPullback _ _ _ _
      ((IsPullback.of_hasPullback G.source G.target).map (Over.forget S)) r)

private theorem isoSpec_hom_isoSpec_inv_apply {X : Scheme.{u}} [IsAffine X]
    (p : PrimeSpectrum Γ(X, ⊤)) : X.isoSpec.hom (X.isoSpec.inv p) = p :=
  Scheme.inv_hom_apply X.isoSpec p

/-- Over a local invariant ring, every maximal ideal of the object ring has the same image in
the invariant spectrum. -/
private theorem objectsToInvariantSpectrum_base_eq_of_maximal {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsLocalRing (invariantRing G)] (p q : MaximalSpectrum Γ(G.objects.left, ⊤)) :
    (objectsToInvariantSpectrum G)
        (G.objects.left.isoSpec.inv p.toPrimeSpectrum) =
      (objectsToInvariantSpectrum G)
        (G.objects.left.isoSpec.inv q.toPrimeSpectrum) := by
  have hmax (p : MaximalSpectrum Γ(G.objects.left, ⊤)) :
      Ideal.comap (invariantRing G).subtype p.asIdeal =
        IsLocalRing.maximalIdeal (invariantRing G) := by
    let : p.asIdeal.IsMaximal := p.isMaximal
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _
      (isIntegral_invariantRing G) p.asIdeal)
  rw [objectsToInvariantSpectrum_base, objectsToInvariantSpectrum_base,
    isoSpec_hom_isoSpec_inv_apply, isoSpec_hom_isoSpec_inv_apply]
  exact PrimeSpectrum.ext ((hmax p).trans (hmax q).symm)

/-- Over a local invariant ring, two maximal ideals of the object ring are the target and the source
of a prime ideal of the arrow ring. -/
private theorem exists_comap_eq_of_maximal {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsLocalRing (invariantRing G)]
    (p q : MaximalSpectrum Γ(G.objects.left, ⊤)) :
    ∃ r : PrimeSpectrum Γ(G.arrows.left, ⊤),
      r.comap (targetMap G) = p.toPrimeSpectrum ∧ r.comap (sourceMap G) = q.toPrimeSpectrum := by
  obtain ⟨a, ht, hs⟩ := (base_objectsToInvariantSpectrum_eq_iff G _ _).mp
    (objectsToInvariantSpectrum_base_eq_of_maximal G p q)
  have h (f : G.arrows.left ⟶ G.objects.left) (y : PrimeSpectrum Γ(G.objects.left, ⊤))
      (hf : f a = G.objects.left.isoSpec.inv y) :
      (Spec.map f.appTop) (G.arrows.left.isoSpec.hom a) = y := by
    have hn := congrArg (fun k : G.arrows.left ⟶ Spec Γ(G.objects.left, ⊤) ↦ k a)
      (Scheme.isoSpec_hom_naturality f)
    simpa only [Scheme.Hom.comp_apply, hf, isoSpec_hom_isoSpec_inv_apply] using hn
  exact ⟨G.arrows.left.isoSpec.hom a, h _ _ ht, h _ _ hs⟩

/-- Over a local invariant ring, the object ring is semilocal. -/
private theorem finite_maximalSpectrum_objectRing {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsLocalRing (invariantRing G)] :
    Finite (MaximalSpectrum Γ(G.objects.left, ⊤)) := by
  obtain _ | ⟨⟨p₀⟩⟩ := isEmpty_or_nonempty (MaximalSpectrum Γ(G.objects.left, ⊤))
  · infer_instance
  · have : IsFinite G.target.left := IsFiniteLocallyFree.isFinite _
    exact finite_maximalSpectrum_of_comap_eq (targetMap G) (sourceMap G)
      G.target.left.finite_appTop p₀.toPrimeSpectrum (exists_comap_eq_of_maximal G p₀)

/-- Over a local invariant ring, the fibres of the arrow ring over the maximal ideals of the object
ring have the same dimension. -/
private theorem exists_finrank_quotient_tensor_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    [IsAffine G.objects.left] [IsAffine G.arrows.left] [IsFiniteLocallyFree G.source.left]
    [IsFiniteLocallyFree G.target.left] [IsLocalRing (invariantRing G)] :
    letI := (sourceMap G).toAlgebra
    ∃ r, ∀ P : MaximalSpectrum Γ(G.objects.left, ⊤),
      Module.finrank (Γ(G.objects.left, ⊤) ⧸ P.asIdeal)
        ((Γ(G.objects.left, ⊤) ⧸ P.asIdeal) ⊗[Γ(G.objects.left, ⊤)] Γ(G.arrows.left, ⊤)) = r := by
  let : Algebra Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := (sourceMap G).toAlgebra
  have : IsFinite G.source.left := IsFiniteLocallyFree.isFinite _
  have : Flat G.source.left := IsFiniteLocallyFree.flat _
  have : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := G.source.left.finite_appTop
  have : Module.Flat Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := G.source.left.flat_appTop
  obtain _ | ⟨⟨P₀⟩⟩ := isEmpty_or_nonempty (MaximalSpectrum Γ(G.objects.left, ⊤))
  · exact ⟨0, isEmptyElim⟩
  refine ⟨G.source.left.finrank (G.objects.left.isoSpec.inv P₀.toPrimeSpectrum), fun P ↦ ?_⟩
  rw [finrank_quotient_tensor_eq_rankAtStalk]
  change G.source.left.appTop.hom.finrank P.toPrimeSpectrum = _
  refine (finrank_appTop G.source.left P.toPrimeSpectrum).trans ?_
  obtain ⟨a, ht, hs⟩ := (base_objectsToInvariantSpectrum_eq_iff G _ _).mp
    (objectsToInvariantSpectrum_base_eq_of_maximal G P P₀)
  rw [← ht, ← hs]
  exact (source_finrank_eq G a).symm

/-- Over a local invariant ring with infinite residue field, the object ring of an equivalence
relation is finite free over the invariant ring and the arrow ring is its tensor square. -/
theorem exists_basis_tensorEquiv_of_local_invariants {S : Scheme.{u}}
    (G : GroupoidScheme S) [IsAffine G.objects.left] [IsAffine G.arrows.left]
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    [IsEquivalenceRelation G.target G.source] [IsLocalRing (invariantRing G)]
    [Infinite (IsLocalRing.ResidueField (invariantRing G))] :
    ∃ (n : ℕ) (_ : Module.Basis (Fin n) (invariantRing G) Γ(G.objects.left, ⊤))
      (e : Γ(G.objects.left, ⊤) ⊗[invariantRing G] Γ(G.objects.left, ⊤) ≃+*
        Γ(G.arrows.left, ⊤)),
      ∀ a a', e (a ⊗ₜ[invariantRing G] a') = sourceMap G a * targetMap G a' := by
  let : Algebra Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := (sourceMap G).toAlgebra
  have : IsFinite G.source.left := IsFiniteLocallyFree.isFinite _
  have : Flat G.source.left := IsFiniteLocallyFree.flat _
  have : Module.Finite Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := G.source.left.finite_appTop
  have : Module.Flat Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) := G.source.left.flat_appTop
  obtain ⟨r, hrank⟩ := exists_finrank_quotient_tensor_eq G
  have := finite_maximalSpectrum_objectRing G
  have : Module.Free Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) :=
    Module.free_of_flat_of_finrank_eq Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) r hrank
  let : Algebra (invariantRing G) Γ(G.arrows.left, ⊤) := invariantRingAlgebraArrow G
  have : IsScalarTower (invariantRing G) Γ(G.objects.left, ⊤) Γ(G.arrows.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨n, b, hb⟩ := contains_sBasis_of_generates (R := invariantRing G)
    (S := Γ(G.objects.left, ⊤)) (M := Γ(G.arrows.left, ⊤)) (finite_maximalSpectrum_objectRing G)
    (map_maximalIdeal_le_jacobson_of_local_integral _ (isIntegral_invariantRing G))
    (LinearMap.range (targetAlgHom G).toLinearMap)
    (by
      rw [GeneratesAsSModule, LinearMap.coe_range]
      exact span_range_eq_top_of_lift_surjective _ _ (tensorMap_surjective G))
  choose x hx using hb
  obtain ⟨bC, -⟩ := basis_over_invariantRing G x ⟨b, fun i ↦ (hx i).symm⟩
  obtain ⟨e, he⟩ := tensorProduct_equiv_arrowRing G x ⟨b, fun i ↦ (hx i).symm⟩
  exact ⟨n, bC, e, he⟩

end AlgebraicGeometry.GroupoidScheme

end

end

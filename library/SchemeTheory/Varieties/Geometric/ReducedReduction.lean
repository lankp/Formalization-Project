/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/ReducedReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.ReducedTensorTower
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.PurelyInseparable.BaseChange
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue
public import SchemeTheory.ConstructionsOfSchemes.ResidueFieldClosedImmersion
public import SchemeTheory.MoreOnMorphisms.AffineBaseChange
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.ResidueField
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
public import SchemeTheory.Varieties.Defs.SpecResidueFieldCongr
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic

/-!
# Geometric reducedness after a finite purely inseparable extension

Let `X` be a scheme locally of finite type over a field `k` with finitely many irreducible
components.  There is a finite purely inseparable extension `k'` of `k` such that the reduction of
the base change of `X` to `k'` is geometrically reduced over `k'`.

## Main results

* `AlgebraicGeometry.exists_finite_purelyInseparable_extension_geometricallyReduced_reduction`: the
  statement above.

## References

* [Stacks Project, Tag 04KT](https://stacks.math.columbia.edu/tag/04KT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- A closed immersion that is surjective maps generic points of irreducible components to generic
points of irreducible components. -/
private lemma mem_genericPoints_of_isClosedImmersion_of_range_eq_univ {X Y : Scheme} (f : X ⟶ Y)
    [IsClosedImmersion f] (hfull : Set.range f = Set.univ) {x : X} (hx : x ∈ genericPoints X) :
    f x ∈ genericPoints Y := by
  rw [mem_genericPoints_iff_forall_specializes_eq]
  intro y hy
  obtain ⟨x', rfl⟩ : y ∈ Set.range f := hfull ▸ Set.mem_univ y
  simp [(mem_genericPoints_iff_forall_specializes_eq x).1 hx x'
    (f.isClosedEmbedding.isInducing.specializes_iff.mp hy)]

/-- If `F / k` is purely inseparable and `K / k` is an extension of fields, then `F ⊗ K` has exactly
one prime ideal. -/
private lemma subsingleton_primeSpectrum_tensorProduct (k F K : Type*) [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [IsPurelyInseparable k F] :
    Subsingleton (PrimeSpectrum (F ⊗[k] K)) :=
  have : Subsingleton (PrimeSpectrum (K ⊗[k] F)) :=
    (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k F K).injective.subsingleton
  (PrimeSpectrum.homeomorphOfRingEquiv
    (Algebra.TensorProduct.comm k F K).toRingEquiv).injective.subsingleton

/-- In a ring with only one prime ideal, that prime ideal is maximal. -/
private lemma isMaximal_of_subsingleton_primeSpectrum {R : Type*} [CommRing R]
    [Subsingleton (PrimeSpectrum R)] (P : Ideal R) [hP : P.IsPrime] : P.IsMaximal := by
  obtain ⟨m, hm, -⟩ := P.exists_le_maximal hP.ne_top
  have h : (⟨P, hP⟩ : PrimeSpectrum R) = ⟨m, hm.isPrime⟩ := Subsingleton.elim _ _
  rwa [show P = m from congrArg PrimeSpectrum.asIdeal h]

/-- Let `R` be an algebra over a field with only one prime ideal.  If `R` maps to a geometrically
reduced algebra `B`, then every field that is a quotient of `R` is geometrically reduced. -/
private lemma isGeometricallyReduced_of_surjective {F R B L : Type*} [Field F] [CommRing R]
    [Algebra F R] [Subsingleton (PrimeSpectrum R)] [CommRing B] [Algebra F B] [Nontrivial B]
    [Algebra.IsGeometricallyReduced F B] [Field L] [Algebra F L] (ψ : R →ₐ[F] B) (φ : R →ₐ[F] L)
    (hφ : Function.Surjective φ) : Algebra.IsGeometricallyReduced F L := by
  have : _root_.IsReduced B := Algebra.isReduced_of_isGeometricallyReduced (k := F)
  have hker (a : R) (ha : a ∈ RingHom.ker φ) : ψ a = 0 := by
    have hprime : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
    have hnil : a ∈ nilradical R := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro P hP
      have h : (⟨P, hP⟩ : PrimeSpectrum R) = ⟨_, hprime⟩ := Subsingleton.elim _ _
      rwa [show P = _ from congrArg PrimeSpectrum.asIdeal h]
    exact ((mem_nilradical.mp hnil).map ψ).eq_zero
  let g : L →ₐ[F] B := (Ideal.Quotient.liftₐ (RingHom.ker φ) ψ hker).comp
    (Ideal.quotientKerAlgEquivOfSurjective hφ).symm.toAlgHom
  exact .of_injective g g.toRingHom.injective

/-- Geometrically reduced algebras stay geometrically reduced after an extension of the ground
field. -/
private lemma isGeometricallyReduced_tensorProduct (k F B : Type*) [Field k] [Field F] [CommRing B]
    [Algebra k F] [Algebra k B] [Algebra.IsGeometricallyReduced k B] :
    Algebra.IsGeometricallyReduced F (F ⊗[k] B) := by
  let e := Algebra.TensorProduct.cancelBaseChange k F (AlgebraicClosure F) (AlgebraicClosure F) B
  exact (Algebra.isGeometricallyReduced_field_iff F _).mpr
    (isReduced_of_injective e.toRingEquiv.toRingHom e.toRingEquiv.injective)

/-- Let `k₀ / k` and `F / k₀` be extensions of fields with `F / k` purely inseparable, and let
`K₁ / K` be an extension of fields over `k` such that `K₁` is a separable extension of `k₀`.  Then
every field that is a quotient of `F ⊗[k] K` is geometrically reduced over `F`. -/
private lemma isGeometricallyReduced_of_surjective_tensorProduct
    (k k₀ : Type*) {K : Type*} (K₁ : Type*) {F L : Type*} [Field k] [Field k₀] [Field K] [Field K₁]
    [Field F] [Field L] [Algebra k k₀] [Algebra k K] [Algebra k K₁] [Algebra K K₁]
    [IsScalarTower k K K₁] [Algebra k₀ K₁] [IsScalarTower k k₀ K₁]
    [Algebra.IsSeparableExtension k₀ K₁] [Algebra k F] [Algebra k₀ F] [IsScalarTower k k₀ F]
    [IsPurelyInseparable k F] [Algebra F L] (φ : F ⊗[k] K →ₐ[F] L) (hφ : Function.Surjective φ) :
    Algebra.IsGeometricallyReduced F L := by
  have : Algebra.IsGeometricallyReduced k₀ K₁ :=
    DCAG.FormallySmooth.SeparableTFAE.isGeometricallyReduced_of_isSeparableExtension k₀ K₁
  have := isGeometricallyReduced_tensorProduct k₀ F K₁
  have := subsingleton_primeSpectrum_tensorProduct k F K
  exact isGeometricallyReduced_of_surjective
    ((Algebra.TensorProduct.mapOfCompatibleSMul k₀ k F F K₁).comp
      (Algebra.TensorProduct.map (.id F F) (IsScalarTower.toAlgHom k K K₁))) φ hφ

/-- For a finitely generated extension `K / k` of fields there is a finite purely inseparable
extension `G / k` such that, for every purely inseparable extension `F / k` containing `G`, every
field that is a quotient of `F ⊗[k] K` is geometrically reduced over `F`. -/
private lemma exists_intermediateField_forall_isGeometricallyReduced
    (k : Type*) (K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    ∃ G : IntermediateField k (AlgebraicClosure k), Module.Finite k G ∧ IsPurelyInseparable k G ∧
      ∀ F : IntermediateField k (AlgebraicClosure k), G ≤ F → IsPurelyInseparable k F →
        ∀ (L : Type u) [Field L] [Algebra F L] (φ : F ⊗[k] K →ₐ[F] L),
          Function.Surjective φ → Algebra.IsGeometricallyReduced F L := by
  obtain ⟨K', k', _, _, _, _, _, _⟩ :=
    exists_isPurelyInseparable_and_isSeparableExtension_of_essFiniteType k K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic k k' := .of_finite k k'
  let i : k' →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let e : k' ≃ₐ[k] i.fieldRange := AlgEquiv.ofInjectiveField i
  refine ⟨i.fieldRange, .of_surjective e.toLinearMap e.surjective, e.isPurelyInseparable,
    fun F hF _ L _ _ φ hφ ↦ ?_⟩
  let j : k' →ₐ[k] F := (IntermediateField.inclusion hF).comp e.toAlgHom
  let _ : Algebra k' F := j.toAlgebra
  have : IsScalarTower k k' F := .of_algebraMap_eq fun x ↦ (j.commutes x).symm
  exact isGeometricallyReduced_of_surjective_tensorProduct k k' K' φ hφ

/-- For finitely many finitely generated extensions `K i / k` of fields there is one finite purely
inseparable extension `F / k` such that every field that is a quotient of some `F ⊗[k] K i` is
geometrically reduced over `F`. -/
private lemma exists_intermediateField_forall_forall_isGeometricallyReduced
    (k : Type*) [Field k] {ι : Type*} [Finite ι] (K : ι → Type u) [∀ i, Field (K i)]
    [∀ i, Algebra k (K i)] [∀ i, Algebra.EssFiniteType k (K i)] :
    ∃ F : IntermediateField k (AlgebraicClosure k), Module.Finite k F ∧ IsPurelyInseparable k F ∧
      ∀ (i : ι) (L : Type u) [Field L] [Algebra F L] (φ : F ⊗[k] K i →ₐ[F] L),
        Function.Surjective φ → Algebra.IsGeometricallyReduced F L := by
  choose G hfin hpi hG using fun i ↦
    exists_intermediateField_forall_isGeometricallyReduced k (K i)
  exact ⟨⨆ i, G i, IntermediateField.finiteDimensional_iSup_of_finite, inferInstance,
    fun i ↦ hG i _ (le_iSup G i) inferInstance⟩

/-- The structural maps from the ground field to the residue fields commute with morphisms. -/
private lemma fieldToResidue_comp_residueFieldMap {k : Type u} [Field k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (g : Z ⟶ X) (z : Z) :
    fieldToResidue f (g z) ≫ g.residueFieldMap z = fieldToResidue (g ≫ f) z := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation (g z)) ≫ g.residueFieldMap z =
    (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ f).appTop ≫ Z.Γevaluation z
  simp only [Category.assoc, Scheme.Γevaluation_naturality, Scheme.Hom.comp_appTop]

/-- The structural map from a field `k` to a residue field of a scheme over an extension `K / k`
factors through `K`. -/
private lemma ofHom_algebraMap_comp_fieldToResidue {k K : Type u} [Field k] [Field K] [Algebra k K]
    {Z : Scheme.{u}} (g : Z ⟶ Spec (.of K)) (z : Z) :
    CommRingCat.ofHom (algebraMap k K) ≫ fieldToResidue g z =
      fieldToResidue (g ≫ Spec.map (CommRingCat.ofHom (algebraMap k K))) z := by
  simp only [fieldToResidue, fieldToStalk, Category.assoc, Scheme.Hom.comp_appTop,
    Scheme.ΓSpecIso_inv_naturality_assoc]

/-- Let `z` be a point of the base change of `X` to `K`, over `x`, and let `β : K ⊗[k] κ(x) → κ(z)`
be the homomorphism that is the canonical map on both factors.  Every element of `κ(z)` is a
quotient of two elements of the image of `β`. -/
private lemma exists_mul_eq_of_comp_includeRight_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    {A : Type u} [CommRing A] [Algebra k A] (e : X.residueField (pullback.fst f _ z) ⟶ .of A)
    (he : fieldToResidue f _ ≫ e = CommRingCat.ofHom (algebraMap k A))
    (β : CommRingCat.of (K ⊗[k] A) ⟶
      (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueField z)
    (hl : CommRingCat.ofHom (algebraMap K (K ⊗[k] A)) ≫ β = fieldToResidue (pullback.snd f _) z)
    (hr : e ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom ≫ β =
      (pullback.fst f _).residueFieldMap z)
    (r : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueField z) :
    ∃ a s : K ⊗[k] A, β s ≠ 0 ∧ r * β s = β a := by
  let P : Scheme.{u} := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  let p : P ⟶ X := pullback.fst f _
  obtain ⟨φ, hφl, hφr, hloc⟩ := stalkBaseChange_isLocalization k K X f z
  have hw : fieldToStalk f (p z) ≫ X.residue (p z) ≫ e ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toRingHom =
      CommRingCat.ofHom (algebraMap k K) ≫ CommRingCat.ofHom (algebraMap K (K ⊗[k] A)) := by
    rw [← Category.assoc, ← Category.assoc, Category.assoc (fieldToStalk f (p z))]
    exact (congrArg (· ≫ _) he).trans (CommRingCat.isPushout_tensorProduct k K A).w.symm
  let θ := pushout.desc _ _ hw
  have hcomm : θ ≫ β = φ ≫ P.residue z := by
    apply pushout.hom_ext
    · rw [pushout.inl_desc_assoc, Category.assoc, Category.assoc, hr]
      exact (Scheme.residue_residueFieldMap p z).trans (congrArg (· ≫ P.residue z) hφl).symm
    · rw [pushout.inr_desc_assoc, hl]
      exact (congrArg (· ≫ P.residue z) hφr).symm
  algebraize [φ.hom]
  obtain ⟨r, rfl⟩ := P.residue_surjective z r
  obtain ⟨⟨a, s, hs⟩, has⟩ := IsLocalization.surj
    (Ideal.comap φ.hom (IsLocalRing.maximalIdeal (P.presheaf.stalk z))).primeCompl r
  refine ⟨θ a, θ s, fun h ↦ hs ?_, ?_⟩
  · exact (IsLocalRing.residue_eq_zero_iff (φ.hom s)).mp (congr($hcomm s).symm.trans h)
  · exact (congrArg _ (congr($hcomm s))).trans <| (map_mul (P.residue z).hom _ _).symm.trans <|
      (congrArg (P.residue z).hom has).trans congr($hcomm a).symm

/-- Let `z` be a point over `x` of the base change of `X` along a purely inseparable extension
`K / k`.  The residue field `κ(z)` is a quotient of `K ⊗[k] κ(x)`. -/
private lemma exists_surjective_tensorProduct_residueField {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsPurelyInseparable k K] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (z : ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    {A : Type u} [Field A] [Algebra k A] (e : X.residueField (pullback.fst f _ z) ≅ .of A)
    (he : fieldToResidue f _ ≫ e.hom = CommRingCat.ofHom (algebraMap k A)) :
    ∃ β : CommRingCat.of (K ⊗[k] A) ⟶
        (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))).residueField z,
      CommRingCat.ofHom (algebraMap K (K ⊗[k] A)) ≫ β = fieldToResidue (pullback.snd f _) z ∧
        Function.Surjective β := by
  have hpush := CommRingCat.isPushout_tensorProduct k K A
  have hw : CommRingCat.ofHom (algebraMap k K) ≫ fieldToResidue (pullback.snd f _) z =
      CommRingCat.ofHom (algebraMap k A) ≫ e.inv ≫ (pullback.fst f _).residueFieldMap z := by
    rw [← he, Category.assoc, e.hom_inv_id_assoc, fieldToResidue_comp_residueFieldMap,
      pullback.condition, ofHom_algebraMap_comp_fieldToResidue]
  let β := hpush.desc _ _ hw
  have hl := hpush.inl_desc _ _ hw
  refine ⟨β, hl, fun r ↦ ?_⟩
  obtain ⟨a, s, hs, hr⟩ := exists_mul_eq_of_comp_includeRight_eq f z e.hom he β hl
    ((congrArg (e.hom ≫ ·) (hpush.inr_desc _ _ hw)).trans (e.hom_inv_id_assoc _)) r
  have : (RingHom.ker β.hom).IsPrime := RingHom.ker_isPrime _
  have := subsingleton_primeSpectrum_tensorProduct k K A
  obtain ⟨t, i, hi, hti⟩ :=
    (isMaximal_of_subsingleton_primeSpectrum (RingHom.ker β.hom)).exists_inv hs
  have hts : β t * β s = 1 := by
    simpa [RingHom.mem_ker.mp hi] using congrArg β hti
  exact ⟨a * t, by rw [map_mul, ← hr, mul_assoc, mul_comm (β s), hts, mul_one]⟩

/-- The structural map from the ground field to a local ring factors through the local ring of the
spectrum of the field. -/
private lemma toStalk_comp_stalkMap {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) :
    StructureSheaf.toStalk k (f x) ≫ f.stalkMap x = fieldToStalk f x := by
  have h := f.germ_stalkMap ⊤ x trivial
  exact congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) h

/-- Let `Y` be a reduced closed subscheme of the base change of `X` along a purely inseparable
extension `K / k`, and let `ξ` be a generic point of `Y` over `x`.  If every field that is a
quotient of `K ⊗[k] κ(x)` is geometrically reduced over `K`, then `Y` is geometrically reduced at
`ξ`. -/
private lemma isGeometricallyReducedAt_of_forall_surjective {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsPurelyInseparable k K] {X Y : Scheme.{u}} [IsReduced Y]
    (f : X ⟶ Spec (.of k)) (q : Y ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [IsClosedImmersion q] {ξ : Y} (hξ : ξ ∈ genericPoints Y)
    {A : Type u} [Field A] [Algebra k A] (e : X.residueField (pullback.fst f _ (q ξ)) ≅ .of A)
    (he : fieldToResidue f _ ≫ e.hom = CommRingCat.ofHom (algebraMap k A))
    (h : ∀ (L : Type u) [Field L] [Algebra K L] (φ : K ⊗[k] A →ₐ[K] L),
      Function.Surjective φ → Algebra.IsGeometricallyReduced K L) :
    IsGeometricallyReducedAt (q ≫ pullback.snd f _) ξ := by
  let g := q ≫ pullback.snd f _
  obtain ⟨β, hβ, hsurj⟩ := exists_surjective_tensorProduct_residueField f (q ξ) e he
  have := residueFieldMap_isIso_of_isClosedImmersion q ξ
  let _ : Algebra K (Y.residueField ξ) := (fieldToResidue g ξ).hom.toAlgebra
  let φ : K ⊗[k] A →ₐ[K] Y.residueField ξ :=
    { (β ≫ q.residueFieldMap ξ).hom with
      commutes' := fun t ↦ congr($((congrArg (· ≫ q.residueFieldMap ξ) hβ).trans
        (fieldToResidue_comp_residueFieldMap _ q ξ)) t) }
  have hgeo := h _ φ
    ((ConcreteCategory.bijective_of_isIso (q.residueFieldMap ξ)).surjective.comp hsurj)
  rw [isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk]
  intro _
  let _ : Field (Y.presheaf.stalk ξ) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Y ξ hξ).toField
  let ρ : Y.presheaf.stalk ξ →ₐ[K] Y.residueField ξ :=
    { (Y.residue ξ).hom with
      commutes' := fun t ↦
        congr($(congrArg (· ≫ Y.residue ξ) (toStalk_comp_stalkMap g ξ)) t) }
  exact .of_injective ρ (Y.residue ξ).hom.injective

/-- **Stacks Project, Tag 04KT.** After a finite purely inseparable extension of the ground
field, the reduction of the base change of a scheme with finitely many irreducible components
is geometrically reduced. -/
@[stacks 04KT,
  ega "IV 17.15.14.2" "geom. reduced reduction",
  ega "IV 4.6.6" "more general",
  ega "IV 4.6.8" "First clause"]
theorem exists_finite_purelyInseparable_extension_geometricallyReduced_reduction
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : (irreducibleComponents X).Finite) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k')
      (_ : Module.Finite k k') (_ : IsPurelyInseparable k k'),
      let g : Spec (.of k') ⟶ Spec (.of k) :=
        Spec.map (CommRingCat.ofHom (algebraMap k k'))
      let p : pullback f g ⟶ Spec (.of k') := pullback.snd f g
      let I := Scheme.IdealSheafData.vanishingIdeal
        (X := (pullback f g : Scheme.{u})) (⊤ : Closeds (pullback f g : Scheme.{u}))
      GeometricallyReduced (I.subschemeι ≫ p) := by
  have : Finite (genericPoints X) := genericPoints.finite hX
  let _ (x : genericPoints X) : Algebra k (X.residueField x) := (fieldToResidue f x).hom.toAlgebra
  have (x : genericPoints X) : Algebra.EssFiniteType k (X.residueField x) :=
    residueField_essFiniteType k f x
  obtain ⟨F, hFfin, hFpure, hF⟩ :=
    exists_intermediateField_forall_forall_isGeometricallyReduced k
      fun x : genericPoints X ↦ X.residueField x
  refine ⟨F, inferInstance, inferInstance, hFfin, hFpure, ?_⟩
  intro g p I
  have hfull : Set.range I.subschemeι = Set.univ := by
    simp [I, Scheme.IdealSheafData.range_subschemeι]
  have : IsReduced I.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  refine geometricallyReduced_of_isGeometricallyReducedAt_genericPoints _ fun ξ hξ ↦ ?_
  have hx : pullback.fst f g (I.subschemeι ξ) ∈ genericPoints X :=
    (pullback.fst f g).mem_genericPoints_of_flat
      (mem_genericPoints_of_isClosedImmersion_of_range_eq_univ _ hfull hξ)
  let x : genericPoints X := ⟨_, hx⟩
  exact isGeometricallyReducedAt_of_forall_surjective f _ hξ (A := X.residueField x) (Iso.refl _)
    (Category.comp_id _) (hF x)

end AlgebraicGeometry

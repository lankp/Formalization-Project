/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/FunctionField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Subalgebra
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.SeparableClosure.SeparablyClosedBase
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Tower
public import Preliminaries.Fields.MvRatFunc.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.IrreducibleLocal

/-!
# Geometric irreducibility and the function field

Let `X` be an irreducible scheme over a field `k` with generic point `ξ`.  Then `X` is geometrically
irreducible over `k` if and only if `κ(ξ)` is, and if and only if `k` is separably closed in `κ(ξ)`.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_tfae_functionField`
* `AlgebraicGeometry.isGeometricallyIrreducible_iff_of_algEquiv`: isomorphic algebras are
  geometrically irreducible together.

## References

* [Stacks Project, Tag 054Q](https://stacks.math.columbia.edu/tag/054Q)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open CommRingCat

namespace AlgebraicGeometry

universe u

section

open scoped TensorProduct

/-- For an embedding with dense image, the source is irreducible if and only if the target is. -/
private theorem irreducibleSpace_iff_of_denseEmbedding {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] (f : α → β) (hf : Topology.IsEmbedding f)
    (hd : DenseRange f) : IrreducibleSpace α ↔ IrreducibleSpace β := by
  refine ⟨fun _ ↦ irreducibleSpace_of_denseRange hf.continuous hd, fun _ ↦ ?_⟩
  have hrange : IsIrreducible (Set.range f) := by
    rw [← isIrreducible_iff_closure, hd.closure_range]
    exact IrreducibleSpace.isIrreducible_univ β
  exact hf.toHomeomorph.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace hrange)

/-- The generic point of an irreducible affine scheme `Spec A` is the nilradical of `A`. -/
private theorem genericPoint_eq_nilradical (A : Type u) [CommRing A]
    [hA : IrreducibleSpace (Spec (.of A))] :
    genericPoint (Spec (.of A)) = ⟨nilradical A,
      PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp hA⟩ := by
  apply (genericPoint_spec (Spec (.of A))).eq
  change closure ({⟨nilradical A,
    PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp ‹_›⟩} :
      Set (PrimeSpectrum A)) = Set.univ
  rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.vanishingIdeal_singleton, ← PrimeSpectrum.zeroLocus_nilradical]

/-- In an irreducible scheme, the prime ideal of the ring of sections over an affine open subset
that corresponds to the generic point is the nilradical. -/
private theorem asIdeal_primeIdealOf_genericPoint {X : Scheme.{u}} [IrreducibleSpace X]
    {U : X.Opens} (hU : IsAffineOpen U) (hξ : genericPoint X ∈ U) :
    (hU.primeIdealOf ⟨genericPoint X, hξ⟩).asIdeal = nilradical Γ(X, U) := by
  have : Nonempty U := ⟨⟨_, hξ⟩⟩
  have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have : IrreducibleSpace (Spec Γ(X, U)) := hU.isoSpec.hom.homeomorph.irreducibleSpace_iff.mp ‹_›
  have hp : hU.primeIdealOf ⟨genericPoint X, hξ⟩ = genericPoint (Spec Γ(X, U)) := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hU.fromSpec_primeIdealOf]
    exact (genericPoint_eq_of_isOpenImmersion hU.fromSpec).symm
  rw [hp]
  exact congrArg PrimeSpectrum.asIdeal (genericPoint_eq_nilradical Γ(X, U))

/-- The residue field of a localization of `A` at a prime ideal `I` is `κ(I)`. -/
private noncomputable def residueFieldLocalizationEquiv
    (k A S : Type u) [Field k] [CommRing A] [CommRing S] [IsLocalRing S]
    [Algebra k A] [Algebra A S] [Algebra k S] [IsScalarTower k A S]
    (I : Ideal A) [I.IsPrime] [IsLocalization I.primeCompl S] :
    I.ResidueField ≃ₐ[k] IsLocalRing.ResidueField S :=
  (IsLocalRing.ResidueField.mapAlgEquiv
    (IsLocalization.algEquiv I.primeCompl (Localization.AtPrime I) S)).restrictScalars k

/-- Let `X` be a scheme over a field `k`.  The `k`-algebra structure on the stalk at `ξ` is
compatible with the one on the ring of sections over an open neighbourhood of `ξ`. -/
private theorem affineSections_stalk_scalarTower
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (ξ : X) (U : X.Opens) (hξU : ξ ∈ U) :
    letI : Algebra k Γ(X, U) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
    letI : Algebra k (X.presheaf.stalk ξ) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.presheaf.germ ⊤ ξ (by simp)).hom.toAlgebra
    letI : Algebra Γ(X, U) (X.presheaf.stalk ξ) :=
      (X.presheaf.germ U ξ hξU).hom.toAlgebra
    IsScalarTower k Γ(X, U) (X.presheaf.stalk ξ) := by
  let : Algebra k Γ(X, U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra
  let : Algebra k (X.presheaf.stalk ξ) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ ξ (by simp)).hom.toAlgebra
  let : Algebra Γ(X, U) (X.presheaf.stalk ξ) :=
    (X.presheaf.germ U ξ hξU).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  refine RingHom.ext fun a ↦ ?_
  change X.presheaf.germ ⊤ ξ (by simp)
      ((f.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)) =
    X.presheaf.germ U ξ hξU
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
        ((f.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a)))
  exact (X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) ξ hξU _).symm

/-- Geometric irreducibility of two `k`-algebras is equivalent once irreducibility of the prime
spectra of their base changes to every field extension agrees. -/
private theorem isGeometricallyIrreducible_iff_of_forall_irreducibleSpace_iff
    (k A B : Type u) [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (h : ∀ (F : Type u) [Field F] [Algebra k F],
      IrreducibleSpace (PrimeSpectrum (A ⊗[k] F)) ↔ IrreducibleSpace (PrimeSpectrum (B ⊗[k] F))) :
    Algebra.IsGeometricallyIrreducible k A ↔ Algebra.IsGeometricallyIrreducible k B := by
  rw [Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct,
    Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct]
  exact ⟨fun hA F _ _ ↦ (h F).mp (hA F), fun hB F _ _ ↦ (h F).mpr (hB F)⟩

/-- Two isomorphic `k`-algebras are geometrically irreducible over `k` together. -/
theorem isGeometricallyIrreducible_iff_of_algEquiv
    (k A B : Type u) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    Algebra.IsGeometricallyIrreducible k A ↔ Algebra.IsGeometricallyIrreducible k B :=
  ⟨fun _ ↦ DCAG.Irreducibility.TrivialSepClosure.isGeometricallyIrreducible_of_injective
      e.symm.toAlgHom e.symm.injective,
    fun _ ↦ DCAG.Irreducibility.TrivialSepClosure.isGeometricallyIrreducible_of_injective
      e.toAlgHom e.injective⟩

/-- If the kernel of `g : A →ₐ[k] E` consists of nilpotent elements, so does that of
`g ⊗ id : A ⊗[k] F → E ⊗[k] F`. -/
private theorem ker_tensorProduct_map_id_le_nilradical (k A E : Type u) [Field k] [CommRing A]
    [Algebra k A] [CommRing E] [Algebra k E] (g : A →ₐ[k] E)
    (hg : RingHom.ker g.toRingHom ≤ nilradical A) (F : Type u) [Field F] [Algebra k F] :
    RingHom.ker (Algebra.TensorProduct.map g (AlgHom.id k F)).toRingHom ≤
      nilradical (A ⊗[k] F) := by
  intro z hz
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact F
    (LinearMap.exact_subtype_ker_map g.toLinearMap) z).mp hz
  clear hz
  induction y using TensorProduct.inductionOn with
  | tmul w f =>
    obtain ⟨n, hn⟩ := hg w.property
    exact ⟨n, by simp [Algebra.TensorProduct.tmul_pow, Ideal.mem_bot.mp hn]⟩
  | add a b ha hb => simpa only [map_add] using add_mem ha hb

/-- For a localization `D → L` of `k`-algebras and a `k`-algebra `F`, the map
`Spec (L ⊗[k] F) → Spec (D ⊗[k] F)` is an embedding. -/
private theorem isEmbedding_comap_tensorProduct_map_of_isLocalization
    (k D L F : Type u) [Field k] [CommRing D] [CommRing L] [CommRing F] [Algebra k D] [Algebra k L]
    [Algebra k F] [Algebra D L] [IsScalarTower k D L] (M : Submonoid D) [IsLocalization M L] :
    Topology.IsEmbedding (PrimeSpectrum.comap (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k D L) (AlgHom.id k F)).toRingHom) := by
  let ψ : D ⊗[k] F →ₐ[k] L ⊗[k] F :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k D L) (AlgHom.id k F)
  let : Algebra (D ⊗[k] F) (L ⊗[k] F) := ψ.toRingHom.toAlgebra
  let : Algebra D (L ⊗[k] F) := Algebra.TensorProduct.leftAlgebra
  have : IsScalarTower D (D ⊗[k] F) (L ⊗[k] F) := .of_algebraMap_eq fun x ↦
    ((Algebra.TensorProduct.map_tmul _ _ x (1 : F)).trans (by simp)).symm
  have hcomm : (algebraMap (D ⊗[k] F) (L ⊗[k] F)).comp
      Algebra.TensorProduct.includeRight.toRingHom =
        Algebra.TensorProduct.includeRight.toRingHom :=
    RingHom.ext fun x ↦ (Algebra.TensorProduct.map_tmul _ _ (1 : D) x).trans (by simp)
  have : IsLocalization (Algebra.algebraMapSubmonoid (D ⊗[k] F) M) (L ⊗[k] F) :=
    IsLocalization.tensorProduct_tensorProduct k F M L hcomm
  exact PrimeSpectrum.localization_comap_isEmbedding (L ⊗[k] F)
    (Algebra.algebraMapSubmonoid (D ⊗[k] F) M)

/-- For a prime ideal `I` of a `k`-algebra `A` and a `k`-algebra `F`, the map
`Spec (κ(I) ⊗[k] F) → Spec (A ⊗[k] F)` is an embedding. -/
private theorem isEmbedding_comap_tensorProduct_map_residueField
    (k A F : Type u) [Field k] [CommRing A] [CommRing F] [Algebra k A] [Algebra k F]
    (I : Ideal A) [I.IsPrime] :
    Topology.IsEmbedding (PrimeSpectrum.comap (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k A I.ResidueField) (AlgHom.id k F)).toRingHom) := by
  let ψ₀ : A ⊗[k] F →ₐ[k] (A ⧸ I) ⊗[k] F :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k F)
  let ψ₁ : (A ⧸ I) ⊗[k] F →ₐ[k] I.ResidueField ⊗[k] F :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k (A ⧸ I) I.ResidueField) (AlgHom.id k F)
  have hψ : Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A I.ResidueField) (AlgHom.id k F) =
      ψ₁.comp ψ₀ :=
    Algebra.TensorProduct.ext' fun a x ↦ by simp [ψ₀, ψ₁]
  have h₀ : Function.Surjective ψ₀.toRingHom :=
    TensorProduct.map_surjective Ideal.Quotient.mk_surjective Function.surjective_id
  rw [hψ]
  exact (PrimeSpectrum.isEmbedding_comap_of_surjective _ ψ₀.toRingHom h₀).comp
    (isEmbedding_comap_tensorProduct_map_of_isLocalization k (A ⧸ I) I.ResidueField F
      (nonZeroDivisors (A ⧸ I)))

/-- Let `A` be a `k`-algebra whose nilradical `I` is a prime ideal.  Then `A` is geometrically
irreducible over `k` if and only if `κ(I)` is. -/
private theorem isGeometricallyIrreducible_iff_residueField
    (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (I : Ideal A) [I.IsPrime] (hI : I = nilradical A) :
    Algebra.IsGeometricallyIrreducible k A ↔
      Algebra.IsGeometricallyIrreducible k I.ResidueField := by
  refine isGeometricallyIrreducible_iff_of_forall_irreducibleSpace_iff k A _ fun F _ _ ↦ ?_
  have hker : RingHom.ker (IsScalarTower.toAlgHom k A I.ResidueField).toRingHom ≤ nilradical A :=
    (I.ker_algebraMap_residueField.trans hI).le
  exact (irreducibleSpace_iff_of_denseEmbedding _
    (isEmbedding_comap_tensorProduct_map_residueField k A F I)
    ((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (ker_tensorProduct_map_id_le_nilradical k A _ _ hker F))).symm

/-- Let `X` be an irreducible scheme over a field `k`.  The ring of sections over a nonempty affine
open subset is geometrically irreducible over `k` if and only if the residue field at the generic
point is. -/
private theorem affineSections_iff_geometricallyIrreducible_residueField
    (k : Type u) [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Spec (.of k)) (U : X.affineOpens) (hU : Nonempty (U : Set X)) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
    letI : Algebra k (X.residueField (genericPoint X)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
        X.Γevaluation (genericPoint X)).hom.toAlgebra
    Algebra.IsGeometricallyIrreducible k Γ(X, U.1) ↔
      Algebra.IsGeometricallyIrreducible k (X.residueField (genericPoint X)) := by
  have hξU : genericPoint X ∈ U.1 :=
    ((genericPoint_spec X).mem_open_set_iff U.1.isOpen).mpr
      (by simpa using Set.nonempty_coe_sort.mp hU)
  let I : Ideal Γ(X, U.1) := (U.2.primeIdealOf ⟨genericPoint X, hξU⟩).asIdeal
  let : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U.1 (by simp)).hom.toAlgebra
  let : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.Γevaluation (genericPoint X)).hom.toAlgebra
  let : Algebra k (X.presheaf.stalk (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.toAlgebra
  let : Algebra Γ(X, U.1) (X.presheaf.stalk (genericPoint X)) :=
    (X.presheaf.germ U.1 (genericPoint X) hξU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk (genericPoint X)) :=
    affineSections_stalk_scalarTower k f (genericPoint X) U.1 hξU
  have : IsLocalization I.primeCompl (X.presheaf.stalk (genericPoint X)) :=
    U.2.isLocalization_stalk ⟨genericPoint X, hξU⟩
  let e : I.ResidueField ≃ₐ[k] X.residueField (genericPoint X) :=
    residueFieldLocalizationEquiv k Γ(X, U.1) (X.presheaf.stalk (genericPoint X)) I
  exact (isGeometricallyIrreducible_iff_residueField k Γ(X, U.1) I
    (asIdeal_primeIdealOf_genericPoint U.2 hξU)).trans
      (isGeometricallyIrreducible_iff_of_algEquiv k _ _ e)

end

/-- **Stacks Project, Tag 054Q.** Let `X` be an irreducible scheme over a field `k` with generic
point `ξ`.  The following are equivalent: `X` is geometrically irreducible over `k`; the residue
field `κ(ξ)` is geometrically irreducible over `k`; the separable closure of `k` in `κ(ξ)` is `k`.
-/
@[stacks 054Q, ega "IV 4.5.12", ega "IV 4.5.9" "(a) ⇔ (c)"]
theorem geometricallyIrreducible_tfae_functionField
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IrreducibleSpace X] (ξ : X) (hξ : IsGenericPoint ξ Set.univ) :
    letI : Algebra k (X.residueField ξ) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation ξ).hom.toAlgebra
    List.TFAE [
      GeometricallyIrreducible f,
      Algebra.IsGeometricallyIrreducible k (X.residueField ξ),
      separableClosure k (X.residueField ξ) = ⊥] := by
  obtain rfl : ξ = genericPoint X := hξ.eq (genericPoint_spec X)
  let : Algebra k (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫
      X.Γevaluation (genericPoint X)).hom.toAlgebra
  tfae_have 1 ↔ 2 := by
    have hlocal := (geometricallyIrreducible_tfae_local k f).out 1 2
    refine ⟨fun hf ↦ ?_, fun hK ↦ hlocal.mpr ⟨⟨genericPoint X⟩, fun U hU ↦
      (affineSections_iff_geometricallyIrreducible_residueField k f U hU).mpr hK⟩⟩
    let U : X.affineOpens :=
      ⟨(X.affineCover.f (X.affineCover.idx (genericPoint X))).opensRange,
        isAffineOpen_opensRange _⟩
    have hU : Nonempty (U : Set X) := ⟨genericPoint X, X.affineCover.covers (genericPoint X)⟩
    exact (affineSections_iff_geometricallyIrreducible_residueField k f U hU).mp
      ((hlocal.mp hf).2 U hU)
  tfae_have 2 ↔ 3 := by
    change Algebra.IsGeometricallyIrreducible k (X.residueField (genericPoint X)) ↔
      separableClosure k (X.residueField (genericPoint X)) = ⊥
    exact (separableClosure.eq_bot_iff_geometricallyIrreducible k
      (X.residueField (genericPoint X))).symm
  tfae_finish

end AlgebraicGeometry

end

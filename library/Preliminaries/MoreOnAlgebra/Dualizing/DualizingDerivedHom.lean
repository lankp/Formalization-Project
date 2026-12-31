/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualizingDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomFiniteCohomology
public import Preliminaries.MoreOnAlgebra.Dualizing.AdjunctionCoherence
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedEvaluation

/-!
# Duality with respect to a dualizing complex

Let `A` be a Noetherian ring and `ω` a dualizing complex. The functor `RHom_A(-, ω)` exchanges upper
and lower bounds of the cohomology, up to the injective amplitude of `ω`. It preserves finiteness of
the cohomology.

The biduality `K ⟶ RHom_A(RHom_A(K, ω), ω)` is the composition of the homothety `A ⟶ RHom_A(ω, ω)`,
tensored with `K`, with the evaluation `RHom_A(ω, ω) ⊗ K ⟶ RHom_A(RHom_A(K, ω), ω)`. This holds for
every derived tensor-Hom adjunction with a coherent unit.

## Main definitions

* `Dualizing.dualizingDerivedHomFunctor`: the functor `RHom_A(-, ω)`
* `Dualizing.extIntoOmegaAt`: the functor `Ext^i_A(-, ω)` on modules
* `Dualizing.derivedHomothety`: the homothety
* `Dualizing.bidualityMor`: the biduality; `Dualizing.dualizingBidualityMor` is that over `A`

## Main results

* `Dualizing.dualizingDerivedHom_isLE_of_isGE`, `Dualizing.dualizingDerivedHom_isGE_of_isLE`: the
  exchange of the bounds
* `Dualizing.dualizingDerivedHom_bounded`, `Dualizing.dualizingDerivedHom_finiteCohomology`:
  boundedness and finiteness are preserved
* `Dualizing.bidualityMor_eq_internalCurryMor`: the factorization of the biduality
* `Dualizing.derivedHomothety_transport`: the homothety under an equivalence of derived categories

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0A67](https://stacks.math.columbia.edu/tag/0A67)
* [Stacks Project, Tag 0G4H](https://stacks.math.columbia.edu/tag/0G4H)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

/-- A morphism to the image of an object under the inverse of an equivalence is the transpose of its
transpose. -/
theorem CategoryTheory.Equivalence.unit_comp_inverse_map_counit {C D : Type*} [Category* C]
    [Category* D] (e : C ≌ D) {X : C} {Y : D} (w : X ⟶ e.inverse.obj Y) :
    e.unit.app X ≫ e.inverse.map (e.functor.map w ≫ e.counitIso.hom.app Y) = w := by
  rw [e.inverse.map_comp, reassoc_of% (Equivalence.unit_naturality e w),
    Equivalence.unit_inverse_comp, Category.comp_id]

namespace Dualizing

open DCAG.DerivedHom

universe u v

variable (A : Type u) [CommRing A]

/-- The functor `RHom_A(-, ω)`. -/
@[stacks 0A7C "the functor"]
def dualizingDerivedHomFunctor
    (ω : DerivedCategory (ModuleCat.{max u v} A)) :
    (DerivedCategory (ModuleCat.{max u v} A))ᵒᵖ ⥤
      DerivedCategory (ModuleCat.{max u v} A) :=
  Functor.prod' (Functor.id _) ((Functor.const _).obj ω) ⋙
    (derivedHomAdjunctionOverRing A).hom

/-- The functor `M ↦ Ext^i_A(M, ω)` on `A`-modules. -/
def extIntoOmegaAt
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (i : ℤ) :
    (ModuleCat.{max u v} A)ᵒᵖ ⥤ ModuleCat.{max (u + 1) (v + 1)} A :=
  (DerivedCategory.singleFunctor (ModuleCat.{max u v} A) 0).op ⋙
    (linearYoneda A (DerivedCategory (ModuleCat.{max u v} A))).obj
      ((shiftFunctor (DerivedCategory (ModuleCat.{max u v} A)) i).obj ω)

section ScalarTransport

/-- An object of `D(A)` without cohomology below `n` is the restriction of scalars of a complex of
`ULift A`-modules that vanishes below `n`. -/
theorem exists_scalarModel_isStrictlyGE
    (X : DerivedCategory (ModuleCat.{max u v} A)) (n : ℤ) (hX : X.IsGE n) :
    ∃ F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ, F.IsStrictlyGE n ∧
      Nonempty (X ≅ (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj F)) := by
  let := hX
  obtain ⟨F, hF, ⟨iF⟩⟩ := X.exists_iso_Q_obj_of_isGE n
  refine ⟨(scalarComplexEquivalence.{u, v} A).inverse.obj F,
    isStrictlyGE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).inverse F n hF, ⟨iF ≪≫ ?_⟩⟩
  exact (DerivedCategory.Q.mapIso
      ((scalarComplexEquivalence.{u, v} A).counitIso.app F)).symm ≪≫
    (scalarFactors.{u, v} A ((scalarComplexEquivalence.{u, v} A).inverse.obj F)).symm

/-- An object of `D(A)` without cohomology above `n` is the restriction of scalars of a complex of
`ULift A`-modules that vanishes above `n`. -/
theorem exists_scalarModel_isStrictlyLE
    (X : DerivedCategory (ModuleCat.{max u v} A)) (n : ℤ) (hX : X.IsLE n) :
    ∃ F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ, F.IsStrictlyLE n ∧
      Nonempty (X ≅ (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj F)) := by
  let := hX
  obtain ⟨F, hF, ⟨iF⟩⟩ := X.exists_iso_Q_obj_of_isLE n
  refine ⟨(scalarComplexEquivalence.{u, v} A).inverse.obj F,
    isStrictlyLE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).inverse F n hF, ⟨iF ≪≫ ?_⟩⟩
  exact (DerivedCategory.Q.mapIso
      ((scalarComplexEquivalence.{u, v} A).counitIso.app F)).symm ≪≫
    (scalarFactors.{u, v} A ((scalarComplexEquivalence.{u, v} A).inverse.obj F)).symm

/-- If a complex of `ULift A`-modules vanishes above `n`, its restriction of scalars to `A` has no
cohomology above `n`. -/
theorem isLE_scalarTransport (F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ)
    (n : ℤ) (hF : F.IsStrictlyLE n) :
    ((derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj F)).IsLE n := by
  let h : CochainComplex.IsStrictlyLE ((scalarComplexEquivalence.{u, v} A).functor.obj F) n :=
    isStrictlyLE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).functor F n hF
  let := h
  exact DerivedCategory.TStructure.t.isLE_of_iso (scalarFactors.{u, v} A F).symm n

/-- If a complex of `ULift A`-modules vanishes below `n`, its restriction of scalars to `A` has no
cohomology below `n`. -/
theorem isGE_scalarTransport (F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ)
    (n : ℤ) (hF : F.IsStrictlyGE n) :
    ((derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj F)).IsGE n := by
  let h : CochainComplex.IsStrictlyGE ((scalarComplexEquivalence.{u, v} A).functor.obj F) n :=
    isStrictlyGE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).functor F n hF
  let := h
  exact DerivedCategory.TStructure.t.isGE_of_iso (scalarFactors.{u, v} A F).symm n

end ScalarTransport

/-- Let `ω` have injective amplitude in `[a, b]`. If `X` has no cohomology below `n`, then
`RHom_A(X, ω)` has none above `b - n`. -/
theorem dualizingDerivedHom_isLE_of_isGE
    (ω X : DerivedCategory (ModuleCat.{max u v} A)) (n a b : ℤ) (hX : X.IsGE n)
    (hω : DCAG.InjectiveDimension.HasInjectiveAmplitude ω a b) :
    ((dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op X)).IsLE (b - n) := by
  obtain ⟨F, hF, ⟨iF⟩⟩ := exists_scalarModel_isStrictlyGE.{u, v} A X n hX
  obtain ⟨J, hJa, hJb, hJK, ⟨iJ⟩⟩ := exists_scalarModel_isKInjective.{u, v} A ω a b hω
  let := hJK
  let key : (dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op X) ≅
      (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR (ULift.{v} A) F J)) :=
    (derivedHomAdjunctionOverRing A).hom.mapIso (Iso.prod iF.symm.op iJ) ≪≫
      derivedHomModelIso.{u, v} A F J
  let := isLE_scalarTransport.{u, v} A (CochainComplex.HomComplexR (ULift.{v} A) F J) (b - n)
    (homComplexR_isStrictlyLE F J n b hF hJb)
  exact DerivedCategory.TStructure.t.isLE_of_iso key.symm (b - n)

/-- Let `ω` have injective amplitude in `[a, b]`. If `X` has no cohomology above `n`, then
`RHom_A(X, ω)` has none below `a - n`. -/
theorem dualizingDerivedHom_isGE_of_isLE
    (ω X : DerivedCategory (ModuleCat.{max u v} A)) (n a b : ℤ) (hX : X.IsLE n)
    (hω : DCAG.InjectiveDimension.HasInjectiveAmplitude ω a b) :
    ((dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op X)).IsGE (a - n) := by
  obtain ⟨F, hF, ⟨iF⟩⟩ := exists_scalarModel_isStrictlyLE.{u, v} A X n hX
  obtain ⟨J, hJa, hJb, hJK, ⟨iJ⟩⟩ := exists_scalarModel_isKInjective.{u, v} A ω a b hω
  let := hJK
  let key : (dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op X) ≅
      (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR (ULift.{v} A) F J)) :=
    (derivedHomAdjunctionOverRing A).hom.mapIso (Iso.prod iF.symm.op iJ) ≪≫
      derivedHomModelIso.{u, v} A F J
  let := isGE_scalarTransport.{u, v} A (CochainComplex.HomComplexR (ULift.{v} A) F J) (a - n)
    (homComplexR_isStrictlyGE F J n a hF hJa)
  exact DerivedCategory.TStructure.t.isGE_of_iso key.symm (a - n)

/-- Let `ω` be a dualizing complex. If `K` is bounded with finite cohomology, then `RHom_A(K, ω)` is
bounded. -/
@[stacks 0A7C "preservation of bounded coherent objects"]
theorem dualizingDerivedHom_bounded [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω)
    (K : DerivedCategory (ModuleCat.{max u v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K))
    (hK' : (DerivedCategory.TStructure.t).bounded K) :
    (DerivedCategory.TStructure.t).bounded
      ((dualizingDerivedHomFunctor.{u, v} A ω).obj (.op K)) := by
  have := hK
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := hK'
  obtain ⟨a, b, hamp⟩ := hω.finiteInjectiveDimension
  exact ⟨⟨a - m, dualizingDerivedHom_isGE_of_isLE.{u, v} A ω K m a b hm hamp⟩,
    ⟨b - n, dualizingDerivedHom_isLE_of_isGE.{u, v} A ω K n a b hn hamp⟩⟩

/-- Let `ω` be a dualizing complex. If `K` has finite cohomology, then so has `RHom_A(K, ω)`. -/
@[stacks 0A7C "preservation of coherent objects"]
theorem dualizingDerivedHom_finiteCohomology [IsNoetherianRing A]
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω)
    (K : DerivedCategory (ModuleCat.{max u v} A))
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj K)) :
    ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((dualizingDerivedHomFunctor.{u, v} A ω).obj (.op K))) :=
  derivedHom_finiteCohomology.{u, v} K ω hK hω.finiteCohomology hω.finiteInjectiveDimension

section AbstractBiduality

universe u₁ v₁ w₁

variable {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    (d : DerivedHomAdjunction R) (one : DerivedCategory (ModuleCat.{v₁} R))
    (lam : ∀ K : DerivedCategory (ModuleCat.{v₁} R), d.tensor.obj (one, K) ≅ K)

/-- The tensor product of compositions. -/
private theorem tensorMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : DerivedCategory (ModuleCat.{v₁} R)}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (f' : B₁ ⟶ B₂) (g' : B₂ ⟶ B₃) :
    d.tensor.map ((f, f') : (A₁, B₁) ⟶ (A₂, B₂)) ≫
        d.tensor.map ((g, g') : (A₂, B₂) ⟶ (A₃, B₃)) =
      d.tensor.map ((f ≫ g, f' ≫ g') : (A₁, B₁) ⟶ (A₃, B₃)) :=
  (d.tensor.map_comp _ _).symm

/-- The tensor product of identities. -/
private theorem tensorMap_id (A B : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((𝟙 A, 𝟙 B) : (A, B) ⟶ (A, B)) = 𝟙 (d.tensor.obj (A, B)) :=
  d.tensor.map_id (A, B)

/-- The tensor product of a composition with an object. -/
private theorem tensorMap_fst_comp {A₁ A₂ A₃ : DerivedCategory (ModuleCat.{v₁} R)}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃) (W : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((f ≫ g, 𝟙 W) : (A₁, W) ⟶ (A₃, W)) =
      d.tensor.map ((f, 𝟙 W) : (A₁, W) ⟶ (A₂, W)) ≫
        d.tensor.map ((g, 𝟙 W) : (A₂, W) ⟶ (A₃, W)) := by
  rw [tensorMap_comp, Category.comp_id]

/-- The homothety `1 ⟶ RHom(ω, ω)`, the transpose of the unitor of `ω`. -/
def derivedHomothety (ω : DerivedCategory (ModuleCat.{v₁} R)) :
    one ⟶ d.hom.obj (Opposite.op ω, ω) :=
  (d.homEquiv one ω ω).symm (lam ω).hom

/-- The homothety of `ω` tensored with `ω`, followed by the evaluation, is the unitor. -/
theorem tensorMap_derivedHomothety_comp_evaluation (ω : DerivedCategory (ModuleCat.{v₁} R)) :
    d.tensor.map ((derivedHomothety d one lam ω, 𝟙 ω) :
        (one, ω) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) ≫ d.evaluation ω ω =
      (lam ω).hom := by
  rw [DerivedHomAdjunction.evaluation, ← d.homEquiv_naturality_left, Category.comp_id,
    derivedHomothety, AddEquiv.apply_symm_apply]

/-- The biduality `K ⟶ RHom(RHom(K, ω), ω)`, the transpose of the evaluation with exchanged factors.
-/
def bidualityMor (ω K : DerivedCategory (ModuleCat.{v₁} R)) :
    K ⟶ d.hom.obj (Opposite.op (d.hom.obj (Opposite.op K, ω)), ω) :=
  (d.homEquiv K (d.hom.obj (Opposite.op K, ω)) ω).symm
    ((d.tensorSwap K (d.hom.obj (Opposite.op K, ω))).hom ≫ d.evaluation K ω)

/-- For a morphism `φ : X ⟶ ω`, the homothety of `ω` tensored with `φ`, followed by the evaluation,
is `φ`. -/
private theorem tensorMap_derivedHomothety_comp_evaluation_of_hom
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    {ω X : DerivedCategory (ModuleCat.{v₁} R)} (φ : X ⟶ ω) :
    d.tensor.map ((derivedHomothety d one lam ω, φ) :
        (one, X) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) ≫ d.evaluation ω ω = (lam X).hom ≫ φ := by
  have h : d.tensor.map ((derivedHomothety d one lam ω, φ) :
        (one, X) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) =
      d.tensor.map ((𝟙 one, φ) : (one, X) ⟶ (one, ω)) ≫
        d.tensor.map ((derivedHomothety d one lam ω, 𝟙 ω) :
          (one, ω) ⟶ (d.hom.obj (Opposite.op ω, ω), ω)) := by
    rw [tensorMap_comp, Category.id_comp, Category.comp_id]
  rw [h, Category.assoc, tensorMap_derivedHomothety_comp_evaluation]
  exact hlam φ

/-- The biduality is the inverse of the unitor, followed by the homothety of `ω` tensored with `K`
and by the evaluation. -/
theorem bidualityMor_eq_internalCurryMor
    (hlam : DerivedHomAdjunction.IsUnitorNatural d one lam)
    (htri : ∀ K X : DerivedCategory (ModuleCat.{v₁} R),
      DerivedHomAdjunction.IsUnitorTriangleAt d one lam K X)
    (ω K : DerivedCategory (ModuleCat.{v₁} R)) :
    bidualityMor d ω K =
      (lam K).inv ≫
        d.tensor.map ((derivedHomothety d one lam ω, 𝟙 K) :
          (one, K) ⟶ (d.hom.obj (Opposite.op ω, ω), K)) ≫
        d.internalCurryMor K ω ω := by
  let W := d.hom.obj (Opposite.op K, ω)
  let φ : d.tensor.obj (K, W) ⟶ ω := (d.tensorSwap K W).hom ≫ d.evaluation K ω
  have hassoc := d.tensorAssoc_naturality (derivedHomothety d one lam ω) (𝟙 K) (𝟙 W)
  rw [d.tensor_map_id] at hassoc
  have hφ : d.tensor.map ((derivedHomothety d one lam ω, 𝟙 (d.tensor.obj (K, W))) :
        (one, d.tensor.obj (K, W)) ⟶ (d.hom.obj (Opposite.op ω, ω), d.tensor.obj (K, W))) ≫
      d.tensor.map ((𝟙 (d.hom.obj (Opposite.op ω, ω)), (d.tensorSwap K W).hom) :
        (d.hom.obj (Opposite.op ω, ω), d.tensor.obj (K, W)) ⟶
          (d.hom.obj (Opposite.op ω, ω), d.tensor.obj (W, K))) ≫
      d.tensor.map ((𝟙 (d.hom.obj (Opposite.op ω, ω)), d.evaluation K ω) :
        (d.hom.obj (Opposite.op ω, ω), d.tensor.obj (W, K)) ⟶
          (d.hom.obj (Opposite.op ω, ω), ω)) ≫ d.evaluation ω ω = (lam _).hom ≫ φ := by
    rw [← tensorMap_derivedHomothety_comp_evaluation_of_hom d one lam hlam φ, ← Category.assoc,
      ← Category.assoc, tensorMap_comp, tensorMap_comp]
    simp [φ]
  have htri' := (htri K W : (d.tensorAssoc one K W).hom ≫ (lam (d.tensor.obj (K, W))).hom = _)
  apply (d.homEquiv K W ω).injective
  rw [bidualityMor, AddEquiv.apply_symm_apply, ← Category.assoc,
    d.homEquiv_naturality_left, DerivedHomAdjunction.internalCurryMor,
    AddEquiv.apply_symm_apply, tensorMap_fst_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hassoc, hφ, reassoc_of% htri', ← Category.assoc, tensorMap_comp,
    Category.comp_id, Iso.inv_hom_id, tensorMap_id, Category.id_comp]

section HomothetyTransport

universe u₂ v₂ w₂

variable {S : Type u₂} [CommRing S] [HasDerivedCategory.{w₂} (ModuleCat.{v₂} S)]
    (e : DerivedCategory (ModuleCat.{v₁} R) ≌ DerivedCategory (ModuleCat.{v₂} S))
    [e.functor.Additive]

omit [e.functor.Additive] in
/-- The transpose of the unitor of `ω`, composed with the unit of an equivalence on `1`, is the
homothety composed with it. -/
private theorem homEquiv_symm_tensorMap_unitorLeft (ω : DerivedCategory (ModuleCat.{v₂} S)) :
    (d.homEquiv (e.inverse.obj (e.functor.obj one)) (e.inverse.obj ω)
          (e.inverse.obj ω)).symm
        (d.tensor.map ((e.unitIso.inv.app one, 𝟙 (e.inverse.obj ω)) :
            (e.inverse.obj (e.functor.obj one), e.inverse.obj ω) ⟶
              (one, e.inverse.obj ω)) ≫ (lam (e.inverse.obj ω)).hom) =
      e.unitIso.inv.app one ≫ derivedHomothety d one lam (e.inverse.obj ω) := by
  apply (d.homEquiv _ (e.inverse.obj ω) (e.inverse.obj ω)).injective
  rw [AddEquiv.apply_symm_apply, d.homEquiv_naturality_left, derivedHomothety]
  simp only [Functor.id_obj, AddEquiv.apply_symm_apply]

/-- Let an adjunction be transported along an equivalence of derived categories. The homothety of
`ω` is the image of that of the preimage of `ω`, composed with the unit and the counit of the
equivalence. -/
theorem derivedHomothety_transport (ω : DerivedCategory (ModuleCat.{v₂} S)) :
    derivedHomothety (d.transport e) (e.functor.obj one)
        (DerivedHomAdjunction.transportUnitorLeft d one lam e) ω =
      e.counitInv.app (e.functor.obj one) ≫
        e.functor.map (e.unitIso.inv.app one ≫
          derivedHomothety d one lam (e.inverse.obj ω)) := by
  dsimp only [derivedHomothety, DerivedHomAdjunction.transport,
    DerivedHomAdjunction.transportHomEquiv, DerivedHomAdjunction.transportUnitorLeft,
    DerivedHomAdjunction.transportTensor, DerivedHomAdjunction.transportHom]
  simp only [AddEquiv.symm_trans_apply, AddEquiv.symm_symm, Adjunction.homAddEquiv_apply,
    Adjunction.homEquiv_unit, Equivalence.toAdjunction_unit, Equivalence.symm_functor,
    Equivalence.symm_inverse, Equivalence.symm_unit, Iso.trans_hom, Functor.mapIso_hom,
    Iso.prod_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Iso.refl_hom]
  rw [Equivalence.unit_comp_inverse_map_counit e,
    homEquiv_symm_tensorMap_unitorLeft d one lam e ω, derivedHomothety]

/-- Let an adjunction be transported along an equivalence of derived categories. The homothety of
`ω` is an isomorphism if that of the preimage of `ω` is. -/
theorem isIso_derivedHomothety_transport (ω : DerivedCategory (ModuleCat.{v₂} S))
    (h : IsIso (derivedHomothety d one lam (e.inverse.obj ω))) :
    IsIso (derivedHomothety (d.transport e) (e.functor.obj one)
      (DerivedHomAdjunction.transportUnitorLeft d one lam e) ω) := by
  have := h
  have h2 : IsIso (e.counitInv.app (e.functor.obj one) ≫
      e.functor.map (e.unitIso.inv.app one ≫
        derivedHomothety d one lam (e.inverse.obj ω))) := inferInstance
  rw [derivedHomothety_transport]
  exact h2

end HomothetyTransport

end AbstractBiduality

/-- The biduality `K ⟶ RHom_A(RHom_A(K, ω), ω)`. -/
def dualizingBidualityMor (ω K : DerivedCategory (ModuleCat.{max u v} A)) :
    K ⟶ (dualizingDerivedHomFunctor.{u, v} A ω).obj
      (Opposite.op ((dualizingDerivedHomFunctor.{u, v} A ω).obj (Opposite.op K))) :=
  bidualityMor (derivedHomAdjunctionOverRing A) ω K

open CategoryTheory.MonoidalCategory in
/-- The homothety of `ω` over `A` is an isomorphism if that over `ULift A` of the preimage of `ω`
is. -/
theorem isIso_derivedHomothety_overRing (ω : DerivedCategory (ModuleCat.{max u v} A))
    (h : IsIso (derivedHomothety
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (Model.Complex (ULift.{v} A))))
      (derivedHomAdjunctionULift.{u, v, max u v + 1} (R := A)).tensorUnitLeft
      ((derivedScalarEquivalence.{u, v} A).inverse.obj ω))) :
    IsIso (derivedHomothety (derivedHomAdjunctionOverRing A) (derivedTensorUnit A)
      (derivedTensorUnitLeft A) ω) :=
  isIso_derivedHomothety_transport _ _ _ (derivedScalarEquivalence.{u, v} A) ω h

end Dualizing

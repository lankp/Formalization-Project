/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingModuleProperties/Properties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.Tags.StacksAttribute
import all Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure

/-!
# Properties, tensor products and algebras under formal glueing

The equivalences of formal glueing detect finite generation, finite presentation, flatness and
projectivity on the components of a glueing datum.  They are symmetric monoidal for the tensor
product of glueing data by components, and so induce equivalences on commutative algebras.

## Main results

* `FormalGlueing.formalGlueing_preserves_moduleProperties_tensor_and_algebras`: this statement for
  a finite family, for one element, and for the completion of a Noetherian ring.

## Implementation notes

The tensor product of glueing data is determined by the condition that the projections to the
generic and to the local components are braided monoidal functors.

## References

* [Stacks Project, Tag 05EU](https://stacks.math.columbia.edu/tag/05EU)
-/

@[expose] public section

namespace FormalGlueing

universe u v w

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped TensorProduct
open TensorProduct

private theorem baseChange_hom_ext
    {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {φ ψ : S ⊗[R] M →ₗ[S] N}
    (h : ∀ m, φ ((1 : S) ⊗ₜ[R] m) = ψ ((1 : S) ⊗ₜ[R] m)) : φ = ψ := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    have eq : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [eq, map_smul, map_smul, h]

/-- A functor out of the transported symmetric monoidal structure is braided as soon as its
precomposition with the equivalence is isomorphic to a braided functor. -/
private noncomputable abbrev braidedProjectionOfIso
    {C D E : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] [Category D]
    [Category E] [MonoidalCategory E] [SymmetricCategory E]
    (e : C ≌ D) (P : D ⥤ E) {Q : C ⥤ E} [Q.Braided] (i : Q ≅ e.functor ⋙ P) :
    letI := Monoidal.transport e
    letI : SymmetricCategory D := Monoidal.Transported.instSymmetricCategory e
    P.Braided :=
  letI := braidedOfNatIso i
  braidedProjection e P

/-- The transported monoidal structure makes an equivalence monoidal. -/
private theorem isMonoidal_transport
    {C D : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] [Category D]
    (e : C ≌ D) :
    letI := Monoidal.transport e
    letI : SymmetricCategory D := Monoidal.Transported.instSymmetricCategory e
    letI : e.functor.Braided := Monoidal.instBraidedTransportedFunctorEquivalenceTransported e
    letI : e.inverse.Braided := Monoidal.instBraidedTransportedInverseEquivalenceTransported e
    e.IsMonoidal := by
  let := Monoidal.transport e
  let : SymmetricCategory D := Monoidal.Transported.instSymmetricCategory e
  let : e.functor.Braided := Monoidal.instBraidedTransportedFunctorEquivalenceTransported e
  let : e.inverse.Braided := Monoidal.instBraidedTransportedInverseEquivalenceTransported e
  let : (Monoidal.equivalenceTransported e).symm.IsMonoidal := inferInstance
  exact Equivalence.isMonoidal_symm (e := (Monoidal.equivalenceTransported e).symm)

/-- The base change of a tensor product is natural in both factors. -/
private theorem distribBaseChange_map_apply {R S M M' N N' : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N]
    [Module R N] [AddCommGroup N'] [Module R N'] (g : M →ₗ[R] M') (h : N →ₗ[R] N')
    (t : M ⊗[R] N) :
    TensorProduct.map (g.baseChange S) (h.baseChange S)
        (AlgebraTensorModule.distribBaseChange R S M N ((1 : S) ⊗ₜ[R] t)) =
      AlgebraTensorModule.distribBaseChange R S M' N' ((1 : S) ⊗ₜ[R] TensorProduct.map g h t) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul m n => rfl

/-- The base change of a tensor product is compatible with the associativity. -/
private theorem distribBaseChange_assoc_apply {R M N K : Type*} (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup K] [Module R K] (t : (M ⊗[R] N) ⊗[R] K) :
    TensorProduct.assoc S (S ⊗[R] M) (S ⊗[R] N) (S ⊗[R] K)
        (TensorProduct.map (AlgebraTensorModule.distribBaseChange R S M N).toLinearMap
          LinearMap.id (AlgebraTensorModule.distribBaseChange R S (M ⊗[R] N) K
            ((1 : S) ⊗ₜ[R] t))) =
      TensorProduct.map LinearMap.id (AlgebraTensorModule.distribBaseChange R S N K).toLinearMap
        (AlgebraTensorModule.distribBaseChange R S M (N ⊗[R] K)
          ((1 : S) ⊗ₜ[R] TensorProduct.assoc R M N K t)) := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul x k =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m n => rfl

@[instance_reducible]
private noncomputable def finiteScalarExtensionMonoidal
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (FormalGlueing.finiteExtensionOfScalars.{u, u, u} R S).Monoidal := by
  let unit := AlgebraTensorModule.rid R S S
  exact Functor.CoreMonoidal.toMonoidal
    (Functor.CoreMonoidal.mk'
      (εIso := unit.symm.toFGModuleCatIso)
      (μIso := fun M N ↦ (AlgebraTensorModule.distribBaseChange R S M N).symm.toFGModuleCatIso)
      (μIso_inv_natural_left := fun g N ↦ FGModuleCat.hom_ext (baseChange_hom_ext
        fun t ↦ by
          have h := distribBaseChange_map_apply (S := S) g.hom.hom (.id (R := R) (M := N)) t
          rw [LinearMap.baseChange_id] at h
          exact h))
      (μIso_inv_natural_right := fun M g ↦ FGModuleCat.hom_ext (baseChange_hom_ext
        fun t ↦ by
          have h := distribBaseChange_map_apply (S := S) (.id (R := R) (M := M)) g.hom.hom t
          rw [LinearMap.baseChange_id] at h
          exact h))
      (oplax_associativity := fun M N K ↦ FGModuleCat.hom_ext (baseChange_hom_ext
        (distribBaseChange_assoc_apply S)))
      (oplax_left_unitality := fun M ↦ FGModuleCat.hom_ext (baseChange_hom_ext fun m ↦
        congrArg (· ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)) (one_smul R (1 : S)).symm))
      (oplax_right_unitality := fun M ↦ FGModuleCat.hom_ext (baseChange_hom_ext fun m ↦
        congrArg (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] ·) (one_smul R (1 : S)).symm)))

-- Normalize the two tensor flips through extension of scalars.
@[instance_reducible]
private noncomputable def finiteScalarExtensionBraided
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    (FormalGlueing.finiteExtensionOfScalars.{u, u, u} R S).Braided := by
  refine { __ := finiteScalarExtensionMonoidal R S, braided := ?_ }
  intro M N
  apply FGModuleCat.hom_ext
  change ((TensorProduct.comm R M N).toLinearMap.baseChange S).comp
      (AlgebraTensorModule.distribBaseChange R S M N).symm.toLinearMap =
    (AlgebraTensorModule.distribBaseChange R S N M).symm.toLinearMap.comp
      (TensorProduct.comm S (S ⊗[R] M) (S ⊗[R] N)).toLinearMap
  apply TensorProduct.ext'
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul b n =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        AlgebraTensorModule.distribBaseChange_symm_tmul, LinearMap.baseChange_tmul,
        TensorProduct.comm_tmul, mul_comm]

/-- Linear maps from the twofold base change of a tensor product are equal if they agree on the
images of the pure tensors. -/
private theorem doubleTensor_tmul_hom_ext {R S U M N P : Type*} [CommRing R] [CommRing S]
    [CommRing U] [Algebra R S] [Algebra S U] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module U P] {φ ψ : U ⊗[S] (S ⊗[R] (M ⊗[R] N)) →ₗ[U] P}
    (h : ∀ m n, φ ((1 : U) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (m ⊗ₜ[R] n))) =
      ψ ((1 : U) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (m ⊗ₜ[R] n)))) : φ = ψ := by
  refine doubleTensor_hom_ext fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul m n => exact h m n

/-- A natural transformation between two iterated extensions of scalars that sends `1 ⊗ 1 ⊗ m` to
`1 ⊗ 1 ⊗ m` is monoidal. -/
private theorem finiteScalarComparison_isMonoidal
    (R S T U : Type u) [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra R T] [Algebra S U] [Algebra T U]
    (τ : FormalGlueing.finiteExtensionOfScalars R S ⋙ FormalGlueing.finiteExtensionOfScalars S U ⟶
      FormalGlueing.finiteExtensionOfScalars R T ⋙ FormalGlueing.finiteExtensionOfScalars T U)
    (hτ : ∀ (M : FGModuleCat.{u} R) (m : M),
      τ.app M ((1 : U) ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m)) =
        (1 : U) ⊗ₜ[T] ((1 : T) ⊗ₜ[R] m)) :
    letI := finiteScalarExtensionMonoidal R S
    letI := finiteScalarExtensionMonoidal R T
    letI := finiteScalarExtensionMonoidal S U
    letI := finiteScalarExtensionMonoidal T U
    τ.IsMonoidal := by
  let := finiteScalarExtensionMonoidal R S
  let := finiteScalarExtensionMonoidal R T
  let := finiteScalarExtensionMonoidal S U
  let := finiteScalarExtensionMonoidal T U
  let F := FormalGlueing.finiteExtensionOfScalars.{u, u, u} R S ⋙
    FormalGlueing.finiteExtensionOfScalars S U
  let G := FormalGlueing.finiteExtensionOfScalars.{u, u, u} R T ⋙
    FormalGlueing.finiteExtensionOfScalars T U
  constructor
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change τ.app (FGModuleCat.of R R) (s ⊗ₜ[S] ((1 : S) ⊗ₜ[R] (1 : R))) =
      s ⊗ₜ[T] ((1 : T) ⊗ₜ[R] (1 : R))
    have h (V : Type u) [CommRing V] [Algebra R V] [Algebra V U] (z : V ⊗[R] R) :
        (s : U) ⊗ₜ[V] z = (s : U) • ((1 : U) ⊗ₜ[V] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg _ (h S _)).trans ((map_smul (τ.app (FGModuleCat.of R R)).hom.hom s _).trans
      ((congrArg _ (hτ (FGModuleCat.of R R) (1 : R))).trans (h T _).symm))
  · intro M N
    apply (cancel_epi (Functor.OplaxMonoidal.δ F M N)).mp
    apply (cancel_mono (Functor.OplaxMonoidal.δ G M N)).mp
    simp only [F, G, Category.assoc, Functor.Monoidal.δ_μ_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
    apply FGModuleCat.hom_ext
    exact doubleTensor_tmul_hom_ext fun m n ↦
      (congrArg (Functor.OplaxMonoidal.δ G M N) (hτ (M ⊗ N) (m ⊗ₜ[R] n))).trans
        (congrArg₂ (fun (a : U ⊗[T] (T ⊗[R] M)) (b : U ⊗[T] (T ⊗[R] N)) ↦ a ⊗ₜ[U] b)
          (hτ M m) (hτ N n)).symm

/-- An equivalence `e` transports a symmetric monoidal structure such that `e` is braided and so are
the functors whose compositions with `e` are braided. -/
private theorem exists_transported_braided {ι : Type*} {𝒜 𝒟 𝒳 : Type*} {𝒴 : ι → Type*}
    [Category 𝒜] [Category 𝒟] [Category 𝒳] [∀ i, Category (𝒴 i)]
    {_ : MonoidalCategory 𝒜} {_ : SymmetricCategory 𝒜} {_ : MonoidalCategory 𝒳}
    {_ : SymmetricCategory 𝒳} {_ : ∀ i, MonoidalCategory (𝒴 i)} {_ : ∀ i, SymmetricCategory (𝒴 i)}
    (e : 𝒜 ≌ 𝒟) {F : 𝒜 ⥤ 𝒟} {G : 𝒟 ⥤ 𝒜} (hF : e.functor = F) (hG : e.inverse = G)
    {g : 𝒜 ⥤ 𝒳} {l : ∀ i, 𝒜 ⥤ 𝒴 i} {p : 𝒟 ⥤ 𝒳} {q : ∀ i, 𝒟 ⥤ 𝒴 i}
    (hg : g.Braided) (hl : ∀ i, (l i).Braided) (ep : F ⋙ p ≅ g) (eq : ∀ i, F ⋙ q i ≅ l i) :
    ∃ (_ : MonoidalCategory 𝒟) (_ : SymmetricCategory 𝒟) (_ : p.Braided)
      (_ : ∀ i, (q i).Braided) (_ : F.Braided) (_ : G.Braided) (_ : e.functor.Braided)
      (_ : e.inverse.Braided), e.IsMonoidal := by
  subst hF hG
  exact ⟨Monoidal.transport e, Monoidal.Transported.instSymmetricCategory e,
    braidedProjectionOfIso e p ep.symm, fun i ↦ braidedProjectionOfIso e (q i) (eq i).symm,
    Monoidal.instBraidedTransportedFunctorEquivalenceTransported e,
    Monoidal.instBraidedTransportedInverseEquivalenceTransported e,
    Monoidal.instBraidedTransportedFunctorEquivalenceTransported e,
    Monoidal.instBraidedTransportedInverseEquivalenceTransported e, isMonoidal_transport e⟩

/-- The equivalence with a category of glueing data that a commutative square of braided functors
gives is symmetric monoidal, for a structure that makes the two projections braided. -/
private theorem exists_monoidal_glueing {𝒜 𝒳 𝒴 𝒵 : Type*}
    [Category 𝒜] [Category 𝒳] [Category 𝒴] [Category 𝒵]
    {_ : MonoidalCategory 𝒜} {_ : SymmetricCategory 𝒜} {_ : MonoidalCategory 𝒳}
    {_ : SymmetricCategory 𝒳} {_ : MonoidalCategory 𝒴} {_ : SymmetricCategory 𝒴}
    {_ : MonoidalCategory 𝒵} {_ : SymmetricCategory 𝒵}
    {g : 𝒜 ⥤ 𝒳} {l : 𝒜 ⥤ 𝒴} {g' : 𝒳 ⥤ 𝒵} {l' : 𝒴 ⥤ 𝒵} (hg : g.Braided) (hl : l.Braided)
    (hg' : g'.Braided) (hl' : l'.Braided) (c : g ⋙ g' ≅ l ⋙ l') (hc : c.hom.IsMonoidal)
    (hF : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g' l' 𝒜).obj
      ⟨g, l, c⟩).IsEquivalence) {P : 𝒜 → Prop} (hP : ∀ M, P M) :
    letI F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g' l' 𝒜).obj
      ⟨g, l, c⟩
    ∃ (glueingTensor : MonoidalCategory (CategoricalPullback g' l'))
        (e : 𝒜 ≌ CategoricalPullback g' l'),
      letI := glueingTensor
      ∃ (_ : SymmetricCategory (CategoricalPullback g' l')) (_ : g.Braided) (_ : l.Braided)
          (_ : g'.Braided) (_ : l'.Braided) (_ : c.hom.IsMonoidal)
          (_ : (CategoricalPullback.π₁ g' l').Braided)
          (_ : (CategoricalPullback.π₂ g' l').Braided)
          (_ : F.Braided) (_ : e.functor.Braided) (_ : e.inverse.Braided) (_ : e.IsMonoidal),
        e.functor = F ∧ (∀ M, P M) ∧
          ∃ algebraEquivalence : CommMon 𝒜 ≌ CommMon (CategoricalPullback g' l'),
            algebraEquivalence = e.mapCommMon := by
  let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g' l' 𝒜).obj
    ⟨g, l, c⟩
  have : F.IsEquivalence := hF
  let e := F.asEquivalence
  let := Monoidal.transport e
  let s : SymmetricCategory (CategoricalPullback g' l') :=
    Monoidal.Transported.instSymmetricCategory e
  let hf : e.functor.Braided := Monoidal.instBraidedTransportedFunctorEquivalenceTransported e
  let hi : e.inverse.Braided := Monoidal.instBraidedTransportedInverseEquivalenceTransported e
  have hm : e.IsMonoidal := isMonoidal_transport e
  exact ⟨Monoidal.transport e, e, s, hg, hl, hg', hl', hc,
    braidedProjectionOfIso e _ (Q := g) (Iso.refl _),
    braidedProjectionOfIso e _ (Q := l) (Iso.refl _), hf, hf, hi, hm, rfl, hP,
    e.mapCommMon, rfl⟩

/-- A module has one of the four properties if the components of its glueing datum have it. -/
private theorem moduleProperty_iff_canonicalFunctor {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] {r : ℕ} (f : Fin r → R) (hflat : Module.Flat R S)
    (hq : Function.Bijective (Ideal.quotientMap
      ((Ideal.span (Set.range f)).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (M : ModuleCat.{max u v w} R) (k : Fin 4) :
    let c := moduleGlueingConstruction.{u, v, w} S f
    letI := c.category
    moduleProperty k R M ↔ moduleProperty k S (c.canonical.obj M).generic ∧
      ∀ i, moduleProperty k (Localization.Away (f i)) ((c.canonical.obj M).localPiece i) := by
  intro c
  refine (moduleProperty_iff_glueing_baseChange k S f hflat hq M).trans
    (and_congr (moduleProperty_equiv_iff k (c.canonicalGeneric M)).symm (forall_congr' fun i ↦ ?_))
  exact (moduleProperty_equiv_iff k ((c.canonicalLocal M i).trans
    (LocalizedModule.equivTensorProduct (Submonoid.powers (f i)) M))).symm

/-- A finite module over a Noetherian ring has one of the four properties if its completion and its
localization have it. -/
private theorem moduleProperty_iff_adicCompletion {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : R) (M : FGModuleCat.{u} R) (k : Fin 4) :
    moduleProperty k R M ↔
      moduleProperty k (AdicCompletion (Ideal.span {f}) R)
          ((finiteAdicCompletion R (Ideal.span {f})).obj M) ∧
        moduleProperty k (Localization.Away f)
          ((finiteExtensionOfScalars R (Localization.Away f)).obj M) :=
  (moduleProperty_iff_principal_baseChange k _ f (AdicCompletion.flat_of_isNoetherian _)
    (AdicCompletion.quotientMap_bijective _ (Ideal.fg_of_isNoetherianRing _)) M.obj).trans
      (and_congr (moduleProperty_equiv_iff k ((largeExtendScalarsEquiv _ M.obj).trans
        (adicCompletionTensorEquiv R _ M)))
        (moduleProperty_equiv_iff k (largeExtendScalarsEquiv _ M.obj)))

/-- The completion of finite modules over a Noetherian ring is a braided functor. -/
@[instance_reducible]
private noncomputable def finiteAdicCompletionBraided (R : Type u) [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) : (finiteAdicCompletion.{u, u} R I).Braided :=
  letI := finiteScalarExtensionBraided R (AdicCompletion I R)
  braidedOfNatIso (finiteAdicCompletionIsoExtensionOfScalars.{u, u} R I).symm

/-- The comparison over the overlap of the completion with the localization is monoidal. -/
private theorem adicCompletion_comparison_isMonoidal {R T U : Type u} [CommRing R]
    [IsNoetherianRing R] [CommRing T] [CommRing U] (I : Ideal R) [Algebra R T]
    [Algebra (AdicCompletion I R) U] [Algebra T U]
    (c : finiteAdicCompletion.{u, u} R I ⋙ finiteExtensionOfScalars (AdicCompletion I R) U ≅
      finiteExtensionOfScalars.{u, u, u} R T ⋙ finiteExtensionOfScalars T U)
    (hc : ∀ (M : FGModuleCat.{u} R) (m : M), c.hom.app M
      ((1 : U) ⊗ₜ[AdicCompletion I R] AdicCompletion.of I M m) = (1 : U) ⊗ₜ[T] ((1 : T) ⊗ₜ[R] m)) :
    letI := finiteAdicCompletionBraided R I
    letI := finiteScalarExtensionBraided R T
    letI := finiteScalarExtensionBraided (AdicCompletion I R) U
    letI := finiteScalarExtensionBraided T U
    c.hom.IsMonoidal := by
  let := finiteScalarExtensionBraided R (AdicCompletion I R)
  let := finiteAdicCompletionBraided R I
  let := finiteScalarExtensionBraided R T
  let := finiteScalarExtensionBraided (AdicCompletion I R) U
  let := finiteScalarExtensionBraided T U
  let a := finiteAdicCompletionIsoExtensionOfScalars.{u, u} R I
  have : a.symm.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport a.symm
  have : a.hom.IsMonoidal := inferInstanceAs a.symm.inv.IsMonoidal
  let c' := Functor.isoWhiskerRight a.symm (finiteExtensionOfScalars (AdicCompletion I R) U) ≪≫ c
  have : c'.hom.IsMonoidal := by
    refine finiteScalarComparison_isMonoidal R _ T U c'.hom fun M m ↦ ?_
    change c.hom.app M ((1 : U) ⊗ₜ[AdicCompletion I R]
      (a.inv.app M ((1 : AdicCompletion I R) ⊗ₜ[R] m))) = _
    rw [finiteAdicCompletionIsoExtensionOfScalars_inv_app_tmul, one_smul]
    exact hc M m
  let G := finiteExtensionOfScalars.{u, u, u} (AdicCompletion I R) U
  have h : c.hom = Functor.whiskerRight a.hom G ≫ c'.hom := NatTrans.ext (funext fun M ↦ by
    change c.hom.app M = G.map (a.hom.app M) ≫ G.map (a.inv.app M) ≫ c.hom.app M
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp])
  rw [h]
  infer_instance

/-- Formal glueing detects finite generation, finite presentation, flatness and projectivity on
components, is symmetric monoidal for the tensor product by components, and induces an equivalence
of categories of commutative algebras.  The three parts are the equivalence for a finite family, the
one for a principal localization, and the one for finitely generated modules over the completion of
a Noetherian ring. -/
@[stacks 05EU]
theorem formalGlueing_preserves_moduleProperties_tensor_and_algebras :
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
      (r : ℕ) (f : Fin r → R), Module.Flat R S →
      Function.Bijective
        (Ideal.quotientMap
          ((Ideal.span (Set.range f)).map (algebraMap R S))
          (algebraMap R S) Ideal.le_comap_map) →
      let c := moduleGlueingConstruction.{u, v, w} S f
      letI := c.category
      let G := ModuleGlueingDatum.{u, v, w} S f c.comparison
      ∃ (sourceTensor : LargeModuleMonoidalStructure.{u, max u v w} R)
          (genericTensor : LargeModuleMonoidalStructure.{v, max u v w} S)
          (localTensor : ∀ i, LargeModuleMonoidalStructure.{u, max u v w}
            (Localization.Away (f i)))
          (glueingTensor : MonoidalCategory G)
          (e : ModuleCat.{max u v w} R ≌ G),
        letI := sourceTensor.monoidal
        letI := genericTensor.monoidal
        letI (i : Fin r) := (localTensor i).monoidal
        letI := sourceTensor.symmetric
        letI := genericTensor.symmetric
        letI (i : Fin r) := (localTensor i).symmetric
        letI := glueingTensor
        ∃ (_ : SymmetricCategory G)
            (_ : (genericProjection S f c).Braided)
            (_ : ∀ i, (localProjection S f c i).Braided)
            (_ : c.canonical.Braided) (_ : c.sections.Braided)
            (_ : e.functor.Braided) (_ : e.inverse.Braided) (_ : e.IsMonoidal),
          e.functor = c.canonical ∧ e.inverse = c.sections ∧
          (∀ M : ModuleCat.{max u v w} R,
            (Module.Finite R M ↔
              Module.Finite S (e.functor.obj M).generic ∧
                ∀ i, Module.Finite (Localization.Away (f i))
                  ((e.functor.obj M).localPiece i)) ∧
            (Module.FinitePresentation R M ↔
              Module.FinitePresentation S (e.functor.obj M).generic ∧
                ∀ i, Module.FinitePresentation (Localization.Away (f i))
                  ((e.functor.obj M).localPiece i)) ∧
            (Module.Flat R M ↔
              Module.Flat S (e.functor.obj M).generic ∧
                ∀ i, Module.Flat (Localization.Away (f i))
                  ((e.functor.obj M).localPiece i)) ∧
            (Module.Projective R M ↔
              Module.Projective S (e.functor.obj M).generic ∧
                ∀ i, Module.Projective (Localization.Away (f i))
                  ((e.functor.obj M).localPiece i))) ∧
          ∃ algebraEquivalence : CommMon (ModuleCat.{max u v w} R) ≌ CommMon G,
            algebraEquivalence = e.mapCommMon) ∧
    (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [Algebra R S]
      (f : R), Module.Flat R S →
      Function.Bijective
        (Ideal.quotientMap ((Ideal.span {f}).map (algebraMap R S))
          (algebraMap R S) Ideal.le_comap_map) →
      let Rf := Localization.Away f
      let Sf := Localization.Away (algebraMap R S f)
      let ρ := FormalGlueing.principalLocalizationMap R S f
      letI : Algebra Rf Sf := ρ.toAlgebra
      let generic := ModuleCat.extendScalars.{u, v, max u v w} (algebraMap R S)
      let localPiece := ModuleCat.extendScalars.{u, u, max u v w} (algebraMap R Rf)
      let genericOverlap := ModuleCat.extendScalars.{v, v, max u v w} (algebraMap S Sf)
      let localOverlap := ModuleCat.extendScalars.{u, v, max u v w} (algebraMap Rf Sf)
      ∃ comparison : generic ⋙ genericOverlap ≅ localPiece ⋙ localOverlap,
        (∀ (M : ModuleCat.{max u v w} R) (m : M),
          comparison.hom.app M
              ((ModuleCat.extendRestrictScalarsAdj.{max u v w, v, v}
                (algebraMap S Sf)).unit.app
                (generic.obj M)
                ((ModuleCat.extendRestrictScalarsAdj.{max u v w, u, v}
                  (algebraMap R S)).unit.app M m)) =
            (ModuleCat.extendRestrictScalarsAdj.{max u v w, u, v}
              (algebraMap Rf Sf)).unit.app
              (localPiece.obj M)
              ((ModuleCat.extendRestrictScalarsAdj.{max u v w, u, u}
                (algebraMap R Rf)).unit.app M m)) ∧
        let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          genericOverlap localOverlap (ModuleCat.{max u v w} R)).obj
          { fst := generic, snd := localPiece, iso := comparison }
        ∃ (sourceTensor : LargeModuleMonoidalStructure.{u, max u v w} R)
            (genericTensor : LargeModuleMonoidalStructure.{v, max u v w} S)
            (localTensor : LargeModuleMonoidalStructure.{u, max u v w} Rf)
            (overlapTensor : LargeModuleMonoidalStructure.{v, max u v w} Sf)
            (glueingTensor : MonoidalCategory
              (CategoricalPullback genericOverlap localOverlap))
            (e : ModuleCat.{max u v w} R ≌
              CategoricalPullback genericOverlap localOverlap),
          letI := sourceTensor.monoidal
          letI := genericTensor.monoidal
          letI := localTensor.monoidal
          letI := overlapTensor.monoidal
          letI := sourceTensor.symmetric
          letI := genericTensor.symmetric
          letI := localTensor.symmetric
          letI := overlapTensor.symmetric
          letI := glueingTensor
          ∃ (_ : SymmetricCategory (CategoricalPullback genericOverlap localOverlap))
              (_ : generic.Braided) (_ : localPiece.Braided)
              (_ : genericOverlap.Braided) (_ : localOverlap.Braided)
              (_ : comparison.hom.IsMonoidal)
              (_ : (CategoricalPullback.π₁ genericOverlap localOverlap).Braided)
              (_ : (CategoricalPullback.π₂ genericOverlap localOverlap).Braided)
              (_ : F.Braided) (_ : e.functor.Braided) (_ : e.inverse.Braided)
              (_ : e.IsMonoidal),
            e.functor = F ∧
            (∀ M : ModuleCat.{max u v w} R,
              (Module.Finite R M ↔ Module.Finite S (F.obj M).fst ∧
                Module.Finite Rf (F.obj M).snd) ∧
              (Module.FinitePresentation R M ↔
                Module.FinitePresentation S (F.obj M).fst ∧
                  Module.FinitePresentation Rf (F.obj M).snd) ∧
              (Module.Flat R M ↔ Module.Flat S (F.obj M).fst ∧
                Module.Flat Rf (F.obj M).snd) ∧
              (Module.Projective R M ↔ Module.Projective S (F.obj M).fst ∧
                Module.Projective Rf (F.obj M).snd)) ∧
            ∃ algebraEquivalence : CommMon (ModuleCat.{max u v w} R) ≌
                CommMon (CategoricalPullback genericOverlap localOverlap),
              algebraEquivalence = e.mapCommMon) ∧
    (∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (f : R),
      let I := Ideal.span {f}
      let Rhat := AdicCompletion I R
      let Rf := Localization.Away f
      let Sf := Localization.Away (algebraMap R Rhat f)
      let ρ := FormalGlueing.principalLocalizationMap R Rhat f
      letI : Algebra Rf Sf := ρ.toAlgebra
      let completion := FormalGlueing.finiteAdicCompletion R I
      let localPiece := FormalGlueing.finiteExtensionOfScalars R Rf
      let completionOverlap := FormalGlueing.finiteExtensionOfScalars Rhat Sf
      let localOverlap := FormalGlueing.finiteExtensionOfScalars Rf Sf
      ∃ comparison : completion ⋙ completionOverlap ≅ localPiece ⋙ localOverlap,
        (∀ (M : FGModuleCat.{u} R) (m : M) (s : Sf),
          comparison.hom.app M (s ⊗ₜ[Rhat] AdicCompletion.of I M m) =
            s ⊗ₜ[Rf] ((1 : Rf) ⊗ₜ[R] m)) ∧
        let F := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          completionOverlap localOverlap (FGModuleCat.{u} R)).obj
          { fst := completion, snd := localPiece, iso := comparison }
        ∃ (glueingTensor : MonoidalCategory
              (CategoricalPullback completionOverlap localOverlap))
            (e : FGModuleCat.{u} R ≌
              CategoricalPullback completionOverlap localOverlap),
          letI := glueingTensor
          ∃ (_ : SymmetricCategory (CategoricalPullback completionOverlap localOverlap))
              (_ : completion.Braided) (_ : localPiece.Braided)
              (_ : completionOverlap.Braided) (_ : localOverlap.Braided)
              (_ : comparison.hom.IsMonoidal)
              (_ : (CategoricalPullback.π₁ completionOverlap localOverlap).Braided)
              (_ : (CategoricalPullback.π₂ completionOverlap localOverlap).Braided)
              (_ : F.Braided) (_ : e.functor.Braided) (_ : e.inverse.Braided)
              (_ : e.IsMonoidal),
            e.functor = F ∧
            (∀ M : FGModuleCat.{u} R,
              (Module.Finite R M ↔ Module.Finite Rhat (F.obj M).fst ∧
                Module.Finite Rf (F.obj M).snd) ∧
              (Module.FinitePresentation R M ↔
                Module.FinitePresentation Rhat (F.obj M).fst ∧
                  Module.FinitePresentation Rf (F.obj M).snd) ∧
              (Module.Flat R M ↔ Module.Flat Rhat (F.obj M).fst ∧
                Module.Flat Rf (F.obj M).snd) ∧
              (Module.Projective R M ↔ Module.Projective Rhat (F.obj M).fst ∧
                Module.Projective Rf (F.obj M).snd)) ∧
            ∃ algebraEquivalence : CommMon (FGModuleCat.{u} R) ≌
                CommMon (CategoricalPullback completionOverlap localOverlap),
              algebraEquivalence = e.mapCommMon) := by
  refine ⟨?_, ?_, ?_⟩
  · intro R S _ _ _ r f hflat hq c
    obtain ⟨e, he, hi⟩ := FormalGlueing.canonicalFunctor_sections_areQuasiInverse R S f hflat hq
    let := c.category
    obtain ⟨m, s, hp, hl, hF, hG, hf, hi', hm⟩ := exists_transported_braided e he hi
      (scalarExtensionBraided.{u, v, max u v w} (algebraMap R S))
      (fun i ↦ scalarExtensionBraided.{u, u, max u v w} (algebraMap R (Localization.Away (f i))))
      (canonicalGenericIso S f) (canonicalLocalIso S f)
    refine ⟨largeModuleTensor R, largeModuleTensor S, fun i ↦ largeModuleTensor _, m, e, s, hp, hl,
      hF, hG, hf, hi', hm, he, hi, fun M ↦ ?_, _, rfl⟩
    have h := moduleProperty_iff_canonicalFunctor.{u, v, w} S f hflat hq M
    exact he ▸ ⟨h 0, h 1, h 2, h 3⟩
  · intro R S _ _ _ f hflat hq
    obtain ⟨c, hc, hF⟩ := FormalGlueing.exists_canonicalModuleGlueingEquivalence R S f hflat hq
    have h M k := moduleProperty_iff_principal_baseChange.{u, v, max u v w} k S f hflat hq M
    exact ⟨c, hc, largeModuleTensor R, largeModuleTensor S, largeModuleTensor _,
      largeModuleTensor _, exists_monoidal_glueing (scalarExtensionBraided.{u, v, max u v w} _)
      (scalarExtensionBraided.{u, u, max u v w} _) (scalarExtensionBraided.{v, v, max u v w} _)
      (scalarExtensionBraided.{u, v, max u v w} _) c
      (scalarComparison_isMonoidal.{max u v w, u, v, u, v} _ _ _ _ c.hom hc) hF
      fun M ↦ ⟨h M 0, h M 1, h M 2, h M 3⟩⟩
  · intro R _ _ f
    obtain ⟨c, hc, hF⟩ := FormalGlueing.exists_adicCompletionGlueingEquivalence R f
    let := (principalLocalizationMap R (AdicCompletion (Ideal.span {f}) R) f).toAlgebra
    have h := moduleProperty_iff_adicCompletion f
    exact ⟨c, hc, exists_monoidal_glueing (finiteAdicCompletionBraided R _)
      (finiteScalarExtensionBraided R _) (finiteScalarExtensionBraided _ _)
      (finiteScalarExtensionBraided _ _) c
      (adicCompletion_comparison_isMonoidal _ c fun M m ↦ hc M m 1) hF
      fun M ↦ ⟨h M 0, h M 1, h M 2, h M 3⟩⟩

end FormalGlueing

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.IsTensorProduct
import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.TensorUnitIso
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsModelComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.Tor.Independence
public import Preliminaries.MoreOnAlgebra.Tor.UniverseChange
public import Preliminaries.MoreOnAlgebra.Tor.VanishingResolution
public import Preliminaries.Tags.StacksAttribute

/-!
# Tor-independent base change

Let `R → A` and `R → R'` be homomorphisms of commutative rings, and let `A'` be a pushout, so `A' ≃
A ⊗[R] R'`. If `A` and `R'` are Tor independent over `R`, then the comparison `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A
A'` is an isomorphism in `D(R')` for every complex `K` of `A`-modules.

## Main results

* `RingTheory.TorIndependence.isIso_derivedBaseChangeComparison_of_torIndependent`: the comparison
  is an isomorphism.

## Implementation notes

It is enough to consider a K-flat complex `K` of `A`-modules. There `K ⊗ᴸ_A A'` is `K ⊗_A A'`. The
restriction of `K` to `R` need not be K-flat, but Tor independence gives a K-flat resolution of `R'`
over `R` that stays a resolution after extension of scalars to `A`, so `K ⊗ᴸ_R R'` is `K ⊗_R R'`.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings

namespace RingTheory.TorIndependence

universe uR uA uB uRp uAp v w

/-- For a pushout square, `R' ⊗[R] M ⟶ A' ⊗[A] M` is an isomorphism. -/
private theorem isIso_baseChange_of_isPushout
    {R : Type uR} {A : Type uA} {B : Type uB} {S : Type uAp}
    [CommRing R] [CommRing A] [CommRing B] [CommRing S]
    [Algebra R A] [Algebra R B] [Algebra R S] [Algebra A S] [Algebra B S]
    [IsScalarTower R A S] [IsScalarTower R B S] [Algebra.IsPushout R A B S]
    (τ : ModuleCat.restrictScalars.{max v uR uA uB uAp} (algebraMap R A) ⋙
        ModuleCat.extendScalars (algebraMap R B) ⟶
      ModuleCat.extendScalars (algebraMap A S) ⋙
        ModuleCat.restrictScalars (algebraMap B S))
    (hτ : ∀ (M : ModuleCat.{max v uR uA uB uAp} A) (b : B) (m : M),
      τ.app M (b ⊗ₜ[R,algebraMap R B] m) =
        (algebraMap B S b) ⊗ₜ[A,algebraMap A S] m) : IsIso τ := by
  have (M : ModuleCat.{max v uR uA uB uAp} A) : IsIso (τ.app M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let : Module R M := Module.compHom M (algebraMap R A)
    have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
    have : Algebra.IsPushout R B A S := .symm inferInstance
    let eB : (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B B) ≃ₗ[R] B :=
      { AddEquiv.refl B with map_smul' r b := (Algebra.smul_def (R := R) (A := B) r b).symm }
    let eS : (ModuleCat.restrictScalars (algebraMap A S)).obj (ModuleCat.of S S) ≃ₗ[A] S :=
      { AddEquiv.refl S with map_smul' a x := (Algebra.smul_def (R := A) (A := S) a x).symm }
    let u := TensorProduct.congr eB (LinearEquiv.refl R M)
    let w := TensorProduct.congr eS (LinearEquiv.refl A M)
    let c := (Algebra.IsPushout.cancelBaseChange R B A S M).symm
    have he : (τ.app M : _ → _) = w.symm ∘ c ∘ u := by
      funext x
      induction x using TensorProduct.inductionOn with
      | tmul b m =>
        refine (hτ M b m).trans (w.injective ?_)
        exact (Algebra.IsPushout.cancelBaseChange_symm_tmul R B A S M b m).symm
      | add x y hx hy =>
        exact ((τ.app M).hom.map_add x y).trans ((congrArg₂ (· + ·) hx hy).trans
          ((congrArg w.symm ((congrArg c (map_add u x y)).trans (map_add c _ _))).trans
            (map_add w.symm _ _)).symm)
    rw [he]
    exact w.symm.bijective.comp (c.bijective.comp u.bijective)
  exact NatIso.isIso_of_isIso_app τ

section TensorComparison

open CochainComplex.DerivedTensor

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive

/-- Isomorphic functors send the same morphisms to quasi-isomorphisms. -/
private theorem quasiIso_map_iff_of_natIso
    {C D ι : Type*} [Category* C] [Category* D] [Abelian D]
    {c : ComplexShape ι} {F G : C ⥤ HomologicalComplex D c} (e : F ≅ G) {X Y : C} (f : X ⟶ Y) :
    QuasiIso (F.map f) ↔ QuasiIso (G.map f) :=
  quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)

/-- The tensor product over `R` with the restriction of `K` is extension of scalars to `A`, followed
by the tensor product with `K` over `A` and restriction of scalars. -/
private theorem exists_tensor_restrictScalars_iso
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (K : CochainComplex (ModuleCat.{max v uR uA} A) ℤ) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA}
    letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
      ModuleCat.liftedModuleMonoidal.{uR, max v uA}
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR}
    letI : MonoidalCategory (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidal.{uA, max v uR}
    Nonempty (CochainComplex.trightCochain
      ((CochainComplex.restrictScalarsLarge.{v, uR, uA} f).obj K) ≅
      CochainComplex.extendScalarsLarge.{v, uR, uA} f ⋙ CochainComplex.trightCochain K ⋙
        CochainComplex.restrictScalarsLarge.{v, uR, uA} f) := by
  exact ⟨(tensorUnderlyingIso.{uR, uA, v} f K).symm ≪≫ Functor.associator _ _ _⟩

/-- Let `K` be a K-flat complex of `A`-modules. If extension of scalars to `A` sends `q` to a
quasi-isomorphism, then so does the tensor product over `R` with the restriction of `K`. -/
private theorem quasiIso_tensor_restrictScalars_of_kFlat
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (K : CochainComplex (ModuleCat.{max v uR uA} A) ℤ)
    (hK : CochainComplex.KFlat.{uA, max v uR} K)
    {E F : CochainComplex (ModuleCat.{max v uR uA} R) ℤ} (q : E ⟶ F)
    [QuasiIso ((CochainComplex.extendScalarsLarge.{v, uR, uA} f).map q)] :
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{uR, max v uA}
    letI : MonoidalCategory (ModuleCat.{max v uR uA} R) :=
      ModuleCat.liftedModuleMonoidal.{uR, max v uA}
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidalStruct.{uA, max v uR}
    letI : MonoidalCategory (ModuleCat.{max v uR uA} A) :=
      ModuleCat.liftedModuleMonoidal.{uA, max v uR}
    QuasiIso ((CochainComplex.trightCochain
      ((CochainComplex.restrictScalarsLarge.{v, uR, uA} f).obj K)).map q) := by
  obtain ⟨e⟩ := exists_tensor_restrictScalars_iso.{uR, uA, v} f K
  rw [quasiIso_map_iff_of_natIso e]
  have : QuasiIso ((CochainComplex.trightCochain K).map
      ((CochainComplex.extendScalarsLarge.{v, uR, uA} f).map q)) :=
    CochainComplex.DerivedTensor.quasiIso_tright_map.{uA, max v uR} K hK _
  change QuasiIso (((ModuleCat.restrictScalars f).mapHomologicalComplex
    (ComplexShape.up ℤ)).map _)
  infer_instance

/-- The tensor products with `K` from the left and from the right send the same morphisms to
quasi-isomorphisms. -/
private theorem quasiIso_tleft_map_iff_tright_map
    {R : Type uR} [CommRing R]
    (K : CochainComplex (ModuleCat.{max v uR} R) ℤ)
    {E F : CochainComplex (ModuleCat.{max v uR} R) ℤ} (q : E ⟶ F) :
    QuasiIso ((CochainComplex.tleftCochain K).map q) ↔ QuasiIso
      ((CochainComplex.trightCochain K).map q) := by
  apply quasiIso_iff_of_arrow_mk_iso
  exact Arrow.isoMk (CochainComplex.DerivedTensor.tensorFlipIso.{uR, v} K E)
    (CochainComplex.DerivedTensor.tensorFlipIso.{uR, v} K F)
    (CochainComplex.DerivedTensor.tensorFlipIso_naturality.{uR, v} K q).symm

/-- Let `e : E ⟶ K` and `q : P ⟶ N` be quasi-isomorphisms with `E` and `P` K-flat. If the tensor
product of `q` with `K` is a quasi-isomorphism, then so is the tensor product of `e` with `N`. -/
private theorem quasiIso_tleft_map_of_resolution
    {R : Type uR} [CommRing R]
    {E K P N : CochainComplex (ModuleCat.{max v uR} R) ℤ}
    (e : E ⟶ K) [QuasiIso e] (q : P ⟶ N) [QuasiIso q]
    (hE : CochainComplex.KFlat.{uR, v} E) (hP : CochainComplex.KFlat.{uR, v} P)
    [hqK : QuasiIso ((CochainComplex.trightCochain K).map q)] :
    QuasiIso ((CochainComplex.tleftCochain N).map e) := by
  have hqE : QuasiIso ((CochainComplex.trightCochain E).map q) :=
    CochainComplex.DerivedTensor.quasiIso_tright_map.{uR, v} E hE q
  have hpE : QuasiIso ((CochainComplex.tleftCochain P).map e) :=
    (quasiIso_tleft_map_iff_tright_map P e).2
      (CochainComplex.DerivedTensor.quasiIso_tright_map.{uR, v} P hP e)
  apply (quasiIso_iff_comp_left ((CochainComplex.trightCochain E).map q) _).1
  have h : (CochainComplex.trightCochain E).map q ≫ (CochainComplex.tleftCochain N).map e =
      (CochainComplex.tleftCochain P).map e ≫ (CochainComplex.trightCochain K).map q := by
    exact (((CategoryTheory.MonoidalCategory.curriedTensor
      (ModuleCat.{max v uR} R)).map₂CochainComplex).map q).naturality e |>.symm
  rw [h]
  exact quasiIso_comp (hφ := hpE) (hφ' := hqK) _ _

/-- Extension of scalars to `B` and the tensor product over `R` with the tensor unit over `B` send
the same morphisms to quasi-isomorphisms. -/
private theorem quasiIso_extendScalars_map_iff_tensor_unit
    {R : Type uR} {B : Type uB} [CommRing R] [CommRing B] (g : R →+* B)
    {E K : CochainComplex (ModuleCat.{max v uR uB} R) ℤ} (e : E ⟶ K) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uB} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{uR, max v uB}
    letI : MonoidalCategory (ModuleCat.{max v uR uB} R) :=
      ModuleCat.liftedModuleMonoidal.{uR, max v uB}
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uB} B) :=
      ModuleCat.liftedModuleMonoidalStruct.{uB, max v uR}
    letI : MonoidalCategory (ModuleCat.{max v uR uB} B) :=
      ModuleCat.liftedModuleMonoidal.{uB, max v uR}
    QuasiIso ((CochainComplex.extendScalarsLarge.{v, uR, uB} g).map e) ↔
      QuasiIso ((CochainComplex.trightCochain
        ((CochainComplex.restrictScalarsLarge.{v, uR, uB} g).obj
        (HomologicalComplex.tensorUnit (ModuleCat.{max v uR uB} B)
          (ComplexShape.up ℤ)))).map e) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uB} B) :=
    ModuleCat.liftedModuleMonoidalStruct.{uB, max v uR}
  let : MonoidalCategory (ModuleCat.{max v uR uB} B) :=
    ModuleCat.liftedModuleMonoidal.{uB, max v uR}
  obtain ⟨t⟩ := exists_tensor_restrictScalars_iso.{uR, uB, v} g
    (HomologicalComplex.tensorUnit (ModuleCat.{max v uR uB} B) (ComplexShape.up ℤ))
  let t' := t ≪≫ Functor.isoWhiskerLeft (CochainComplex.extendScalarsLarge.{v, uR, uB} g)
    (Functor.isoWhiskerRight (CochainComplex.trightCochainTensorUnitIso _)
      (CochainComplex.restrictScalarsLarge.{v, uR, uB} g) ≪≫ Functor.leftUnitor _)
  rw [quasiIso_map_iff_of_natIso t']
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars g)).symm

end TensorComparison

/-- If `F` sends `f` to a quasi-isomorphism, then also the extension of `f` along an embedding of
complex shapes. -/
private theorem quasiIso_map_extendMap
    {C D ι ι' : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') [e.IsRelIff]
    {K L : HomologicalComplex C c} (f : K ⟶ L)
    [QuasiIso ((F.mapHomologicalComplex c).map f)] :
    QuasiIso ((F.mapHomologicalComplex c').map (HomologicalComplex.extendMap f e)) := by
  apply (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (HomologicalComplex.mapHomologicalComplexExtendIso F K e).symm
      (HomologicalComplex.mapHomologicalComplexExtendIso F L e).symm
      (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality F K f e).symm)).2
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance

section LiftedTensor

/-- The functor from modules over `ULift R` to `R`-modules in a larger universe. -/
private abbrev lower (R : Type uR) [CommRing R] :
    ModuleCat.{max uR w} (ULift.{w} R) ⥤ ModuleCat.{max v uR w} R :=
  restrictUlift.{max uR w, uR, v} (ULift.ringEquiv.symm : R ≃+* ULift.{w} R)

attribute [local instance] ULift.algebra'

/-- Extension of scalars to `A` of a module `lower M`, restricted to `R`, is `lower` of the tensor
product of `ULift A` and `M`. -/
private def lowerExtendScalarsIso
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A] :
    lower.{uR, v, max uR uA uB} R ⋙
        ModuleCat.extendScalars.{uR, uA, max v uR uA uB} (algebraMap R A) ⋙
        ModuleCat.restrictScalars (algebraMap R A) ≅
      ((CategoryTheory.MonoidalCategory.tensoringLeft
        (ModuleCat.{max uR uA uB} (ULift.{max uR uA uB} R))).obj
          (ModuleCat.of (ULift.{max uR uA uB} R) (ULift.{max uR uA uB} A))) ⋙
        lower.{uR, v, max uR uA uB} R :=
  let a : (ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A A) ≃ₗ[R]
      (lower.{uR, v, max uR uA uB} R).obj (ModuleCat.of (ULift.{max uR uA uB} R)
        (ULift.{max uR uA uB} A)) :=
    { AddEquiv.ulift.symm.trans AddEquiv.ulift.symm with
      map_smul' r x := congrArg (fun z : A ↦ ULift.up (ULift.up z))
        (Algebra.smul_def (R := R) (A := A) r x).symm }
  NatIso.ofComponents (fun M ↦ LinearEquiv.toModuleIso
    (TensorProduct.congr a (LinearEquiv.refl R _) ≪≫ₗ
      restrictUliftTensorEquiv.{max uR uA uB, uR, v} _ _ M)) fun f ↦ by
    ext : 1
    exact TensorProduct.ext' fun _ _ ↦ rfl

/-- If `A` and `B` are Tor independent over `R`, then extension of scalars to `A` sends a projective
resolution of `lower B` to a quasi-isomorphism. -/
private theorem quasiIso_extendScalars_map_lower
    {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (hTor : TorIndependent R A B)
    (P : ProjectiveResolution (ModuleCat.of (ULift.{max uR uA uB} R) (ULift.{max uR uA uB} B))) :
    QuasiIso (((ModuleCat.extendScalars.{uR, uA, max v uR uA uB}
      (algebraMap R A)).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (((lower.{uR, v, max uR uA uB} R).mapHomologicalComplex
          (ComplexShape.down ℕ)).map P.π)) := by
  have := quasiIso_tensor_map_projectiveResolution_of_isZero_Tor _ _ P hTor
  have := HomologicalComplex.quasiIso_map_of_preservesHomology
    (((MonoidalCategory.tensoringLeft (ModuleCat.{max uR uA uB} (ULift.{max uR uA uB} R))).obj
      (ModuleCat.of _ (ULift.{max uR uA uB} A))).mapHomologicalComplex _ |>.map P.π)
    (lower.{uR, v, max uR uA uB} R)
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars (algebraMap R A))).1 ((quasiIso_map_iff_of_natIso
      (NatIso.mapHomologicalComplex lowerExtendScalarsIso.{uR, uA, uB, v}
        (ComplexShape.down ℕ)) P.π).2 this)

end LiftedTensor

section UnitResolution

open CochainComplex.DerivedTensor CochainComplex.KFlat

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct
  ModuleCat.liftedModuleMonoidal ModuleCat.liftedModuleMonoidalPreadditive ULift.algebra'

private theorem quasiIso_map_cochainComplex_π' {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (Ext : C ⥤ D) [Ext.Additive] {M : C} (P : ProjectiveResolution M)
    (hπ : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π)) :
    QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map P.π') := by
  have := quasiIso_map_extendMap Ext ComplexShape.embeddingDownNat P.π
  change QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (HomologicalComplex.extendMap P.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat _ 0 0 (by simp)).hom))
  rw [Functor.map_comp]
  infer_instance
private noncomputable def lowerULiftEquivRestrictScalars (R : Type uR) (B : Type uB) [CommRing R]
    [CommRing B] [Algebra R B] :
    (lower.{uR, v, max uR uA uB} R).obj (ModuleCat.of _ (ULift.{max uR uA uB} B)) ≃ₗ[R]
      (ModuleCat.restrictScalars (algebraMap R B)).obj (ModuleCat.of B (ULift.{max v uR uA} B)) :=
  { (AddEquiv.ulift.trans AddEquiv.ulift).trans AddEquiv.ulift.symm with
    map_smul' r x := congrArg ULift.up (Algebra.smul_def (R := R) (A := B) r x.down.down) }

/-- If `A` and `B` are Tor independent over `R`, then the tensor unit over `B`, restricted to `R`,
has a K-flat resolution that extension of scalars to `A` sends to a quasi-isomorphism. -/
private theorem exists_kFlat_resolution_tensor_unit_of_torIndependent
    {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (hTor : TorIndependent R A B) :
    letI : MonoidalCategoryStruct (ModuleCat.{max v uR uA uB} B) :=
      ModuleCat.liftedModuleMonoidalStruct.{uB, max v uR uA}
    letI : MonoidalCategory (ModuleCat.{max v uR uA uB} B) :=
      ModuleCat.liftedModuleMonoidal.{uB, max v uR uA}
    let N := (CochainComplex.restrictScalarsLarge.{max v uA, uR, uB} (algebraMap R B)).obj
      (HomologicalComplex.tensorUnit (ModuleCat.{max v uR uA uB} B) (ComplexShape.up ℤ))
    ∃ (P : CochainComplex (ModuleCat.{max v uR uA uB} R) ℤ) (q : P ⟶ N),
      CochainComplex.KFlat.{uR, max v uA uB} P ∧ QuasiIso q ∧
        QuasiIso ((CochainComplex.extendScalarsLarge.{max v uB, uR, uA}
          (algebraMap R A)).map q) := by
  let : MonoidalCategoryStruct (ModuleCat.{max v uR uA uB} B) :=
    ModuleCat.liftedModuleMonoidalStruct.{uB, max v uR uA}
  let : MonoidalCategory (ModuleCat.{max v uR uA uB} B) :=
    ModuleCat.liftedModuleMonoidal.{uB, max v uR uA}
  let P₀ := projectiveResolution (ModuleCat.of (ULift.{max uR uA uB} R) (ULift.{max uR uA uB} B))
  let P := (lower.{uR, v, max uR uA uB} R).mapProjectiveResolution P₀
  let Ext := ModuleCat.extendScalars.{uR, uA, max v uR uA uB} (algebraMap R A)
  have hπ : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) := by
    have : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map _) :=
      quasiIso_extendScalars_map_lower.{uR, uA, uB, v} hTor P₀
    dsimp only [P, Functor.mapProjectiveResolution]
    rw [Functor.map_comp]
    exact quasiIso_comp (hφ := this) (hφ' := quasiIso_of_isIso _) _ _
  have hπ' := quasiIso_map_cochainComplex_π' Ext P hπ
  let b := lowerULiftEquivRestrictScalars.{uR, uA, uB, v} R B
  let t := (HomologicalComplex.single (ModuleCat.{max v uR uA uB} R)
      (ComplexShape.up ℤ) 0).mapIso b.toModuleIso ≪≫
    ((HomologicalComplex.singleMapHomologicalComplex
      (ModuleCat.restrictScalars (algebraMap R B)) (ComplexShape.up ℤ) 0).app
        (CategoryTheory.MonoidalCategory.tensorUnit (ModuleCat.{max v uR uA uB} B))).symm
  refine ⟨P.cochainComplex, P.π' ≫ t.hom, ?_, ?_, ?_⟩
  · have (n : ℤ) : Module.Flat R (P.cochainComplex.X n) := by
      have : Module.Projective R (P.cochainComplex.X n) :=
        ModuleCat.projective_of_module_projective _
      infer_instance
    exact kFlat_of_flat _ 0
  · exact quasiIso_comp (hφ := inferInstance) (hφ' := quasiIso_of_isIso t.hom) _ _
  · change QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map (P.π' ≫ t.hom))
    rw [Functor.map_comp]
    infer_instance

/-- Let `A` and `B` be Tor independent over `R`, and `K` a K-flat complex of `A`-modules. Extension
of scalars to `B` sends a K-flat resolution of the restriction of `K` to a quasi-isomorphism. -/
private theorem quasiIso_extendScalars_map_of_torIndependent
    {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (hTor : TorIndependent R A B)
    (K : CochainComplex (ModuleCat.{max v uR uA uB} A) ℤ)
    (hK : CochainComplex.KFlat.{uA, max v uR uB} K)
    {E : CochainComplex (ModuleCat.{max v uR uA uB} R) ℤ}
    (hE : CochainComplex.KFlat.{uR, max v uA uB} E)
    (e : E ⟶ (CochainComplex.restrictScalarsLarge.{max v uB, uR, uA} (algebraMap R A)).obj K)
    [QuasiIso e] :
    QuasiIso ((CochainComplex.extendScalarsLarge.{max v uA, uR, uB} (algebraMap R B)).map e) := by
  obtain ⟨P, q, hP, hq, hfq⟩ :=
    exists_kFlat_resolution_tensor_unit_of_torIndependent.{uR, uA, uB, v} hTor
  have := hq
  have := hfq
  have : QuasiIso ((CochainComplex.trightCochain
      ((CochainComplex.restrictScalarsLarge.{max v uB, uR, uA} (algebraMap R A)).obj K)).map q) :=
    quasiIso_tensor_restrictScalars_of_kFlat.{uR, uA, max v uB}
      (algebraMap R A) K hK q
  apply (quasiIso_extendScalars_map_iff_tensor_unit.{uR, uB, max v uA}
    (algebraMap R B) e).2
  apply (quasiIso_tleft_map_iff_tright_map _ e).1
  exact quasiIso_tleft_map_of_resolution e q hE hP

/-- Let `A` and `B` be Tor independent over `R`, and `K` a K-flat complex of `A`-modules. Then
derived extension of scalars to `B` at the restriction of `K` is extension of scalars. -/
private theorem isIso_extendScalarsCounit_app_restrict_of_torIndependent
    {R : Type uR} {A : Type uA} {B : Type uB}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [HasDerivedCategory (ModuleCat.{max v uR uA uB} R)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uB} B)]
    (hTor : TorIndependent R A B)
    (L : DerivedCategory (ModuleCat.{max v uR uA uB} R) ⥤
      DerivedCategory (ModuleCat.{max v uR uA uB} B))
    (α : DerivedCategory.Q ⋙ L ⟶
      CochainComplex.extendScalarsLarge.{max v uA, uR, uB} (algebraMap R B) ⋙ DerivedCategory.Q)
    [L.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uB} R) (ComplexShape.up ℤ))]
    (K : CochainComplex (ModuleCat.{max v uR uA uB} A) ℤ)
    (hK : CochainComplex.KFlat.{uA, max v uR uB} K) :
    IsIso (α.app ((CochainComplex.restrictScalarsLarge.{max v uB, uR, uA}
      (algebraMap R A)).obj K)) := by
  obtain ⟨E, e, hE, _, he, _⟩ := exists_kFlat_resolution.{uR, max v uA uB}
    ((CochainComplex.restrictScalarsLarge.{max v uB, uR, uA} (algebraMap R A)).obj K)
  have := he
  have : QuasiIso ((CochainComplex.extendScalarsLarge.{max v uA, uR, uB}
      (algebraMap R B)).map e) :=
    quasiIso_extendScalars_map_of_torIndependent.{uR, uA, uB, v} hTor K hK hE e
  have : IsIso (α.app E) :=
    CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uR, uB,
      max v uA} (algebraMap R B) L α E hE
  have : IsIso ((DerivedCategory.Q ⋙ L).map e) := by
    dsimp only [Functor.comp_map]
    infer_instance
  have hnat := α.naturality e
  have : IsIso ((DerivedCategory.Q ⋙ L).map e ≫ α.app _) := by
    rw [hnat]
    dsimp only [Functor.comp_map]
    infer_instance
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ L).map e) _

end UnitResolution

section Main

open CochainComplex.KFlat

/-- Let `A'` be a pushout of `A` and `R'` over `R`. If `A` and `R'` are Tor independent over `R`,
then the comparison `K ⊗ᴸ_R R' ⟶ K ⊗ᴸ_A A'` is an isomorphism. -/
@[stacks 0661]
theorem isIso_derivedBaseChangeComparison_of_torIndependent
    {R : Type uR} {A : Type uA} {R' : Type uRp} {A' : Type uAp}
    [CommRing R] [CommRing A] [CommRing R'] [CommRing A']
    [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
    [IsScalarTower R A A'] [IsScalarTower R R' A'] [Algebra.IsPushout R A R' A']
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A)]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} R')]
    [HasDerivedCategory (ModuleCat.{max v uR uA uRp uAp} A')]
    (hTor : TorIndependent R A R') :
    let f : R →+* A := algebraMap R A
    let g : R →+* R' := algebraMap R R'
    let h : A →+* A' := algebraMap A A'
    let i : R' →+* A' := algebraMap R' A'
    let sq : h.comp f = i.comp g := by
      exact (IsScalarTower.algebraMap_eq R A A').symm.trans
        (IsScalarTower.algebraMap_eq R R' A')
    let Ext_g := ModuleCat.extendScalars.{uR, uRp, max v uR uA uRp uAp} g
    let Ext_h := ModuleCat.extendScalars.{uA, uAp, max v uR uA uRp uAp} h
    letI : Ext_g.IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uR, uRp}
        g).isLeftAdjoint
    letI : Ext_h.IsLeftAdjoint :=
      (ModuleCat.extendRestrictScalarsAdj.{max v uR uA uRp uAp, uA, uAp}
        h).isLeftAdjoint
    let U_g := Ext_g.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R')
    let U_h := Ext_h.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A')
    ∀ (L_g : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R) ⥤
          DerivedCategory (ModuleCat.{max v uR uA uRp uAp} R'))
      (L_h : DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A) ⥤
          DerivedCategory (ModuleCat.{max v uR uA uRp uAp} A'))
      (alpha_g : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} R) ⋙ L_g ⟶ U_g)
      (alpha_h : DerivedCategory.Q (C := ModuleCat.{max v uR uA uRp uAp} A) ⋙ L_h ⟶ U_h),
      [L_g.IsLeftDerivedFunctor alpha_g
        (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} R)
          (ComplexShape.up ℤ))] →
      [L_h.IsLeftDerivedFunctor alpha_h
        (HomologicalComplex.quasiIso (ModuleCat.{max v uR uA uRp uAp} A)
          (ComplexShape.up ℤ))] →
      let comparison := derivedBaseChangeComparison f g h i sq
        L_g L_h alpha_g alpha_h
      IsIso comparison.2.1 := by
  dsimp only
  intro L_g L_h alpha_g alpha_h _ _
  generalize derivedBaseChangeComparison (algebraMap R A) (algebraMap R R') (algebraMap A A')
    (algebraMap R' A') _ L_g L_h alpha_g alpha_h = c
  have hc : IsIso c.1 := isIso_baseChange_of_isPushout c.1 c.2.2.1
  refine DCAG.DerivedExtensionScalarsModelComp.isIso_of_isIso_app_kFlat.{uA, max v uR uRp uAp} c.2.1
    fun K hK ↦ ?_
  let β_h : DerivedCategory.Q ⋙ L_h ⟶ CochainComplex.extendScalarsLarge.{max v uR uRp, uA, uAp}
    (algebraMap A A') ⋙ DerivedCategory.Q := alpha_h
  let β_g : DerivedCategory.Q ⋙ L_g ⟶ CochainComplex.extendScalarsLarge.{max v uA uAp, uR, uRp}
    (algebraMap R R') ⋙ DerivedCategory.Q := alpha_g
  have : L_h.IsLeftDerivedFunctor β_h (HomologicalComplex.quasiIso _ (.up ℤ)) :=
    ‹L_h.IsLeftDerivedFunctor alpha_h _›
  have : L_g.IsLeftDerivedFunctor β_g (HomologicalComplex.quasiIso _ (.up ℤ)) :=
    ‹L_g.IsLeftDerivedFunctor alpha_g _›
  have hh : IsIso (alpha_h.app K) :=
    CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uA, uAp,
      max v uR uRp} (algebraMap A A') L_h β_h K hK
  have hg : IsIso (alpha_g.app (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K)) :=
    isIso_extendScalarsCounit_app_restrict_of_torIndependent.{uR, uA, uRp, max v uAp}
      hTor L_g β_g K hK
  have ht : IsIso ((NatTrans.mapHomologicalComplex c.1 (ComplexShape.up ℤ)).app K) := by
    change IsIso ((NatIso.mapHomologicalComplex (asIso c.1) (ComplexShape.up ℤ)).hom.app K)
    infer_instance
  have hfac := congr_app c.2.2.2 K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.assoc] at hfac
  exact IsIso.of_isIso_fac_right hfac

end Main

end RingTheory.TorIndependence

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/BLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.Equivariance
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.FiniteDual

/-!
# The action of `B` on the derived coextension of scalars

Let `f : A → B` be a homomorphism of commutative rings and `ω` an object of `D(A)`. Over `A` the
object `RHom_A(B, ω)` is the internal derived Hom from `B` to `ω`, and the multiplication by an
element of `B` corresponds to that on the source `B`. If `f` is finite and `ω` dualizing, the
endomorphisms of `RHom_A(B, ω)` are the morphisms `A ⟶ B` in `D(A)`, compatibly with the action of
`B`.

## Main definitions

* `Dualizing.targetMul`: the multiplication by `b` on the `A`-module `B`.

## Main results

* `Dualizing.restrictScalarsDerivedHomIso_smul`: the first statement.
* `Dualizing.exists_endAddEquiv_hom_derivedTensorUnit`: the second statement.

## References

* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The multiplication by `b` on the `A`-module `B`. It is an abbreviation, since it is a
restriction of scalars. -/
abbrev targetMul (f : A →+* B) (b : B) :
    targetAsModule.{u, v} f ⟶ targetAsModule.{u, v} f :=
  (ModuleCat.restrictScalars.{max v u} f).map
    (b • 𝟙 (ModuleCat.of B (ULift.{max v u} B)))

/-- The multiplication by `b` on `Hom_A(B, M)` is the composition with the multiplication by `b` on
`B`. -/
theorem coextendScalarsHomLinearEquiv_smul (f : A →+* B) (M : ModuleCat.{max v u} A) (b : B)
    (w : ((ModuleCat.restrictScalars.{max v u} f).obj
      ((ModuleCat.coextendScalars.{u, u, max v u} f).obj M) : Type (max v u))) :
    coextendScalarsHomLinearEquiv.{u, v} f M
        (((ModuleCat.restrictScalars.{max v u} f).map
          (b • 𝟙 ((ModuleCat.coextendScalars.{u, u, max v u} f).obj M))).hom w) =
      (coextendScalarsHomLinearEquiv.{u, v} f M w).comp
        (targetMul.{u, v} f b).hom := by
  ext x
  change (ModuleCat.CoextendScalars.equiv f M w) (x.down * b) =
    (ModuleCat.CoextendScalars.equiv f M w) (b * x.down)
  rw [mul_comm]

/-- The multiplication by `b` on the complex `Hom_A(B, I)` is that on the source of the Hom complex
from `B`. -/
theorem coextendComplexIsoHomComplexSingle_smul (f : A →+* B) (b : B)
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) :
    ((ModuleCat.restrictScalars.{max v u} f).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (b • 𝟙 ((coextendComplex.{u, u, v} f).obj I)) ≫
        (coextendComplexIsoHomComplexSingle.{u, v} f I).hom =
      (coextendComplexIsoHomComplexSingle.{u, v} f I).hom ≫
        DCAG.HomComplex.TensorHomMap.precomp A
          ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).obj (targetAsModule.{u, v} f))
          ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).obj (targetAsModule.{u, v} f))
          I
          ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).map
            (targetMul.{u, v} f b)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun w ↦ ?_
  change Cochain.fromSingleMk
      (ModuleCat.ofHom (coextendScalarsHomLinearEquiv.{u, v} f (I.X n)
        (((ModuleCat.restrictScalars.{max v u} f).map
          (b • 𝟙 ((ModuleCat.coextendScalars.{u, u, max v u} f).obj (I.X n)))).hom w)))
      (by lia : (0 : ℤ) + n = n) =
    Cochain.comp (Cochain.ofHom ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).map
        (targetMul.{u, v} f b)))
      (Cochain.fromSingleMk
        (ModuleCat.ofHom (coextendScalarsHomLinearEquiv.{u, v} f (I.X n) w))
        (by lia : (0 : ℤ) + n = n)) (zero_add n)
  rw [← Cochain.fromSingleMk_precomp]
  exact congrArg
    (fun φ ↦ Cochain.fromSingleMk (K := I) (ModuleCat.ofHom φ) (show (0 : ℤ) + n = n by lia))
    (coextendScalarsHomLinearEquiv_smul.{u, v} f (I.X n) b w)

/-- Let `I` represent `ω`. The multiplication by `b` on `RHom_A(B, ω)` is that on the complex
`Hom_A(B, I)`. -/
theorem restrictScalarsDerivedHomModelIso_smul (f : A →+* B) (b : B)
    {ω : DerivedCategory (ModuleCat.{max v u} A)}
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hinj : ∀ i, Injective (I.X i))
    (e : ω ≅ DerivedCategory.Q.obj I) :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          (b • 𝟙 ((derivedHom.{u, v, u} f).obj ω)) ≫
        (restrictScalarsDerivedHomModelIso.{u, v} f I a hGE hinj e).hom =
      (restrictScalarsDerivedHomModelIso.{u, v} f I a hGE hinj e).hom ≫
        DerivedCategory.Q.map
          (((ModuleCat.restrictScalars.{max v u} f).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (b • 𝟙 ((coextendComplex.{u, u, v} f).obj I))) := by
  have hQ : DerivedCategory.Q.map (b • 𝟙 ((coextendComplex.{u, u, v} f).obj I)) =
      b • 𝟙 (DerivedCategory.Q.obj ((coextendComplex.{u, u, v} f).obj I)) := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  have hA : (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          (b • 𝟙 ((derivedHom.{u, v, u} f).obj ω)) ≫
        (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          ((derivedHom.{u, v, u} f).mapIso e ≪≫ derivedHomObjIsoCoextend.{u, v} f I
            (CochainComplex.isKInjective_of_injective I a)).hom =
      (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          ((derivedHom.{u, v, u} f).mapIso e ≪≫ derivedHomObjIsoCoextend.{u, v} f I
            (CochainComplex.isKInjective_of_injective I a)).hom ≫
        (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          (DerivedCategory.Q.map (b • 𝟙 ((coextendComplex.{u, u, v} f).obj I))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hQ, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have hB := (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategoryFactors.hom.naturality
    (b • 𝟙 ((coextendComplex.{u, u, v} f).obj I))
  exact (CommSq.vert_comp ⟨hA⟩ ⟨hB⟩).w

/-- A bifunctor sends a morphism of the first variable and an isomorphism of the second to a
commutative square. -/
private theorem map_op_comp_mapIso_prod {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (H : Cᵒᵖ × D ⥤ E) {X Y : C} (g : X ⟶ Y) {Z W : D} (e : Z ≅ W) :
    H.map ((g.op, 𝟙 Z) : (Opposite.op Y, Z) ⟶ (Opposite.op X, Z)) ≫
        (H.mapIso ((Iso.refl (Opposite.op X)).prod e)).hom =
      (H.mapIso ((Iso.refl (Opposite.op Y)).prod e)).hom ≫
        H.map ((g.op, 𝟙 W) : (Opposite.op Y, W) ⟶ (Opposite.op X, W)) := by
  dsimp only [Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Prod.ext <;> simp

/-- The multiplication by `b` on `RHom_A(B, ω)` is that on the source of the internal derived Hom
from `B` to `ω`. -/
theorem restrictScalarsDerivedHomIso_smul [IsNoetherianRing A] (f : A →+* B) (b : B)
    {ω : DerivedCategory (ModuleCat.{max v u} A)}
    (I : CochainComplex (ModuleCat.{max v u} A) ℤ) (a : ℤ)
    (hGE : I.IsStrictlyGE a) (hinj : ∀ i, Injective (I.X i))
    (e : ω ≅ DerivedCategory.Q.obj I) :
    (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map
          (b • 𝟙 ((derivedHom.{u, v, u} f).obj ω)) ≫
        (restrictScalarsDerivedHomIso.{u, v} f I a hGE hinj e).hom =
      (restrictScalarsDerivedHomIso.{u, v} f I a hGE hinj e).hom ≫
        (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom.map
          ((((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
              (targetMul.{u, v} f b)).op, 𝟙 ω) :
            (Opposite.op (targetSingle.{u, v} f), ω) ⟶
              (Opposite.op (targetSingle.{u, v} f), ω)) := by
  have h₁ := restrictScalarsDerivedHomModelIso_smul.{u, v} f b I a hGE hinj e
  have h₂ := congrArg DerivedCategory.Q.map
    (coextendComplexIsoHomComplexSingle_smul.{u, v} f b I)
  simp only [Functor.map_comp] at h₂
  have hphi := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} A) 0).hom.naturality
    (targetMul.{u, v} f b)
  have hmodel := derivedInternalHomModelIso₂_naturality_left.{u, max v u}
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} A) 0).app
      (targetAsModule.{u, v} f))
    ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{max v u} A) 0).app
      (targetAsModule.{u, v} f))
    ((CochainComplex.singleFunctor (ModuleCat.{max v u} A) 0).map (targetMul.{u, v} f b))
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (targetMul.{u, v} f b))
    hphi I a hGE hinj
  have h₃ := (CommSq.mk hmodel.symm).horiz_inv.w.symm
  have h₄ := map_op_comp_mapIso_prod
    (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A).hom
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (targetMul.{u, v} f b)) e.symm
  exact ((CommSq.mk h₁.symm).horiz_comp (.horiz_comp ⟨h₂.symm⟩
    (.horiz_comp ⟨h₃.symm⟩ ⟨h₄.symm⟩))).w.symm

/-- The composition with an isomorphism of the target, as an additive isomorphism. -/
def postcompAddEquiv {C : Type*} [Category* C] [Preadditive C] (W : C) {X Y : C} (e : X ≅ Y) :
    (W ⟶ X) ≃+ (W ⟶ Y) where
  __ := e.homToEquiv
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- The transposition under an adjunction with linear left adjoint, here restriction of scalars,
sends the multiplication by `b` to that on the source. -/
private theorem homAddEquiv_symm_smul (f : A →+* B)
    (adj : (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory ⊣ derivedHom.{u, v, u} f)
    {X : DerivedCategory (ModuleCat.{max v u} B)} {ω : DerivedCategory (ModuleCat.{max v u} A)}
    (b : B) (φ : X ⟶ (derivedHom.{u, v, u} f).obj ω) :
    (adj.homAddEquiv X ω).symm (b • φ) =
      (ModuleCat.restrictScalars.{max v u} f).mapDerivedCategory.map (b • 𝟙 X) ≫
        (adj.homAddEquiv X ω).symm φ := by
  apply (adj.homEquiv X ω).injective
  rw [Adjunction.homAddEquiv_symm_apply, Equiv.apply_symm_apply, adj.homEquiv_naturality_left,
    Adjunction.homAddEquiv_symm_apply, Equiv.apply_symm_apply, Linear.smul_comp, Category.id_comp]

/-- Let `θ : X ≅ Y` carry the endomorphism `m` of `X` to `m'`. The morphism from the unit to the
dual of `Y` that is given by `m ≫ x` is that given by `x`, followed by the dual of `m'`. -/
private theorem homUnitAddEquiv_symm_precomp {X Y ω : DerivedCategory (ModuleCat.{max v u} A)}
    (θ : X ≅ Y) {m : X ⟶ X} {m' : Y ⟶ Y} (h : θ.inv ≫ m = m' ≫ θ.inv) (x : X ⟶ ω) :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A
    let e := homUnitAddEquiv d (DCAG.DerivedHom.derivedTensorUnit.{u, max v u} A)
      (DCAG.DerivedHom.derivedTensorUnitLeft.{u, max v u} A) ω Y
    e.symm (θ.inv ≫ m ≫ x) = e.symm (θ.inv ≫ x) ≫
      d.hom.map ((m'.op, 𝟙 ω) : (Opposite.op Y, ω) ⟶ (Opposite.op Y, ω)) := by
  intro d e
  apply e.injective
  rw [AddEquiv.apply_symm_apply, homUnitAddEquiv_naturality d _ _
    (DCAG.DerivedHom.derivedTensorUnitLeft_natural.{u, max v u} A), AddEquiv.apply_symm_apply,
    ← Category.assoc, h, Category.assoc]

/-- Let `f` be finite and `ω` dualizing. The endomorphisms of `RHom_A(B, ω)` are the morphisms
`A ⟶ B` in `D(A)`, and the multiplication by `b` corresponds to the composition with that on `B`. -/
theorem exists_endAddEquiv_hom_derivedTensorUnit [IsNoetherianRing A] (f : A →+* B)
    (hf : f.Finite) {ω : DerivedCategory (ModuleCat.{max v u} A)} (hω : IsDualizingComplex ω) :
    ∃ E : End ((derivedHom.{u, v, u} f).obj ω) ≃+
        (DCAG.DerivedHom.derivedTensorUnit.{u, max v u} A ⟶ targetSingle.{u, v} f),
      ∀ (b : B) (φ : End ((derivedHom.{u, v, u} f).obj ω)),
        E (b • φ) = E φ ≫ (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
          (targetMul.{u, v} f b) := by
  obtain ⟨a, _, I, hGE, _, hinj, ⟨e⟩⟩ := hω.finiteInjectiveDimension
  obtain ⟨adj⟩ := restrictScalarsDerived_adj_derivedHom.{u, v, u} f
  have := isIso_dualizingBidualityMor_of_finiteCohomology.{u, max v u} A ω
    (targetSingle.{u, v} f) hω (finite_homology_targetSingle.{u, v} f hf)
  let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, max v u} A
  let θ := restrictScalarsDerivedHomIso.{u, v} f I a hGE hinj e
  let β := asIso (dualizingBidualityMor.{u, max v u} A ω (targetSingle.{u, v} f))
  let X := (derivedHom.{u, v, u} f).obj ω
  let U := homUnitAddEquiv d (DCAG.DerivedHom.derivedTensorUnit.{u, max v u} A)
    (DCAG.DerivedHom.derivedTensorUnitLeft.{u, max v u} A) ω
    (d.hom.obj (Opposite.op (targetSingle.{u, v} f), ω))
  refine ⟨End.addEquiv.trans ((adj.homAddEquiv X ω).symm.trans ((precompAddEquiv θ ω).symm.trans
    (U.symm.trans (postcompAddEquiv _ β.symm)))), fun b φ ↦ ?_⟩
  have h₁ := homAddEquiv_symm_smul.{u, v} f adj b φ.asHom
  have h₂ := homUnitAddEquiv_symm_precomp.{u, v} θ
    (CommSq.mk (restrictScalarsDerivedHomIso_smul.{u, v} f b I a hGE hinj e).symm).horiz_inv.w
    ((adj.homAddEquiv X ω).symm φ.asHom)
  have h₃ := (CommSq.mk (show β.hom ≫ _ = _ ≫ β.hom from (bidualityMor_naturality d ω
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
      (targetMul.{u, v} f b))).symm)).horiz_inv.w.symm
  change U.symm (θ.inv ≫ (adj.homAddEquiv X ω).symm (b • φ.asHom)) ≫ β.inv =
    (U.symm (θ.inv ≫ (adj.homAddEquiv X ω).symm φ.asHom) ≫ β.inv) ≫ _
  rw [h₁, h₂]
  exact (Category.assoc _ _ _).trans
    ((congrArg (U.symm _ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

end Dualizing

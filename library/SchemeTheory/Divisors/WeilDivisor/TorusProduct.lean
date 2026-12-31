/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Smooth
public import Preliminaries.CommutativeAlgebra.MonoidAlgebra.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.GRing.FormallySmoothCompletion
public import SchemeTheory.Divisors.RegularPullback.Basic
public import SchemeTheory.Divisors.WeilDivisor.Factorial
public import SchemeTheory.Divisors.GenericFunctions.Affine
import Preliminaries.CommutativeAlgebra.MonoidAlgebra.Units
public import SchemeTheory.EtaleCohomology.Curves.GenericFibreStalk
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Regular
public import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne
import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Weil divisors on the product of a variety with a split torus

Let `X` be a normal variety over a field `k` and `T` the torus with character lattice `M`.  Every
Weil divisor on `X × T` is the sum of the pullback of a Weil divisor on `X` and the divisor of a
rational function.

## Main results

* `AlgebraicGeometry.exists_regularPullback_add_principalCycle_eq`.
* `AlgebraicGeometry.exists_eq_genericPullback_mul_torusCharacter`: units on `X × T`.
* `AlgebraicGeometry.exists_principalCycle_eq_of_regularPullback_eq`.
* `AlgebraicGeometry.exists_apply_eq_add_orderAt`: translates of a Weil divisor.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 3.

## Tags

Weil divisor, torus, linear equivalence
-/

public section

open CategoryTheory CategoryTheory.Limits Order
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable (k M) in
/-- The structure morphism of the torus with character lattice `M`. -/
noncomputable abbrev torusMap : Spec (.of (AddMonoidAlgebra k M)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The base change of the structure morphism of `K[M]` along the identification
`K ⊗ k[M] ≅ K[M]` is the first projection. -/
private theorem specMap_scalarTensorEquiv_symm_comp_algebraMap (K : Type u) [CommRing K]
    [Algebra k K] :
    Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm.toRingEquiv)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K M))) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := k) (A := K) (B := AddMonoidAlgebra k M))) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun c ↦ (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm.commutes c

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The change of coefficients `k[M] → K[M]` corresponds to the second factor of
`K ⊗ k[M] ≅ K[M]`. -/
private theorem specMap_scalarTensorEquiv_symm_comp_mapRingHom (K : Type u) [CommRing K]
    [Algebra k K] (φ : k →+* K) (hφ : algebraMap k K = φ) :
    Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom
          (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm.toRingEquiv)) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M φ)) =
      Spec.map (CommRingCat.ofHom (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight
        (R := k) (A := K) (B := AddMonoidAlgebra k M)))) := by
  subst hφ
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine AddMonoidAlgebra.ringHom_ext (fun c ↦ ?_) fun m ↦ ?_
  · change (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm
      (AddMonoidAlgebra.mapRingHom M (algebraMap k K) (AddMonoidAlgebra.single 0 c)) =
        1 ⊗ₜ AddMonoidAlgebra.single 0 c
    rw [AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.scalarTensorEquiv_symm_single,
      Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]
  · change (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm
      (AddMonoidAlgebra.mapRingHom M (algebraMap k K) (AddMonoidAlgebra.single m 1)) =
        1 ⊗ₜ AddMonoidAlgebra.single m 1
    rw [AddMonoidAlgebra.mapRingHom_single, map_one,
      AddMonoidAlgebra.scalarTensorEquiv_symm_single]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The fibre of the projection `X × T → X` over a point of `X` with values in a ring `K` is the
torus over `K`. -/
theorem exists_iso_spec_pullback_torus {K : Type u} [CommRing K] (x : Spec (.of K) ⟶ X) :
    ∃ e : pullback x (pullback.fst f (torusMap k M)) ≅ Spec (.of (AddMonoidAlgebra K M)),
      e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AddMonoidAlgebra K M))) =
        pullback.fst x (pullback.fst f (torusMap k M)) ∧
      e.hom ≫ Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapRingHom M (Spec.preimage (x ≫ f)).hom)) =
        pullback.snd x (pullback.fst f (torusMap k M)) ≫ pullback.snd f (torusMap k M) := by
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : CommRingCat.of k ⟶ .of K,
      Spec.map φ = x ≫ f ∧ Spec.preimage (x ≫ f) = φ :=
    ⟨Spec.preimage (x ≫ f), Spec.map_preimage _, rfl⟩
  rw [hφ']
  let := φ.hom.toAlgebra
  have h : Spec.map (CommRingCat.ofHom (algebraMap k K)) = x ≫ f := hφ
  refine ⟨pullbackRightPullbackFstIso f (torusMap k M) x ≪≫ pullback.congrHom h.symm rfl ≪≫
    pullbackSpecIso k K (AddMonoidAlgebra k M) ≪≫ Scheme.Spec.mapIso
      (AddMonoidAlgebra.scalarTensorEquiv (M := M) k K).symm.toRingEquiv.toCommRingCatIso.op,
          ?_, ?_⟩
  · simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
      Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom]
    rw [specMap_scalarTensorEquiv_symm_comp_algebraMap, pullbackSpecIso_hom_fst,
      pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
      pullbackRightPullbackFstIso_hom_fst]
  · simp only [Iso.trans_hom, Category.assoc, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
      Quiver.Hom.unop_op, RingEquiv.toCommRingCatIso_hom]
    rw [specMap_scalarTensorEquiv_symm_comp_mapRingHom K φ.hom rfl, pullbackSpecIso_hom_snd,
      pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
      pullbackRightPullbackFstIso_hom_snd]

theorem smooth_torusMap : Smooth (torusMap k M) := by
  have := AddMonoidAlgebra.smooth k M
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).2
    (RingHom.smooth_algebraMap.2 inferInstance)

theorem isRegular_torusMap : (torusMap k M).IsRegular := by
  have := AddMonoidAlgebra.smooth k M
  have : IsNoetherianRing (AddMonoidAlgebra k M) := Algebra.FiniteType.isNoetherianRing k _
  exact (isRegular_specMap_iff (R := .of k) (R' := .of (AddMonoidAlgebra k M)) _).2
    (isRegularRingHom_of_formallySmooth_of_flat (A := k) (B := AddMonoidAlgebra k M))

variable [LocallyOfFiniteType f]

theorem isRegular_fst_torusMap :
    (pullback.fst f (torusMap k M)).IsRegular := by
  have := AddMonoidAlgebra.smooth k M
  have : IsNoetherianRing (AddMonoidAlgebra k M) := Algebra.FiniteType.isNoetherianRing k _
  exact .of_isPullback (IsPullback.of_hasPullback f (torusMap k M)).flip isRegular_torusMap

omit [Module.Finite ℤ M] in
/-- A free abelian group has two unique sums. -/
private theorem twoUniqueSums_of_free : TwoUniqueSums M :=
  TwoUniqueSums.of_injective_addHom
    (Module.Free.chooseBasis ℤ M).repr.toAddEquiv.toAddMonoidHom.toAddHom
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance

instance : IsDomain (AddMonoidAlgebra k M) := by
  have : TwoUniqueSums M := twoUniqueSums_of_free
  infer_instance

instance : Smooth (pullback.fst f (torusMap k M)) := by
  have : Smooth (torusMap k M) := smooth_torusMap
  infer_instance

instance : Surjective (pullback.fst f (torusMap k M)) := by
  have : Surjective (torusMap k M) := ⟨fun y ↦ ⟨(inferInstance :
    Nonempty (Spec (.of (AddMonoidAlgebra k M)))).some, Subsingleton.elim _ _⟩⟩
  infer_instance

instance : IsAffineHom (pullback.fst f (torusMap k M)) := by
  exact MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback f (torusMap k M)).flip inferInstance

/-- The fibres of the projection `X × T → X` are irreducible. -/
instance (x : X) : IrreducibleSpace ((pullback.fst f (torusMap k M)).fiber x) := by
  obtain ⟨e, -, -⟩ := exists_iso_spec_pullback_torus (M := M) f (X.fromSpecResidueField x)
  exact (pullbackSymmetry _ _ ≪≫ e).inv.homeomorph.surjective.irreducibleSpace
    (pullbackSymmetry _ _ ≪≫ e).inv.homeomorph.continuous

/-- The product of a normal variety with a split torus is irreducible. -/
theorem irreducibleSpace_pullback_torusMap [IsIntegral X] :
    IrreducibleSpace ↥(pullback f (torusMap k M)) := by
  have := AddMonoidAlgebra.smooth k M
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian (pullback f (torusMap k M)) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (torusMap k M))
  set p := pullback.fst f (torusMap k M) with hp
  let z := p.fiberι (genericPoint X) (genericPoint (p.fiber (genericPoint X)))
  have key (w : ↥(pullback f (torusMap k M))) : z ⤳ w := by
    let ζ := (pullback f (torusMap k M)).componentGenericPoint w
    have hζ : p ζ.1 = genericPoint X := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using
        (isMaximallyDominating_of_flat p).mapsTo ζ.2
    obtain ⟨t, ht⟩ : ζ.1 ∈ Set.range (p.fiberι (genericPoint X)) := by
      rw [p.range_fiberι]
      exact hζ
    have hzζ : z ⤳ ζ.1 :=
      ht ▸ (genericPoint_specializes t).map (p.fiberι _).continuous
    have hζz : ζ.1 ⤳ z := Scheme.le_iff_specializes.1
      (coheight_eq_zero.1 (mem_genericPoints_iff_coheight_eq_zero.1 ζ.2)
        (Scheme.le_iff_specializes.2 hzζ))
    exact (hζz.antisymm hzζ).eq ▸
      (pullback f (torusMap k M)).componentGenericPoint_specializes w
  have huniv : closure {z} = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ specializes_iff_mem_closure.1 (key w)
  rw [irreducibleSpace_def, Set.top_eq_univ, ← huniv]
  exact isIrreducible_singleton.closure

/-- The group ring of a lattice over a field is Noetherian. -/
private theorem isNoetherianRing_addMonoidAlgebra (K : Type u) [Field K] :
    IsNoetherianRing (AddMonoidAlgebra K M) := by
  have := AddMonoidAlgebra.smooth K M
  exact Algebra.FiniteType.isNoetherianRing K _

/-- The torus over a field is normal. -/
private theorem isNormal_spec_addMonoidAlgebra (K : Type u) [Field K] :
    IsNormal (Spec (.of (AddMonoidAlgebra K M))) := by
  have : UniqueFactorizationMonoid (AddMonoidAlgebra K M) :=
    AddMonoidAlgebra.uniqueFactorizationMonoid K M
  have : IsDomain (CommRingCat.of (AddMonoidAlgebra K M)) :=
    inferInstanceAs (IsDomain (AddMonoidAlgebra K M))
  have : IsIntegrallyClosed (CommRingCat.of (AddMonoidAlgebra K M)) :=
    inferInstanceAs (IsIntegrallyClosed (AddMonoidAlgebra K M))
  exact isNormal_spec_of_isIntegrallyClosed (AddMonoidAlgebra K M)

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- The inclusion of the torus over the function field of `X` into `X × T`. -/
private theorem exists_torusOverGenericPoint [IsIntegral X] :
    ∃ j : Spec (.of (AddMonoidAlgebra X.functionField M)) ⟶ pullback f (torusMap k M),
      (∀ v, IsIso (j.stalkMap v)) ∧ IsPreimmersion j ∧ IsMaximallyDominating j ∧
      j ≫ pullback.fst f (torusMap k M) =
        Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AddMonoidAlgebra X.functionField M))) ≫
          X.fromSpecStalk (genericPoint X) ∧
      j ≫ pullback.snd f (torusMap k M) =
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M
          (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom)) ∧
      ∀ w, pullback.fst f (torusMap k M) w = genericPoint X → w ∈ Set.range j := by
  set p := pullback.fst f (torusMap k M) with hp
  let x : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)
  have : Flat x := flat_fromSpecStalk X _
  have : IsPreimmersion x := inferInstanceAs (IsPreimmersion (X.fromSpecStalk _))
  obtain ⟨e, he, he'⟩ := exists_iso_spec_pullback_torus f x (M := M)
  let j : Spec (.of (AddMonoidAlgebra X.functionField M)) ⟶ pullback f (torusMap k M) :=
    e.inv ≫ pullback.snd x p
  have : Flat j := inferInstance
  have : IsPreimmersion j := inferInstance
  refine ⟨j, fun v ↦ isIso_stalkMap_of_flat_of_isPreimmersion j v, this,
    isMaximallyDominating_of_flat j, ?_, ?_, fun w hw ↦ ?_⟩
  · change (e.inv ≫ pullback.snd x p) ≫ p = _ ≫ x
    rw [Category.assoc, ← pullback.condition, ← he, Category.assoc, e.inv_hom_id_assoc]
  · change (e.inv ≫ pullback.snd x p) ≫ pullback.snd f (torusMap k M) = _
    rw [Category.assoc, ← he', e.inv_hom_id_assoc]
  · have hx : p w ∈ Set.range x := by
      rw [hw]
      exact ⟨IsLocalRing.closedPoint X.functionField, X.fromSpecStalk_closedPoint⟩
    obtain ⟨t, ht⟩ := hx
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback t w ht
    refine ⟨e.hom z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply]
    simp [j]

/-- The restriction of an algebraic cycle along a preimmersion. -/
private noncomputable def cycleRestrict {V W : Scheme.{u}} (j : V ⟶ W) [IsPreimmersion j]
    (D : AlgebraicCycle W ℤ) : AlgebraicCycle V ℤ where
  toFun v := D (j v)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' v _ := by
    obtain ⟨U, hU, hfin⟩ := D.supportLocallyFiniteWithinDomain' (j v) trivial
    exact ⟨j ⁻¹' U, j.continuous.continuousAt hU,
      (hfin.preimage (f := j) j.isEmbedding.injective.injOn).subset fun _ h ↦ h⟩

private theorem isWeilDivisor_cycleRestrict {V W : Scheme.{u}} (j : V ⟶ W) [IsPreimmersion j]
    (hiso : ∀ v, IsIso (j.stalkMap v)) {D : AlgebraicCycle W ℤ} (hD : D.IsWeilDivisor) :
    (cycleRestrict j D).IsWeilDivisor := fun v hv ↦ by
  have := hiso v
  change coheight v = 1
  rw [← Scheme.coheight_apply_of_isIso_stalkMap j v]
  exact hD hv

/-- A nonzero rational function on `V` lifts along a dominant morphism `V → W` which is an
isomorphism on local rings. -/
private theorem exists_units_genericPullback_eq {V W : Scheme.{u}} [IsIntegral V] [IsNormal V]
    [IsNormal W] (j : V ⟶ W) (hj : IsMaximallyDominating j)
    (hiso : ∀ v, IsIso (j.stalkMap v))
    (ψ : V.GenericFunctionsˣ) :
    ∃ φ : W.GenericFunctionsˣ, j.genericPullback hj φ = (ψ : V.GenericFunctions) := by
  let ξ : genericPoints V := ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have := hiso ξ.1
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (j.stalkMap ξ.1)).2
    ((ψ : V.GenericFunctions) ξ)
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, map_zero] at ha
    exact Scheme.isUnit_iff_forall_ne_zero.1 ψ.isUnit ξ ha.symm
  obtain ⟨φ, hφ⟩ := Scheme.exists_units_apply_eq (W := W) ⟨j ξ.1, hj.mapsTo ξ.2⟩ ha0
  refine ⟨φ, funext fun ζ ↦ ?_⟩
  obtain rfl : ζ = ξ := Subtype.ext (by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2 :)
  rw [Scheme.Hom.genericPullback_apply, hφ, ha]

omit [LocallyOfFiniteType f] in
/-- **The generic fibre step of Lemma 3**: a Weil divisor on `X × T` agrees, on the torus over the
function field of `X`, with the divisor of a rational function of `X × T`. -/
private theorem exists_units_apply_sub_principalCycle_eq_zero [IsIntegral X] [IsNormal X]
    [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]
    {D : AlgebraicCycle (pullback f (torusMap k M)) ℤ} (hD : D.IsWeilDivisor) :
    ∃ φ : (pullback f (torusMap k M)).GenericFunctionsˣ,
      ∀ w, (pullback.fst f (torusMap k M)) w = genericPoint X →
        D w = principalCycle (φ : (pullback f (torusMap k M)).GenericFunctions) w := by
  classical
  obtain ⟨j, hiso, _, hjmax, -, -, hrange⟩ := exists_torusOverGenericPoint (M := M) f
  let R : CommRingCat.{u} := .of (AddMonoidAlgebra X.functionField M)
  have : UniqueFactorizationMonoid R :=
    AddMonoidAlgebra.uniqueFactorizationMonoid X.functionField M
  have : IsDomain R := inferInstanceAs (IsDomain (AddMonoidAlgebra X.functionField M))
  have : IsNoetherianRing R := isNoetherianRing_addMonoidAlgebra X.functionField
  have : IsNormal (Spec R) := isNormal_spec_addMonoidAlgebra X.functionField
  -- the restriction of `D` to the generic fibre
  obtain ⟨ψ, hψ⟩ := (isWeilDivisor_cycleRestrict (V := Spec R) j hiso
    hD).exists_principalCycle_eq_of_factorial
  -- lift the rational function to the product
  obtain ⟨φ, hpull⟩ := exists_units_genericPullback_eq (V := Spec R) j hjmax hiso ψ
  refine ⟨φ, fun w hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hrange w hw
  have := hiso v
  rw [principalCycle_apply]
  refine Eq.trans ?_ (Scheme.orderAt_genericPullback (h := j) hjmax _ v)
  rw [hpull, ← principalCycle_apply, hψ]
  rfl

omit [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- Over a point of codimension one of `X` lies only one point of codimension one of `X × T`. -/
private theorem eq_of_coheight_eq_one_of_apply_eq [IsLocallyNoetherian X]
    [IsLocallyNoetherian (pullback f (torusMap k M))] {w w' : ↥(pullback f (torusMap k M))}
    (h : (pullback.fst f (torusMap k M)) w = (pullback.fst f (torusMap k M)) w')
    (hx : coheight ((pullback.fst f (torusMap k M)) w) = 1) (hw : coheight w = 1)
    (hw' : coheight w' = 1) : w = w' := by
  set p := pullback.fst f (torusMap k M)
  have key (v : ↥(pullback f (torusMap k M))) (hv : p v = p w) (hv1 : coheight v = 1) :
      ∃ z : p.fiber (p w), p.fiberι (p w) z = v ∧ z = genericPoint (p.fiber (p w)) := by
    obtain ⟨z, hz⟩ : v ∈ Set.range (p.fiberι (p w)) := by
      rw [p.range_fiberι]
      exact hv
    refine ⟨z, hz, ?_⟩
    have h0 := coheight_fiberι_of_flat (p := p) z
    rw [hz, hv1, hx] at h0
    have : z ∈ genericPoints (p.fiber (p w)) := by
      rw [mem_genericPoints_iff_coheight_eq_zero]
      exact (WithTop.add_left_cancel (by decide : (1 : ℕ∞) ≠ ⊤)
        (h0.symm.trans (add_zero 1).symm))
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using this
  obtain ⟨z, hz, hzg⟩ := key w rfl hw
  obtain ⟨z', hz', hzg'⟩ := key w' h.symm hw'
  rw [← hz, ← hz', hzg, hzg']

open scoped Classical in
/-- The cycle on `X` whose coefficient at a prime divisor `x` is that of `E` at the point of
codimension one of `X × T` over `x`. -/
private noncomputable def liftedCycle (E : AlgebraicCycle (pullback f (torusMap k M)) ℤ)
    (g : ∀ x : X, coheight x = 1 → ↥(pullback f (torusMap k M)))
    (hg : ∀ x h, pullback.fst f (torusMap k M) (g x h) = x) : AlgebraicCycle X ℤ where
  toFun x := if h : coheight x = 1 then E (g x h) else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' x _ := by
    set p := pullback.fst f (torusMap k M) with hp
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hc : IsCompact ((p ⁻¹ᵁ U : (pullback f (torusMap k M)).Opens) :
        Set ↥(pullback f (torusMap k M))) := (hU.preimage p).isCompact
    choose t ht hfin using fun w ↦ E.supportLocallyFiniteWithinDomain' w trivial
    obtain ⟨S, -, hS⟩ := hc.elim_nhds_subcover t fun w _ ↦ ht w
    refine ⟨U, U.isOpen.mem_nhds hxU, ((S.finite_toSet.biUnion fun w _ ↦ hfin w).image
      p).subset ?_⟩
    rintro y ⟨hyU, hy⟩
    by_cases h : coheight y = 1
    swap
    · exact absurd (dite_eq_right h) hy
    have hyE : E (g y h) ≠ 0 := fun h0 ↦ hy ((dite_eq_left h).trans h0)
    have hmem : g y h ∈ (p ⁻¹ᵁ U : (pullback f (torusMap k M)).Opens) := by
      change p (g y h) ∈ U
      rwa [hg]
    obtain ⟨w, hwS, hw⟩ := Set.mem_iUnion₂.1 (hS hmem)
    exact ⟨g y h, Set.mem_biUnion hwS ⟨hw, hyE⟩, hg y h⟩

/-- A Weil divisor on `X × T` without components over the generic point of `X` is the pullback of
the cycle of its coefficients. -/
private theorem eq_regularPullback_liftedCycle [IsIntegral X] [IsLocallyNoetherian X]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (E : AlgebraicCycle (pullback f (torusMap k M)) ℤ) (hE : E.IsWeilDivisor)
    (hgen : ∀ w, pullback.fst f (torusMap k M) w = genericPoint X → E w = 0)
    (g : ∀ x : X, coheight x = 1 → ↥(pullback f (torusMap k M)))
    (hg₁ : ∀ x h, coheight (g x h) = 1)
    (hg₂ : ∀ x h, pullback.fst f (torusMap k M) (g x h) = x) :
    E = (liftedCycle f E g hg₂).regularPullback (isRegular_fst_torusMap f) := by
  set p := pullback.fst f (torusMap k M) with hp
  ext w
  rw [AlgebraicCycle.regularPullback_apply]
  split_ifs with h
  · have h' : coheight (p w) = 1 := h.2
    change E w = liftedCycle f E g hg₂ (p w)
    rw [show liftedCycle f E g hg₂ (p w) = E (g (p w) h') from dite_eq_left h']
    congr 1
    exact eq_of_coheight_eq_one_of_apply_eq f (hg₂ _ h').symm h' h.1 (hg₁ _ h')
  · by_cases hw : coheight w = 1
    swap
    · exact by_contra fun h0 ↦ hw (hE h0)
    have := (isRegular_fst_torusMap (M := M) f).flat
    have h0 : coheight (p w) = 0 := by
      have hle : coheight (p w) ≤ 1 := hw ▸ coheight_apply_le_of_flat (p := p) w
      exact Order.lt_one_iff.1 (lt_of_le_of_ne hle fun h' ↦ h ⟨hw, h'⟩)
    exact hgen w (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using
        mem_genericPoints_iff_coheight_eq_zero.2 h0)

/-- **Lemma 3**: every Weil divisor on the product of a normal variety `X` with a split torus is
the pullback of a Weil divisor on `X` plus the divisor of a rational function. -/
theorem exists_regularPullback_add_principalCycle_eq [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian (pullback f (torusMap k M))]
    [IsNormal (pullback f (torusMap k M))]
    {D : AlgebraicCycle (pullback f (torusMap k M)) ℤ} (hD : D.IsWeilDivisor) :
    ∃ (D₁ : AlgebraicCycle X ℤ) (φ : (pullback f (torusMap k M)).GenericFunctionsˣ),
      D₁.IsWeilDivisor ∧ D = D₁.regularPullback (isRegular_fst_torusMap f) +
        principalCycle (φ : (pullback f (torusMap k M)).GenericFunctions) := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  have : IrreducibleSpace ↥(pullback f (torusMap k M)) := irreducibleSpace_pullback_torusMap f
  have : IsIntegral (pullback f (torusMap k M)) := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨φ, hφ⟩ := exists_units_apply_sub_principalCycle_eq_zero f hD
  let E := D - principalCycle (φ : (pullback f (torusMap k M)).GenericFunctions)
  have hE (w) : E w = D w - principalCycle
      (φ : (pullback f (torusMap k M)).GenericFunctions) w := rfl
  have hEW : E.IsWeilDivisor := fun w hw ↦ by
    by_contra h
    refine hw ?_
    rw [hE, show D w = 0 from by_contra fun h' ↦ h (hD h'), principalCycle_apply,
      Scheme.orderAt_of_coheight_ne_one _ h, sub_zero]
  have hex (x : X) (hx : coheight x = 1) : ∃ w, coheight w = 1 ∧ p w = x :=
    exists_coheight_eq_one_and_apply_eq hx (p.surjective x)
  choose g hg₁ hg₂ using hex
  refine ⟨liftedCycle f E g hg₂, φ, fun x hx ↦ by_contra fun h ↦ hx (dite_eq_right h), ?_⟩
  have hdec := eq_regularPullback_liftedCycle f E hEW
    (fun w hw ↦ by rw [hE, hφ w hw, sub_self]) g hg₁ hg₂
  rw [← hdec]
  exact (sub_add_cancel D _).symm

/-- The character `χ^m` of the torus, as a rational function on `X × T`. -/
@[expose] noncomputable def torusCharacter (m : M) :
    (pullback f (torusMap k M)).GenericFunctions := fun ζ ↦
  (pullback f (torusMap k M)).presheaf.germ ⊤ ζ.1 trivial
    ((pullback.snd f (torusMap k M)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)))

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
theorem isUnit_torusCharacter_section (m : M) :
    IsUnit ((pullback.snd f (torusMap k M)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1))) := by
  have h1 : IsUnit (AddMonoidAlgebra.single m (1 : k)) :=
    .of_mul_eq_one (AddMonoidAlgebra.single (-m) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
        AddMonoidAlgebra.one_def])
  exact (h1.map (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv.hom).map
    (pullback.snd f (torusMap k M)).appTop.hom

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
theorem torusCharacter_ne_zero (m : M) (ζ) : torusCharacter f m ζ ≠ 0 :=
  ((isUnit_torusCharacter_section f m).map _).ne_zero

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- A character has neither zeros nor poles. -/
theorem orderAt_torusCharacter [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))] (m : M)
    (w : ↥(pullback f (torusMap k M))) :
    (pullback f (torusMap k M)).orderAt (torusCharacter f m) w = 0 :=
  Scheme.orderAt_eq_zero_of_isUnit_of_specializes
    ((pullback f (torusMap k M)).componentGenericPoint_specializes w)
    ((isUnit_torusCharacter_section f m).map
      ((pullback f (torusMap k M)).presheaf.germ ⊤ w trivial).hom)
    (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _)

/-- A rational function on the spectrum of a Noetherian normal domain without zeros and poles is
a unit of the ring. -/
private theorem exists_isUnit_of_orderAt_eq_zero (R : CommRingCat.{u}) [IsDomain R]
    [IsNoetherianRing R] [IsNormal (Spec R)] (φ : (Spec R).GenericFunctionsˣ)
    (hφ : ∀ v, (Spec R).orderAt (φ : (Spec R).GenericFunctions) v = 0) :
    ∃ b : R, IsUnit b ∧ specGenericFunctionsEquiv R (FractionRing R) (algebraMap R _ b) = φ := by
  have hint (φ : (Spec R).GenericFunctionsˣ)
      (hφ : ∀ v, (Spec R).orderAt (φ : (Spec R).GenericFunctions) v = 0) :
      ∃ b : R, specGenericFunctionsEquiv R (FractionRing R) (algebraMap R _ b) = φ := by
    obtain ⟨b, hb⟩ := (exists_algebraMap_eq_iff_forall_orderAt_nonneg (B := R)
      (K := FractionRing R) ((specGenericFunctionsEquiv R (FractionRing R)).symm φ)).2
      fun v _ ↦ by rw [RingEquiv.apply_symm_apply, hφ]
    exact ⟨b, by rw [hb, RingEquiv.apply_symm_apply]⟩
  obtain ⟨b, hb⟩ := hint φ hφ
  obtain ⟨c, hc⟩ := hint φ⁻¹ fun v ↦ by
    have h := Scheme.orderAt_units_zpow φ (-1) v
    rwa [zpow_neg_one, hφ, mul_zero] at h
  refine ⟨b, isUnit_iff_exists_inv.2 ⟨c, IsFractionRing.injective R (FractionRing R)
    ((specGenericFunctionsEquiv R (FractionRing R)).injective ?_)⟩, hb⟩
  rw [map_mul, map_mul, hb, hc, map_one, map_one, ← Units.val_mul, mul_inv_cancel,
    Units.val_one]

omit [LocallyOfFiniteType f] in
/-- A function of the function field of `X`, extended to an open and pulled back to the torus over
the function field, is the corresponding constant of the group ring. -/
private theorem germ_app_eq_germ_algebraMap [IsIntegral X] {R : CommRingCat.{u}}
    [Algebra X.functionField R] (h : Spec R ⟶ X)
    (hh : h = Spec.map (CommRingCat.ofHom (algebraMap X.functionField R)) ≫
      X.fromSpecStalk (genericPoint X))
    (U : X.Opens) (hηU : genericPoint X ∈ U) (sa : Γ(X, U)) (a : X.functionField)
    (hsa : X.presheaf.germ U (genericPoint X) hηU sa = a) (ξ : Spec R) (hU : h ξ ∈ U) :
    (Spec R).presheaf.germ (h ⁻¹ᵁ U) ξ hU (h.app U sa) =
      (Spec R).presheaf.germ ⊤ ξ trivial
        ((Scheme.ΓSpecIso R).inv (algebraMap X.functionField R a)) := by
  subst hh
  set x := X.fromSpecStalk (genericPoint X) with hx
  set q := Spec.map (CommRingCat.ofHom (algebraMap X.functionField R)) with hq
  have h2 : (Scheme.ΓSpecIso R).inv (algebraMap X.functionField R a) =
      q.appTop ((Scheme.ΓSpecIso X.functionField).inv a) :=
    congr($(Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap X.functionField R))) a)
  have h3 : x.app U sa = (Spec X.functionField).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso X.functionField).inv a) := by
    refine (congr($(X.fromSpecStalk_app hηU) sa)).trans ?_
    exact congrArg (fun y ↦ (Spec X.functionField).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso X.functionField).inv y)) hsa
  have h4 := congr($(q.naturality (homOfLE (le_top : x ⁻¹ᵁ U ≤ ⊤)).op)
    ((Scheme.ΓSpecIso X.functionField).inv a))
  change (Spec R).presheaf.germ (q ⁻¹ᵁ (x ⁻¹ᵁ U)) ξ hU (q.app (x ⁻¹ᵁ U) (x.app U sa)) = _
  rw [h2, h3]
  refine (congrArg _ h4).trans ?_
  exact (Spec R).presheaf.germ_res_apply _ _ _ _

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- The character `χ^m` restricted to the torus over a `k`-algebra is the monomial `m`. -/
private theorem stalkMap_germ_torusMonomial {R : Type u} [CommRing R] (φ : k →+* R)
    (j : Spec (.of (AddMonoidAlgebra R M)) ⟶ pullback f (torusMap k M))
    (hj : j ≫ pullback.snd f (torusMap k M) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M φ)))
    (ξ : Spec (.of (AddMonoidAlgebra R M))) (m : M) :
    j.stalkMap ξ ((pullback f (torusMap k M)).presheaf.germ ⊤ (j ξ) trivial
        ((pullback.snd f (torusMap k M)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)))) =
      (Spec (.of (AddMonoidAlgebra R M))).presheaf.germ ⊤ ξ trivial
        ((Scheme.ΓSpecIso _).inv (AddMonoidAlgebra.single m 1)) := by
  refine (Scheme.Hom.germ_stalkMap_apply j ⊤ ξ trivial _).trans ?_
  have key (h : Spec (.of (AddMonoidAlgebra R M)) ⟶ Spec (.of (AddMonoidAlgebra k M)))
      (hh : h = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M φ))) :
      h.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
          (AddMonoidAlgebra.single m 1)) =
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R M))).inv (AddMonoidAlgebra.single m 1) := by
    subst hh
    refine congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (AddMonoidAlgebra.mapRingHom M φ))) (AddMonoidAlgebra.single m 1)).symm.trans ?_
    change (Scheme.ΓSpecIso (.of (AddMonoidAlgebra R M))).inv
      (AddMonoidAlgebra.mapRingHom M φ (AddMonoidAlgebra.single m 1)) = _
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  exact congrArg ((Spec (.of (AddMonoidAlgebra R M))).presheaf.germ ⊤ ξ trivial)
    (key (j ≫ pullback.snd f (torusMap k M)) hj)

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- A rational function of `X`, pulled back to the torus over the function field of `X`, is the
corresponding constant of the group ring. -/
private theorem stalkMap_genericPullback_fst_eq_germ [IsIntegral X] {R : CommRingCat.{u}}
    [Algebra X.functionField R]
    (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (j : Spec R ⟶ pullback f (torusMap k M)) (hjmax : IsMaximallyDominating j)
    (hjp : j ≫ pullback.fst f (torusMap k M) =
      Spec.map (CommRingCat.ofHom (algebraMap X.functionField R)) ≫
        X.fromSpecStalk (genericPoint X))
    (a : X.functionField) (φ : X.GenericFunctions)
    (hφ : φ ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ = a)
    (ξ : genericPoints ↥(Spec R)) :
    j.stalkMap ξ.1 ((pullback.fst f (torusMap k M)).stalkMap (j ξ.1)
        (φ ⟨pullback.fst f (torusMap k M) (j ξ.1), hpmax.mapsTo (hjmax.mapsTo ξ.2)⟩)) =
      (Spec R).presheaf.germ ⊤ ξ.1 trivial
        ((Scheme.ΓSpecIso R).inv (algebraMap X.functionField R a)) := by
  set p := pullback.fst f (torusMap k M) with hp
  obtain ⟨U, hηU, sa, hsa⟩ := X.presheaf.exists_germ_eq (x := genericPoint X) a
  have hφU (ζ : genericPoints X) (hζ : (ζ : X) ∈ U) :
      φ ζ = X.presheaf.germ U ζ.1 hζ sa := by
    obtain rfl : ζ = ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ :=
      Subtype.ext (by simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2 :)
    rw [hφ]
    exact hsa.symm
  have hpj : p (j ξ.1) ∈ U := by
    have h1 := hpmax.mapsTo (hjmax.mapsTo ξ.2)
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1
    rw [h1]
    exact hηU
  rw [hφU _ hpj, Scheme.Hom.germ_stalkMap_apply p]
  exact (Scheme.Hom.germ_stalkMap_apply j (p ⁻¹ᵁ U) ξ.1 hpj _).trans
    (germ_app_eq_germ_algebraMap (R := R) (j ≫ p) hjp U hηU sa a hsa ξ.1 hpj)

omit [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- A rational function on `X × T` which on the torus over the function field of `X` is the
monomial `a χ^m` is the product of the rational function `a` of `X` and the character `χ^m`. -/
private theorem eq_genericPullback_mul_torusCharacter_of_monomial [IsIntegral X]
    [IsIntegral (pullback f (torusMap k M))]
    (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (j : Spec (.of (AddMonoidAlgebra X.functionField M)) ⟶ pullback f (torusMap k M))
    (hiso : ∀ v, IsIso (j.stalkMap v)) (hjmax : IsMaximallyDominating j)
    (hjp : j ≫ pullback.fst f (torusMap k M) =
      Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (AddMonoidAlgebra X.functionField M))) ≫
        X.fromSpecStalk (genericPoint X))
    (hjt : j ≫ pullback.snd f (torusMap k M) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M
        (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ f)).hom)))
    (ψ : (pullback f (torusMap k M)).GenericFunctions) (a : X.functionField) (m : M)
    (φ : X.GenericFunctions)
    (hφ : φ ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ = a)
    (hψ : j.genericPullback hjmax ψ =
      specGenericFunctionsEquiv (.of (AddMonoidAlgebra X.functionField M))
        (FractionRing (AddMonoidAlgebra X.functionField M))
        (algebraMap _ _ (AddMonoidAlgebra.single m a))) :
    ψ = (pullback.fst f (torusMap k M)).genericPullback hpmax φ * torusCharacter f m := by
  set p := pullback.fst f (torusMap k M) with hp
  let R : CommRingCat.{u} := .of (AddMonoidAlgebra X.functionField M)
  have : IsDomain R := inferInstanceAs (IsDomain (AddMonoidAlgebra X.functionField M))
  funext ζ
  let ξ : genericPoints ↥(Spec R) := ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  obtain rfl : ζ = ⟨j ξ.1, hjmax.mapsTo ξ.2⟩ := by
    refine Subtype.ext ?_
    have h1 := hjmax.mapsTo ξ.2
    have h2 := ζ.2
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
    exact h2.trans h1.symm
  have := hiso ξ.1
  refine (ConcreteCategory.bijective_of_isIso (j.stalkMap ξ.1)).1 ?_
  -- the two factors on the torus over the function field
  have hA := stalkMap_genericPullback_fst_eq_germ (R := .of (AddMonoidAlgebra X.functionField M))
    f hpmax j hjmax hjp a φ hφ ξ
  have hB := stalkMap_germ_torusMonomial f _ j hjt ξ.1 m
  have hC := congrFun hψ ξ
  rw [specGenericFunctionsEquiv_algebraMap] at hC
  have hsplit : (AddMonoidAlgebra.single m a : AddMonoidAlgebra X.functionField M) =
      algebraMap X.functionField (AddMonoidAlgebra X.functionField M) a *
        AddMonoidAlgebra.single m 1 := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rfl
  refine hC.trans ?_
  refine Eq.trans ?_ (map_mul (j.stalkMap ξ.1).hom _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· * ·) hA hB).symm
  rw [← map_mul, ← map_mul]
  exact congrArg (fun y ↦ (Spec R).presheaf.germ ⊤ ξ.1 trivial ((Scheme.ΓSpecIso R).inv y))
    hsplit

/-- **Units on `X × T`** (Rosenlicht): a rational function on `X × T` without zeros and poles over
the generic point of `X` is the product of a rational function of `X` and a character. -/
theorem exists_eq_genericPullback_mul_torusCharacter [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k M))]
    (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (ψ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hψ : ∀ w, (pullback.fst f (torusMap k M)) w = genericPoint X →
      (pullback f (torusMap k M)).orderAt
        (ψ : (pullback f (torusMap k M)).GenericFunctions) w = 0) :
    ∃ (a : X.GenericFunctionsˣ) (m : M),
      (ψ : (pullback f (torusMap k M)).GenericFunctions) =
        (pullback.fst f (torusMap k M)).genericPullback hpmax a * torusCharacter f m := by
  classical
  have := (isRegular_fst_torusMap (M := M) f).flat
  obtain ⟨j, hiso, _, hjmax, hjp, hjt, -⟩ := exists_torusOverGenericPoint (M := M) f
  let R : CommRingCat.{u} := .of (AddMonoidAlgebra X.functionField M)
  have : TwoUniqueSums M := twoUniqueSums_of_free
  have : IsDomain R := inferInstanceAs (IsDomain (AddMonoidAlgebra X.functionField M))
  have : IsNoetherianRing R := isNoetherianRing_addMonoidAlgebra X.functionField
  have : IsNormal (Spec R) := isNormal_spec_addMonoidAlgebra X.functionField
  -- on the torus over the function field, `ψ` has neither zeros nor poles
  let ψ' : (Spec R).GenericFunctionsˣ :=
    Units.map (Scheme.Hom.genericPullback (Y := Spec R) j hjmax).toMonoidHom ψ
  have hψ' (v : Spec R) : (Spec R).orderAt (ψ' : (Spec R).GenericFunctions) v = 0 := by
    have := hiso v
    change (Spec R).orderAt (Scheme.Hom.genericPullback (Y := Spec R) j hjmax ψ) v = 0
    rw [Scheme.orderAt_genericPullback]
    refine hψ _ ?_
    rw [← Scheme.Hom.comp_apply, hjp, Scheme.Hom.comp_apply]
    refine (congrArg _ (Subsingleton.elim _ (IsLocalRing.closedPoint X.functionField))).trans ?_
    exact X.fromSpecStalk_closedPoint
  obtain ⟨b, hbu, hb⟩ := exists_isUnit_of_orderAt_eq_zero R ψ' hψ'
  obtain ⟨m, a, ha, hbm⟩ := AddMonoidAlgebra.exists_eq_single_of_isUnit
    (R := X.functionField) (M := M) (f := b) hbu
  -- the rational function on `X` and the character
  obtain ⟨φ, hφ⟩ := Scheme.exists_units_apply_eq (W := X)
    ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ (a := a) ha.ne_zero
  refine ⟨φ, m, eq_genericPullback_mul_torusCharacter_of_monomial f hpmax j hiso hjmax hjp hjt
    ψ a m φ hφ ?_⟩
  rw [← hbm]
  exact hb.symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- The pullback of a cycle of `X` has no component over the generic point of `X`. -/
private theorem regularPullback_apply_eq_zero_of_apply_eq_genericPoint [IsIntegral X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian (pullback f (torusMap k M))]
    (E : AlgebraicCycle X ℤ) (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (w : ↥(pullback f (torusMap k M)))
    (hw : pullback.fst f (torusMap k M) w = genericPoint X) : E.regularPullback hreg w = 0 := by
  rw [AlgebraicCycle.regularPullback_apply, ite_eq_right]
  rintro ⟨-, h1⟩
  have h0 : coheight (genericPoint X) = 0 :=
    mem_genericPoints_iff_coheight_eq_zero.1 (Scheme.genericPoint_mem_genericPoints _)
  rw [hw, h0] at h1
  exact zero_ne_one h1

/-- **The pullback to `X × T` reflects principal divisors**: a Weil divisor on `X` whose pullback
is principal is principal. -/
theorem exists_principalCycle_eq_of_regularPullback_eq [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X] [IsLocallyNoetherian (pullback f (torusMap k M))]
    [IsNormal (pullback f (torusMap k M))]
    {E : AlgebraicCycle X ℤ} (hE : E.IsWeilDivisor)
    {ψ : (pullback f (torusMap k M)).GenericFunctionsˣ}
    (hψ : E.regularPullback (isRegular_fst_torusMap f) =
      principalCycle (ψ : (pullback f (torusMap k M)).GenericFunctions)) :
    ∃ a : X.GenericFunctionsˣ, E = principalCycle (a : X.GenericFunctions) := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  have : IrreducibleSpace ↥(pullback f (torusMap k M)) := irreducibleSpace_pullback_torusMap f
  have : IsIntegral (pullback f (torusMap k M)) := isIntegral_of_irreducibleSpace_of_isReduced _
  have hreg := isRegular_fst_torusMap (M := M) f
  have := hreg.flat
  have hpmax : IsMaximallyDominating p := isMaximallyDominating_of_flat p
  obtain ⟨φ, m, hkey⟩ := exists_eq_genericPullback_mul_torusCharacter f hpmax ψ fun w hw ↦ by
    rw [← principalCycle_apply, ← hψ]
    exact regularPullback_apply_eq_zero_of_apply_eq_genericPoint f E hreg w hw
  -- compare the orders
  refine ⟨φ, ?_⟩
  ext z
  rw [principalCycle_apply]
  by_cases hz : coheight z = 1
  swap
  · rw [Scheme.orderAt_of_coheight_ne_one _ hz]
    exact by_contra fun h ↦ hz (hE h)
  obtain ⟨w, hw, rfl⟩ := exists_coheight_eq_one_and_apply_eq (p := p) hz (p.surjective z)
  have h1 := congrArg (fun C : AlgebraicCycle _ ℤ ↦ C w) hψ
  simp only [AlgebraicCycle.regularPullback_apply, principalCycle_apply] at h1
  rw [ite_eq_left ⟨hw, hz⟩, hkey, Scheme.orderAt_mul
    (Scheme.isUnit_iff_forall_ne_zero.1 (φ.isUnit.map (p.genericPullback hpmax)) _)
    (torusCharacter_ne_zero f m _), orderAt_torusCharacter, add_zero,
    hreg.orderAt_genericPullback hpmax φ hw hz] at h1
  exact h1

/-- The transport of a cycle along an automorphism. -/
@[expose] noncomputable def cycleComap {W : Scheme.{u}} (e : W ≅ W) (D : AlgebraicCycle W ℤ) :
    AlgebraicCycle W ℤ where
  toFun w := D (e.hom w)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' w _ := by
    obtain ⟨V, hV, hfin⟩ := D.supportLocallyFiniteWithinDomain' (e.hom w) trivial
    exact ⟨e.hom ⁻¹' V, e.hom.continuous.continuousAt hV,
      (hfin.preimage (f := e.hom) e.hom.isEmbedding.injective.injOn).subset fun _ h ↦ h⟩

theorem coheight_iso_apply {W W' : Scheme.{u}} (e : W ≅ W') (w : W) :
    coheight (e.hom w) = coheight w :=
  Scheme.coheight_apply_of_isIso_stalkMap e.hom w

/-- The difference of a Weil divisor and its pullback under an automorphism is a Weil divisor. -/
private theorem isWeilDivisor_cycleComap_sub {W : Scheme.{u}} (a : W ≅ W) {D : AlgebraicCycle W ℤ}
    (hD : D.IsWeilDivisor) : (cycleComap a D - D).IsWeilDivisor := fun x hx ↦ by
  change coheight x = 1
  by_contra h
  refine hx ?_
  change D (a.hom x) - D x = 0
  rw [show D x = 0 from by_contra fun h' ↦ h (hD h'),
    show D (a.hom x) = 0 from by_contra fun h' ↦ h (by
      rw [← coheight_iso_apply a x]; exact hD h'), sub_zero]

/-- The order of `Φ_* (τ^* φ / φ)` at `Φ y` is the difference of the orders of `φ` at `τ y` and
at `y`. -/
private theorem orderAt_genericPullback_div {W : Scheme.{u}} [IsNormal W]
    [IsLocallyNoetherian W] (Φ τ : W ≅ W) (hτ : IsMaximallyDominating τ.hom)
    (hΦ : IsMaximallyDominating Φ.inv) (φ : W.GenericFunctionsˣ) (y : W) :
    W.orderAt (Φ.inv.genericPullback hΦ
        ((Units.map (τ.hom.genericPullback hτ).toMonoidHom φ * φ⁻¹ : W.GenericFunctionsˣ) :
          W.GenericFunctions)) (Φ.hom y) =
      W.orderAt (φ : W.GenericFunctions) (τ.hom y) - W.orderAt (φ : W.GenericFunctions) y := by
  have hy : Φ.inv (Φ.hom y) = y := by
    rw [← Scheme.Hom.comp_apply, Φ.hom_inv_id]; rfl
  rw [Scheme.orderAt_genericPullback, hy, Scheme.orderAt_units_mul]
  change W.orderAt (τ.hom.genericPullback hτ φ) y + _ = _
  rw [Scheme.orderAt_genericPullback, sub_eq_add_neg]
  congr 1
  have h := Scheme.orderAt_units_zpow φ (-1) y
  rwa [zpow_neg_one, neg_one_mul] at h

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- The translation `τ` changes the pullback of `pr^* D` under `Φ` by the pullback of
`a^* D - D`. -/
private theorem regularPullback_translate_sub [IsLocallyNoetherian X]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ τ : pullback f (torusMap k M) ≅ pullback f (torusMap k M)) (a : X ≅ X)
    (h2 : τ.hom ≫ Φ.hom ≫ pullback.fst f (torusMap k M) =
      Φ.hom ≫ pullback.fst f (torusMap k M) ≫ a.hom)
    (D : AlgebraicCycle X ℤ) (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (y : ↥(pullback f (torusMap k M))) :
    D.regularPullback hreg (Φ.hom (τ.hom y)) - D.regularPullback hreg (Φ.hom y) =
      (cycleComap a D - D).regularPullback hreg (Φ.hom y) := by
  set p := pullback.fst f (torusMap k M) with hp
  have hpa : p (Φ.hom (τ.hom y)) = a.hom (p (Φ.hom y)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h2]
    rfl
  have hco : coheight (Φ.hom (τ.hom y)) = coheight (Φ.hom y) := by
    rw [coheight_iso_apply Φ, coheight_iso_apply Φ, coheight_iso_apply τ]
  have hco' : coheight (p (Φ.hom (τ.hom y))) = coheight (p (Φ.hom y)) := by
    rw [hpa, coheight_iso_apply a]
  rw [AlgebraicCycle.regularPullback_apply, AlgebraicCycle.regularPullback_apply,
    AlgebraicCycle.regularPullback_apply, hco, hco', hpa]
  split_ifs
  · rfl
  · exact sub_zero _

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- If `Φ_* pr^* D` is `pr^* D₁` plus the divisor of `φ`, then `pr^* (a^* D - D)` is principal. -/
private theorem exists_regularPullback_cycleComap_sub_eq_principalCycle [IsLocallyNoetherian X]
    [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ τ : pullback f (torusMap k M) ≅ pullback f (torusMap k M)) (a : X ≅ X)
    (h1 : τ.hom ≫ pullback.fst f (torusMap k M) = pullback.fst f (torusMap k M))
    (h2 : τ.hom ≫ Φ.hom ≫ pullback.fst f (torusMap k M) =
      Φ.hom ≫ pullback.fst f (torusMap k M) ≫ a.hom)
    (D D₁ : AlgebraicCycle X ℤ) (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hdec : ∀ w, D.regularPullback hreg (Φ.hom w) = D₁.regularPullback hreg w +
      (pullback f (torusMap k M)).orderAt
        (φ : (pullback f (torusMap k M)).GenericFunctions) w) :
    ∃ χ : (pullback f (torusMap k M)).GenericFunctionsˣ,
      (cycleComap a D - D).regularPullback hreg =
        principalCycle (χ : (pullback f (torusMap k M)).GenericFunctions) := by
  set p := pullback.fst f (torusMap k M) with hp
  have hτ : IsMaximallyDominating τ.hom := isMaximallyDominating_of_flat _
  have hΦ : IsMaximallyDominating Φ.inv := isMaximallyDominating_of_flat _
  let χ' : (pullback f (torusMap k M)).GenericFunctionsˣ :=
    Units.map (Φ.inv.genericPullback hΦ).toMonoidHom
      (Units.map (τ.hom.genericPullback hτ).toMonoidHom φ * φ⁻¹)
  refine ⟨χ', ?_⟩
  ext w
  obtain ⟨y, rfl⟩ : ∃ y, Φ.hom y = w :=
    ⟨Φ.inv w, by rw [← Scheme.Hom.comp_apply, Φ.inv_hom_id]; rfl⟩
  -- the three terms of the decomposition at `y` and at `τ y`
  have hpτ : p (τ.hom y) = p y := by rw [← Scheme.Hom.comp_apply, h1]
  have hB : D₁.regularPullback hreg (τ.hom y) = D₁.regularPullback hreg y := by
    rw [AlgebraicCycle.regularPullback_apply, AlgebraicCycle.regularPullback_apply, hpτ,
      coheight_iso_apply τ]
  have hA := regularPullback_translate_sub f Φ τ a h2 D hreg y
  have hord : (pullback f (torusMap k M)).orderAt
        (χ' : (pullback f (torusMap k M)).GenericFunctions) (Φ.hom y) = _ :=
    orderAt_genericPullback_div Φ τ hτ hΦ φ y
  rw [principalCycle_apply, ← hA, hord, hdec, hdec, hB]
  abel

/-- **Lemma 1, the translates of the divisor**: let `Φ` and `τ` be automorphisms of `X × T` and
`a` an automorphism of `X` such that `τ` lies over `X` and `Φ ≫ pr₁` turns `τ` into `a`.  Then
every Weil divisor `D` on `X` is linearly equivalent to its pullback under `a`.  For the shear
`Φ (x, t) = (t x, t)`, the translation `τ (x, t) = (x, t h)` and `a x = h x` this says that `D` is
linearly equivalent to its translates. -/
theorem exists_apply_eq_add_orderAt [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    [IsLocallyNoetherian (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    (Φ τ : pullback f (torusMap k M) ≅ pullback f (torusMap k M)) (a : X ≅ X)
    (h1 : τ.hom ≫ pullback.fst f (torusMap k M) = pullback.fst f (torusMap k M))
    (h2 : τ.hom ≫ Φ.hom ≫ pullback.fst f (torusMap k M) =
      Φ.hom ≫ pullback.fst f (torusMap k M) ≫ a.hom)
    {D : AlgebraicCycle X ℤ} (hD : D.IsWeilDivisor) :
    ∃ g : X.GenericFunctionsˣ, ∀ x, D (a.hom x) = D x + X.orderAt g x := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  have : IrreducibleSpace ↥(pullback f (torusMap k M)) := irreducibleSpace_pullback_torusMap f
  have : IsIntegral (pullback f (torusMap k M)) := isIntegral_of_irreducibleSpace_of_isReduced _
  have hreg := isRegular_fst_torusMap (M := M) f
  -- the pullback of `D` under the action, decomposed by Lemma 3
  let S := cycleComap Φ (D.regularPullback hreg)
  have hS : S.IsWeilDivisor := fun w hw ↦ by
    change coheight w = 1
    rw [← coheight_iso_apply Φ w]
    exact AlgebraicCycle.isWeilDivisor_regularPullback hreg D hw
  obtain ⟨D₁, φ, -, hdec⟩ := exists_regularPullback_add_principalCycle_eq f hS
  have hdec' (w) : S w = D₁.regularPullback hreg w +
      (pullback f (torusMap k M)).orderAt (φ : (pullback f (torusMap k M)).GenericFunctions) w :=
    congrArg (fun C : AlgebraicCycle _ ℤ ↦ C w) hdec
  obtain ⟨χ', key⟩ := exists_regularPullback_cycleComap_sub_eq_principalCycle f Φ τ a h1 h2
    D D₁ φ hreg hdec'
  obtain ⟨g, hg⟩ := exists_principalCycle_eq_of_regularPullback_eq f
    (isWeilDivisor_cycleComap_sub a hD) key
  refine ⟨g, fun x ↦ ?_⟩
  have h := congrArg (fun C : AlgebraicCycle X ℤ ↦ C x) hg
  change D (a.hom x) - D x = X.orderAt g x at h
  rw [← h]
  abel

end AlgebraicGeometry

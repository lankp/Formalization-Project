/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/GeometricIrreducibleComponents/FiniteExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometric.BaseChangeTower
public import SchemeTheory.Varieties.Geometric.GaloisInvariantClosed
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction
public import SchemeTheory.Varieties.GroupScheme.OverField.GaloisFixedComponentDescent

/-!
# Geometric irreducible components are defined over a finite extension

Let `K` be a separable closure of a field `k` and let `X` be locally of finite type over `k`.  Every
irreducible component of `X_K` is fixed by the automorphisms of `K` over some finite extension
`E` of `k` in `K`, and it is the inverse image of an irreducible component of `X_E`.

## Main results

* `AlgebraicGeometry.exists_finite_subextension_stabilizing_irreducible_component`: every
  irreducible component of `X_K` is fixed by the automorphisms over some finite extension of `k`.
* `AlgebraicGeometry.exists_geometricallyIrreducible_component_of_fixed`: a component fixed by the
  automorphisms over `E` is the inverse image of a geometrically irreducible component of `X_E`.
* `AlgebraicGeometry.exists_finite_subextension_defining_component`: every irreducible component of
  `X_K` is the inverse image of a component of `X_E` for some finite extension `E` of `k`.

## References

* [Stacks Project, Tag 04KZ](https://stacks.math.columbia.edu/tag/04KZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-! ### Elements and ideals of a tensor product -/

/-- Every element of `A ⊗[k] K` is fixed by the automorphisms of `K` over some finite extension of
`k`. -/
private theorem exists_finite_field_fixing_tensor {k K A : Type u} [Field k] [Field K]
    [CommRing A] [Algebra k K] [Algebra k A] [Algebra.IsAlgebraic k K] (z : A ⊗[k] K) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) → tensorGaloisAut k K A σ z = z := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    refine ⟨IntermediateField.adjoin k {b}, IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral b), fun σ hσ ↦ ?_⟩
    exact (Algebra.TensorProduct.map_tmul (AlgHom.id A A) (σ : K →ₐ[k] K) a b).trans
      (congrArg (a ⊗ₜ[k] ·) (hσ ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩))
  | add x y hx hy =>
    obtain ⟨E, _, hE⟩ := hx
    obtain ⟨F, _, hF⟩ := hy
    refine ⟨E ⊔ F, inferInstance, fun σ hσ ↦ ?_⟩
    rw [map_add, hE σ fun x ↦ hσ ⟨x, le_sup_left (a := E) x.2⟩,
      hF σ fun x ↦ hσ ⟨x, le_sup_right (a := E) x.2⟩]

/-- Every finitely generated ideal of `A ⊗[k] K` is stable under the automorphisms of `K` over some
finite extension of `k`. -/
private theorem exists_finite_field_fixing_tensor_fg_ideal {k K A : Type u} [Field k] [Field K]
    [CommRing A] [Algebra k K] [Algebra k A] [Algebra.IsAlgebraic k K]
    (I : Ideal (A ⊗[k] K)) (hI : I.FG) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
        Ideal.comap (tensorGaloisAut k K A σ).toRingEquiv.toRingHom I = I := by
  obtain ⟨s, rfl⟩ := hI
  choose E _ hfix using exists_finite_field_fixing_tensor (k := k) (K := K) (A := A)
  refine ⟨⨆ z ∈ s, E z, inferInstance, fun σ hσ ↦ ?_⟩
  let τ := (tensorGaloisAut k K A σ).toRingEquiv.toRingHom
  have hτ (z) (hz : z ∈ s) : τ z = z :=
    hfix z σ fun x ↦ hσ ⟨x, le_iSup₂_of_le (f := fun z _ ↦ E z) z hz le_rfl x.2⟩
  have hmap : (Ideal.span (s : Set (A ⊗[k] K))).map τ = Ideal.span s := by
    rw [Ideal.map_span, Set.image_congr hτ, Set.image_id']
  exact (congrArg (Ideal.comap τ) hmap).symm.trans
    (Ideal.comap_map_of_bijective τ (tensorGaloisAut k K A σ).bijective)

/-- If `Spec A` is locally of finite type over a field `k`, then `A ⊗[k] K` is Noetherian for every
extension `K` of `k`. -/
private theorem isNoetherianRing_tensorProduct {k K A : Type u} [Field k] [Field K]
    [CommRing A] [Algebra k K] [Algebra k A]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A)))] :
    IsNoetherianRing (A ⊗[k] K) := by
  have : IsLocallyNoetherian (Spec (.of K)) := isLocallyNoetherian_Spec.mpr inferInstance
  have : IsLocallyNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := inferInstance
  exact (isLocallyNoetherian_Spec (R := .of (A ⊗[k] K))).mp
    (isLocallyNoetherian_of_isOpenImmersion (pullbackSpecIso k A K).inv)

/-! ### Components fixed by an open subgroup of the Galois group -/

/-- If an automorphism of `K` over `k` fixes the generic point of an irreducible component of `X_K`,
then the component is its own inverse image under the action. -/
private theorem preimage_galoisBaseChangeMap_eq_of_genericPoint
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[k] K)
    (Z : irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (hZ : (galoisBaseChangeMap k K X f σ).base Z.2.1.genericPoint = Z.2.1.genericPoint) :
    (galoisBaseChangeMap k K X f σ).base ⁻¹' (Z : Set _) = Z := by
  let a := Scheme.homeoOfIso
    ((galoisActionOnBaseChange k K (Over.mk f)).ρAut (MulOpposite.op σ)).asIso
  have hcl := Z.2.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents Z.1 Z.2)
  have hpt : a ⁻¹' {Z.2.1.genericPoint} = {Z.2.1.genericPoint} := by
    rw [← a.image_symm, Set.image_singleton, a.symm_apply_eq.mpr hZ.symm]
  have h := a.preimage_closure {Z.2.1.genericPoint}
  rwa [hpt, hcl] at h

/-- Let `R` be a `k`-algebra with `Spec R` locally of finite type over `k`.  Every point of
`Spec R ×_{Spec k} Spec K` is fixed by the automorphisms of `K` over some finite extension of `k`.
-/
private theorem exists_finite_field_fixing_point_spec
    {k K R : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K] [CommRing R]
    [Algebra k R] [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R)))]
    (y : pullback (C := Scheme.{u}) (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
        (galoisBaseChangeMap k K (Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap k R))) σ).base y = y := by
  let e := pullbackSpecIso k R K
  let p : PrimeSpectrum (R ⊗[k] K) := e.hom.base y
  obtain ⟨E, hE, hI⟩ := exists_finite_field_fixing_tensor_fg_ideal (k := k) (K := K) (A := R)
    p.asIdeal ((isNoetherianRing_iff_ideal_fg _).mp isNoetherianRing_tensorProduct p.asIdeal)
  refine ⟨E, hE, fun σ hσ ↦ e.hom.isEmbedding.injective ?_⟩
  have hcomm : galoisBaseChangeMap k K _ _ σ ≫ e.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (tensorGaloisAut k K R σ).toRingEquiv.toRingHom) := by
    simp [galoisBaseChangeMap_pullbackSpecIso, e]
  have hp : PrimeSpectrum.comap (tensorGaloisAut k K R σ).toRingEquiv.toRingHom p = p :=
    PrimeSpectrum.ext (hI σ hσ)
  exact congr($hcomm y).trans hp

/-- Let `K` be algebraic over `k` and let `X` be locally of finite type over `k`.  Every irreducible
component of `X_K` is stable under the automorphisms of `K` over some finite extension of `k`. -/
private theorem exists_finite_field_stabilizing_component
    {k K : Type u} [Field k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (Z : irreducibleComponents
      (pullback (C := Scheme.{u}) f
        (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    ∃ E : IntermediateField k K, FiniteDimensional k E ∧
      ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
        (galoisBaseChangeMap k K X f σ).base ⁻¹' (Z : Set _) = (Z : Set _) := by
  obtain ⟨R, _, i, _, h, y, hy⟩ := exists_mem_range_fieldBaseChangeMap k K f Z.2.1.genericPoint
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
    h ▸ inferInstance
  obtain ⟨E, hE, hfix⟩ := exists_finite_field_fixing_point_spec (K := K) y
  refine ⟨E, hE, fun σ hσ ↦ preimage_galoisBaseChangeMap_eq_of_genericPoint X f σ Z ?_⟩
  have hcomm := congr($(fieldBaseChangeMap_comp_galoisBaseChangeMap k K f _ i h σ) y)
  rw [← hy]
  exact hcomm.trans (congrArg (fieldBaseChangeMap k K f _ i h) (hfix σ hσ))

/-- **Stacks Project, Tag 04KZ.** Let `K` be a separable closure of `k` and let `X` be locally of
finite type over `k`.  Every irreducible component of `X_K` is fixed by the automorphisms of `K`
over some finite extension of `k`. -/
theorem exists_finite_subextension_stabilizing_irreducible_component
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (T : (galoisActionOnGeometricIrreducibleComponents k K X).V) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E),
      ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
        ConcreteCategory.hom
          ((galoisActionOnGeometricIrreducibleComponents k K X).ρ
            (MulOpposite.op σ)).asHom T = T := by
  obtain ⟨E, hE, hfix⟩ := exists_finite_field_stabilizing_component X.left X.hom T
  exact ⟨E, hE, fun σ hσ ↦ (galoisActionOnGeometricIrreducibleComponents_apply_eq_self_iff
    k K X.left X.hom T _).mpr (hfix σ hσ)⟩

/-! ### Descent to an intermediate field -/

/-- A separable closure of a field is a separable closure of each of its intermediate fields. -/
theorem isSepClosure_of_intermediateField {k K : Type u} [Field k] [Field K]
    [Algebra k K] [IsSepClosure k K] (E : IntermediateField k K) : IsSepClosure E K :=
  ⟨IsSepClosure.sep_closed k, Algebra.isSeparable_tower_top_of_isSeparable k E K⟩

/-- For an intermediate field `E` of `K/k`, the isomorphism `(X_E)_K ≅ X_K` is equivariant for the
automorphisms of `K` over `E`. -/
private theorem baseChangeTowerIsoTo_comp_galoisBaseChangeMap
    {k K : Type u} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[E] K) :
    (baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom ≫
        galoisBaseChangeMap k K X f (σ.restrictScalars k) =
      galoisBaseChangeMap E K _
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) σ ≫
        (baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, galoisBaseChangeMap_fst, Category.assoc, baseChangeTowerIsoTo_hom_fst,
      ← Category.assoc, galoisBaseChangeMap_fst]
  · rw [Category.assoc, galoisBaseChangeMap_snd, Category.assoc, baseChangeTowerIsoTo_hom_snd,
      ← Category.assoc, baseChangeTowerIsoTo_hom_snd]
    exact (galoisBaseChangeMap_snd E K _ _ σ).symm

/-- For an intermediate field `E` of `K/k`, a subset of `X_K` that is stable under an automorphism
of `K` over `E` corresponds to a stable subset of `(X_E)_K`. -/
private theorem preimage_galoisBaseChangeMap_preimage_baseChangeTowerIsoTo
    {k K : Type u} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (σ : K ≃ₐ[E] K)
    {Z : Set (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k K))))}
    (hZ : (galoisBaseChangeMap k K X f (σ.restrictScalars k)).base ⁻¹' Z = Z) :
    galoisBaseChangeMap E K _
          (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) σ ⁻¹'
        ((baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom.base ⁻¹' Z) =
      (baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom.base ⁻¹' Z := by
  conv_rhs => rw [← hZ]
  rw [← Set.preimage_comp, ← Set.preimage_comp, ← TopCat.coe_comp, ← TopCat.coe_comp,
    ← Scheme.Hom.comp_base, ← Scheme.Hom.comp_base, baseChangeTowerIsoTo_comp_galoisBaseChangeMap]

/-- For an intermediate field `E` of `K/k`, the isomorphism `(X_E)_K ≅ X_K` lies over `X_E`. -/
private theorem baseChangeTowerIsoTo_comp_baseChangeComparison
    {k K : Type u} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    (baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom ≫
        baseChangeComparison k E K X f =
      pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E))))
        (Spec.map (CommRingCat.ofHom (algebraMap E K))) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, baseChangeComparison, pullback.lift_fst, baseChangeTowerIsoTo_hom_fst]
  · rw [Category.assoc, baseChangeComparison, pullback.lift_snd, ← Category.assoc,
      baseChangeTowerIsoTo_hom_snd, pullback.condition]

/-- For an intermediate field `E` of `K/k`, the inverse image in `(X_E)_K` of a subset of `X_E` is
the inverse image under `(X_E)_K ≅ X_K` of its inverse image in `X_K`. -/
theorem preimage_baseChangeTowerIsoTo_preimage_baseChangeComparison
    {k K : Type u} [Field k] [Field K] [Algebra k K] (E : IntermediateField k K)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (T : Set (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k E))))) :
    (baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm).hom.base ⁻¹'
        ((baseChangeComparison k E K X f).base ⁻¹' T) =
      (pullback.fst (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E))))
        (Spec.map (CommRingCat.ofHom (algebraMap E K)))).base ⁻¹' T := by
  rw [← Set.preimage_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base,
    baseChangeTowerIsoTo_comp_baseChangeComparison]

/-- Let `K` be a separable closure of `k` and let `E` be an intermediate field.  An irreducible
component of `X_K` that is stable under the automorphisms of `K` over `E` is the inverse image of a
geometrically irreducible component of `X_E`. -/
theorem exists_geometricallyIrreducible_component_of_fixed
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (E : IntermediateField k K)
    (Z : irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k K)))))
    (hZ : ∀ σ : K ≃ₐ[k] K, (∀ x : E, σ x = x) →
      (galoisBaseChangeMap k K X f σ).base ⁻¹' (Z : Set _) = Z) :
    ∃ T : irreducibleComponents
        (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k E)))),
      GeometricallyIrreducible
        ((Scheme.IdealSheafData.vanishingIdeal
            ⟨T.1, isClosed_of_mem_irreducibleComponents T.1 T.2⟩).subschemeι ≫
          pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) ∧
        (baseChangeComparison k E K X f).base ⁻¹' (T : Set _) = Z := by
  have := isSepClosure_of_intermediateField E
  let e := baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm
  have he : e.hom.base ⁻¹' (Z : Set _) ∈ irreducibleComponents _ :=
    preimage_mem_irreducibleComponents_of_iso e Z.2
  have hfixed (σ : MulOpposite (K ≃ₐ[E] K)) :=
    (galoisActionOnGeometricIrreducibleComponents_apply_eq_self_iff E K _
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) ⟨_, he⟩ σ).mpr
      (preimage_galoisBaseChangeMap_preimage_baseChangeTowerIsoTo E f σ.unop
        (hZ (σ.unop.restrictScalars k) σ.unop.commutes))
  obtain ⟨T, hT, hpre⟩ :=
    (fixed_geometricComponent_iff_exists_geometricallyIrreducible_component E K _
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E)))) ⟨_, he⟩).mp hfixed
  have hsurj : Function.Surjective e.hom.base := e.hom.homeomorph.surjective
  exact ⟨T, hT, Set.preimage_injective.mpr hsurj
    ((preimage_baseChangeTowerIsoTo_preimage_baseChangeComparison E f T).trans hpre)⟩

/-- **Stacks Project, Tag 04KZ.** Let `K` be a separable closure of `k` and let `X` be locally of
finite type over `k`.  Every irreducible component of `X_K` is the inverse image of an irreducible
component of `X_E` for some finite extension `E` of `k` in `K`. -/
@[stacks 04KZ "component_defined_over_finite_extension"]
theorem exists_finite_subextension_defining_component
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (Z : irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    ∃ (E : IntermediateField k K) (_ : FiniteDimensional k E)
      (T : irreducibleComponents
        (pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k E)))))
      (p : pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶
        pullback (C := Scheme.{u}) f (Spec.map (CommRingCat.ofHom (algebraMap k E)))),
      p ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k E))) =
          pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        p ≫ pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k E))) =
          pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≫
            Spec.map (CommRingCat.ofHom E.val) ∧
        p.base ⁻¹' (T : Set _) = (Z : Set _) := by
  obtain ⟨E, hE, hfix⟩ := exists_finite_field_stabilizing_component X f Z
  obtain ⟨T, -, hT⟩ := exists_geometricallyIrreducible_component_of_fixed f E Z hfix
  exact ⟨E, hE, T, baseChangeComparison k E K X f, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, hT⟩

end AlgebraicGeometry

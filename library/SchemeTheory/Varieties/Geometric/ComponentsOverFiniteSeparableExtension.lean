/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/ComponentsOverFiniteSeparableExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.Varieties.Geometric.BaseChangeTower
public import SchemeTheory.Varieties.Geometric.GaloisInvariantClosed
public import SchemeTheory.Varieties.Geometric.IrreducibleComponentsBaseChange
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.FiniteExtension
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.OrbitDecomposition
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparableClosure
public import SchemeTheory.Varieties.GroupScheme.OverField.GaloisFixedComponentDescent

/-!
# Geometrically irreducible components after a finite separable extension

Let `X` be a scheme locally of finite type over a field `k` with finitely many irreducible
components.  Then `X` has finitely many irreducible components over a separable closure of `k`, and
there is a finite separable extension `k'` of `k` such that every irreducible component of `X_{k'}`
is geometrically irreducible.

## Main results

* `AlgebraicGeometry.finite_irreducibleComponents_baseChange_of_isSepClosure`
* `AlgebraicGeometry.geometricallyIrreducible_irreducibleComponents_of_forall_fixed`
* `AlgebraicGeometry.exists_finite_separable_extension_geometricallyIrreducible_components`

## References

* [Stacks Project, Tag 054R](https://stacks.math.columbia.edu/tag/054R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

open CommRingCat

/-- A scheme locally of finite type over a field `k` with finitely many irreducible components has
finitely many irreducible components after base change to a separable closure of `k`. -/
theorem finite_irreducibleComponents_baseChange_of_isSepClosure
    (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (hX : (irreducibleComponents X).Finite) :
    (irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k K))))).Finite := by
  classical
  let p := pullback.fst f (Spec.map (ofHom (algebraMap k K)))
  refine Set.Finite.of_finite_fibers (p.base '' ·)
    (hX.subset (mapsTo_irreducibleComponents_baseChange k K X f).image_subset) ?_
  rintro T ⟨W, hW, rfl⟩
  have : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  obtain ⟨s, -, hs, -⟩ := exists_finite_single_orbit_decomposition (k := k) (K := K) (Over.mk f)
    ⟨p.base '' W, mapsTo_irreducibleComponents_baseChange k K X f hW⟩
  refine (s.finite_toSet.image Subtype.val).subset ?_
  rintro Z ⟨hZ, hZW⟩
  refine mem_of_subset_sUnion_irreducibleComponents Z hZ _ (s.finite_toSet.image Subtype.val)
    (Set.image_subset_iff.mpr fun V _ ↦ V.2) ?_
  intro x hx
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hs.subset (Set.image_subset_iff.mp hZW.subset hx))
  exact ⟨V.1, ⟨V, hV, rfl⟩, hxV⟩

/-- Let `K` be a separable closure of `k` and let `E` be an intermediate field such that every
irreducible component of `X_K` is stable under the automorphisms of `K` over `E`.  Then every
irreducible component of `X_E` is geometrically irreducible. -/
theorem geometricallyIrreducible_irreducibleComponents_of_forall_fixed
    {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) (E : IntermediateField k K)
    (hE : ∀ (W : irreducibleComponents
        (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k K))))) (σ : K ≃ₐ[k] K),
      (∀ x : E, σ x = x) → (galoisBaseChangeMap k K X f σ).base ⁻¹' (W : Set _) = W)
    (Z : irreducibleComponents (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k E))))) :
    GeometricallyIrreducible
      ((Scheme.IdealSheafData.vanishingIdeal
          (X := pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k E))))
          ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩).subschemeι ≫
        pullback.snd f (Spec.map (ofHom (algebraMap k E)))) := by
  let e := baseChangeTowerIsoTo f _ _ _ (specMap_algebraMap_comp k E K).symm
  let r := pullback.fst (pullback.snd f (Spec.map (ofHom (algebraMap k E))))
    (Spec.map (ofHom (algebraMap E K)))
  obtain ⟨W, hW, hWZ⟩ := surjOn_irreducibleComponents_baseChange E K _
    (pullback.snd f (Spec.map (ofHom (algebraMap k E)))) Z.2
  obtain ⟨T, hT, hTW⟩ := exists_geometricallyIrreducible_component_of_fixed f E
    ⟨e.hom.base '' W, image_mem_irreducibleComponents_of_iso e hW⟩ (hE _)
  have hinj : Function.Injective e.hom.base := e.hom.homeomorph.injective
  have hrT : r.base ⁻¹' T.1 = W :=
    (preimage_baseChangeTowerIsoTo_preimage_baseChangeComparison E f T.1).symm.trans
      ((congrArg (e.hom.base ⁻¹' ·) hTW).trans (Set.preimage_image_eq W hinj))
  have : Surjective (Spec.map (ofHom (algebraMap E K))) := ⟨Function.surjective_to_subsingleton _⟩
  have hr : Function.Surjective r.base := r.surjective
  have hTZ : T = Z := Subtype.ext
    ((Set.image_preimage_eq T.1 hr).symm.trans ((congrArg _ hrT).trans hWZ))
  exact hTZ ▸ hT

/-- **Stacks Project, Tag 054R.** Let `X` be a scheme locally of finite type over a field `k` with
finitely many irreducible components.  There is a finite separable extension `k'` of `k` such that
every irreducible component of `X_{k'}` is geometrically irreducible over `k'`. -/
@[stacks 054R]
theorem exists_finite_separable_extension_geometricallyIrreducible_components
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : (irreducibleComponents X).Finite) :
    ∃ (k' : Type u) (_ : Field k') (_ : Algebra k k')
      (_ : FiniteDimensional k k') (_ : Algebra.IsSeparable k k'),
      let X' := pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k k')))
      ∀ Z : irreducibleComponents X',
        GeometricallyIrreducible
          ((Scheme.IdealSheafData.vanishingIdeal (X := X')
              ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩).subschemeι ≫
            pullback.snd f (Spec.map (ofHom (algebraMap k k')))) := by
  let K := SeparableClosure k
  have : Finite (irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k K))))) :=
    (finite_irreducibleComponents_baseChange_of_isSepClosure k K X f hX).to_subtype
  have : LocallyOfFiniteType (Over.mk f).hom := inferInstanceAs (LocallyOfFiniteType f)
  choose E₀ _ hfix using fun W : irreducibleComponents
      (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k K)))) ↦
    exists_finite_subextension_stabilizing_irreducible_component (K := K) (Over.mk f) W
  let E : IntermediateField k K := ⨆ Z, E₀ Z
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_iSup_of_finite
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine geometricallyIrreducible_irreducibleComponents_of_forall_fixed X f E fun W σ hσ ↦ ?_
  exact (galoisActionOnGeometricIrreducibleComponents_apply_eq_self_iff k K X f W _).mp
    (hfix W σ fun x ↦ hσ ⟨x, le_iSup E₀ W x.2⟩)

end AlgebraicGeometry

end

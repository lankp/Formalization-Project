/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GaloisFixedComponentDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometric.GaloisInvariantClosed
public import SchemeTheory.Varieties.Geometrically.IrreducibleGaloisAction
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparableClosure

/-!
# Descent of geometric irreducible components fixed by the Galois group

Let `X` be a scheme over a field `k` with separable closure `kˢ`.  An irreducible component of the
base change of `X` to `kˢ` is fixed by the Galois group if and only if it is the inverse image of a
geometrically irreducible component of `X`.

## Main results

* `AlgebraicGeometry.mem_irreducibleComponents_of_preimage_eq`
* `AlgebraicGeometry.geometricallyIrreducible_vanishingIdeal_subschemeι_comp`
* `AlgebraicGeometry.fixed_geometricComponent_iff_exists_geometricallyIrreducible_component`

## References

* [Stacks Project, Tag 038J](https://stacks.math.columbia.edu/tag/038J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- Let `p` be a continuous surjective map of quasi-sober spaces along which generalizations lift.
A closed subset whose inverse image under `p` is an irreducible component is an irreducible
component. -/
theorem mem_irreducibleComponents_of_preimage_eq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [QuasiSober X] [QuasiSober Y] {p : Y → X} (hp : Continuous p)
    (hsurj : Function.Surjective p) (hgen : GeneralizingMap p) {S : Set Y}
    (hS : S ∈ irreducibleComponents Y) {T : Set X} (hT : IsClosed T) (hpre : p ⁻¹' T = S) :
    T ∈ irreducibleComponents X := by
  have himage : p '' S = T := hpre ▸ Set.image_preimage_eq T hsurj
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.1 (isClosed_of_mem_irreducibleComponents S hS)
  refine ⟨himage ▸ hS.1.image p hp.continuousOn, fun T' hT' hsub ↦ ?_⟩
  obtain ⟨η', hη'⟩ := QuasiSober.sober hT'.closure isClosed_closure
  have hηT : p η ∈ T := himage ▸ Set.mem_image_of_mem p hη.mem
  obtain ⟨z, hz, rfl⟩ := hgen (hη'.specializes (subset_closure (hsub hηT)))
  have hzS : z ∈ S := hS.2 isIrreducible_singleton.closure
    (hη.def ▸ hz.closure_subset) (subset_closure rfl)
  have hzT : p z ∈ T := himage ▸ Set.mem_image_of_mem p hzS
  exact subset_closure.trans
    (hη'.def ▸ closure_minimal (Set.singleton_subset_iff.mpr hzT) hT)

/-- Let `T` be a closed subset of a scheme `X` over `k` whose inverse image in the base change of
`X` to a separable closure of `k` is irreducible.  Then `T` with its reduced scheme structure is
geometrically irreducible over `k`. -/
theorem geometricallyIrreducible_vanishingIdeal_subschemeι_comp
    (k ksep : Type u) [Field k] [Field ksep] [Algebra k ksep] [IsSepClosure k ksep]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (T : TopologicalSpace.Closeds X)
    {S : Set (pullback (C := Scheme) f
      (Spec.map (CommRingCat.ofHom (algebraMap k ksep))))}
    (hS : IsIrreducible S)
    (hpre : (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))).base ⁻¹'
      (T : Set X) = S) :
    GeometricallyIrreducible ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ f) := by
  let p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal T
  have hIsupport : (I.support : Set X) = T :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal T
  let J := I.comap p
  have hJrange : Set.range J.subschemeι = S := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    simpa only [TopologicalSpace.Closeds.coe_preimage, hIsupport] using hpre
  have hJirr : IrreducibleSpace J.subscheme :=
    J.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
      (Subtype.irreducibleSpace (hJrange ▸ hS))
  let q := I.subschemeι ≫ f
  let eComap : J.subscheme ≅ pullback I.subschemeι p :=
    I.comapIso p ≪≫ pullbackSymmetry p I.subschemeι
  let e : pullback q (Spec.map (CommRingCat.ofHom (algebraMap k ksep))) ≅ J.subscheme :=
    (pullbackRightPullbackFstIso f _ I.subschemeι).symm ≪≫ eComap.symm
  exact ((geometricallyIrreducible_tfae_of_isSepClosure k I.subscheme q ksep).out 1 3).mpr
    (e.schemeIsoToHomeo.irreducibleSpace_iff.mpr hJirr)

/-- An irreducible component of the base change of `X` along a field extension is fixed by an
automorphism if and only if it is its own inverse image under the action on the points. -/
theorem galoisActionOnGeometricIrreducibleComponents_apply_eq_self_iff
    (k ksep : Type u) [Field k] [Field ksep] [Algebra k ksep]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (Tbar : (galoisActionOnGeometricIrreducibleComponents k ksep (Over.mk f)).V)
    (σ : MulOpposite (ksep ≃ₐ[k] ksep)) :
    ConcreteCategory.hom
        ((galoisActionOnGeometricIrreducibleComponents k ksep (Over.mk f)).ρ σ).asHom Tbar =
        Tbar ↔
      galoisBaseChangeMap k ksep X f σ.unop ⁻¹' Tbar.1 = Tbar.1 := by
  have hbij : Function.Bijective (galoisBaseChangeMap k ksep X f σ.unop).base :=
    (Scheme.homeoOfIso
      ((galoisActionOnBaseChange k ksep (Over.mk f)).ρAut σ).asIso).bijective
  exact Subtype.ext_iff.trans (eq_comm.trans (Set.preimage_eq_iff_eq_image hbij).symm)

/-- **Stacks Project, Tag 038J.** An irreducible component of the base change of `X` to a separable
closure of `k` is fixed by the Galois group if and only if it is the inverse image of a
geometrically irreducible component of `X`. -/
@[stacks 038J "fixed_component_descent"]
theorem fixed_geometricComponent_iff_exists_geometricallyIrreducible_component
    (k ksep : Type u) [Field k] [Field ksep] [Algebra k ksep]
    [IsSepClosure k ksep]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    (Tbar : (galoisActionOnGeometricIrreducibleComponents k ksep (Over.mk f)).V) :
    (∀ σ : MulOpposite (ksep ≃ₐ[k] ksep),
      ConcreteCategory.hom
        ((galoisActionOnGeometricIrreducibleComponents k ksep (Over.mk f)).ρ σ).asHom Tbar =
        Tbar) ↔
      ∃ T : irreducibleComponents X,
        GeometricallyIrreducible
          ((Scheme.IdealSheafData.vanishingIdeal
              ⟨(T : Set X), isClosed_of_mem_irreducibleComponents T.1 T.2⟩).subschemeι ≫ f) ∧
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))).base ⁻¹'
          (T : Set X) = Tbar.1 := by
  let p := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k ksep)))
  simp only [galoisActionOnGeometricIrreducibleComponents_apply_eq_self_iff]
  constructor
  · intro hfixed
    obtain ⟨T, hTclosed, hpre⟩ :=
      exists_closed_subset_with_preimage_eq_of_galois_invariant
        k ksep X f Tbar.1 (isClosed_of_mem_irreducibleComponents Tbar.1 Tbar.2)
        fun σ ↦ hfixed (MulOpposite.op σ)
    have hT : T ∈ irreducibleComponents X :=
      mem_irreducibleComponents_of_preimage_eq p.continuous p.surjective
        (Flat.generalizingMap p) Tbar.2 hTclosed hpre
    exact ⟨⟨T, hT⟩, geometricallyIrreducible_vanishingIdeal_subschemeι_comp k ksep f
      ⟨T, hTclosed⟩ Tbar.2.1 hpre, hpre⟩
  · rintro ⟨T, -, hpre⟩ σ
    rw [← hpre, ← Set.preimage_comp]
    exact congrArg (fun q ↦ q.base ⁻¹' T.1) (galoisBaseChangeMap_fst k ksep X f σ.unop)

end AlgebraicGeometry

end

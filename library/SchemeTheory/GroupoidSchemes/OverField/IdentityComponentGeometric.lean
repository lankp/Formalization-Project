/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/IdentityComponentGeometric.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.OverField.IdentityComponent
public import SchemeTheory.Varieties.GroupScheme.OverField.GaloisFixedComponentDescent

/-!
# Irreducible components through the identity of a group scheme

Every irreducible component of a group scheme over a field which contains the identity is
geometrically irreducible over the field.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_irreducibleComponent_of_identity`: an irreducible
  component containing the identity is geometrically irreducible.

## References

* [Stacks Project, Tag 047M](https://stacks.math.columbia.edu/tag/047M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

namespace AlgebraicGeometry

universe u

/-- The identity point of a base-changed group scheme is fixed by the Galois action on the
base change. -/
private theorem galoisActionOnBaseChange_one_left_closedPoint
    {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
    (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) :
    letI : GrpObj (Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :=
      Over.grpObjMkPullbackSnd
    let e := (η[Over.mk (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))]).left
      (IsLocalRing.closedPoint K)
    ((galoisActionOnBaseChange k K (Over.mk f)).ρ (MulOpposite.op σ)).asHom e = e := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : GrpObj (Over.mk (pullback.snd f g)) := Over.grpObjMkPullbackSnd
  let e := (η[Over.mk (pullback.snd f g)]).left
  have hsnd : e ≫ pullback.snd f g = 𝟙 _ := Over.w (η[Over.mk (pullback.snd f g)])
  have h : e ≫ pullback.map f g f g (𝟙 G) (specMapAlgAut k K σ) (𝟙 _) (by simp)
      ((Category.comp_id _).trans (specMapAlgAut_comp_structureMap k K σ).symm) =
        specMapAlgAut k K σ ≫ e := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, Category.comp_id,
        one_left_comp_pullback_fst, ← Category.assoc, specMapAlgAut_comp_structureMap]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, reassoc_of% hsnd, hsnd]
      exact (Category.comp_id _).symm
  exact (congrArg (fun q ↦ q (IsLocalRing.closedPoint K)) h).trans
    (congrArg e (tensorUnit_left_eq_closedPoint _))

/-- **Stacks Project, Tag 047M.** An irreducible component of a group scheme over a field
which contains the identity is geometrically irreducible over that field. -/
@[stacks 047M "identity_component_geometrically_irreducible",
  sga "3 VIA 2.4" "(i) geom. irred., field",
  sga "3 VIA 2.6.5" "(ii) geom. irreducible",
  sga "3 VIA 2.6.2"]
theorem geometricallyIrreducible_irreducibleComponent_of_identity
    (k : Type u) [Field k] (G : Scheme.{u}) (f : G ⟶ Spec (.of k))
    [GrpObj (Over.mk f)] (Z : irreducibleComponents G)
    (he : Set.range (η[Over.mk f]).left ⊆ Z.1) :
    GeometricallyIrreducible
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩ :
          TopologicalSpace.Closeds G)).subschemeι ≫ f) := by
  let K := SeparableClosure k
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let : GrpObj (Over.mk (pullback.snd f g)) := Over.grpObjMkPullbackSnd
  let Act := galoisActionOnGeometricIrreducibleComponents k K (Over.mk f)
  obtain ⟨C, hC, hCunique⟩ :=
    existsUnique_irreducibleComponent_containing_identity (pullback.snd f g)
  have hfixed (σ : MulOpposite (K ≃ₐ[k] K)) :
      ConcreteCategory.hom (Act.ρ σ).asHom ⟨C.1, C.2⟩ = ⟨C.1, C.2⟩ := by
    refine hCunique _ ?_
    change _ ∈ (ConcreteCategory.hom (Act.ρ σ).asHom ⟨C.1, C.2⟩).1
    exact (galoisActionOnGeometricIrreducibleComponents_ρ_apply_coe k K (Over.mk f) σ
      ⟨C.1, C.2⟩).symm.subset ⟨_, hC, galoisActionOnBaseChange_one_left_closedPoint f K σ.unop⟩
  obtain ⟨T, hT, hTC⟩ := (fixed_geometricComponent_iff_exists_geometricallyIrreducible_component
    k K G f ⟨C.1, C.2⟩).1 hfixed
  have hTe : (η[Over.mk f]).left (IsLocalRing.closedPoint k) ∈ (T : Set G) :=
    pullback_fst_one_left_closedPoint f K ▸ hTC.symm.subset hC
  obtain rfl := (existsUnique_irreducibleComponent_containing_identity f).unique hTe
    (he ⟨_, rfl⟩)
  exact hT

end AlgebraicGeometry

end

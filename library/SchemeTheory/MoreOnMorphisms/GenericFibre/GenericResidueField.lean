/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GenericResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GeometricallyIntegral.Defs
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.GenericFibre.DomainBaseDescent
public import SchemeTheory.Varieties.GeometricIrreducibleComponents.FunctionField
public import SchemeTheory.Varieties.Geometrically.Reduced

/-!
# The function field of a scheme with geometrically integral generic fibre

Let `R` be a domain with fraction field `K` and let `f : X ⟶ Spec R` be locally of finite type with
`X` integral and with generic point over the generic point `η` of `Spec R`. The residue field of `X`
at its generic point is the function field of the generic fibre. If the generic fibre is
geometrically irreducible and geometrically reduced, the function field stays a domain after base
change to an algebraic closure of `K`, and `X` has geometrically irreducible fibres over a nonempty
open subscheme of `Spec R`.

## Main results

* `AlgebraicGeometry.exists_open_geometricallyIrreducible_restrict_of_isDomain`: Tag 0559 for a
  domain and an integral source with geometrically reduced generic fibre.

## References

* [Stacks Project, Lemma 33.8.6 (Tag 054Q)](https://stacks.math.columbia.edu/tag/054Q)
* [Stacks Project, Lemma 33.6.2 (Tag 035W)](https://stacks.math.columbia.edu/tag/035W)
* [Stacks Project, Lemma 10.49.2 (Tag 05DY)](https://stacks.math.columbia.edu/tag/05DY)
* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory CommRingCat

open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- The algebra structure on a local ring of a scheme over a field coming from the stalk map of the
structure morphism is the one coming from germs of global sections. -/
theorem stalkAlgebra_eq_germ_appTop {k : Type u} [Field k] {Y : Scheme.{u}}
    (h : Y ⟶ Spec (.of k)) (y : Y) :
    ((h.stalkMap y).hom.comp (@algebraMap k ↥((Spec (.of k)).presheaf.stalk (h.base y)) _ _
        (StructureSheaf.stalkAlgebra k (h.base y)))).toAlgebra =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
        Y.presheaf.germ ⊤ y trivial).hom.toAlgebra := by
  refine congrArg RingHom.toAlgebra ?_
  have hcat : CommRingCat.ofHom (@algebraMap k ↥((Spec (.of k)).presheaf.stalk (h.base y)) _ _
        (StructureSheaf.stalkAlgebra k (h.base y))) ≫ h.stalkMap y =
      (Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫ Y.presheaf.germ ⊤ y trivial := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (h.base y) trivial) ≫ h.stalkMap y = _
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Scheme.Hom.germ_stalkMap h ⊤ y trivial))
  exact congrArg CommRingCat.Hom.hom hcat

/-- The function field of a geometrically reduced integral scheme over a field is geometrically
reduced over that field. -/
theorem geometricallyReduced_residueField_genericPoint (k : Type u) [Field k] {Y : Scheme.{u}}
    (h : Y ⟶ Spec (.of k)) [IsIntegral Y] [GeometricallyReduced h] :
    letI : Algebra k ↥(Y.residueField (genericPoint Y)) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
        Y.Γevaluation (genericPoint Y)).hom.toAlgebra
    _root_.GeometricallyReduced.{u, u, u} k ↥(Y.residueField (genericPoint Y)) := by
  let algStalk : Algebra k ↥(Y.presheaf.stalk (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
      Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom.toAlgebra
  let algRes : Algebra k ↥(Y.residueField (genericPoint Y)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫
      Y.Γevaluation (genericPoint Y)).hom.toAlgebra
  have h035 : Algebra.IsGeometricallyReduced k ↥(Y.presheaf.stalk (genericPoint Y)) := by
    have hpt := (isGeometricallyReducedAt_iff_isGeometricallyReduced_stalk h
      (genericPoint Y)).mp
      ((geometricallyReduced_iff_forall_isGeometricallyReducedAt h).mp ‹_› (genericPoint Y))
    rwa [stalkAlgebra_eq_germ_appTop h (genericPoint Y)] at hpt
  have hall : ∀ (L : Type u) [Field L] [Algebra k L],
      _root_.IsReduced (L ⊗[k] ↥(Y.presheaf.stalk (genericPoint Y))) :=
    ((Algebra.isGeometricallyReduced_tfae k (ringExpChar k)
      ↥(Y.presheaf.stalk (genericPoint Y)) (perfectClosure k (AlgebraicClosure k))
      (AlgebraicClosure k)).out 6 5).mp h035
  have := isIso_residue_genericPoint Y
  let e : ↥(Y.presheaf.stalk (genericPoint Y)) ≃ₐ[k] ↥(Y.residueField (genericPoint Y)) :=
    AlgEquiv.ofRingEquiv
      (f := (asIso (Y.residue (genericPoint Y))).commRingCatIsoToRingEquiv) fun _ ↦ rfl
  intro L _ _
  exact isReduced_of_ringEquiv
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := k) (A₁ := L)) e.symm).toRingEquiv
    (hall L)

/-- If the generic point of an irreducible scheme `X` lies in an irreducible fibre, it is the
generic point of that fibre. -/
theorem fiberι_genericPoint_fiber {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Y) {y : Y}
    [IrreducibleSpace (f.fiber y)] (hy : f (genericPoint X) = y) :
    f.fiberι y (genericPoint (f.fiber y)) = genericPoint X := by
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range (f.fiberι y) := by
    rw [f.range_fiberι y]
    exact hy
  have h := (genericPoint_specializes z).map (f.fiberι y).continuous
  rw [hz] at h
  exact (h.antisymm (genericPoint_specializes _)).eq

/-- For a point `z` of the fibre of `f` over `y` with image `x` in `X`, the map `κ(y) ⟶ κ(x) ⟶ κ(z)`
is the canonical one of the scheme `f.fiber y` over `κ(y)`. -/
theorem residueFieldMapOfEq_comp_residueFieldMapOfEq_fiberι {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    {y : Y} {z : f.fiber y} (hy : f x = y) (hz : f.fiberι y z = x) :
    f.residueFieldMapOfEq hy ≫ (f.fiberι y).residueFieldMapOfEq hz =
      (Scheme.ΓSpecIso (Y.residueField y)).inv ≫ (f.fiberToSpecResidueField y).appTop ≫
        (f.fiber y).Γevaluation z := by
  refine Spec.map_injective ((cancel_mono (Y.fromSpecResidueField y)).1 ?_)
  rw [specMap_ΓSpecIso_inv_appTop_Γevaluation, Spec.map_comp, Category.assoc,
    f.specMap_residueFieldMapOfEq_fromSpecResidueField,
    Scheme.Hom.specMap_residueFieldMapOfEq_fromSpecResidueField_assoc, Category.assoc, f.fiber_fac]

/-- Let `X` be an irreducible scheme whose generic point lies in a geometrically irreducible and
geometrically reduced fibre of `f : X ⟶ Y`, over a point `y`. The residue field of `X` at its
generic point stays a domain after base change to an algebraic closure of `κ(y)`. -/
private theorem isDomain_residueField_genericPoint_tensor {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) {y : Y} (hy : f (genericPoint X) = y)
    [hgi : GeometricallyIrreducible (f.fiberToSpecResidueField y)]
    [GeometricallyReduced (f.fiberToSpecResidueField y)] :
    letI := residueFieldAlgebraOfEq f hy
    IsDomain (X.residueField (genericPoint X) ⊗[Y.residueField y]
      AlgebraicClosure (Y.residueField y)) := by
  have : IrreducibleSpace (f.fiber y) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := f.fiberToSpecResidueField y)
  have : IsReduced (f.fiber y) := self_of_isIntegral_of_geometrically
    (GeometricallyReduced.geometrically_isReduced (f := f.fiberToSpecResidueField y))
  have : IsIntegral (f.fiber y) := isIntegral_of_irreducibleSpace_of_isReduced _
  let K := Y.residueField y
  let F := (f.fiber y).residueField (genericPoint (f.fiber y))
  let : Algebra K F := ((Scheme.ΓSpecIso K).inv ≫ (f.fiberToSpecResidueField y).appTop ≫
    (f.fiber y).Γevaluation (genericPoint (f.fiber y))).hom.toAlgebra
  have hirr : _root_.GeometricallyIrreducible.{u, u, u} K F :=
    (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum_tensorProduct _ _).1
      (((geometricallyIrreducible_tfae_functionField K (f.fiber y) (f.fiberToSpecResidueField y)
        _ (genericPoint_spec _)).out 1 2).1 hgi)
  have := (geometricallyIntegral_iff_irreducible_and_reduced K F).2
    ⟨hirr, geometricallyReduced_residueField_genericPoint K (f.fiberToSpecResidueField y)⟩
    (AlgebraicClosure K)
  have hξ := fiberι_genericPoint_fiber f hy
  have : IsIso ((f.fiberι y).residueFieldMap (genericPoint (f.fiber y))) :=
    isIso_residueFieldMap_of_isPreimmersion _ _
  let := residueFieldAlgebraOfEq f hy
  let e : X.residueField (genericPoint X) ≃ₐ[K] F := .ofRingEquiv
    (f := (asIso ((f.fiberι y).residueFieldMapOfEq hξ)).commRingCatIsoToRingEquiv) fun r ↦
      congrArg (fun φ : Y.residueField y ⟶ _ ↦ φ.hom r)
        (residueFieldMapOfEq_comp_residueFieldMapOfEq_fiberι f hy hξ)
  exact MulEquiv.isDomain _
    (Algebra.TensorProduct.congr e (.refl (R := K) (A₁ := AlgebraicClosure K))).toMulEquiv

/-- An integral scheme of finite type over the spectrum of a domain whose generic fibre is
geometrically irreducible and geometrically reduced has geometrically irreducible fibres over a
nonempty open subscheme. -/
theorem exists_open_geometricallyIrreducible_restrict_of_isDomain (R : CommRingCat.{u}) [IsDomain R]
    {X : Scheme.{u}} (f : X ⟶ Spec R) [IsIntegral X] [LocallyOfFiniteType f] [QuasiCompact f]
    (hgi : GeometricallyIrreducible (f.fiberToSpecResidueField (genericPoint (Spec R))))
    (hgr : GeometricallyReduced (f.fiberToSpecResidueField (genericPoint (Spec R)))) :
    ∃ V : (Spec R).Opens, Nonempty V ∧ GeometricallyIrreducible (f ∣_ V) := by
  have hgen : f (genericPoint X) = genericPoint (Spec R) :=
    map_genericPoint_of_geometricallyIrreducible_fiber f
      (by simpa using genericPoint_spec (Spec R)) hgi
  exact exists_open_geometricallyIrreducible_of_isDomain_tensor R f hgen hgi
    (isDomain_residueField_genericPoint_tensor f hgen)

end AlgebraicGeometry

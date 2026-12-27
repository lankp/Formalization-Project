/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Homology.DerivedCategory.SupportHomVanishing
public import StacksFrontier.Homology.DerivedCategory.MapDerivedCategoryIsZero
public import StacksFrontier.Homology.Tor.DerivedChangeOfRingsAdjunction

/-!
# Vanishing of the two adjoints of restriction of scalars along a surjection

Let `φ : R → A` be a surjective homomorphism of commutative rings, with `R` Noetherian, and let `L`
and `G` be the left and the right adjoint of restriction of scalars `D(A) ⥤ D(R)`, that is
`- ⊗ A` and `RHom_R(A, -)`.  Then `L F = 0` if and only if `G F = 0`, for every `F ∈ D(R)`: the
support of `A` in `Spec R` is closed.

## Main results

* `DerivedCategory.isZero_residueFieldObj_tensorObj_algebraObj_iff`: the support of `A`.
* `DerivedCategory.isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj`: the vanishing.

## References

* [ILN15] S. B. Iyengar, J. Lipman, A. Neeman, *Relation between two twisted inverse image
  pseudofunctors in duality theory*, Compos. Math. 151 (2015), Appendix A.

## Tags

derived category, restriction of scalars, support, derived Hom
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated MonoidalCategory StacksDraft.DerivedCategoryHomology
open scoped DerivedCategory.DerivedTensor

namespace DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A)

attribute [local instance] HasDerivedCategory.standard

/-- Restriction of scalars along `φ`, on derived categories.  An abbreviation, so that the shift and
the exactness of the functor induced on derived categories apply. -/
noncomputable abbrev restrictScalarsFunctor :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory

/-- The ring `A`, in degree zero, as an object of `D(R)`. -/
noncomputable def algebraObj : DerivedCategory (ModuleCat.{u} R) :=
  (singleFunctor (ModuleCat.{u} R) 0).obj
    ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A))

/-- The object `algebraObj φ` is the ring `A`, seen as an `R`-module along `φ`, placed in degree
zero. -/
theorem algebraObj_eq : algebraObj φ = (singleFunctor (ModuleCat.{u} R) 0).obj
    ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) :=
  rfl

variable {φ}

/-- **The projection formula for the ring** (Stacks 06Y6): if `L` is left adjoint to restriction of
scalars, then `L E`, as an object of `D(R)`, is `A ⊗ E`. -/
theorem nonempty_restrictScalars_leftAdjoint_iso
    {L : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (adj : L ⊣ restrictScalarsFunctor φ) (E : DerivedCategory (ModuleCat.{u} R)) :
    Nonempty ((restrictScalarsFunctor φ).obj (L.obj E) ≅ algebraObj φ ⊗ E) := by
  obtain ⟨P, f, hP, hf⟩ := CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso R
    (Q.objPreimage E)
  let e : Q.obj P ≅ E := asIso (Q.map f) ≪≫ Q.objObjPreimageIso E
  let T := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} φ
  have := T.comparison_isIso_of_kFlat P hP
  let adjT : T.functor ⊣ restrictScalarsFunctor φ :=
    @CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{u, u, u} R A _ _ φ
      _ _ T.functor T.comparison T.isLeftDerived
  let W := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let e₁ : L.obj E ≅ Q.obj (W ⊗ (CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P) :=
    (adj.leftAdjointUniq adjT).app E ≪≫ T.functor.mapIso e.symm ≪≫ asIso (T.comparison.app P) ≪≫
      Q.mapIso (λ_ ((CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P)).symm
  let e₂ : Q.obj (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj W) ≅ algebraObj φ :=
    ((ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app W).symm ≪≫
      ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).app _
  exact ⟨(restrictScalarsFunctor φ).mapIso e₁ ≪≫
    DerivedTensor.restrictScalarsTensorIso φ W P hP ≪≫ (e₂ ⊗ᵢ e)⟩

/-- If `A ⊗ E = 0` in `D(R)`, then `W ⊗ E = 0` for every complex `W` of `A`-modules. -/
theorem isZero_restrictScalars_obj_tensorObj (W : CochainComplex (ModuleCat.{u} A) ℤ)
    {E : DerivedCategory (ModuleCat.{u} R)} (h : IsZero (algebraObj φ ⊗ E)) :
    IsZero ((restrictScalarsFunctor φ).obj (Q.obj W) ⊗ E) := by
  obtain ⟨P, f, hP, hf⟩ := CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso R
    (Q.objPreimage E)
  let e : Q.obj P ≅ E := asIso (Q.map f) ≪≫ Q.objObjPreimageIso E
  let P' := (CochainComplex.extendScalarsLarge.{u, u, u} φ).obj P
  let A₀ := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let i (V : CochainComplex (ModuleCat.{u} A) ℤ) := DerivedTensor.restrictScalarsTensorIso φ V P hP
  let j (V : CochainComplex (ModuleCat.{u} A) ℤ) :=
    (ModuleCat.restrictScalars φ).mapDerivedCategoryFactors.app V
  let e₂ : Q.obj (((ModuleCat.restrictScalars φ).mapHomologicalComplex _).obj A₀) ≅ algebraObj φ :=
    (j A₀).symm ≪≫ ((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).app _
  have h₁ : IsZero (Q.obj P') := isZero_of_isZero_mapDerivedCategory_obj
    (ModuleCat.restrictScalars φ) (h.of_iso
      ((restrictScalarsFunctor φ).mapIso (Q.mapIso (λ_ P').symm) ≪≫ i A₀ ≪≫ (e₂ ⊗ᵢ e)))
  have h₂ : IsZero (Q.obj (W ⊗ P')) :=
    ((tensorLeft (Q.obj W)).map_isZero h₁).of_iso (DerivedTensor.tensorObjIsoOfKFlat W P'
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u} φ P hP)).symm
  exact ((restrictScalarsFunctor φ).map_isZero h₂).of_iso ((j W ⊗ᵢ e.symm) ≪≫ (i W).symm)

/-- The support of the ring `A`: for a surjection `φ : R → A`, `κ(p) ⊗ A = 0` if and only if `p`
does not contain the kernel of `φ`. -/
theorem isZero_residueFieldObj_tensorObj_algebraObj_iff [IsNoetherianRing R]
    (hφ : Function.Surjective φ) (p : PrimeSpectrum R) :
    IsZero (residueFieldObj p ⊗ algebraObj φ) ↔ ¬ RingHom.ker φ ≤ p.asIdeal := by
  refine ⟨fun h hp ↦ not_isZero_residueFieldObj_tensorObj_self p ?_, fun h ↦ ?_⟩
  · let k := p.asIdeal.ResidueField
    let ψ : A →+* k := RingHom.liftOfSurjective φ hφ
      ⟨algebraMap R _, fun r hr ↦ Ideal.algebraMap_residueField_eq_zero.2 (hp hr)⟩
    have hψ (r : R) : ψ (φ r) = algebraMap R _ r := RingHom.liftOfRightInverse_comp_apply φ _ _ _ r
    let V := (ModuleCat.restrictScalars ψ).obj (ModuleCat.of k k)
    let l : (ModuleCat.restrictScalars φ).obj V ≃ₗ[R] k :=
      { AddEquiv.refl k with
        map_smul' := fun r x ↦ (congrArg (· * (show k from x)) (hψ r)).trans
          (Algebra.smul_def r _).symm }
    exact (isZero_restrictScalars_obj_tensorObj
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj V)
        (h.of_iso (β_ _ _))).of_iso (whiskerRightIso
          (((ModuleCat.restrictScalars φ).mapDerivedCategorySingleFunctor 0).app V ≪≫
            (singleFunctor _ 0).mapIso l.toModuleIso).symm _)
  · obtain ⟨s, hs, hsp⟩ := IsConcreteLE.not_le_iff_exists.1 h
    refine MonoidalLinear.isZero_tensorObj_of_smul_id_right_eq_zero s
      (isIso_smul_id_residueFieldObj hsp) ?_
    have h₀ : s • 𝟙 ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) = 0 := by
      ext x
      exact (congrArg (· * (show A from x)) hs).trans (zero_mul _)
    rw [algebraObj_eq, ← (singleFunctor (ModuleCat.{u} R) 0).map_id, ← Functor.map_smul, h₀,
      Functor.map_zero]

/-- **The two adjoints of restriction of scalars along a surjection** `φ : R → A`, with `R`
Noetherian, vanish at the same objects of `D(R)`: `A ⊗ F = 0` if and only if `RHom_R(A, F) = 0`. -/
theorem isZero_leftAdjoint_obj_iff_isZero_rightAdjoint_obj [IsNoetherianRing R]
    (hφ : Function.Surjective φ)
    {L G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (adj : L ⊣ restrictScalarsFunctor φ) (adj' : restrictScalarsFunctor φ ⊣ G)
    (F : DerivedCategory (ModuleCat.{u} R)) : IsZero (L.obj F) ↔ IsZero (G.obj F) := by
  have hE : StableUnderSpecialization
      {p : PrimeSpectrum R | ¬ IsZero (residueFieldObj p ⊗ algebraObj φ)} := fun p q hpq hp ↦ by
    simp only [Set.mem_ofPred_eq, isZero_residueFieldObj_tensorObj_algebraObj_iff hφ, not_not]
      at hp ⊢
    exact hp.trans ((PrimeSpectrum.le_iff_specializes _ _).2 hpq)
  have h₁ : IsZero (L.obj F) ↔ IsZero (algebraObj φ ⊗ F) := by
    obtain ⟨e⟩ := nonempty_restrictScalars_leftAdjoint_iso adj F
    exact ⟨fun h ↦ ((restrictScalarsFunctor φ).map_isZero h).of_iso e.symm, fun h ↦
      isZero_of_isZero_mapDerivedCategory_obj (ModuleCat.restrictScalars φ) (h.of_iso e)⟩
  rw [h₁, isZero_tensorObj_iff_derivedHomKernel hE]
  refine ⟨fun h ↦ isZero_of_isZero_mapDerivedCategory_obj (ModuleCat.restrictScalars φ)
    ((IsZero.iff_id_eq_zero _).2 ?_), fun h C x ↦ ?_⟩
  · let X := (restrictScalarsFunctor φ).obj (G.obj F)
    refine (adj.homEquiv X (G.obj F)).symm.injective
      ((adj'.homEquiv (L.obj X) F).symm.injective ?_)
    obtain ⟨e⟩ := nonempty_restrictScalars_leftAdjoint_iso adj X
    have h' := prop_tensorObj (derivedHomKernel F) h X
    have h₀ (x : (restrictScalarsFunctor φ).obj (L.obj X) ⟶ F) : x = 0 := by
      rw [← cancel_epi e.inv, ← cancel_epi (λ_ _).hom, comp_zero, comp_zero]
      exact h' _ _
    exact (h₀ _).trans (h₀ _).symm
  · obtain ⟨e⟩ := nonempty_restrictScalars_leftAdjoint_iso adj C
    rw [← cancel_epi (e ≪≫ β_ _ _).hom, comp_zero]
    exact (adj'.homEquiv _ _).injective (h.eq_of_tgt _ _)

end DerivedCategory

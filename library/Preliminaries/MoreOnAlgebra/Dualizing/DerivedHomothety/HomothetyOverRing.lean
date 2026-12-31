/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomothety/HomothetyOverRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.Homothety

/-!
# The homothety of a dualizing complex and restriction of scalars

Let `ω` be a dualizing complex over a Noetherian ring `A`. The homothety `A ⟶ RHom_A(ω, ω)` is an
isomorphism for the derived Hom of `A`-modules in any larger universe. This derived Hom is defined
over `ULift A`, so the dualizing complex is restricted along the isomorphism `ULift A ≃ A`.

## Main definitions

* `Dualizing.endomorphismComplexRestrictScalarsMap`: the map of endomorphism complexes given by the
  restriction of scalars.
* `Dualizing.liftedRingIsoHom`: a ring isomorphism as an isomorphism of the groups in degree zero.

## Main results

* `Dualizing.homothety_restrictScalars`: the restriction of scalars commutes with the homotheties.
* `Dualizing.isIso_derivedHomothety_overRing_of_isDualizingComplex`: the statement above.

## References

* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe w x u v

namespace Dualizing

section RestrictScalars

variable {R : Type w} {S : Type x} [CommRing R] [CommRing S] (e : S ≃+* R)

/-- The map from the endomorphism complex of `I` to that of its restriction of scalars along `e`. -/
def endomorphismComplexRestrictScalarsMap (I : CochainComplex (ModuleCat.{max w x} R) ℤ) :
    liftedEndomorphismComplex I ⟶
      liftedEndomorphismComplex
        (((ModuleCat.restrictScalars.{max w x} e.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I) := by
  refine { f := ?_, comm' := ?_ }
  · intro n
    exact AddCommGrpCat.ofHom
      { toFun := fun z ↦
          ULift.up (z.down.map (ModuleCat.restrictScalars.{max w x} e.toRingHom))
        map_zero' := ULift.ext (CochainComplex.HomComplex.Cochain.map_zero I I n
          (ModuleCat.restrictScalars.{max w x} e.toRingHom))
        map_add' := fun z z' ↦ ULift.ext (CochainComplex.HomComplex.Cochain.map_add
          z.down z'.down (ModuleCat.restrictScalars.{max w x} e.toRingHom)) }
  · intro n m _
    ext z
    exact ULift.ext (CochainComplex.HomComplex.δ_map n m z.down
      (ModuleCat.restrictScalars.{max w x} e.toRingHom))

/-- For a ring isomorphism the map `Dualizing.endomorphismComplexRestrictScalarsMap` is an
isomorphism. -/
instance isIso_endomorphismComplexRestrictScalarsMap
    (I : CochainComplex (ModuleCat.{max w x} R) ℤ) :
    IsIso (endomorphismComplexRestrictScalarsMap e I) := by
  have : (ModuleCat.restrictScalars.{max w x} e.toRingHom).IsEquivalence :=
    ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  have h (n : ℤ) : IsIso ((endomorphismComplexRestrictScalarsMap e I).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr <|
      (Equiv.ulift.symm.bijective.comp
        (cochainAddEquivOfFullyFaithful
          (ModuleCat.restrictScalars.{max w x} e.toRingHom) I I n).bijective).comp
        Equiv.ulift.bijective
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The map of additive groups given by the inverse of a ring isomorphism. -/
def liftedRingIsoHom :
    AddCommGrpCat.of (ULift.{max w x} R) ⟶ AddCommGrpCat.of (ULift.{max w x} S) :=
  AddCommGrpCat.ofHom
    { toFun := fun a ↦ ULift.up (e.symm a.down)
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }

/-- The map `Dualizing.liftedRingIsoHom` is an isomorphism. -/
instance isIso_liftedRingIsoHom : IsIso (liftedRingIsoHom e) := by
  apply (ConcreteCategory.isIso_iff_bijective (liftedRingIsoHom e)).mpr
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ⟨ULift.up (e b.down), ?_⟩⟩
  · exact ULift.ext (e.symm.injective (congrArg ULift.down hab))
  · exact ULift.ext (e.symm_apply_apply b.down)

/-- The restriction of scalars along a ring isomorphism takes the homothety of `I` to that of the
restriction of `I`. -/
theorem homothety_restrictScalars (I : CochainComplex (ModuleCat.{max w x} R) ℤ) :
    homothety I ≫ endomorphismComplexRestrictScalarsMap e I =
      ((CochainComplex.singleFunctor AddCommGrpCat 0).map (liftedRingIsoHom e)) ≫
        homothety
          (((ModuleCat.restrictScalars.{max w x} e.toRingHom).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj I) := by
  apply HomologicalComplex.from_single_hom_ext
  ext a
  apply ULift.ext
  apply CochainComplex.HomComplex.Cochain.ext₀
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  simp only [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply]
  rw [homothety_f_zero_apply_source I a, homothety_f_zero_apply_source _]
  change (((a.down • CochainComplex.HomComplex.Cochain.ofHom (𝟙 I)).map
      (ModuleCat.restrictScalars.{max w x} e.toRingHom)).v n n (add_zero n)).hom y =
    (((e.symm a.down) • CochainComplex.HomComplex.Cochain.ofHom
      (𝟙 (((ModuleCat.restrictScalars.{max w x} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I))).v n n (add_zero n)).hom y
  rw [CochainComplex.HomComplex.Cochain.map_v, CochainComplex.HomComplex.Cochain.smul_v,
    CochainComplex.HomComplex.Cochain.smul_v, CochainComplex.HomComplex.Cochain.ofHom_v,
    CochainComplex.HomComplex.Cochain.ofHom_v]
  let yR : I.X n := y
  change a.down • yR = e (e.symm a.down) • yR
  rw [e.apply_symm_apply]

/-- If the homothety of `I` is a quasi-isomorphism, then so is that of the restriction of `I` along
a ring isomorphism. -/
theorem quasiIso_homothety_restrictScalars (I : CochainComplex (ModuleCat.{max w x} R) ℤ)
    (hI : QuasiIso (homothety I)) :
    QuasiIso (homothety
      (((ModuleCat.restrictScalars.{max w x} e.toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I)) := by
  have hcomp : QuasiIso (homothety I ≫ endomorphismComplexRestrictScalarsMap e I) :=
    inferInstance
  rw [homothety_restrictScalars e I] at hcomp
  exact quasiIso_of_comp_left
    ((CochainComplex.singleFunctor AddCommGrpCat 0).map (liftedRingIsoHom e)) _

end RestrictScalars

section Transport

/-- Let `ω` be a dualizing complex over `R` and `e : S ≃+* R`. The derived homothety of the
restriction of `ω` to `S` is an isomorphism. -/
theorem isIso_derivedHomothety_of_restrictScalars_isDualizingComplex
    {R : Type w} {S : Type (max w x)} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (e : S ≃+* R) (d : DCAG.DerivedHom.DerivedHomData S)
    (ω : DerivedCategory (ModuleCat.{max w x} R)) (hω : IsDualizingComplex ω) :
    IsIso (derivedHomothety d.toDerivedHomAdjunction
      (DerivedCategory.Q.obj (𝟙_ (DCAG.DerivedHom.Model.Complex S))) d.tensorUnitLeft
      ((ModuleCat.restrictScalars.{max w x} e.toRingHom).mapDerivedCategory.obj ω)) := by
  let Φ : ModuleCat.{max w x} R ⥤ ModuleCat.{max w x} S :=
    ModuleCat.restrictScalars.{max w x} e.toRingHom
  have hΦ : Φ.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  obtain ⟨a, b, I, hge, hle, hinj, ⟨eI⟩⟩ := hω.finiteInjectiveDimension
  have : I.IsStrictlyGE a := hge
  have : ∀ i : ℤ, Injective (I.X i) := hinj
  have hJge : CochainComplex.IsStrictlyGE
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) a :=
    (CochainComplex.isStrictlyGE_iff _ a).mpr fun i hi ↦
      Φ.map_isZero ((CochainComplex.isStrictlyGE_iff I a).mp hge i hi)
  have hJinj (i : ℤ) :
      Injective (((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).X i) :=
    Φ.injective_obj_of_injective (hinj i)
  exact isIso_derivedHomothety_of_injectiveRepresentative d _
    ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) a
    ((Φ.mapDerivedCategoryFactors.app I).symm ≪≫ (Φ.mapDerivedCategory.mapIso eI).symm)
    (quasiIso_homothety_restrictScalars e I
      (hω.homothetyQuasiIso I ⟨eI.symm⟩ hinj ⟨a, b, hge, hle⟩))

end Transport

section OverRing

variable (A : Type u) [CommRing A] [IsNoetherianRing A]

/-- For a dualizing complex `ω` over `A` the derived homothety `A ⟶ RHom_A(ω, ω)` is an isomorphism.
-/
theorem isIso_derivedHomothety_overRing_of_isDualizingComplex
    (ω : DerivedCategory (ModuleCat.{max u v} A)) (hω : IsDualizingComplex ω) :
    IsIso (derivedHomothety (derivedHomAdjunctionOverRing A) (derivedTensorUnit A)
      (derivedTensorUnitLeft A) ω) :=
  isIso_derivedHomothety_overRing A ω
    (isIso_derivedHomothety_of_restrictScalars_isDualizingComplex
      (ULift.ringEquiv : ULift.{v} A ≃+* A) _ ω hω)

end OverRing

end Dualizing

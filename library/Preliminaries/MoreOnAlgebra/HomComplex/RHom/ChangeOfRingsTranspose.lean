/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsModelIsoMonoidal.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsModelIsoMonoidalInverse.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsModelIsoRestrictedEvaluation.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsTensorHomTranspose.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsTensorSide.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsTransposeLocalization.lean
StacksFrontier/Homology/HomComplex/RHom/ChangeOfRingsTransposePin.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorFactored.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorHom.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorMate.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorResidue.lean
StacksFrontier/Homology/HomComplex/RHom/RestrictScalarsLaxTensorTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensor

/-!
# The transpose of the change of rings for the Hom complex

The transpose of `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, I)` under the adjunction of tensor product and Hom
complex, for complexes and in the derived category.

## Main results

* `DCAG.DerivedHom.BaseChangeIso.uncurry_homComplexChangeOfRingsMap_eq`: the transpose is the
  evaluation on the elements `1 ⊗ x`.
* `DCAG.DerivedHom.BaseChangeIso.Q_map_homComplexChangeOfRingsMap_eq`: the map in the derived
  category, by its transpose.
* `DCAG.DerivedHom.BaseChangeIso.derivedHomChangeOfRingsModelIso_inv_eq_changeOfRingsMap`: the
  inverse of the change of rings for derived Hom, by the transpose.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex HomologicalComplex TensorProduct ChangeOfRings
  DCAG.HomComplex.MonoidalClosed CochainComplex.ExtendScalars HomComplex

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom.BaseChangeIso

open DerivedInternalHom.Model BaseChange DerivedExtensionScalars

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The transpose of `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, I)` is the evaluation of `Hom_A(A ⊗ K, J)` on
the elements `1 ⊗ x`, followed by `q`. -/
theorem uncurry_homComplexChangeOfRingsMap_eq (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) :
    uncurry (homComplexChangeOfRingsMap f K J I q) =
      (𝟙 _ ⊗ₘ (extendRestrictScalarsComplexAdj f).unit.app K) ≫
        restrictScalarsLaxTensor f (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J)
          ((extendScalarsLarge.{u, u, u} f).obj K) ≫
            (restrictScalarsLarge.{u, u, u} f).map (evaluation _ J) ≫ q := by
  refine tensor_hom_ext fun p s n hn z x ↦ ?_
  let Z := HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J
  let F := (extendScalarsLarge.{u, u, u} f).obj K
  let c := homComplexChangeOfRingsMap f K J I q
  let w : Cochain F J p := z
  refine (tensorHomEquiv_apply c p s n hn z x).trans ?_
  refine congr($(homComplexChangeOfRingsMap_f_apply f K J I q p w s n (by lia)) x).trans ?_
  refine congrArg (q.f n) (Eq.symm ?_ : ((w.v s n (by lia)) ((1 : A) ⊗ₜ[R,f] x) : J.X n) = _)
  refine (congrArg (fun y ↦ (evaluation F J).f n ((restrictScalarsLaxTensor f Z F).f n y))
    (tensorHom_f_ιTensorObj (𝟙 _) ((extendRestrictScalarsComplexAdj f).unit.app K) hn z x)).trans ?_
  refine (congrArg ((evaluation F J).f n)
    (restrictScalarsLaxTensor_f_ιTensorObj f Z F hn _ _)).trans ?_
  exact evaluation_apply hn w ((1 : A) ⊗ₜ[R,f] x)

/-- The transpose of a map to `Hom_A(A ⊗ P, J)|_R`, followed by the change of rings. -/
theorem uncurry_unit_comp (K P : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I)
    (t : (extendScalarsLarge.{u, u, u} f).obj K ⟶
      HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J) :
    uncurry ((extendRestrictScalarsComplexAdj f).unit.app K ≫
        (restrictScalarsLarge.{u, u, u} f).map t ≫ homComplexChangeOfRingsMap f P J I q) =
      (extendRestrictScalarsComplexAdj f).unit.app (K ⊗ P) ≫
        (restrictScalarsLarge.{u, u, u} f).map
          ((extendScalarsMonoidalIso f K P).inv ≫ uncurry t) ≫ q := by
  refine tensor_hom_ext fun p s n hn x y ↦ ?_
  let F := (extendScalarsLarge.{u, u, u} f).obj P
  let c := homComplexChangeOfRingsMap f P J I q
  let x' : ((extendScalarsLarge.{u, u, u} f).obj K).X p := (1 : A) ⊗ₜ[R,f] x
  let w : Cochain F J p := t.f p x'
  refine (tensorHomEquiv_apply _ p s n hn x y).trans ?_
  refine congr($(homComplexChangeOfRingsMap_f_apply f P J I q p w s n (by lia)) y).trans ?_
  refine congrArg (q.f n) (Eq.symm ?_ : ((w.v s n (by lia)) ((1 : A) ⊗ₜ[R,f] y) : J.X n) = _)
  refine (congrArg ((uncurry t).f n)
    (extendScalarsMonoidalIso_inv_f_one_tmul f K P hn x y)).trans ?_
  exact tensorHomEquiv_apply t p s n hn x' ((1 : A) ⊗ₜ[R,f] y)

/-- The transpose of the counit of `Hom_A(A ⊗ K, J)`, followed by `q`. -/
theorem homEquiv_monoidalIso_inv_uncurry_counit_comp (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) {I : CochainComplex (ModuleCat.{u} R) ℤ}
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) :
    let Z := HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J
    (extendRestrictScalarsComplexAdj f).homEquiv
          ((restrictScalarsLarge.{u, u, u} f).obj Z ⊗ K) J
          ((extendScalarsMonoidalIso f ((restrictScalarsLarge.{u, u, u} f).obj Z) K).inv ≫
            uncurry ((extendRestrictScalarsComplexAdj f).counit.app Z)) ≫ q =
      (𝟙 ((restrictScalarsLarge.{u, u, u} f).obj Z) ⊗ₘ
          (extendRestrictScalarsComplexAdj f).unit.app K) ≫
        restrictScalarsLaxTensor f Z ((extendScalarsLarge.{u, u, u} f).obj K) ≫
          (restrictScalarsLarge.{u, u, u} f).map (evaluation _ J) ≫ q := by
  intro Z
  let adj := extendRestrictScalarsComplexAdj f
  refine Eq.trans ?_ (uncurry_homComplexChangeOfRingsMap_eq f K J I q)
  have h := uncurry_unit_comp f ((restrictScalarsLarge.{u, u, u} f).obj Z) K J I q
    (adj.counit.app Z)
  refine (congrArg (· ≫ q) (adj.homEquiv_unit _ _ _)).trans <| (Category.assoc _ _ _).trans <|
    h.symm.trans (congrArg uncurry ((Category.assoc _ _ _).symm.trans ?_))
  exact (congrArg (· ≫ homComplexChangeOfRingsMap f K J I q)
    (adj.right_triangle_components Z)).trans (Category.id_comp _)

/-- A map to `Hom_A(A ⊗ P, J)|_R` is the transpose of a map `t`, and its transpose after the change
of rings is given by the transpose of `t`. -/
theorem exists_uncurry_unit_value (K P : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I)
    (w : K ⟶ (restrictScalarsLarge.{u, u, u} f).obj
      (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J)) :
    ∃ t : (extendScalarsLarge.{u, u, u} f).obj K ⟶
        HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J,
      w = (extendRestrictScalarsComplexAdj f).unit.app K ≫
          (restrictScalarsLarge.{u, u, u} f).map t ∧
        uncurry (w ≫ homComplexChangeOfRingsMap f P J I q) =
          (extendRestrictScalarsComplexAdj f).unit.app (K ⊗ P) ≫
            (restrictScalarsLarge.{u, u, u} f).map
              ((extendScalarsMonoidalIso f K P).inv ≫ uncurry t) ≫ q := by
  obtain ⟨t, rfl⟩ := ((extendRestrictScalarsComplexAdj f).homEquiv _ _).surjective w
  rw [Adjunction.homEquiv_unit]
  exact ⟨t, rfl, (congrArg uncurry (Category.assoc _ _ _)).trans (uncurry_unit_comp f K P J I q t)⟩

/-- The change of rings in the derived category, given by its transpose. -/
theorem Q_map_homComplexChangeOfRingsMap_eq (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (I : CochainComplex (ModuleCat.{u} R) ℤ)
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) (hK : K.KFlat) [I.IsKInjective] :
    let Z := HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J
    let P := (restrictScalarsLarge.{u, u, u} f).obj Z
    DerivedCategory.Q.map (homComplexChangeOfRingsMap f K J I q) =
      (homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I)).symm
          (((adjunction R).tensorIso P K hK).hom ≫ DerivedCategory.Q.map
            ((extendRestrictScalarsComplexAdj f).homEquiv (P ⊗ K) J
              ((extendScalarsMonoidalIso f P K).inv ≫
                uncurry ((extendRestrictScalarsComplexAdj f).counit.app Z)) ≫ q)) ≫
        ((adjunction R).homIso K I).hom := by
  intro Z P
  rw [homEquiv_monoidalIso_inv_uncurry_counit_comp, ← uncurry_homComplexChangeOfRingsMap_eq]
  exact (homEquiv_symm_tensorIso_uncurry_comp_homIso _ K I hK _).symm

/-- The inverse of the change-of-rings isomorphism on models, given by the transpose of the change
of rings for complexes. -/
theorem derivedHomChangeOfRingsModelIso_inv_eq_changeOfRingsMap
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge.{u, u, u} f ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{u} R) (.up ℤ))]
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] [I.IsKInjective]
    (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I) [QuasiIso q] (hK : K.KFlat) :
    haveI : IsIso (α.app K) :=
      DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α K hK
    let Z := HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J
    let P := (restrictScalarsLarge.{u, u, u} f).obj Z
    (derivedHomChangeOfRingsModelIso f F α K J I q hK).inv =
      (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.map
          (homModelIso ((extendScalarsLarge.{u, u, u} f).obj K) J (asIso (α.app K))
            (Iso.refl _)).hom ≫
        ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.app Z).hom ≫
          ((homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj K)
              (DerivedCategory.Q.obj I)).symm (((adjunction R).tensorIso P K hK).hom ≫
                DerivedCategory.Q.map (uncurry (homComplexChangeOfRingsMap f K J I q)))) ≫
            ((adjunction R).homIso K I).hom ≫
              (homModelIso K I (Iso.refl _)
                ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.app J ≪≫
                  @asIso _ _ _ _ (DerivedCategory.Q.map q)
                    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 inferInstance))).inv := by
  intro Z P
  refine Eq.trans ?_ (congrArg (fun g ↦ _ ≫ _ ≫ g)
    (homEquiv_symm_tensorIso_uncurry_comp_homIso_assoc P K I hK _ _).symm)
  simp only [derivedHomChangeOfRingsModelIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  exact Category.assoc _ _ _

/-- The transpose of a map `t` out of `A ⊗ X`, computed by the map `w` out of `X`. -/
theorem Q_map_uncurry_eq_of_unit_comp
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
    (α : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{u} R) (.up ℤ))]
    (X K₀ : CochainComplex (ModuleCat.{u} R) ℤ) (hK₀ : K₀.KFlat)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] [IsIso (α.app X)]
    (t : (extendScalarsLarge.{u, u, u} f).obj X ⟶
      HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K₀) J)
    (w : X ⟶ (restrictScalarsLarge.{u, u, u} f).obj
      (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K₀) J))
    (hw : w = (extendRestrictScalarsComplexAdj f).unit.app X ≫
      (restrictScalarsLarge.{u, u, u} f).map t) :
    DerivedCategory.Q.map (uncurry t) =
      ((adjunction A).tensorIso _ _
          (KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u} f K₀ hK₀)).inv ≫
        DerivedInternalHom.Model.homEquiv _ _ (DerivedCategory.Q.obj J)
          ((inv (α.app X) ≫ ((derivedExtensionScalarsAdjunction.{u, u, u} f F α).homEquiv _ _).symm
              (DerivedCategory.Q.map w ≫
                (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors.inv.app _)) ≫
            ((adjunction A).homIso ((extendScalarsLarge.{u, u, u} f).obj K₀) J).inv) := by
  have h := derivedExtensionScalarsAdjunction_homEquiv_Q_map.{u, u, u} f F α X _ t
  have h' := ((derivedExtensionScalarsAdjunction.{u, u, u} f F α).homEquiv _ _).symm_apply_eq.2
    ((congrArg (DerivedCategory.Q.map · ≫ _)
      (hw.trans ((extendRestrictScalarsComplexAdj f).homEquiv_unit _ _ _).symm)).trans h.symm)
  refine ((Iso.eq_inv_comp _).2 (homEquiv_map_uncurry _ _ J _ t).symm).trans
    (congrArg (fun g ↦ _ ≫ DerivedInternalHom.Model.homEquiv _ _ _ (g ≫ _)) ?_)
  exact ((IsIso.inv_comp_eq _).2 h').symm

/-- The transpose of `a` followed by the change of rings, for `a` given by a map `w` of
complexes. -/
theorem tensor_map_comp_homEquiv_comp_eq_of_uncurry
    (XK XL MM : DerivedCategory (ModuleCat.{u} R))
    (K P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) (I : CochainComplex (ModuleCat.{u} R) ℤ)
    [I.IsKInjective] (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I)
    (w : K ⟶ (restrictScalarsLarge.{u, u, u} f).obj
      (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J))
    (eK : XK ≅ DerivedCategory.Q.obj K) (lam : XL ⟶ DerivedCategory.Q.obj P)
    (a : XK ⟶ DerivedCategory.Q.obj ((restrictScalarsLarge.{u, u, u} f).obj
      (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J)))
    (c : (tensor R).obj
        (DerivedCategory.Q.obj ((restrictScalarsLarge.{u, u, u} f).obj
          (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj P) J)), DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj I)
    (rho : DerivedCategory.Q.obj I ⟶ MM) (rhs : (tensor R).obj (XK, XL) ⟶ MM)
    (ha : a = eK.hom ≫ DerivedCategory.Q.map w)
    (hc : DerivedCategory.Q.map (homComplexChangeOfRingsMap f P J I q) =
      (homEquiv _ (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj I)).symm c ≫
        ((adjunction R).homIso P I).hom)
    (hrhs : rhs = (tensor R).map ((eK.hom, lam) : (XK, XL) ⟶
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj P)) ≫
        ((adjunction R).tensorIso K P hP).hom ≫
          DerivedCategory.Q.map (uncurry (w ≫ homComplexChangeOfRingsMap f P J I q)) ≫ rho) :
    (tensor R).map ((a, lam) : (XK, XL) ⟶ (_, DerivedCategory.Q.obj P)) ≫ c ≫ rho = rhs := by
  have hc' : c = homEquiv _ _ _ (DerivedCategory.Q.map (homComplexChangeOfRingsMap f P J I q) ≫
      ((adjunction R).homIso P I).inv) := by
    rw [hc, Category.assoc, Iso.hom_inv_id, Category.comp_id, AddEquiv.apply_symm_apply]
  have h : (tensor R).map (DerivedCategory.Q.map w, 𝟙 (DerivedCategory.Q.obj P)) ≫ c =
      ((adjunction R).tensorIso K P hP).hom ≫
        DerivedCategory.Q.map (uncurry (w ≫ homComplexChangeOfRingsMap f P J I q)) := by
    rw [hc', ← homEquiv_map_uncurry, Functor.map_comp, Category.assoc]
    exact ((adjunction R).homEquiv_naturality_left _ _).symm
  have ha' : (tensor R).map ((a, lam) : (XK, XL) ⟶ (_, DerivedCategory.Q.obj P)) =
      (tensor R).map ((eK.hom, lam) : (XK, XL) ⟶ (_, _)) ≫
        (tensor R).map (DerivedCategory.Q.map w, 𝟙 (DerivedCategory.Q.obj P)) :=
    (congrArg (tensor R).map (Prod.ext ha (Category.comp_id lam).symm)).trans
      ((tensor R).map_comp _ _)
  rw [ha', hrhs, Category.assoc]
  exact congrArg (_ ≫ ·) <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ rho) h).trans (Category.assoc _ _ _)

end DCAG.DerivedHom.BaseChangeIso

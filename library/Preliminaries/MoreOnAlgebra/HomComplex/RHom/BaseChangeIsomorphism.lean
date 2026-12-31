/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ProjectionFormula.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexAdjunction.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelCriterion.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/Invertibility.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/BaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.MonoidalExtendScalars
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedTensorHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeMap
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# When the base change map of derived Hom is an isomorphism

The map `RHom_R(K, M) ⊗ᴸ A ⟶ RHom_A(K ⊗ᴸ A, M ⊗ᴸ A)` is an isomorphism in each of four cases, which
include `K` perfect and `A` perfect over `R`.  Restricted to `R` it is the map
`RHom_R(K, M) ⊗ᴸ A ⟶ RHom_R(K, M ⊗ᴸ A)`, and the four cases are those of that map.

## Main results

* `DCAG.DerivedHom.BaseChangeIso.isIso_derivedHomBaseChange`: the four cases.

## References

* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V)
* [Stacks Project, Tag 0A6A](https://stacks.math.columbia.edu/tag/0A6A)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex HomComplex HomologicalComplex TensorProduct
  DCAG.HomComplex.TensorHomMap DCAG.HomComplex.TensorHomComparison ChangeOfRings

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom.BaseChangeIso

open DerivedInternalHom.Model BaseChange DerivedExtensionScalars

section Action

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The ring `A` as a complex of `R`-modules in degree `0`. -/
private abbrev scalars : CochainComplex (ModuleCat.{u} R) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj ((ModuleCat.restrictScalars f).obj (.of A A))

/-- The complex of `R`-modules underlying `A ⊗ K` is the tensor product of `A` and `K`. -/
private def extensionRestrictionIso :
    extendScalarsLarge f ⋙ restrictScalarsLarge f ≅ tensorLeft (scalars f) :=
  letI := f.toAlgebra
  Functor.mapHomologicalComplexCompIso (ModuleCat.tensorLeftIsoExtendRestrictScalars R A)
    (.up ℤ) ≪≫ DerivedTensor.KFlatDerived.tensorLeftMapComplexIso.{u, u} _

private lemma extensionRestrictionIso_hom_app_tmul (K : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ)
    (a : A) (x : K.X n) :
    ((extensionRestrictionIso f).hom.app K).f n (a ⊗ₜ[R,f] x) =
      ιTensorObj (scalars f) K 0 n n (zero_add n)
        ((show ((ModuleCat.restrictScalars f).obj (.of A A) : Type u) from a) ⊗ₜ[R] x) :=
  rfl

/-- The multiplication `A ⊗ J ⟶ J` for a complex `J` of `A`-modules. -/
private def action (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    scalars f ⊗ (restrictScalarsLarge f).obj J ⟶ (restrictScalarsLarge f).obj J :=
  (extensionRestrictionIso f).inv.app _ ≫ (restrictScalarsLarge f).map
    (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).counit.app J)

private lemma hom_app_action (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    (extensionRestrictionIso f).hom.app _ ≫ action f J = (restrictScalarsLarge f).map
      (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).counit.app J) :=
  ((extensionRestrictionIso f).app _).hom_inv_id_assoc _

/-- The multiplication `A ⊗ J ⟶ J` sends `a ⊗ y` to `a y`. -/
private lemma action_f_ιTensorObj (J : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) (a : A)
    (y : J.X n) :
    (action f J).f n (ιTensorObj (scalars f) ((restrictScalarsLarge f).obj J) 0 n n (zero_add n)
        ((show ((ModuleCat.restrictScalars f).obj (.of A A) : Type u) from a) ⊗ₜ[R]
          (show ((restrictScalarsLarge f).obj J).X n from y))) = a • y := by
  refine (congrArg ((action f J).f n) (extensionRestrictionIso_hom_app_tmul f _ n a _).symm).trans
    ?_
  exact congr($(HomologicalComplex.congr_hom (hom_app_action f J) n) _).trans rfl

/-- The map `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, J|_R)` is linear over `A`. -/
private lemma action_comp_homComplexChangeOfRingsMap (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    action f (HomComplexR A ((extendScalarsLarge f).obj K) J) ≫
        homComplexChangeOfRingsMap f K J _ (𝟙 _) =
      scalars f ◁ homComplexChangeOfRingsMap f K J _ (𝟙 _) ≫ theta _ _ K ≫
        postcomp R K _ _ (action f J) := by
  let Z := HomComplexR A ((extendScalarsLarge f).obj K) J
  let c := homComplexChangeOfRingsMap f K J _ (𝟙 _)
  refine (cancel_epi ((extensionRestrictionIso f).hom.app
    ((restrictScalarsLarge f).obj Z))).1 <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ c) (hom_app_action f Z)).trans <|
        Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ theta _ _ K ≫ postcomp R K _ _ (action f J))
    ((extensionRestrictionIso f).hom.naturality c))
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| TensorProduct.ext'
    fun (a : A) (z : Cochain _ J n) ↦ Cochain.ext _ _ fun p r hpr ↦ ModuleCat.hom_ext <|
      LinearMap.ext fun x ↦ ?_
  have hc (w : Cochain _ J n) : ((c.f n w : Cochain _ _ n).v p r hpr) x =
      (w.v p r hpr) ((1 : A) ⊗ₜ[R,f] x) :=
    congr($(homComplexChangeOfRingsMap_f_apply f K J _ (𝟙 _) n w p r hpr) x)
  refine (hc (a • z)).trans ?_
  have h (s : ℤ) (h₀ : 0 + s = r) (hs : p + n = s) :
      (action f J).f r (ιTensorObj (scalars f) _ 0 s r h₀
        ((show ((ModuleCat.restrictScalars f).obj (.of A A) : Type u) from a) ⊗ₜ[R]
          ((c.f n z : Cochain _ _ n).v p s hs) x)) = a • (z.v p r hpr) ((1 : A) ⊗ₜ[R,f] x) := by
    obtain rfl : s = r := by lia
    exact (action_f_ιTensorObj f J s a _).trans (congrArg (fun y : J.X s ↦ a • y) (hc z))
  let w : Cochain K _ n := (theta _ ((restrictScalarsLarge f).obj J) K).f n
    (ιTensorObj (scalars f) _ 0 n n (zero_add n)
      ((show ((ModuleCat.restrictScalars f).obj (.of A A) : Type u) from a) ⊗ₜ[R] c.f n z))
  refine Eq.trans ?_ (congr($(Cochain.comp_zero_cochain_v w (Cochain.ofHom (action f J)) p r hpr)
    x).trans congr($(Cochain.ofHom_v (action f J) r) _)).symm
  refine Eq.trans ?_ (congrArg ((action f J).f r)
    (theta_apply _ _ _ n 0 n (zero_add n) _ (c.f n z) p r hpr x)).symm
  exact (h _ _ _).symm

end Action

section Mate

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U)

/-- Let `T ⟶ F ⋙ U` be a map to the monad of an adjunction, and let `e : U ⋙ H ⟶ J ⋙ U` commute
with the actions of `T`, for a map `δ : H ⋙ T ⟶ T ⋙ H`.  Then the map `F (H M) ⟶ J (F M)` that
corresponds to `e` is, after `U`, the map `δ` followed by `e`. -/
private lemma comp_map_homEquiv_symm (H T : C ⥤ C) (J : D ⥤ D) (h : T ⟶ F ⋙ U)
    (e : U ⋙ H ⟶ J ⋙ U) (δ : H ⋙ T ⟶ T ⋙ H) (M : C)
    (hlin : T.map (e.app (F.obj M)) ≫ h.app (U.obj (J.obj (F.obj M))) ≫
        U.map (a.counit.app (J.obj (F.obj M))) =
      δ.app (U.obj (F.obj M)) ≫ H.map (h.app (U.obj (F.obj M)) ≫ U.map (a.counit.app (F.obj M))) ≫
        e.app (F.obj M)) :
    h.app (H.obj M) ≫ U.map ((a.homEquiv _ _).symm (H.map (a.unit.app M) ≫ e.app (F.obj M))) =
      δ.app M ≫ H.map (h.app M) ≫ e.app (F.obj M) := by
  have h₁ := h.naturality (H.map (a.unit.app M) ≫ e.app (F.obj M))
  have h₂ := h.naturality (a.unit.app M)
  have h₃ := δ.naturality (a.unit.app M)
  dsimp at h₁ h₂ h₃
  rw [Adjunction.homEquiv_counit, U.map_comp, ← reassoc_of% h₁, T.map_comp, Category.assoc, hlin,
    reassoc_of% h₃, ← H.map_comp_assoc, reassoc_of% h₂, ← U.map_comp,
    a.left_triangle_components, U.map_id, Category.comp_id]

private lemma isIso_homEquiv_symm_iff {X : C} {Y : D} (g : X ⟶ U.obj Y) :
    IsIso ((a.homEquiv X Y).symm g) ↔
      ∀ Z, Function.Bijective fun z : Y ⟶ Z ↦ g ≫ U.map z := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun Z ↦ ?_
  rw [← (a.homEquiv X Z).bijective.of_comp_iff']
  exact iff_of_eq (congrArg _ (funext fun z ↦ by
    simp [Adjunction.homEquiv_unit, a.homEquiv_counit]))

/-- The map corresponding to `g : X ⟶ U Y` under an adjunction is an isomorphism if this holds for
the corresponding map after equivalences of the two categories. -/
private lemma isIso_homEquiv_symm_of_equivalence {C' D' : Type*} [Category* C'] [Category* D']
    {F' : C' ⥤ D'} {V : D' ⥤ C'} (a' : F' ⊣ V) (E : C ≌ C') (S : D ≌ D')
    (δ : S.inverse ⋙ U ≅ V ⋙ E.inverse) {X : C'} {Y : D'} (g : X ⟶ V.obj Y)
    [h : IsIso ((a'.homEquiv X Y).symm g)] :
    IsIso ((a.homEquiv (E.inverse.obj X) (S.inverse.obj Y)).symm
      (E.inverse.map g ≫ δ.inv.app Y)) := by
  rw [isIso_homEquiv_symm_iff] at h ⊢
  intro Z
  let j : S.inverse.obj (S.functor.obj Z) ≅ Z := (S.unitIso.app Z).symm
  let e₁ : (S.inverse.obj Y ⟶ Z) ≃ (Y ⟶ S.functor.obj Z) :=
    (j.symm.homToEquiv).trans S.fullyFaithfulInverse.homEquiv.symm
  let e₂ : (X ⟶ V.obj (S.functor.obj Z)) ≃ (E.inverse.obj X ⟶ U.obj Z) :=
    E.fullyFaithfulInverse.homEquiv.trans
      ((δ.app (S.functor.obj Z)).symm ≪≫ U.mapIso j).homToEquiv
  have h' := (e₂.bijective.comp (h (S.functor.obj Z))).comp e₁.bijective
  convert h' using 1
  funext z
  have hz : S.inverse.map (e₁ z) = z ≫ j.inv := S.fullyFaithfulInverse.map_preimage _
  have hδ := δ.inv.naturality (e₁ z)
  dsimp only [Functor.comp_map] at hδ
  change _ = E.inverse.map (g ≫ V.map (e₁ z)) ≫ δ.inv.app _ ≫ U.map j.hom
  rw [Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hδ, ← Functor.map_comp, hz,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Mate

private lemma isIso_of_isIso_mapDerivedCategory_map {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] (G : C ⥤ D) [G.Additive]
    [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G] [G.ReflectsIsomorphisms]
    {X Y : DerivedCategory C} (g : X ⟶ Y) [IsIso (G.mapDerivedCategory.map g)] : IsIso g := by
  refine (DerivedCategory.isIso_iff _ _).2 fun n ↦ ?_
  have : IsIso (G.map ((DerivedCategory.homologyFunctor C n).map g)) :=
    (NatIso.isIso_map_iff
      (_root_.DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso G n) g).1
      (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor D n).map
        (G.mapDerivedCategory.map g))))
  exact isIso_of_reflects_iso ((DerivedCategory.homologyFunctor C n).map g) G

section Derived

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- The derived tensor product of two maps. -/
private abbrev tmap {X X' Y Y' : DerivedCategory (ModuleCat.{u} R)} (a : X ⟶ X') (b : Y ⟶ Y') :
    (tensor R).obj (X, Y) ⟶ (tensor R).obj (X', Y') :=
  (tensor R).map (a, b)

@[reassoc]
private lemma tmap_comp {X X' X'' Y Y' Y'' : DerivedCategory (ModuleCat.{u} R)} (a : X ⟶ X')
    (b : Y ⟶ Y') (a' : X' ⟶ X'') (b' : Y' ⟶ Y'') :
    tmap a b ≫ tmap a' b' = tmap (a ≫ a') (b ≫ b') :=
  (adjunction R).tensor_map_comp a b a' b'

/-- Derived tensor product with the `R`-module `A`. -/
private abbrev scalarsTensor :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (Functor.curry.obj (tensor R)).obj (DerivedCategory.Q.obj (scalars f))

variable {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat)

/-- The map `A ⊗ᴸ L ⟶ A ⊗ L`, computed by a K-flat resolution `P` of `A`. -/
private def scalarsTensorCounit (p : P ⟶ scalars f) [QuasiIso p] :
    DerivedCategory.Q ⋙ scalarsTensor f ⟶ tensorLeft (scalars f) ⋙ DerivedCategory.Q where
  app L := tmap (inv (DerivedCategory.Q.map p)) (𝟙 _) ≫ (tensorLeftIso P L hP).hom ≫
    DerivedCategory.Q.map (p ▷ L)
  naturality L L' g := by
    have h := tensorLeftIso_naturality (𝟙 P) g hP hP
    rw [DerivedCategory.Q.map_id] at h
    have h₁ : tmap (𝟙 _) (DerivedCategory.Q.map g) ≫ tmap (inv (DerivedCategory.Q.map p)) (𝟙 _) =
        tmap (inv (DerivedCategory.Q.map p)) (𝟙 _) ≫ tmap (𝟙 _) (DerivedCategory.Q.map g) := by
      rw [tmap_comp, tmap_comp, Category.id_comp, Category.comp_id, Category.comp_id,
        Category.id_comp]
    refine ((reassoc_of% h₁) _).trans <| Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (tmap (inv (DerivedCategory.Q.map p)) (𝟙 _) ≫ ·) <|
      (((reassoc_of% h) _).trans ?_).trans (Category.assoc _ _ _).symm
    refine congrArg ((tensorLeftIso P L hP).hom ≫ ·) ?_
    refine (DerivedCategory.Q.map_comp _ _).symm.trans <| Eq.trans ?_
      (DerivedCategory.Q.map_comp _ _)
    rw [id_tensorHom]
    exact congrArg DerivedCategory.Q.map (whisker_exchange p g)

@[reassoc]
private lemma tmap_comp_scalarsTensorCounit (p : P ⟶ scalars f) [QuasiIso p]
    (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ (scalarsTensorCounit f hP p).app L =
      (tensorLeftIso P L hP).hom ≫ DerivedCategory.Q.map (p ▷ L) := by
  refine (tmap_comp_assoc _ _ _ _ _).trans ?_
  rw [IsIso.hom_inv_id, Category.id_comp]
  exact (congrArg (· ≫ _) ((tensor R).map_id _)).trans (Category.id_comp _)

private lemma isIso_scalarsTensorCounit_app (p : P ⟶ scalars f) [QuasiIso p]
    {L : CochainComplex (ModuleCat.{u} R) ℤ} (hL : L.KFlat) :
    IsIso ((scalarsTensorCounit f hP p).app L) := by
  suffices (scalarsTensorCounit f hP p).app L = ((adjunction R).tensorIso _ L hL).hom from
    this ▸ inferInstance
  have h := (adjunction R).tensorIso_naturality p (𝟙 L) hL hL
  rw [DerivedCategory.Q.map_id, tensorHom_id, ← tensorLeftIso_eq P L hP hL] at h
  have : IsIso (tmap (DerivedCategory.Q.map p) (𝟙 (DerivedCategory.Q.obj L))) :=
    ((tensor R).mapIso ((asIso (DerivedCategory.Q.map p)).prod (Iso.refl _))).isIso_hom
  exact (cancel_epi (tmap (DerivedCategory.Q.map p) (𝟙 _))).1
    ((tmap_comp_scalarsTensorCounit f hP p L).trans h.symm)

variable (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{u} R) (.up ℤ))]

/-- The isomorphism `A ⊗ᴸ X ≅ F X` of `D(R)`, characterized by its value on complexes. -/
private lemma exists_scalarsTensorIso (p : P ⟶ scalars f) [QuasiIso p] :
    ∃ h : scalarsTensor f ≅ F ⋙ (ModuleCat.restrictScalars f).mapDerivedCategory,
      ∀ L : CochainComplex (ModuleCat.{u} R) ℤ,
        h.hom.app (DerivedCategory.Q.obj L) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategory.map (α.app L) =
          (scalarsTensorCounit f hP p).app L ≫
            DerivedCategory.Q.map ((extensionRestrictionIso f).inv.app L) ≫
              (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app
                ((extendScalarsLarge f).obj L) := by
  let U := (ModuleCat.restrictScalars f).mapDerivedCategory
  let β : DerivedCategory.Q ⋙ U ≅ restrictScalarsLarge f ⋙ DerivedCategory.Q :=
    (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
  let α' := (Functor.associator DerivedCategory.Q F U).inv ≫ Functor.whiskerRight α U
  have := DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{u, u, u} f F α U
  let γ : DerivedCategory.Q ⋙ scalarsTensor f ⟶ (extendScalarsLarge f ⋙ DerivedCategory.Q) ⋙ U :=
    scalarsTensorCounit f hP p ≫
      Functor.whiskerRight (extensionRestrictionIso f).inv DerivedCategory.Q ≫
        Functor.whiskerLeft (extendScalarsLarge f) β.inv
  let h := (F ⋙ U).leftDerivedLift α' (quasiIso _ (.up ℤ)) (scalarsTensor f) γ
  have hh (L) : h.app (DerivedCategory.Q.obj L) ≫ α'.app L = γ.app L :=
    (F ⋙ U).leftDerived_fac_app α' (quasiIso _ (.up ℤ)) (scalarsTensor f) γ L
  have hα (L) : α'.app L = U.map (α.app L) := Category.id_comp _
  suffices IsIso h from ⟨asIso h, fun L ↦ congr(_ ≫ $(hα L)).symm.trans (hh L)⟩
  suffices ∀ X, IsIso (h.app X) from NatIso.isIso_of_isIso_app h
  intro X
  obtain ⟨L, l, hL, -, hl, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X)
  rw [← NatTrans.isIso_app_iff_of_iso h
    (asIso (DerivedCategory.Q.map l) ≪≫ DerivedCategory.Q.objObjPreimageIso X)]
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α L hL
  have := isIso_scalarsTensorCounit_app f hP p hL
  have : IsIso (α'.app L) := hα L ▸ inferInstance
  have : IsIso (γ.app L) := inferInstanceAs (IsIso (_ ≫ _ ≫ _))
  exact IsIso.of_isIso_fac_right (hh L)

/-- The action of `A` on `Y|_R` in the derived category is `action` on complexes. -/
private lemma exists_action_eq (p : P ⟶ scalars f) [QuasiIso p]
    (a : F ⊣ (ModuleCat.restrictScalars f).mapDerivedCategory)
    (ha : ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
      (g : (extendScalarsLarge f).obj K ⟶ J), a.homEquiv _ _ (α.app K ≫ DerivedCategory.Q.map g) =
        DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex
          (.up ℤ)).homEquiv K J g) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) :
    ∃ h : scalarsTensor f ≅ F ⋙ (ModuleCat.restrictScalars f).mapDerivedCategory,
      ∀ J : CochainComplex (ModuleCat.{u} A) ℤ,
        (scalarsTensor f).map ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) ≫
            h.hom.app _ ≫ (ModuleCat.restrictScalars f).mapDerivedCategory.map
              (a.counit.app (DerivedCategory.Q.obj J)) =
          (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
            DerivedCategory.Q.map (action f J) ≫
              (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J := by
  obtain ⟨h, hh⟩ := exists_scalarsTensorIso f hP F α p
  refine ⟨h, fun J ↦ ?_⟩
  let U := (ModuleCat.restrictScalars f).mapDerivedCategory
  let β : DerivedCategory.Q ⋙ U ≅ restrictScalarsLarge f ⋙ DerivedCategory.Q :=
    (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
  let c := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).counit.app J
  have h₁ : F.map (β.inv.app J) ≫ a.counit.app (DerivedCategory.Q.obj J) =
      α.app ((restrictScalarsLarge f).obj J) ≫ DerivedCategory.Q.map c := by
    refine (a.homEquiv_counit _ _ _).symm.trans <| (a.homEquiv _ _).symm_apply_eq.2 ?_
    refine Eq.trans ?_ (ha _ J c).symm
    refine (Category.id_comp _).symm.trans (congrArg (· ≫ β.inv.app J) ?_)
    refine (DerivedCategory.Q.map_id _).symm.trans (congrArg _ ?_)
    exact (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex
      (.up ℤ)).homEquiv_unit _ _ _).trans
      (Adjunction.right_triangle_components _ J) |>.symm
  refine ((reassoc_of% (h.hom.naturality (β.inv.app J))) _).trans ?_
  refine (congrArg (h.hom.app _ ≫ ·) ((U.map_comp _ _).symm.trans
    ((congrArg U.map h₁).trans (U.map_comp _ _)))).trans ?_
  refine ((reassoc_of% (hh ((restrictScalarsLarge f).obj J))) _).trans ?_
  refine congrArg ((scalarsTensorCounit f hP p).app _ ≫ ·) <| (Category.assoc _ _ _).trans <|
    (congrArg (DerivedCategory.Q.map ((extensionRestrictionIso f).inv.app _) ≫ ·)
      (β.inv.naturality c).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ β.inv.app J) (DerivedCategory.Q.map_comp _ _).symm)

end Derived
section Linear

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

private lemma Q_map_theta_comp_postcomp {K P L I : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : K.KFlat) [I.IsKInjective] {g g' : P ⊗ L ⟶ I}
    (h : DerivedCategory.Q.map g = DerivedCategory.Q.map g') :
    DerivedCategory.Q.map (theta P L K ≫ postcomp R K _ _ g) =
      DerivedCategory.Q.map (theta P L K ≫ postcomp R K _ _ g') := by
  apply (cancel_mono ((adjunction R).homIso K I).inv).1
  apply (DerivedInternalHom.Model.homEquiv _ _ _).injective
  rw [homEquiv_map_uncurry _ K I hK, homEquiv_map_uncurry _ K I hK,
    DerivedInternalHom.Model.uncurry, DerivedInternalHom.Model.uncurry,
    DCAG.HomComplex.MonoidalClosed.tensorHomEquiv_naturality_right,
    DCAG.HomComplex.MonoidalClosed.tensorHomEquiv_naturality_right, Functor.map_comp,
    Functor.map_comp, h]

/-- The two ways to act on a Hom complex agree in the derived category. -/
private lemma Q_map_action_comp_homComplexChangeOfRingsMap
    {P K I : CochainComplex (ModuleCat.{u} R) ℤ} {J : CochainComplex (ModuleCat.{u} A) ℤ}
    (hK : K.KFlat) [I.IsKInjective] (p : P ⟶ scalars f) (q : (restrictScalarsLarge f).obj J ⟶ I)
    (q' : P ⊗ I ⟶ I) (h : DerivedCategory.Q.map (P ◁ q ≫ q') =
      DerivedCategory.Q.map (p ▷ _ ≫ action f J ≫ q)) :
    DerivedCategory.Q.map (p ▷ _ ≫ action f (HomComplexR A ((extendScalarsLarge f).obj K) J) ≫
        homComplexChangeOfRingsMap f K J I q) =
      DerivedCategory.Q.map (P ◁ homComplexChangeOfRingsMap f K J I q ≫ theta P I K ≫
        postcomp R K _ _ q') := by
  have h₁ := theta_naturality p (𝟙 ((restrictScalarsLarge f).obj J)) K
  have h₂ := theta_naturality (𝟙 P) q K
  rw [tensorHom_id, postcomp_id, tensorHom_id] at h₁
  rw [id_tensorHom, id_tensorHom] at h₂
  rw [homComplexChangeOfRingsMap_eq_comp_postcomp, whiskerLeft_comp, Category.assoc,
    ← reassoc_of% h₂, ← postcomp_comp, reassoc_of% (action_comp_homComplexChangeOfRingsMap f K J),
    ← postcomp_comp, ← whisker_exchange_assoc, ← reassoc_of% h₁, ← postcomp_comp]
  exact (DerivedCategory.Q.map_comp _ _).trans <| (congrArg (DerivedCategory.Q.map _ ≫ ·)
    (Q_map_theta_comp_postcomp hK h.symm)).trans (DerivedCategory.Q.map_comp _ _).symm

/-- The map of derived internal Homs given by a map in the second variable. -/
private abbrev hmap (X : DerivedCategory (ModuleCat.{u} R))
    {Y Y' : DerivedCategory (ModuleCat.{u} R)} (g : Y ⟶ Y') :
    (DerivedInternalHom.Model.hom R).obj (Opposite.op X, Y) ⟶
      (DerivedInternalHom.Model.hom R).obj (Opposite.op X, Y') :=
  (DerivedInternalHom.Model.hom R).map (𝟙 (Opposite.op X), g)

@[reassoc]
private lemma hmap_comp (X : DerivedCategory (ModuleCat.{u} R))
    {Y Y' Y'' : DerivedCategory (ModuleCat.{u} R)} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    hmap X (g ≫ g') = hmap X g ≫ hmap X g' :=
  ((Functor.curry.obj (DerivedInternalHom.Model.hom R)).obj (Opposite.op X)).map_comp g g'

/-- The map of derived internal Homs given by a map in the first variable. -/
private abbrev hmap' {X X' : DerivedCategory (ModuleCat.{u} R)} (x : X' ⟶ X)
    (Y : DerivedCategory (ModuleCat.{u} R)) :
    (DerivedInternalHom.Model.hom R).obj (Opposite.op X, Y) ⟶
      (DerivedInternalHom.Model.hom R).obj (Opposite.op X', Y) :=
  (DerivedInternalHom.Model.hom R).map (x.op, 𝟙 Y)

/-- For `P` K-flat, `K` K-flat and `I` K-injective, the tensor–Hom diagonal of `A`, followed by a
map `r : A ⊗ᴸ I ⟶ I`, is computed by a map of complexes `q' : P ⊗ I ⟶ I` that represents `r`. -/
private lemma tmap_comp_diagonal_comp {P K I : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat)
    (hK : K.KFlat) [I.IsKInjective] (p : P ⟶ scalars f)
    (r : (tensor R).obj (DerivedCategory.Q.obj (scalars f), DerivedCategory.Q.obj I) ⟶
      DerivedCategory.Q.obj I) (q' : P ⊗ I ⟶ I)
    (hq' : (tensorLeftIso P I hP).hom ≫ DerivedCategory.Q.map q' =
      tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ r) {W : CochainComplex (ModuleCat.{u} R) ℤ}
    (c : W ⟶ HomComplexR R K I) :
    tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ tmap (𝟙 _) (DerivedCategory.Q.map c) ≫
        tmap (𝟙 _) ((adjunction R).homIso K I).inv ≫ diagonal _ _ _ ≫ hmap _ r ≫
          ((adjunction R).homIso K I).hom =
      (tensorLeftIso P W hP).hom ≫ DerivedCategory.Q.map (P ◁ c ≫ theta P I K ≫
        postcomp R K _ _ q') := by
  have h₁ := diagonal_injective_model P I K I hP hK q'
  rw [hq'] at h₁
  have h₂ := diagonal_naturality_tensor (L := DerivedCategory.Q.obj I)
    (M := DerivedCategory.Q.obj K) (DerivedCategory.Q.map p)
  have h₃ := tensorLeftIso_naturality (𝟙 P) c hP hP
  rw [DerivedCategory.Q.map_id, id_tensorHom] at h₃
  calc
    _ = tmap (𝟙 _) (DerivedCategory.Q.map c) ≫ tmap (𝟙 _) ((adjunction R).homIso K I).inv ≫
        tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ diagonal _ _ _ ≫ hmap _ r ≫
          ((adjunction R).homIso K I).hom := by
      simp only [tmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = tmap (𝟙 _) (DerivedCategory.Q.map c) ≫ tmap (𝟙 _) ((adjunction R).homIso K I).inv ≫
        diagonal _ _ _ ≫ hmap _ (tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ r) ≫
          ((adjunction R).homIso K I).hom := by
      rw [reassoc_of% h₂, hmap_comp_assoc]
    _ = tmap (𝟙 _) (DerivedCategory.Q.map c) ≫ tmap (𝟙 _) ((adjunction R).homIso K I).inv ≫
        tmap (𝟙 _) ((adjunction R).homIso K I).hom ≫ (tensorLeftIso P _ hP).hom ≫
          DerivedCategory.Q.map (theta P I K ≫ postcomp R K _ _ q') := by
      rw [reassoc_of% h₁, Iso.inv_hom_id, Category.comp_id]
    _ = _ := by
      rw [tmap_comp_assoc (𝟙 _) ((adjunction R).homIso K I).inv, Iso.inv_hom_id, Category.id_comp,
        tmap_comp_assoc, Category.id_comp, Category.comp_id, reassoc_of% h₃, ← Functor.map_comp]

/-- A composite of four morphisms, bracketed in two ways. -/
private lemma assoc₄ {C : Type*} [Category* C] {X₀ X₁ X₂ X₃ X₄ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) : (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
  simp only [Category.assoc]

private lemma map_pair_comp {X X' X'' Y Y' Y'' : DerivedCategory (ModuleCat.{u} R)} (x : X' ⟶ X)
    (x' : X'' ⟶ X') (y : Y ⟶ Y') (y' : Y' ⟶ Y'') :
    (DerivedInternalHom.Model.hom R).map (Prod.mkHom x.op y) ≫
        (DerivedInternalHom.Model.hom R).map (Prod.mkHom x'.op y') =
      (DerivedInternalHom.Model.hom R).map (Prod.mkHom (x' ≫ x).op (y ≫ y')) :=
  ((DerivedInternalHom.Model.hom R).map_comp _ _).symm

private lemma diagonal_comp_hmap_naturality {B X X' Y Y' : DerivedCategory (ModuleCat.{u} R)}
    (x : X' ⟶ X) (y : Y ⟶ Y') (a : (tensor R).obj (B, Y) ⟶ Y) (a' : (tensor R).obj (B, Y') ⟶ Y')
    (h : tmap (𝟙 B) y ≫ a' = a ≫ y) :
    tmap (𝟙 B) (hmap' x Y ≫ hmap X' y) ≫ diagonal B Y' X' ≫ hmap X' a' =
      diagonal B Y X ≫ hmap X a ≫ hmap' x Y ≫ hmap X' y := by
  have h₂ : tmap (𝟙 B) (hmap' x Y) ≫ diagonal B Y X' = diagonal B Y X ≫ hmap' x _ :=
    diagonal_naturality_source x
  have h₃ : tmap (𝟙 B) (hmap X' y) ≫ diagonal B Y' X' = diagonal B Y X' ≫ hmap X' (tmap (𝟙 B) y) :=
    diagonal_naturality_target y
  have h₄ : hmap' x _ ≫ hmap X' a = hmap X a ≫ hmap' x Y := by
    refine (map_pair_comp x (𝟙 _) (𝟙 _) a).trans (Eq.trans ?_ (map_pair_comp (𝟙 _) x a (𝟙 _)).symm)
    simp only [Category.id_comp, Category.comp_id]
  rw [← reassoc_of% h₄, ← hmap_comp, ← h, hmap_comp, ← reassoc_of% h₂, ← reassoc_of% h₃,
    tmap_comp_assoc, Category.comp_id]

variable (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{u} R) (.up ℤ))]

/-- Let `a`, `a₀`, `a₁` and `b` be actions of `B` on `Y`, `Y₀`, `Y₁` and `W`, and let `B` act on
`RHom(X, Y)` and on `RHom(X, I) ≅ V` by the action `a` and by an isomorphism `i : Y ≅ I`.  If the
maps `Y₀ ⟶ Y₁ ⟶ W ⟶ V` commute with the actions, their composite is a monomorphism, and their
composite with `e : RHom(X, Y) ⟶ Y₀` is the isomorphism `RHom(X, Y) ≅ V` given by `i`, then `e`
commutes with the actions. -/
private lemma diagonal_comp_hmap_comp_of_mono
    {B X Y I Y₀ Y₁ W V : DerivedCategory (ModuleCat.{u} R)}
    (i : Y ≅ I) (g : (DerivedInternalHom.Model.hom R).obj (Opposite.op X, I) ≅ V)
    (a : (tensor R).obj (B, Y) ⟶ Y) (a₀ : (tensor R).obj (B, Y₀) ⟶ Y₀)
    (a₁ : (tensor R).obj (B, Y₁) ⟶ Y₁) (b : (tensor R).obj (B, W) ⟶ W)
    (e : (DerivedInternalHom.Model.hom R).obj (Opposite.op X, Y) ⟶ Y₀) (u : Y₀ ⟶ Y₁) (j : Y₁ ⟶ W)
    (c : W ⟶ V) [Mono (u ≫ j ≫ c)] (hu : a₀ ≫ u = tmap (𝟙 B) u ≫ a₁)
    (hj : a₁ ≫ j = tmap (𝟙 B) j ≫ b)
    (hc : b ≫ c = tmap (𝟙 B) c ≫ tmap (𝟙 B) g.inv ≫ diagonal B I X ≫
      hmap X (tmap (𝟙 B) i.inv ≫ a ≫ i.hom) ≫ g.hom)
    (he : (e ≫ u ≫ j) ≫ c = hmap X i.hom ≫ g.hom) :
    tmap (𝟙 B) e ≫ a₀ = diagonal B Y X ≫ hmap X a ≫ e := by
  have h := diagonal_naturality_target (K := B) (M := X) i.hom
  have hi : tmap (𝟙 B) i.hom ≫ tmap (𝟙 B) i.inv = 𝟙 _ := by
    rw [tmap_comp, i.hom_inv_id, Category.id_comp]
    exact (tensor R).map_id _
  refine (cancel_mono (u ≫ j ≫ c)).1 ?_
  calc
    _ = tmap (𝟙 B) (e ≫ u ≫ j) ≫ b ≫ c := by
      rw [Category.assoc, reassoc_of% hu, reassoc_of% hj, tmap_comp_assoc, tmap_comp_assoc]
      simp only [Category.id_comp, Category.assoc]
    _ = tmap (𝟙 B) (hmap X i.hom) ≫ diagonal B I X ≫
        hmap X (tmap (𝟙 B) i.inv ≫ a ≫ i.hom) ≫ g.hom := by
      rw [hc, tmap_comp_assoc, tmap_comp_assoc, he]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = _ := by
      rw [reassoc_of% h, ← hmap_comp_assoc, reassoc_of% hi, hmap_comp, Category.assoc, ← he]
      simp only [Category.assoc]

/-- The map `act` on `J|_R` in the derived category is `action` on complexes, by the isomorphism
from `J|_R` in the derived category to the complex `J|_R`. -/
private lemma act_app_comp_factors_hom
    (act : (ModuleCat.restrictScalars f).mapDerivedCategory ⋙ scalarsTensor f ⟶
      (ModuleCat.restrictScalars f).mapDerivedCategory)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (p : P ⟶ scalars f) [QuasiIso p]
    (hact : ∀ J : CochainComplex (ModuleCat.{u} A) ℤ,
      tmap (𝟙 _) ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) ≫
          act.app (DerivedCategory.Q.obj J) =
        (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
          DerivedCategory.Q.map (action f J) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) :
    let β := (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
    act.app (DerivedCategory.Q.obj J) ≫ β.hom.app J = tmap (𝟙 _) (β.hom.app J) ≫
      (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
        DerivedCategory.Q.map (action f J) := by
  intro β
  refine (cancel_mono (β.inv.app J)).1 ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) (β.hom_inv_id_app J)).trans ((Category.comp_id _).trans ?_)
  refine Eq.trans ?_ ((congrArg (tmap (𝟙 _) (β.hom.app J) ≫ ·) (hact J)).trans
    (assoc₄ _ _ _ _).symm)
  refine Eq.trans ?_ (tmap_comp_assoc _ _ _ _ _).symm
  refine Eq.symm (Eq.trans (congrArg (· ≫ _) ?_) (Category.id_comp _))
  exact (congrArg₂ tmap (Category.comp_id _) (β.hom_inv_id_app J)).trans ((tensor R).map_id _)

/-- On models, the change-of-rings isomorphism is the inverse of `homComplexChangeOfRingsMap`. -/
private lemma modelRestrictScalarsNatIso_hom_app_comp {K I : CochainComplex (ModuleCat.{u} R) ℤ}
    (hK : K.KFlat) (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] [I.IsKInjective]
    (q : (restrictScalarsLarge f).obj J ⟶ I) [QuasiIso q] [IsIso (α.app K)] :
    let U := (ModuleCat.restrictScalars f).mapDerivedCategory
    let β : DerivedCategory.Q ⋙ U ≅ restrictScalarsLarge f ⋙ DerivedCategory.Q :=
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
    let i : U.obj (DerivedCategory.Q.obj J) ≅ DerivedCategory.Q.obj I :=
      β.app J ≪≫ asIso (DerivedCategory.Q.map q)
    let eA := homModelIso ((extendScalarsLarge f).obj K) J (asIso (α.app K)) (Iso.refl _)
    let j := β.app (HomComplexR A ((extendScalarsLarge f).obj K) J)
    let e := (modelRestrictScalarsNatIso f F α).hom.app
      (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J)
    let c := homComplexChangeOfRingsMap f K J I q
    (e ≫ U.map eA.hom ≫ j.hom) ≫ DerivedCategory.Q.map c =
      hmap _ i.hom ≫ ((adjunction R).homIso K I).hom := by
  intro U β i eA j e c
  have hc : QuasiIso c := quasiIso_homComplexChangeOfRingsMap_of_kFlat f K J I q F α hK
  let eR := homModelIso K I (Iso.refl _) i
  have he : e = eR.hom ≫ inv (DerivedCategory.Q.map c) ≫ j.inv ≫ U.map eA.inv :=
    modelRestrictScalarsNatIso_hom_app f F α K J I q hK
  have hR : eR.hom = hmap _ i.hom ≫ ((adjunction R).homIso K I).hom := rfl
  rw [← hR, he]
  simp only [Category.assoc, ← U.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, IsIso.inv_hom_id, Category.comp_id]

/-- A map of complexes `q' : P ⊗ I ⟶ I` that represents the action of `A` on `I ≅ J|_R` commutes in
the derived category with `action` on `J|_R`. -/
private lemma Q_map_whiskerLeft_comp_eq
    (act : (ModuleCat.restrictScalars f).mapDerivedCategory ⋙ scalarsTensor f ⟶
      (ModuleCat.restrictScalars f).mapDerivedCategory)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (p : P ⟶ scalars f) [QuasiIso p]
    (hact : ∀ J : CochainComplex (ModuleCat.{u} A) ℤ,
      tmap (𝟙 _) ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) ≫
          act.app (DerivedCategory.Q.obj J) =
        (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
          DerivedCategory.Q.map (action f J) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) {I : CochainComplex (ModuleCat.{u} R) ℤ}
    (q : (restrictScalarsLarge f).obj J ⟶ I) [QuasiIso q] (q' : P ⊗ I ⟶ I) :
    let U := (ModuleCat.restrictScalars f).mapDerivedCategory
    let β : DerivedCategory.Q ⋙ U ≅ restrictScalarsLarge f ⋙ DerivedCategory.Q :=
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
    let i : U.obj (DerivedCategory.Q.obj J) ≅ DerivedCategory.Q.obj I :=
      β.app J ≪≫ asIso (DerivedCategory.Q.map q)
    (tensorLeftIso P I hP).hom ≫ DerivedCategory.Q.map q' = tmap (DerivedCategory.Q.map p) (𝟙 _) ≫
        tmap (𝟙 _) i.inv ≫ act.app (DerivedCategory.Q.obj J) ≫ i.hom →
      DerivedCategory.Q.map (P ◁ q ≫ q') = DerivedCategory.Q.map (p ▷ _ ≫ action f J ≫ q) := by
  intro U β i hq'
  have h := tensorLeftIso_naturality (𝟙 P) q hP hP
  rw [DerivedCategory.Q.map_id, id_tensorHom] at h
  refine (cancel_epi (tensorLeftIso P _ hP).hom).1 ?_
  have hi : DerivedCategory.Q.map q ≫ i.inv = β.inv.app J :=
    IsIso.hom_inv_id_assoc (DerivedCategory.Q.map q) (β.inv.app J)
  have hJ : tmap (𝟙 _) (β.inv.app J) ≫ act.app (DerivedCategory.Q.obj J) ≫ i.hom =
      (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
        DerivedCategory.Q.map (action f J) ≫ DerivedCategory.Q.map q := by
    refine (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ i.hom) (hact J)).trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| (Category.assoc _ _ _).trans <|
        congrArg (DerivedCategory.Q.map (action f J) ≫ ·) ?_
    exact β.inv_hom_id_app_assoc J (DerivedCategory.Q.map q)
  rw [Functor.map_comp, ← reassoc_of% h, hq', tmap_comp_assoc, tmap_comp_assoc, Category.id_comp,
    Category.comp_id, Category.comp_id, hi, ← Category.comp_id (DerivedCategory.Q.map p),
    ← Category.id_comp (β.inv.app J), ← tmap_comp_assoc, hJ]
  refine ((tmap_comp_scalarsTensorCounit_assoc f hP p _ _)).trans ?_
  rw [Functor.map_comp, Functor.map_comp]

/-- The map `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, I)` commutes in the derived category with the action of
`A` on its source and with the tensor–Hom diagonal followed by an action `r` of `A` on `I`, if a map
of complexes `q'` represents `r` and is compatible with the action of `A` on `J|_R`. -/
private lemma scalarsTensorCounit_app_comp_action_comp
    {P K I : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (hK : K.KFlat) [I.IsKInjective]
    (p : P ⟶ scalars f) [QuasiIso p] {J : CochainComplex (ModuleCat.{u} A) ℤ}
    (q : (restrictScalarsLarge f).obj J ⟶ I)
    (r : (tensor R).obj (DerivedCategory.Q.obj (scalars f), DerivedCategory.Q.obj I) ⟶
      DerivedCategory.Q.obj I) (q' : P ⊗ I ⟶ I)
    (hq' : (tensorLeftIso P I hP).hom ≫ DerivedCategory.Q.map q' =
      tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ r)
    (hq'' : DerivedCategory.Q.map (P ◁ q ≫ q') =
      DerivedCategory.Q.map (p ▷ _ ≫ action f J ≫ q)) :
    let Z := HomComplexR A ((extendScalarsLarge f).obj K) J
    let W := (restrictScalarsLarge f).obj Z
    let c : W ⟶ HomComplexR R K I := homComplexChangeOfRingsMap f K J I q
    (scalarsTensorCounit f hP p).app W ≫ DerivedCategory.Q.map (action f Z) ≫
      DerivedCategory.Q.map c = tmap (𝟙 _) (DerivedCategory.Q.map c) ≫
        tmap (𝟙 _) ((adjunction R).homIso K I).inv ≫ diagonal _ _ _ ≫ hmap _ r ≫
          ((adjunction R).homIso K I).hom := by
  intro Z W c
  have : IsIso (tmap (DerivedCategory.Q.map p) (𝟙 (DerivedCategory.Q.obj W))) :=
    ((tensor R).mapIso ((asIso (DerivedCategory.Q.map p)).prod (Iso.refl _))).isIso_hom
  refine (cancel_epi (tmap (DerivedCategory.Q.map p) (𝟙 _))).1 ?_
  refine Eq.trans ?_ (tmap_comp_diagonal_comp f hP hK p r q' hq' c).symm
  refine (tmap_comp_scalarsTensorCounit_assoc f hP p _ _).trans <|
    congrArg ((tensorLeftIso P W hP).hom ≫ ·) <| Eq.trans ?_
      (Q_map_action_comp_homComplexChangeOfRingsMap f hK p q q' hq'')
  rw [Functor.map_comp, Functor.map_comp]

/-- On models, the change-of-rings isomorphism commutes with the actions of `A`. -/
private lemma modelRestrictScalarsNatIso_action_of_models
    (act : (ModuleCat.restrictScalars f).mapDerivedCategory ⋙ scalarsTensor f ⟶
      (ModuleCat.restrictScalars f).mapDerivedCategory)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (p : P ⟶ scalars f) [QuasiIso p]
    (hact : ∀ J : CochainComplex (ModuleCat.{u} A) ℤ,
      tmap (𝟙 _) ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) ≫
          act.app (DerivedCategory.Q.obj J) =
        (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
          DerivedCategory.Q.map (action f J) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    {K : CochainComplex (ModuleCat.{u} R) ℤ} (hK : K.KFlat)
    (J : CochainComplex (ModuleCat.{u} A) ℤ) [J.IsKInjective] :
    let e := (modelRestrictScalarsNatIso f F α).hom.app
      (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J)
    tmap (𝟙 _) e ≫ act.app ((DerivedInternalHom.Model.hom A).obj
        (Opposite.op (F.obj (DerivedCategory.Q.obj K)), DerivedCategory.Q.obj J)) =
      diagonal _ _ _ ≫ hmap _ (act.app (DerivedCategory.Q.obj J)) ≫ e := by
  intro e
  obtain ⟨I, q, hq, hI⟩ := exists_quasiIso_isKInjective
    (show CochainComplex (ModuleCat.{u} R) ℤ from (restrictScalarsLarge f).obj J)
  let U := (ModuleCat.restrictScalars f).mapDerivedCategory
  let β : DerivedCategory.Q ⋙ U ≅ restrictScalarsLarge f ⋙ DerivedCategory.Q :=
    (ModuleCat.restrictScalars f).mapDerivedCategoryFactors
  let Z := HomComplexR A ((extendScalarsLarge f).obj K) J
  let c : (restrictScalarsLarge f).obj Z ⟶ HomComplexR R K I :=
    homComplexChangeOfRingsMap f K J I q
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α K hK
  have hc : QuasiIso c := quasiIso_homComplexChangeOfRingsMap_of_kFlat f K J I q F α hK
  let i : U.obj (DerivedCategory.Q.obj J) ≅ DerivedCategory.Q.obj I :=
    β.app J ≪≫ asIso (DerivedCategory.Q.map q)
  let eA := homModelIso ((extendScalarsLarge f).obj K) J (asIso (α.app K)) (Iso.refl _)
  let r : (tensor R).obj (DerivedCategory.Q.obj (scalars f), DerivedCategory.Q.obj I) ⟶
      DerivedCategory.Q.obj I :=
    tmap (𝟙 _) i.inv ≫ act.app (DerivedCategory.Q.obj J) ≫ i.hom
  obtain ⟨q', hq'⟩ := DerivedCategory.Q_map_surjective_of_isKInjective (P ⊗ I) I
    ((tensorLeftIso P I hP).inv ≫ tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ r)
  have hq' : (tensorLeftIso P I hP).hom ≫ DerivedCategory.Q.map q' =
      tmap (DerivedCategory.Q.map p) (𝟙 _) ≫ r := by rw [hq', Iso.hom_inv_id_assoc]
  have h := scalarsTensorCounit_app_comp_action_comp f hP hK p q r q' hq'
    (Q_map_whiskerLeft_comp_eq f act hP p hact J q q' hq')
  exact diagonal_comp_hmap_comp_of_mono i ((adjunction R).homIso K I) (act.app _) (act.app _)
    (act.app _) ((scalarsTensorCounit f hP p).app _ ≫ DerivedCategory.Q.map (action f Z)) e
    (U.map eA.hom) (β.app Z).hom (DerivedCategory.Q.map c) (act.naturality eA.hom).symm
    (act_app_comp_factors_hom f act hP p hact Z) ((Category.assoc _ _ _).trans h)
    (modelRestrictScalarsNatIso_hom_app_comp f F α hK J q)

/-- The functor `(X, Y) ↦ RHom_R(X, Y|_R)` on a pair of maps, one variable after the other. -/
private lemma homRestrictSource_map
    {X Y : (DerivedCategory (ModuleCat.{u} R))ᵒᵖ × DerivedCategory (ModuleCat.{u} A)}
    (x : X.1 ⟶ Y.1) (y : X.2 ⟶ Y.2) :
    (homRestrictSource f).map ((x, y) : X ⟶ Y) =
      hmap' x.unop _ ≫ hmap _ ((ModuleCat.restrictScalars f).mapDerivedCategory.map y) :=
  ((map_pair_comp x.unop (𝟙 _) (𝟙 _) _).trans
    (congrArg₂ (fun s t ↦ (DerivedInternalHom.Model.hom R).map (Prod.mkHom s t))
      (congrArg Quiver.Hom.op (Category.id_comp _)) (Category.id_comp _))).symm

/-- The change-of-rings isomorphism `RHom_R(X, Y|_R) ≅ RHom_A(F X, Y)|_R` commutes with the actions
of `A`. -/
private lemma modelRestrictScalarsNatIso_action
    (act : (ModuleCat.restrictScalars f).mapDerivedCategory ⋙ scalarsTensor f ⟶
      (ModuleCat.restrictScalars f).mapDerivedCategory)
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : P.KFlat) (p : P ⟶ scalars f) [QuasiIso p]
    (hact : ∀ J : CochainComplex (ModuleCat.{u} A) ℤ,
      tmap (𝟙 _) ((ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J) ≫
          act.app (DerivedCategory.Q.obj J) =
        (scalarsTensorCounit f hP p).app ((restrictScalarsLarge f).obj J) ≫
          DerivedCategory.Q.map (action f J) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    (X : (DerivedCategory (ModuleCat.{u} R))ᵒᵖ × DerivedCategory (ModuleCat.{u} A)) :
    tmap (𝟙 _) ((modelRestrictScalarsNatIso f F α).hom.app X) ≫
        act.app ((DerivedInternalHom.Model.hom A).obj (Opposite.op (F.obj X.1.unop), X.2)) =
      diagonal _ _ _ ≫ hmap _ (act.app X.2) ≫ (modelRestrictScalarsNatIso f F α).hom.app X := by
  let e := (modelRestrictScalarsNatIso f F α).hom
  let U := (ModuleCat.restrictScalars f).mapDerivedCategory
  let l : homRestrictSource f ⋙ scalarsTensor f ⟶ homRestrictTarget f F :=
    Functor.whiskerRight e (scalarsTensor f) ≫
      Functor.whiskerLeft (F.op.prod (𝟭 _) ⋙ DerivedInternalHom.Model.hom A) act
  let r : homRestrictSource f ⋙ scalarsTensor f ⟶ homRestrictTarget f F :=
    { app X := diagonal (DerivedCategory.Q.obj (scalars f)) (U.obj X.2) X.1.unop ≫
        hmap _ (act.app X.2) ≫ e.app X
      naturality X Y g := by
        obtain ⟨x, y⟩ := g
        have h₁ : (homRestrictSource f).map ((x, y) : X ⟶ Y) =
            hmap' x.unop _ ≫ hmap _ (U.map y) := homRestrictSource_map f x y
        have h₂ := diagonal_comp_hmap_naturality (B := DerivedCategory.Q.obj (scalars f)) x.unop
          (U.map y) (act.app X.2) (act.app Y.2) (act.naturality y)
        have h₃ := e.naturality ((x, y) : X ⟶ Y)
        rw [← h₁] at h₂
        exact ((reassoc_of% h₂) (e.app Y)).trans <|
          (congr(diagonal _ _ _ ≫ hmap _ _ ≫ $h₃)).trans (by simp only [Category.assoc]) }
  suffices l.app X = r.app X from this
  obtain ⟨K, p', hK, -, hp', -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X.1.unop)
  obtain ⟨J, j, hj, hJ⟩ := exists_quasiIso_isKInjective (DerivedCategory.Q.objPreimage X.2)
  let i : (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) ≅ X :=
    ((asIso (DerivedCategory.Q.map p') ≪≫ DerivedCategory.Q.objObjPreimageIso X.1.unop).symm.op.prod
      ((DerivedCategory.Q.objObjPreimageIso X.2).symm ≪≫ asIso (DerivedCategory.Q.map j)).symm)
  refine (cancel_epi ((homRestrictSource f ⋙ scalarsTensor f).map i.hom)).1 ?_
  rw [l.naturality, r.naturality]
  exact congrArg (· ≫ _) (modelRestrictScalarsNatIso_action_of_models f F α act hP p hact hK J)

/-- The base-change map `F (RHom_R(X, M)) ⟶ RHom_A(F X, F M)` is an isomorphism if the tensor–Hom
diagonal of `A`, `M` and `X` is. -/
private lemma isIso_homEquiv_symm_of_isIso_diagonal
    (a : F ⊣ (ModuleCat.restrictScalars f).mapDerivedCategory)
    (ha : ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
      (g : (extendScalarsLarge f).obj K ⟶ J), a.homEquiv _ _ (α.app K ≫ DerivedCategory.Q.map g) =
        DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex
          (.up ℤ)).homEquiv K J g) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    (X M : DerivedCategory (ModuleCat.{u} R))
    [IsIso (diagonal (DerivedCategory.Q.obj (scalars f)) M X)] :
    IsIso ((a.homEquiv ((DerivedInternalHom.Model.hom R).obj (Opposite.op X, M)) _).symm
      (hmap X (a.unit.app M) ≫
        (modelRestrictScalarsNatIso f F α).hom.app (Opposite.op X, F.obj M))) := by
  obtain ⟨P, p, hP, -, hp, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (scalars f)
  obtain ⟨h, hh⟩ := exists_action_eq f hP F α p a ha
  let U := (ModuleCat.restrictScalars f).mapDerivedCategory
  let act : U ⋙ scalarsTensor f ⟶ U := Functor.whiskerLeft U h.hom ≫ Functor.whiskerRight a.counit U
  let H := (Functor.curry.obj (DerivedInternalHom.Model.hom R)).obj (Opposite.op X)
  let J := (Functor.curry.obj (DerivedInternalHom.Model.hom A)).obj (Opposite.op (F.obj X))
  let e : U ⋙ H ⟶ J ⋙ U :=
    { app Y := (modelRestrictScalarsNatIso f F α).hom.app (Opposite.op X, Y)
      naturality Y Y' g := by
        refine ((modelRestrictScalarsNatIso f F α).hom.naturality
          ((𝟙 (Opposite.op X), g) : (Opposite.op X, Y) ⟶ (Opposite.op X, Y'))).trans ?_
        refine congrArg (_ ≫ U.map ·) (congrArg (DerivedInternalHom.Model.hom A).map ?_)
        exact congrArg (Prod.mkHom · g) (F.op.map_id (Opposite.op X)) }
  let δ : H ⋙ scalarsTensor f ⟶ scalarsTensor f ⋙ H :=
    { app L := diagonal _ L X
      naturality L L' g := diagonal_naturality_target g }
  have hφ := comp_map_homEquiv_symm a H (scalarsTensor f) J h.hom e δ M
    (modelRestrictScalarsNatIso_action f F α act hP p hh (Opposite.op X, F.obj M))
  have : IsIso (δ.app M) := ‹_›
  have : IsIso (e.app (F.obj M)) := inferInstanceAs
    (IsIso ((modelRestrictScalarsNatIso f F α).hom.app (Opposite.op X, F.obj M)))
  have : IsIso (U.map ((a.homEquiv _ _).symm (H.map (a.unit.app M) ≫ e.app (F.obj M)))) := by
    refine IsIso.of_isIso_fac_left (f := h.hom.app (H.obj M)) hφ
  have h : IsIso ((a.homEquiv _ _).symm (H.map (a.unit.app M) ≫ e.app (F.obj M))) :=
    isIso_of_isIso_mapDerivedCategory_map (ModuleCat.restrictScalars f) _
  exact h

/-- The change-of-rings isomorphism is natural in the `A`-module variable. -/
private lemma hmap_comp_modelRestrictScalarsNatIso (X : DerivedCategory (ModuleCat.{u} R))
    {Y Y' : DerivedCategory (ModuleCat.{u} A)} (m : Y ⟶ Y') :
    hmap X ((ModuleCat.restrictScalars f).mapDerivedCategory.map m) ≫
        (modelRestrictScalarsNatIso f F α).hom.app (Opposite.op X, Y') =
      (modelRestrictScalarsNatIso f F α).hom.app (Opposite.op X, Y) ≫
        (ModuleCat.restrictScalars f).mapDerivedCategory.map
          ((DerivedInternalHom.Model.hom A).map (Prod.mkHom (𝟙 (Opposite.op (F.obj X))) m)) := by
  refine ((modelRestrictScalarsNatIso f F α).hom.naturality
    ((𝟙 (Opposite.op X), m) : (Opposite.op X, Y) ⟶ (Opposite.op X, Y'))).trans ?_
  refine congrArg (_ ≫ (ModuleCat.restrictScalars f).mapDerivedCategory.map ·)
    (congrArg (DerivedInternalHom.Model.hom A).map ?_)
  exact congrArg (Prod.mkHom · m) (F.op.map_id (Opposite.op X))

/-- Let `F X ≅ X'` and `Y ≅ Y'`, and let two maps `M ⟶ Y|_R` and `M ⟶ N ⟶ Y'|_R` agree.  Then the
maps `RHom_R(X, M) ⟶ RHom_A(X', Y')|_R` that they give by the change-of-rings isomorphism agree. -/
private lemma hmap_comp_modelRestrictScalarsNatIso_comp {X M N : DerivedCategory (ModuleCat.{u} R)}
    {X' Y Y' : DerivedCategory (ModuleCat.{u} A)} (k : F.obj X ≅ X') (m : Y ≅ Y') (v : M ⟶ N)
    (t : N ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj Y')
    (v' : M ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj Y)
    (h : v ≫ t = v' ≫ (ModuleCat.restrictScalars f).mapDerivedCategory.map m.hom) :
    let U := (ModuleCat.restrictScalars f).mapDerivedCategory
    let HA := DerivedInternalHom.Model.hom A
    let ρ := (modelRestrictScalarsNatIso f F α).hom
    hmap X v ≫ hmap X t ≫ ρ.app (Opposite.op X, Y') ≫
        U.map (HA.map (Prod.mkHom k.inv.op (𝟙 Y'))) =
      (hmap X v' ≫ ρ.app (Opposite.op X, Y)) ≫ U.map (HA.mapIso (k.symm.op.prod m)).hom := by
  intro U HA ρ
  let r : HA.obj (Opposite.op (F.obj X), Y') ⟶ HA.obj (Opposite.op X', Y') :=
    HA.map (Prod.mkHom k.inv.op (𝟙 _))
  have hi : (HA.mapIso (k.symm.op.prod m)).hom = HA.map (Prod.mkHom (𝟙 _) m.hom) ≫ r :=
    ((HA.map_comp _ _).symm.trans (congrArg₂ (fun x y ↦ HA.map (Prod.mkHom x y))
      (Category.id_comp _) (Category.comp_id _))).symm
  have hρ : hmap X (U.map m.hom) ≫ ρ.app (Opposite.op X, Y') =
      ρ.app (Opposite.op X, Y) ≫ U.map (HA.map (Prod.mkHom (𝟙 _) m.hom)) :=
    hmap_comp_modelRestrictScalarsNatIso f F α X m.hom
  rw [← hmap_comp_assoc, h, hmap_comp, hi, U.map_comp, Category.assoc, reassoc_of% hρ]
  exact (Category.assoc _ _ _).symm

end Linear

section Transport

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) {F' : C' ⥤ D'} {V : D' ⥤ C'} (a' : F' ⊣ V) (E : C ≌ C')
  (S : D ≌ D') (δ : S.inverse ⋙ U ≅ V ⋙ E.inverse)

/-- The comparison `E U ≅ V S` of the right adjoints, and the comparison `F' E ≅ S F` of the left
adjoints, are compatible with the units. -/
private lemma unit_comp_leftAdjointUniq (X : C) :
    let τ : U ⋙ E.functor ≅ S.functor ⋙ V :=
      Iso.compInverseIso (H := E.symm)
        ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫ (Functor.associator _ _ _).symm)
    let eF : E.functor ⋙ F' ≅ F ⋙ S.functor :=
      (E.toAdjunction.comp a').leftAdjointUniq ((a.comp S.toAdjunction).ofNatIsoRight δ)
    E.functor.map (a.unit.app X) ≫ τ.hom.app (F.obj X) =
      a'.unit.app (E.functor.obj X) ≫ V.map (eF.hom.app X) := by
  intro τ eF
  have h := Adjunction.unit_leftAdjointUniq_hom_app (E.toAdjunction.comp a')
    ((a.comp S.toAdjunction).ofNatIsoRight δ) X
  apply E.inverse.map_injective
  apply (cancel_epi (E.unit.app X)).1
  have hτ (Y : D) : E.unit.app (U.obj Y) ≫ E.inverse.map (τ.hom.app Y) =
      U.map (S.unit.app Y) ≫ δ.hom.app (S.functor.obj Y) := by
    simp [τ]
  have h' : E.unit.app X ≫ E.inverse.map (a'.unit.app (E.functor.obj X) ≫ V.map (eF.hom.app X)) =
      a.unit.app X ≫ U.map (S.unit.app (F.obj X)) ≫ δ.hom.app (S.functor.obj (F.obj X)) := by
    refine Eq.trans ?_ (h.trans ?_)
    · simp [Adjunction.comp, eF]
    · simp [Adjunction.comp, Adjunction.ofNatIsoRight]
  rw [h', E.inverse.map_comp, ← hτ]
  exact ((reassoc_of% (E.unit.naturality (a.unit.app X))) _).symm

end Transport

section Lift

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor maps a composite of four morphisms to the composite of their images. -/
private lemma map_comp₄ (G : C ⥤ D) {X₀ X₁ X₂ X₃ X₄ : C} {Y : D} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (e : G.obj X₄ ⟶ Y) :
    G.map a ≫ G.map b ≫ G.map c ≫ G.map d ≫ e = G.map (a ≫ b ≫ c ≫ d) ≫ e := by
  simp only [Functor.map_comp, Category.assoc]

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)
  (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{u} R) (.up ℤ))]

/-- Let equivalences `E` and `S` identify an adjunction `F₀ ⊣ U₀` with that of `F` and restriction
of scalars.  The map that corresponds under `F₀ ⊣ U₀` to the map
`RHom_R(E K, E M) ⟶ RHom_A(S F₀ K, S F₀ M)|_R`, carried back along `E` and `S`, is an isomorphism if
the tensor–Hom diagonal of `A`, `E M` and `E K` is. -/
private lemma isIso_homEquiv_symm_lift
    (a : F ⊣ (ModuleCat.restrictScalars f).mapDerivedCategory)
    (ha : ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
      (g : (extendScalarsLarge f).obj K ⟶ J), a.homEquiv _ _ (α.app K ≫ DerivedCategory.Q.map g) =
        DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex
          (.up ℤ)).homEquiv K J g) ≫
            (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.inv.app J)
    {F₀ : C ⥤ D} {U₀ : D ⥤ C} (a₀ : F₀ ⊣ U₀) (E : C ≌ DerivedCategory (ModuleCat.{u} R))
    (S : D ≌ DerivedCategory (ModuleCat.{u} A))
    (δ : S.inverse ⋙ U₀ ≅ (ModuleCat.restrictScalars f).mapDerivedCategory ⋙ E.inverse) (K M : C)
    [IsIso (diagonal (DerivedCategory.Q.obj (scalars f)) (E.functor.obj M) (E.functor.obj K))] :
    let U := (ModuleCat.restrictScalars f).mapDerivedCategory
    let τ : U₀ ⋙ E.functor ≅ S.functor ⋙ U := Iso.compInverseIso (H := E.symm)
      ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫ (Functor.associator _ _ _).symm)
    let eF : E.functor ⋙ F ≅ F₀ ⋙ S.functor :=
      (E.toAdjunction.comp a).leftAdjointUniq ((a₀.comp S.toAdjunction).ofNatIsoRight δ)
    let HA := DerivedInternalHom.Model.hom A
    let ρ := (modelRestrictScalarsNatIso f F α).hom
    IsIso ((a₀.homEquiv _ _).symm (E.inverse.map (hmap (E.functor.obj K)
      (E.functor.map (a₀.unit.app M)) ≫ hmap (E.functor.obj K) (τ.hom.app (F₀.obj M)) ≫
        ρ.app (Opposite.op (E.functor.obj K), S.functor.obj (F₀.obj M)) ≫
          U.map (HA.map (Prod.mkHom (eF.inv.app K).op (𝟙 (S.functor.obj (F₀.obj M)))))) ≫
      δ.inv.app (HA.obj
        (Opposite.op (S.functor.obj (F₀.obj K)), S.functor.obj (F₀.obj M))))) := by
  intro U τ eF HA ρ
  let i : HA.obj (Opposite.op (F.obj (E.functor.obj K)), F.obj (E.functor.obj M)) ≅
      HA.obj (Opposite.op (S.functor.obj (F₀.obj K)), S.functor.obj (F₀.obj M)) :=
    HA.mapIso ((eF.app K).symm.op.prod (eF.app M))
  let ψ := hmap (E.functor.obj K) (a.unit.app (E.functor.obj M)) ≫
    ρ.app (Opposite.op (E.functor.obj K), F.obj (E.functor.obj M))
  have h₁ : IsIso ((a.homEquiv _ _).symm ψ) :=
    isIso_homEquiv_symm_of_isIso_diagonal f F α a ha (E.functor.obj K) (E.functor.obj M)
  have h₂ : IsIso ((a.homEquiv _ _).symm (ψ ≫ U.map i.hom)) := by
    rw [Adjunction.homEquiv_naturality_right_symm]
    infer_instance
  have h := hmap_comp_modelRestrictScalarsNatIso_comp f F α (eF.app K) (eF.app M)
    (E.functor.map (a₀.unit.app M)) (τ.hom.app (F₀.obj M)) (a.unit.app (E.functor.obj M))
    (unit_comp_leftAdjointUniq a₀ a E S δ M)
  exact (congrArg (fun g ↦ IsIso ((a₀.homEquiv _ _).symm (E.inverse.map g ≫ δ.inv.app _))) h).mpr
    (isIso_homEquiv_symm_of_equivalence a₀ a E S δ (ψ ≫ U.map i.hom))

end Lift

section Universes

universe uR uA uM

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

open ScalarTransportedInternalHom DCAG.DerivedHom.ExtensionOfScalars

/-- The homomorphism of the rings lifted to the common universe. -/
private abbrev liftedRingHom : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
  (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom

/-- The base-change map is an isomorphism if the tensor–Hom diagonal of the lifted rings is. -/
private lemma isIso_derivedHomBaseChange_of_isIso_diagonal
    (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (α : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q)
    [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]
    (K M : DerivedCategory (ModuleCat.{max uR uA uM} R))
    [IsIso (diagonal (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f)))
      ((scalarEquivalence.{uR, max uR uA uM} R).functor.obj M)
      ((scalarEquivalence.{uR, max uR uA uM} R).functor.obj K))] :
    IsIso (derivedHomBaseChange.{uR, uA, uM} f F α K M) := by
  let a := derivedExtensionScalarsAdjunction.{uR, uA, uM} f F α
  let E := scalarEquivalence.{uR, max uR uA uM} R
  let S := scalarEquivalence.{uA, max uR uA uM} A
  let f' := liftedRingHom.{uR, uA, uM} f
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
    (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
  let α' : DerivedCategory.Q ⋙ T.B ⟶
    (ModuleCat.extendScalars f').mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := T.alphaB
  have : T.B.IsLeftDerivedFunctor α' (HomologicalComplex.quasiIso _ (.up ℤ)) := T.isLeftDerivedB
  have h := isIso_homEquiv_symm_lift f' T.B T.alphaB
    (derivedExtensionScalarsAdjunction f' T.B α')
    (derivedExtensionScalarsAdjunction_homEquiv_Q_map f' T.B α') a E S
    (scalarRestrictionIso.{uR, uA, uM} f) K M
  have h₀ : (ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R).map
      (Prod.mkHom (𝟙 (Opposite.op K)) (a.unit.app M)) =
        E.inverse.map (hmap (E.functor.obj K) (E.functor.map (a.unit.app M))) :=
    congrArg (fun x ↦ E.inverse.map ((DerivedInternalHom.Model.hom _).map
      (Prod.mkHom x (E.functor.map (a.unit.app M))))) (E.functor.op.map_id (Opposite.op K))
  have h₁ := congrArg₂ (· ≫ ·) h₀
    (derivedHomRestrictScalarsNatIso_hom_app.{uR, uA, uM} f F α (Opposite.op K) (F.obj M))
  exact (congrArg (fun g ↦ IsIso ((a.homEquiv _ _).symm g))
    (h₁.trans (map_comp₄ E.inverse _ _ _ _ _))).mpr h

end Universes

section Cases

open Limits

universe uR uA uM

/-- The equivalence between the modules over `R` and over a lift of `R` to a larger universe.  It is
an abbreviation so that it is used as restriction of scalars. -/
abbrev moduleUniverseEquiv (R : Type uR) [CommRing R] :
    ModuleCat.{max uR u} R ≌ ModuleCat.{max uR u} (ULift.{u} R) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv : ULift.{u} R ≃+* R)

/-- The derived tensor product with a module in degree `0`.  It is an abbreviation so that it is
used as the derived tensor product. -/
abbrev canonTensorMod {R : Type u} [CommRing R] (N : ModuleCat.{u} R) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.flip.obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)

/-- `K` has Tor amplitude in `[a, ∞)`. -/
private abbrev TorAbove {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat.{u} R))
    (a : ℤ) : Prop :=
  ∀ (N : ModuleCat.{u} R) (i : ℤ), i < a →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj ((canonTensorMod N).obj K))

private lemma TorAbove.of_iso {R : Type u} [CommRing R] {K L : DerivedCategory (ModuleCat.{u} R)}
    {a : ℤ} (h : TorAbove K a) (e : K ≅ L) : TorAbove L a :=
  fun N i hi ↦ (h N i hi).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso ((canonTensorMod N).mapIso e.symm))

private lemma torAbove_single {R : Type u} [CommRing R] (M : ModuleCat.{u} R) [Module.Flat R M] :
    TorAbove ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) 0 := by
  refine (TorAmplitude.hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical _ 0).2 ?_
  let P := (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M
  have (i : ℤ) : Module.Flat R (P.X i) := by
    by_cases hi : i = 0
    · subst hi
      exact .of_linearEquiv (HomologicalComplex.singleObjXSelf _ _ M).toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.1
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M i hi)
      infer_instance
  exact ⟨P, CochainComplex.KFlat.kFlat_of_flat P 0, inferInstance, inferInstance, ⟨.refl _⟩⟩

private lemma TorAbove.restrictScalars {R S : Type u} [CommRing R] [CommRing S] (e : S ≃+* R)
    {K : DerivedCategory (ModuleCat.{u} R)} {a : ℤ} (h : TorAbove K a) :
    TorAbove ((ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj K) a := by
  let G := ModuleCat.restrictScalars e.toRingHom
  have : G.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  let i : ModuleCat.extendScalars.{u, u, u} e.symm.toRingHom ≅ G :=
    (ModuleCat.extendRestrictScalarsAdj e.symm.toRingHom).leftAdjointUniq
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).toAdjunction
  obtain ⟨P, hP, hflat, _, ⟨j⟩⟩ :=
    (TorAmplitude.hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical K a).1 h
  refine (TorAmplitude.hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical _ a).2
    ⟨(G.mapHomologicalComplex (.up ℤ)).obj P, fun M hM ↦ ?_, fun n ↦ ?_, inferInstance,
      ⟨G.mapDerivedCategory.mapIso j ≪≫ G.mapDerivedCategoryFactors.app P⟩⟩
  · exact .of_iso ((tensorLeft M).mapIso ((NatIso.mapHomologicalComplex i (.up ℤ)).app P))
      (CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u} _ P hP M hM)
  · have := hflat n
    let := e.toRingHom.toAlgebra
    have : Module.Flat S R := RingHom.Flat.of_bijective e.bijective
    let : Module S (P.X n) := Module.compHom _ e.toRingHom
    have : IsScalarTower S R (P.X n) := .restrictScalars S R _
    exact Module.Flat.trans S R (P.X n)

private lemma isPseudoCoherent_restrictScalars {R S : Type*} [Ring R] [Ring S] (e : S ≃+* R)
    {K : DerivedCategory (ModuleCat R)} (hK : PseudoCoherence.IsPseudoCoherent K) :
    PseudoCoherence.IsPseudoCoherent
      ((ModuleCat.restrictScalars e.toRingHom).mapDerivedCategory.obj K) := by
  let G := ModuleCat.restrictScalars e.toRingHom
  have : G.IsEquivalence := ModuleCat.restrictScalars_isEquivalence_of_ringEquiv e
  obtain ⟨P, ⟨⟨b, _⟩, hf⟩, ⟨i⟩⟩ := hK
  refine ⟨(G.mapHomologicalComplex (.up ℤ)).obj P, ⟨⟨b, inferInstance⟩, fun n ↦ ?_⟩,
    ⟨(G.mapDerivedCategoryFactors.app P).symm ≪≫ G.mapDerivedCategory.mapIso i⟩⟩
  obtain ⟨_, _⟩ := hf n
  have : RingHomInvPair (e.symm : R →+* S) (e : S →+* R) := .of_ringEquiv e.symm
  have : RingHomInvPair (e : S →+* R) (e.symm : R →+* S) := .of_ringEquiv e
  let j : LinearEquiv (e.symm : R →+* S) (σ' := (e : S →+* R)) (P.X n) (G.obj (P.X n)) :=
    { toFun x := x
      invFun x := x
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' r x := by
        change r • x = e (e.symm r) • x
        rw [e.apply_symm_apply] }
  exact ⟨.of_surjective j.toLinearMap j.surjective, .of_equiv j⟩

private lemma isGE_mapDerivedCategory {R A : Type*} [Ring R] [Ring A]
    (G : ModuleCat R ⥤ ModuleCat A) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (X : DerivedCategory (ModuleCat R)) (n : ℤ)
    [DerivedCategory.IsGE X n] : DerivedCategory.IsGE (G.mapDerivedCategory.obj X) n :=
  (DerivedCategory.isGE_iff _ _).2 fun i hi ↦
    (G.map_isZero ((DerivedCategory.isGE_iff X n).1 inferInstance i hi)).of_iso
      ((_root_.DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso G i).app X)

/-- The object `A` of `D(R)`, seen over the lift of `R`, is the lift of `A` as a module over the
lift of `R`. -/
private def liftedScalarsIso {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A) :
    (ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA uM} R).functor.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max uR uA uM} R) 0).obj
          ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max uR uM} A)))) ≅
      DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f)) :=
  let e := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom
  let B := (ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max uR uM} A))
  let B' := (ModuleCat.restrictScalars (liftedRingHom.{uR, uA, uM} f)).obj
    (.of (ULift.{max uR uA uM} A) (ULift.{max uR uA uM} A))
  let i : e.obj B ≃ₗ[ULift.{max uR uA uM} R] B' :=
    { toFun x := ULift.up x.down
      invFun x := ULift.up x.down
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  (e.mapDerivedCategorySingleFunctor 0).app B ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso i.toModuleIso

/-- If `R ⟶ A` is flat, then the lift of `A` has Tor amplitude in `[0, ∞)` over the lift of `R`. -/
private lemma torAbove_liftedScalars_of_flat {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    (f : R →+* A) (hf : f.Flat) :
    TorAbove (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f))) 0 := by
  let e := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom
  have : Module.Flat (ULift.{max uR uA uM} R) (e.obj
      ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max uR uM} A)))) := by
    let := f.toAlgebra
    have : Module.Flat R A := hf
    change Module.Flat (ULift.{max uR uA uM} R) (ULift.{max uR uM} A)
    exact Module.Flat.ulift_left_iff.2 inferInstance
  exact (torAbove_single _).of_iso
    (((e.mapDerivedCategorySingleFunctor 0).app _).symm ≪≫ liftedScalarsIso.{uR, uA, uM} f)

/-- If `A` has Tor amplitude in `[a, ∞)` over `R`, then so has the lift of `A` over the lift of
`R`. -/
private lemma torAbove_liftedScalars {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    (f : R →+* A) (a : ℤ)
    (ha : ∀ (N : ModuleCat.{max uR uA uM} R) (i : ℤ), i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max uR uA uM} (ULift.{max uA uM} R))
        i).obj ((canonTensorMod ((moduleUniverseEquiv.{max uA uM} R).functor.obj N)).obj
          ((moduleUniverseEquiv.{max uA uM} R).functor.mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{max uR uA uM} R) 0).obj
              ((ModuleCat.restrictScalars f).obj
                (ModuleCat.of A (ULift.{max uR uM} A)))))))) :
    TorAbove (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f))) a := by
  let e := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom
  let e₀ := moduleUniverseEquiv.{max uA uM} R
  let r : ULift.{max uR uA uM} R ≃+* ULift.{max uA uM} R :=
    ULift.ringEquiv.trans ULift.ringEquiv.symm
  let G := ModuleCat.restrictScalars.{max uR uA uM} r.toRingHom
  let B := (ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max uR uM} A))
  let G₀ := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uA uM} R ≃+* R).toRingHom
  have h₀ : TorAbove (G₀.mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ 0).obj B)) a :=
    fun N i hi ↦ (ha (e₀.inverse.obj N) i hi).of_iso <|
      (DerivedCategory.homologyFunctor _ i).mapIso
        (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).tensor.obj _).mapIso
          ((DerivedCategory.singleFunctor _ 0).mapIso (e₀.counitIso.app N))).symm
  let j : G.mapDerivedCategory.obj (G₀.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor _ 0).obj B)) ≅
        e.mapDerivedCategory.obj ((DerivedCategory.singleFunctor _ 0).obj B) :=
    G.mapDerivedCategory.mapIso ((G₀.mapDerivedCategorySingleFunctor 0).app B) ≪≫
      (G.mapDerivedCategorySingleFunctor 0).app (G₀.obj B) ≪≫
        ((e.mapDerivedCategorySingleFunctor 0).app B).symm
  exact (h₀.restrictScalars r).of_iso (j ≪≫ liftedScalarsIso.{uR, uA, uM} f)

/-- **Stacks 0A6A.**  The base-change map `RHom_R(K, M) ⊗ᴸ A ⟶ RHom_A(K ⊗ᴸ A, M ⊗ᴸ A)` is an
isomorphism if `K` is perfect, or `A` is perfect over `R`, or `R ⟶ A` is flat, `K` is
pseudo-coherent and `M` is bounded below, or `A` has finite Tor dimension over `R`, `K` is
pseudo-coherent and `M` is bounded below. -/
@[stacks 0E1V "invertibility of the base-change map in each of the four cases", stacks 0A6A]
theorem isIso_derivedHomBaseChange {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]
    (f : R →+* A) (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison (quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]
    (K M : DerivedCategory (ModuleCat.{max uR uA uM} R))
    (h : Perfect.IsPerfect K ∨
      Perfect.IsPerfect ((DerivedCategory.singleFunctor (ModuleCat.{max uR uA uM} R) 0).obj
        ((ModuleCat.restrictScalars f).obj (ModuleCat.of A (ULift.{max uR uM} A)))) ∨
      (f.Flat ∧ PseudoCoherence.IsPseudoCoherent K ∧ ∃ b : ℤ, DerivedCategory.IsGE M b) ∨
      ((∃ a : ℤ, ∀ (N : ModuleCat.{max uR uA uM} R) (i : ℤ), i < a →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max uR uA uM} (ULift.{max uA uM} R))
            i).obj ((canonTensorMod ((moduleUniverseEquiv.{max uA uM} R).functor.obj N)).obj
              ((moduleUniverseEquiv.{max uA uM} R).functor.mapDerivedCategory.obj
                ((DerivedCategory.singleFunctor (ModuleCat.{max uR uA uM} R) 0).obj
                  ((ModuleCat.restrictScalars f).obj
                    (ModuleCat.of A (ULift.{max uR uM} A)))))))) ∧
        PseudoCoherence.IsPseudoCoherent K ∧ ∃ b : ℤ, DerivedCategory.IsGE M b)) :
    IsIso (ExtensionOfScalars.derivedHomBaseChange.{uR, uA, uM} f F comparison K M) := by
  let e := ModuleCat.restrictScalars.{max uR uA uM}
    (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom
  have hpc (h : PseudoCoherence.IsPseudoCoherent K ∧ ∃ b : ℤ, DerivedCategory.IsGE M b) :
      PseudoCoherence.IsPseudoCoherent (e.mapDerivedCategory.obj K) ∧
        ∃ b : ℤ, DerivedCategory.IsGE (e.mapDerivedCategory.obj M) b := by
    obtain ⟨hK, b, _⟩ := h
    exact ⟨isPseudoCoherent_restrictScalars _ hK, b, isGE_mapDerivedCategory e M b⟩
  suffices ∃ a, Perfect.IsPerfect (e.mapDerivedCategory.obj K) ∨
      Perfect.IsPerfect (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f))) ∨
        (PseudoCoherence.IsPseudoCoherent (e.mapDerivedCategory.obj K) ∧
          (∃ b : ℤ, DerivedCategory.IsGE (e.mapDerivedCategory.obj M) b) ∧
            TorAbove (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f))) a) by
    obtain ⟨a, ha⟩ := this
    have : IsIso (diagonal (DerivedCategory.Q.obj (scalars (liftedRingHom.{uR, uA, uM} f)))
        ((ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA uM} R).functor.obj M)
        ((ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA uM} R).functor.obj K)) :=
      DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal _ (e.mapDerivedCategory.obj M)
        (e.mapDerivedCategory.obj K) a ha
    exact isIso_derivedHomBaseChange_of_isIso_diagonal f F comparison K M
  rcases h with hK | hA | ⟨hf, h⟩ | ⟨⟨a, ha⟩, h⟩
  · exact ⟨0, .inl (Perfect.isPerfect_restrictScalars_ringEquiv _ K hK)⟩
  · exact ⟨0, .inr (.inl (Perfect.isPerfect_of_iso (liftedScalarsIso.{uR, uA, uM} f).symm
      (Perfect.isPerfect_restrictScalars_ringEquiv _ _ hA)))⟩
  · exact ⟨0, .inr (.inr ⟨(hpc h).1, (hpc h).2, torAbove_liftedScalars_of_flat.{uR, uA, uM} f hf⟩)⟩
  · exact ⟨a, .inr (.inr ⟨(hpc h).1, (hpc h).2, torAbove_liftedScalars.{uR, uA, uM} f a ha⟩)⟩

end Cases

end DCAG.DerivedHom.BaseChangeIso

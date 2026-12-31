/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/QuasicoherentDerivedEquivalenceCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareSubmodules
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineEtaleDerivedCoheratorPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCoheratorQuasiInverse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.OpenSubspaceDerivedRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestrictionNaturality
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.DerivedEtale
import Preliminaries.Tags.StacksAttribute

/-!
# A criterion for the equivalence of `D(QCoh(𝒪_X))` and `D_QCoh(𝒪_X)`

Let `X` be a quasi-compact quasi-separated algebraic space. Suppose that for every étale `g : V ⟶ X`
with `V` affine `Rg_*` is computed by `g_*` on K-injective complexes of quasi-coherent modules. It
is enough that the counit of `D(ι) ⊣ RQ_X` is an isomorphism at every `M` in `D_QCoh(𝒪_X)`. This is
shown for `M` that vanish on an open subspace `W`, by descending induction on `W` along elementary
distinguished squares.

## Main definitions

* `AlgebraicGeometry.Space.VanishesOn`: `M` vanishes on the open subspace `W`.
* `AlgebraicGeometry.Space.IsGoodForCoherator`: the counit is an isomorphism at `M`.
* `AlgebraicGeometry.Space.CoheratorClaim`: the counit is an isomorphism at every `M` that vanishes
  on `W`.
* `AffineEtaleChartsDerivedPushforwardComputedOnKInjectives`: the condition on `X`.

## Main results

* `AlgebraicGeometry.Space.coheratorClaim_step`: the induction step.
* `AlgebraicGeometry.Space.quasicoherentDerivedComparison_isEquivalence_of_forall_affineEtale`: the
  equivalence.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 09IT](https://stacks.math.columbia.edu/tag/09IT)
* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.PushforwardMayerVietoris

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_hasDerivedCategory
  DCAG.ModulesOnACategory.ChaoticComparison.sheafOfModules_isGrothendieckAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat
  hasRightDerivedFunctor_mapHomotopyCategory_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Generalities -/

/-- Let `F` be an exact functor that is isomorphic to the identity. If `F` maps an object of the
derived category to zero, then the object is zero. -/
lemma isZero_of_isZero_mapDerivedCategory_obj_of_iso_id {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {F : C ⥤ C} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (e : F ≅ 𝟭 C) (M : DerivedCategory C)
    (h : IsZero (F.mapDerivedCategory.obj M)) : IsZero M := by
  have h' : IsZero ((𝟭 C).mapDerivedCategory.obj M) :=
    h.of_iso ((DCAG.Homology.mapDerivedCategoryIsoOfIso _ _ e).symm.app M)
  refine h'.of_iso ((DerivedCategory.Q.objObjPreimageIso M).symm ≪≫
    DerivedCategory.Q.mapIso ((Functor.mapHomologicalComplexIdIso C _).app _).symm ≪≫
    (𝟭 C).mapDerivedCategoryFactors.symm.app _ ≪≫
    (𝟭 C).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso M))

/-- If `A ⟶ X ⊞ Y` is an isomorphism and `X` is zero, then `A ⟶ Y` is an isomorphism. -/
lemma isIso_of_isIso_biprod_lift {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y) (hX : IsZero X) (hfg : IsIso (biprod.lift f g)) :
    IsIso g := by
  have : IsIso (biprod.snd : X ⊞ Y ⟶ Y) :=
    ⟨⟨biprod.inr, by
      apply biprod.hom_ext <;>
        simp only [Category.assoc, BinaryBicone.inr_fst, BinaryBicone.inr_snd, comp_zero,
          Category.comp_id, Category.id_comp]
      exact hX.eq_of_tgt _ _, by simp⟩⟩
  have h : g = biprod.lift f g ≫ biprod.snd := by simp
  rw [h]
  infer_instance

/-- The derived category of modules on an algebraic space without points is zero. -/
lemma isZero_derivedCategory_of_isEmpty_points (Y : AlgebraicSpaces B S hS)
    (hY : IsEmpty (points B S hS Y.1)) (N : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) :
    IsZero N := by
  have hK : IsZero (DerivedCategory.Q.objPreimage N) := by
    rw [IsZero.iff_id_eq_zero]
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    exact (isZero_of_stalkSet_subsingleton B S hS Y _
      (fun p => (hY.false p.image).elim)).eq_of_src _ _
  exact (DerivedCategory.Q.map_isZero hK).of_iso (DerivedCategory.Q.objObjPreimageIso N).symm

/-! ### Open subspaces -/

section OpenSubspace

variable (X : AlgebraicSpaces B S hS)

/-- The inclusion of an open subspace `W` in `X` is a monomorphism. -/
instance mono_openSubspaceHom {W : Subfunctor X.1} (hW : IsOpenSubspace B S hS W) :
    Mono (openSubspaceHom B S hS _ hW) :=
  have : Mono ((ObjectProperty.ι _).map (openSubspaceHom B S hS _ hW)) :=
    (inferInstance : Mono W.ι)
  (ObjectProperty.ι _).mono_of_mono_map this

/-- The restriction of `M` to the open subspace `W` is zero. -/
def VanishesOn {W : Subfunctor X.1} (hW : IsOpenSubspace B S hS W)
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  letI := etaleModulePullback_additive.{u, u} B S hS (openSubspaceHom B S hS _ hW)
    (isEtale_openSubspaceHom B S hS _ hW)
  letI := preservesFiniteLimits_etaleModulePullback B S hS (openSubspaceHom B S hS _ hW)
    (isEtale_openSubspaceHom B S hS _ hW)
  letI := preservesFiniteColimits_etaleModulePullback B S hS (openSubspaceHom B S hS _ hW)
    (isEtale_openSubspaceHom B S hS _ hW)
  IsZero ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS _ hW)
    (isEtale_openSubspaceHom B S hS _ hW)).mapDerivedCategory.obj M)

end OpenSubspace

/-! ### The condition on the counit -/

section Good

variable (X : AlgebraicSpaces B S hS)

/-- The counit of `D(ι) ⊣ RQ_X` is an isomorphism at `M`. -/
def IsGoodForCoherator (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) : Prop :=
  IsIso ((spaceDerivedInclusionAdjunction B S hS X).counit.app M)

variable {X}

/-- The condition `IsGoodForCoherator` is invariant under isomorphisms. -/
lemma isGoodForCoherator_of_iso {M N : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (e : M ≅ N) (h : IsGoodForCoherator B S hS X M) : IsGoodForCoherator B S hS X N :=
  (NatTrans.isIso_app_iff_of_iso _ e).1 h

/-- The zero object satisfies `IsGoodForCoherator`. -/
lemma isGoodForCoherator_of_isZero {M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (h : IsZero M) : IsGoodForCoherator B S hS X M :=
  have : (spaceDerivedCoherator B S hS X).Additive :=
    (spaceDerivedInclusionAdjunction B S hS X).right_adjoint_additive
  ((spaceDerivedCoherator B S hS X ⋙
    (quasicoherentSheavesι B S hS X).mapDerivedCategory).map_isZero h).isIso h _

/-- If the second and the third object of a distinguished triangle satisfy `IsGoodForCoherator`,
then so does the first. -/
lemma isGoodForCoherator_of_triangle
    (T : Triangle (DerivedCategory (Modules.{u, u} B S hS X.1 X.2))) (hT : T ∈ distTriang _)
    (h₂ : IsGoodForCoherator B S hS X T.obj₂) (h₃ : IsGoodForCoherator B S hS X T.obj₃) :
    IsGoodForCoherator B S hS X T.obj₁ := by
  let adj := spaceDerivedInclusionAdjunction B S hS X
  let : (spaceDerivedCoherator B S hS X).CommShift ℤ := adj.rightAdjointCommShift ℤ
  let : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  let : (spaceDerivedCoherator B S hS X).IsTriangulated := adj.isTriangulated_rightAdjoint
  exact DCAG.DerivedQCoh.isIso_app₁_of_isIso_app₂₃
    (spaceDerivedCoherator B S hS X ⋙ (quasicoherentSheavesι B S hS X).mapDerivedCategory) (𝟭 _)
    adj.counit T hT h₂ h₃

/-- If the first and the second object of a distinguished triangle have quasi-coherent cohomology,
then so has the third. -/
lemma derivedQuasicoherentProperty_of_triangle
    (T : Triangle (DerivedCategory (Modules.{u, u} B S hS X.1 X.2))) (hT : T ∈ distTriang _)
    (h₁ : derivedQuasicoherentProperty B S hS X T.obj₁)
    (h₂ : derivedQuasicoherentProperty B S hS X T.obj₂) :
    derivedQuasicoherentProperty B S hS X T.obj₃ := by
  have := quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS X.1 X.2
  obtain ⟨N, hN, ⟨e⟩⟩ :=
    (derivedQuasicoherentProperty B S hS X).ext_of_isTriangulatedClosed₃' T hT h₁ h₂
  exact derivedCategoryB_quasicoherent_of_iso B S hS X e.symm hN

end Good

/-! ### Restrictions along composites, and the Mayer–Vietoris triangle -/

section Restriction

/-- If the restriction of `N` along `b` is zero, then so is the restriction along `a ≫ b`. -/
lemma isZero_mapDerivedCategory_etaleModulePullback_comp {T U Y : AlgebraicSpaces B S hS}
    (a : T ⟶ U) (b : U ⟶ Y) (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom)
    (hab : IsEtale B S hS (a ≫ b).hom) (N : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (h : IsZero ((etaleModulePullback.{u, u} B S hS b hb).mapDerivedCategory.obj N)) :
    IsZero ((etaleModulePullback.{u, u} B S hS (a ≫ b) hab).mapDerivedCategory.obj N) :=
  ((etaleModulePullback.{u, u} B S hS a ha).mapDerivedCategory.map_isZero h).of_iso
    ((DCAG.Homology.mapDerivedCategoryIsoOfIso _ _
        (etaleModulePullbackCompIso B S hS a b ha hb hab).symm).app N ≪≫
      (Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS b hb)
        (etaleModulePullback.{u, u} B S hS a ha)).app N)

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square and `M` a complex on `W` whose
restriction to `U` is zero. Then `M` is the derived direct image of its restriction to `V`. -/
theorem isIso_derivedUnitEtale_of_isZero_restrict_open
    (M : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (h : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj M)) :
    IsIso ((derivedUnitOfNatTrans (edsAdjEtale B S hS hsq).unit
      (edsDerivedRestrictPushEtale B S hS hsq)
      (edsTotalRightDerivedUnitEtale B S hS hsq)).app M) := by
  obtain ⟨δ, hT⟩ :=
    exists_mem_distTriang_edsDerivedRestrictPushMayerVietorisLowerShriek B S hS hsq M
  have hU : IsZero ((edsDerivedRestrictPushOpen B S hS hsq).obj M) :=
    isZero_derivedRestrictPush_of_isZero B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq) _ (edsTotalRightDerivedUnitOpen B S hS hsq) inferInstance M h
  have hP : IsZero ((edsDerivedRestrictPushInter B S hS hsq).obj M) :=
    isZero_derivedRestrictPush_of_isZero B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq) _ (edsTotalRightDerivedUnitInter B S hS hsq) inferInstance M
      (isZero_mapDerivedCategory_etaleModulePullback_comp B S hS (edsFst B S hS hsq)
        (edsOpenHom B S hS hsq) (isEtale_edsFst B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) M h)
  have h₁ := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hP
  exact isIso_of_isIso_biprod_lift _ _ hU h₁

end Restriction

/-! ### The induction step -/

section Step

variable (X : AlgebraicSpaces B S hS)

/-- A complex that vanishes on the whole algebraic space is zero. -/
lemma isZero_of_vanishesOn_top (hW : IsOpenSubspace B S hS (⊤ : Subfunctor X.1))
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (h : VanishesOn B S hS X hW M) :
    IsZero M := by
  let k := openSubspaceHom B S hS _ hW
  have hk : IsEtale B S hS k.hom := isEtale_openSubspaceHom B S hS _ hW
  have : IsIso ((ObjectProperty.ι _).map k) := (inferInstance : IsIso (⊤ : Subfunctor X.1).ι)
  have : IsIso k := isIso_of_fully_faithful (ObjectProperty.ι _) k
  have : IsIso (inv k).hom := (inferInstance : IsIso ((ObjectProperty.ι _).map (inv k)))
  have hinv : IsEtale B S hS (inv k).hom := isEtale_of_isIso B S hS _
  have hid : IsEtale B S hS (𝟙 X : X ⟶ X).hom := isEtale_of_isIso B S hS _
  have hcomp : IsEtale B S hS (inv k ≫ k).hom := by rw [IsIso.inv_hom_id]; exact hid
  have h₁ := isZero_mapDerivedCategory_etaleModulePullback_comp B S hS (inv k) k hinv hk hcomp M h
  refine isZero_of_isZero_mapDerivedCategory_obj_of_iso_id (etaleModulePullbackIdIso B S hS hid) M
    (h₁.of_iso ?_)
  exact (DCAG.Homology.mapDerivedCategoryIsoOfIso _ _
    (eqToIso (etaleModulePullback_congr B S hS hcomp hid (IsIso.inv_hom_id k)))).symm.app M

/-- The condition on `X` that for every étale `g : V ⟶ X` with `V` affine some right derived functor
of the direct image is computed by `g_*` on K-injective complexes of quasi-coherent modules. -/
def AffineEtaleChartsDerivedPushforwardComputedOnKInjectives : Prop :=
  ∀ (V : AlgebraicSpaces B S hS) (g : V ⟶ X), IsEtale B S hS g.hom → IsAffineSpace B S hS V.1 →
    ∃ (Rj : DerivedCategory (Modules.{u, u} B S hS V.1 V.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
      (βj : (modulePushforward B S hS g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj),
      Rj.IsRightDerivedFunctor βj
          (HomotopyCategory.quasiIso (Modules.{u, u} B S hS V.1 V.2) (ComplexShape.up ℤ)) ∧
        DerivedPushforwardComputedOnKInjectives B S hS g Rj βj

/-- Every object of `D_QCoh(𝒪_X)` that vanishes on the open subspace `W` satisfies
`IsGoodForCoherator`. -/
def CoheratorClaim {W : Subfunctor X.1} (hW : IsOpenSubspace B S hS W) : Prop :=
  ∀ M, derivedQuasicoherentProperty B S hS X M → VanishesOn B S hS X hW M →
    IsGoodForCoherator B S hS X M

attribute [local instance] hasRightDerivedFunctor_modulePushforward

/-- Let `W₁ ⊆ W₂` be open subspaces of `X` that are the open member of an elementary distinguished
square on `W₂`. If `M` vanishes on `W₁`, then the restriction of `M` to `W₂` vanishes on the open
member of the square. -/
private theorem isZero_restrict_edsOpen_of_vanishesOn {W₁ W₂ : Subfunctor X.1}
    (hW₁ : IsOpenSubspace B S hS W₁) (hW₂ : IsOpenSubspace B S hS W₂) (hle : W₁ ≤ W₂)
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : V ⟶ W₂.toFunctor}
    (hsq : IsElementaryDistinguishedSquare B S hS hW₂.1
      (Subfunctor.range (Subfunctor.homOfLe hle)) f)
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hvan : VanishesOn B S hS X hW₁ M) :
    IsZero ((etaleModulePullback.{u, u} B S hS
        (edsOpenHom B S hS (W := openSubspaceSpace B S hS _ hW₂) hsq)
        (isEtale_edsOpenHom B S hS (W := openSubspaceSpace B S hS _ hW₂)
          hsq)).mapDerivedCategory.obj
      ((etaleModulePullback.{u, u} B S hS (openSubspaceHom B S hS _ hW₂)
        (isEtale_openSubspaceHom B S hS _ hW₂)).mapDerivedCategory.obj M)) := by
  let k := openSubspaceHom B S hS _ hW₂
  have hk : IsEtale B S hS k.hom := isEtale_openSubspaceHom B S hS _ hW₂
  let o := edsOpenHom B S hS (W := openSubspaceSpace B S hS _ hW₂) hsq
  have ho : IsEtale B S hS o.hom := isEtale_edsOpenHom B S hS _
  let r := asIso (Subfunctor.toRange (Subfunctor.homOfLe hle))
  let e : edsOpen B S hS (W := openSubspaceSpace B S hS _ hW₂) hsq ⟶
    openSubspaceSpace B S hS _ hW₁ := ObjectProperty.homMk r.inv
  have : IsIso e.hom := (inferInstance : IsIso r.inv)
  have heq : o ≫ k = e ≫ openSubspaceHom B S hS _ hW₁ := by
    apply ObjectProperty.hom_ext
    change (Subfunctor.range (Subfunctor.homOfLe hle)).ι ≫ W₂.ι = r.inv ≫ W₁.ι
    rw [← r.cancel_iso_hom_left, Iso.hom_inv_id_assoc, asIso_hom, ← Category.assoc,
      Subfunctor.toRange_ι, Subfunctor.homOfLe_ι]
  have hok : IsEtale B S hS (o ≫ k).hom := isEtale_comp B S hS ho hk
  exact (isZero_mapDerivedCategory_etaleModulePullback_comp B S hS e _ (isEtale_of_isIso B S hS _)
      (isEtale_openSubspaceHom B S hS _ hW₁) (heq ▸ hok) M hvan).of_iso <|
    (Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS k hk)
      (etaleModulePullback.{u, u} B S hS o ho)).symm.app M ≪≫
    (DCAG.Homology.mapDerivedCategoryIsoOfIso _ _
      (etaleModulePullbackCompIso B S hS o k ho hk hok)).app M ≪≫
    (DCAG.Homology.mapDerivedCategoryIsoOfIso _ _
      (eqToIso (etaleModulePullback_congr B S hS hok (heq ▸ hok) heq))).app M

section Composite

variable {X} {Y Z : AlgebraicSpaces B S hS}

/-- Let `f : Z ⟶ Y` and `k : Y ⟶ X` be étale and `Rk`, `Rj` right derived functors of the direct
images along `k` and `k ∘ f`. Then `Rk(Rf_*(N|_Z)) ≅ Rj(M|_Z)` for `N = M|_Y`. -/
private theorem nonempty_iso_derivedPushforward_restrict_comp (f : Z ⟶ Y)
    (hf : IsEtale B S hS f.hom) (k : Y ⟶ X) (hk : IsEtale B S hS k.hom)
    (hg : IsEtale B S hS (f ≫ k).hom)
    (Rf : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (βf : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    [Rf.IsRightDerivedFunctor βf
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))]
    (Rk : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (βk : (modulePushforward B S hS k).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rk)
    [Rk.IsRightDerivedFunctor βk
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))]
    (Rj : DerivedCategory (Modules.{u, u} B S hS Z.1 Z.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (βj : (modulePushforward B S hS (f ≫ k)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor βj
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Z.1 Z.2) (ComplexShape.up ℤ))]
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    Nonempty (Rk.obj (Rf.obj ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategory.obj
        ((etaleModulePullback.{u, u} B S hS k hk).mapDerivedCategory.obj M))) ≅
      Rj.obj ((etaleModulePullback.{u, u} B S hS (f ≫ k) hg).mapDerivedCategory.obj M)) := by
  have := isRightDerivedFunctor_pushThenPushUnit B S hS f hf k Rf βf Rk βk
  let e : Rf ⋙ Rk ≅ Rj :=
    Functor.rightDerivedNatIso _ _ (pushThenPushUnit B S hS f k Rf βf Rk βk) βj
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight (DCAG.Homology.mapHomotopyCategoryIso
        (modulePushforwardCompIso B S hS f k) (ComplexShape.up ℤ)) DerivedCategory.Qh)
  exact ⟨e.app _ ≪≫ Rj.mapIso
    ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS k hk)
        (etaleModulePullback.{u, u} B S hS f hf)).symm.app M ≪≫
      (DCAG.Homology.mapDerivedCategoryIsoOfIso _ _
        (etaleModulePullbackCompIso B S hS f k hf hk hg)).app M)⟩

/-- Let `k : Y ⟶ X` be étale and `(U ⊆ Y, V ⟶ Y)` an elementary distinguished square. If the
restriction of `M` to `Y` vanishes on `U`, then the derived direct image of `M|_Y` along `k` is that
of `M|_V` along `V ⟶ X`. -/
private theorem nonempty_iso_derivedRestrictPush_of_isZero {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Uo : Subfunctor Y.1} {f : V ⟶ Y.1} (hsq : IsElementaryDistinguishedSquare B S hS Y.2 Uo f)
    (k : Y ⟶ X) (hk : IsEtale B S hS k.hom)
    (hg : IsEtale B S hS (edsEtaleHom B S hS hsq ≫ k).hom)
    (Rj : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (βj : (modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ k)).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rj.IsRightDerivedFunctor βj (HomotopyCategory.quasiIso
      (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2) (ComplexShape.up ℤ))]
    (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hM : IsZero ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
      (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj
        ((etaleModulePullback.{u, u} B S hS k hk).mapDerivedCategory.obj M))) :
    Nonempty ((((etaleModulePullback.{u, u} B S hS k hk ⋙
        modulePushforward B S hS k).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))).obj M ≅
      Rj.obj ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq ≫ k)
        hg).mapDerivedCategory.obj M)) := by
  have hf := isEtale_edsEtaleHom B S hS hsq
  have hu := isIso_derivedUnitEtale_of_isZero_restrict_open B S hS hsq _ hM
  let Rk := ((modulePushforward B S hS k).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh (HomotopyCategory.quasiIso _ _)
  let βk := ((modulePushforward B S hS k).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh (HomotopyCategory.quasiIso _ _)
  let Rf := ((modulePushforward B S hS (edsEtaleHom B S hS hsq)).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ _)
  let βf := ((modulePushforward B S hS (edsEtaleHom B S hS hsq)).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ _)
  have := isRightDerivedFunctor_restrictThenPushUnit B S hS k hk Rk βk
  have := isRightDerivedFunctor_restrictThenPushUnit B S hS _ hf Rf βf
  obtain ⟨e⟩ :=
    nonempty_iso_derivedPushforward_restrict_comp B S hS _ hf k hk hg Rf βf Rk βk Rj βj M
  exact ⟨(Functor.rightDerivedUnique _ _ (Functor.totalRightDerivedUnit _ _ _)
      (restrictThenPushUnit B S hS k hk Rk βk) (HomotopyCategory.quasiIso _ _)).app M ≪≫
    Rk.mapIso (@asIso _ _ _ _ _ hu ≪≫ (Functor.rightDerivedUnique _ _
      (edsTotalRightDerivedUnitEtale B S hS hsq) (restrictThenPushUnit B S hS _ hf Rf βf)
      (HomotopyCategory.quasiIso _ _)).app _) ≪≫ e⟩

end Composite

/-- The direct image along a morphism from an affine algebraic space to a quasi-separated one
preserves quasi-coherence. -/
theorem pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
    {V : AlgebraicSpaces B S hS} (g : V ⟶ X) (hV : IsAffineSpace B S hS V.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    PushforwardPreservesQuasicoherence B S hS g := fun M hM =>
  isQuasicoherentOnSite_modulePushforward_of_qcqs B S hS g
    (isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs hV.isQuasiCompactSpace g.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS V.2
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hV) g.hom) M hM

/-- Let `(W₁ ⊆ W₂, V ⟶ W₂)` be an elementary distinguished square of open subspaces with `V` affine.
Then `CoheratorClaim` for `W₂` implies it for `W₁`. -/
theorem coheratorClaim_step
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hcrit : AffineEtaleChartsDerivedPushforwardComputedOnKInjectives B S hS X)
    {W₁ W₂ : Subfunctor X.1} (hW₁ : IsOpenSubspace B S hS W₁) (hW₂ : IsOpenSubspace B S hS W₂)
    (hle : W₁ ≤ W₂) {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : V ⟶ W₂.toFunctor)
    (hV : IsAffineSpace B S hS V)
    (hsq : IsElementaryDistinguishedSquare B S hS hW₂.1
      (Subfunctor.range (Subfunctor.homOfLe hle)) f)
    (h₂ : CoheratorClaim B S hS X hW₂) : CoheratorClaim B S hS X hW₁ := by
  intro M hM hvan
  let Y := openSubspaceSpace B S hS _ hW₂
  let k := openSubspaceHom B S hS _ hW₂
  have hk : IsEtale B S hS k.hom := isEtale_openSubspaceHom B S hS _ hW₂
  let g := edsEtaleHom B S hS (W := Y) hsq ≫ k
  have hg : IsEtale B S hS g.hom :=
    isEtale_comp B S hS (isEtale_edsEtaleHom B S hS (W := Y) hsq) hk
  -- the cone of `M ⟶ Rk_*(M|_{W₂})` vanishes on `W₂`
  let Φ := (etaleModulePullback.{u, u} B S hS k hk ⋙ modulePushforward B S hS k).mapHomotopyCategory
    (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let Rk := Φ.totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))
  let αk := Φ.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))
  obtain ⟨G, _, _, hT⟩ := distinguished_cocone_triangle
    ((derivedUnitOfNatTrans (etaleModulePullbackAdjunction B S hS k hk).unit Rk αk).app M)
  have hGvan : VanishesOn B S hS X hW₂ G := Triangle.isZero₃_of_isIso₁ _
    ((etaleModulePullback.{u, u} B S hS k hk).mapDerivedCategory.map_distinguished _ hT)
    (isIso_mapDerivedCategory_map_derivedUnitOfNatTrans_of_mono B S hS k hk Rk αk M)
  -- `Rk_*(M|_{W₂})` is the derived direct image of `M|_V`
  obtain ⟨Rj, βj, hRj, H⟩ := hcrit (edsEtale B S hS (W := Y) hsq) g hg hV
  obtain ⟨hPj, hGj⟩ := derivedQuasicoherentProperty_and_isIso_counit_derivedPushforward B S hS
    g hg hV (pushforwardPreservesQuasicoherence_of_isAffineSpace_of_isAbsolutelyQuasiSeparated
      B S hS X g hV hXqs) Rj βj H _ (derivedQuasicoherent_etaleModulePullback B S hS g hg M hM)
  obtain ⟨e⟩ := nonempty_iso_derivedRestrictPush_of_isZero B S hS (Y := Y) hsq k hk hg Rj βj M
    (isZero_restrict_edsOpen_of_vanishesOn B S hS X hW₁ hW₂ hle hsq M hvan)
  exact isGoodForCoherator_of_triangle B S hS _ hT (isGoodForCoherator_of_iso B S hS e.symm hGj)
    (h₂ G (derivedQuasicoherentProperty_of_triangle B S hS _ hT hM
      (derivedCategoryB_quasicoherent_of_iso B S hS X e.symm hPj)) hGvan)

end Step

/-! ### The induction -/

section Induction

variable (X : AlgebraicSpaces B S hS)

/-- The statement `CoheratorClaim` holds for the whole algebraic space. -/
lemma coheratorClaim_top (hW : IsOpenSubspace B S hS (⊤ : Subfunctor X.1)) :
    CoheratorClaim B S hS X hW := fun M _ h =>
  isGoodForCoherator_of_isZero B S hS (isZero_of_vanishesOn_top B S hS X hW M h)

/-- Every object of `D_QCoh(𝒪_X)` satisfies `IsGoodForCoherator`. -/
theorem coheratorClaim_sheafify_bot
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hcrit : AffineEtaleChartsDerivedPushforwardComputedOnKInjectives B S hS X) :
    CoheratorClaim B S hS X (isOpenSubspace_sheafify_bot B S hS X.1 X.2) := by
  have hW₀ := isOpenSubspace_sheafify_bot B S hS X.1 X.2
  have hW₀qc : IsQuasiCompactSpace B S hS
      ((⊥ : Subfunctor X.1).sheafify (BigFppfOver.topology B S hS)).toFunctor := by
    let := pointTopology B S hS
      ((⊥ : Subfunctor X.1).sheafify (BigFppfOver.topology B S hS)).toFunctor
    have := isEmpty_points_sheafify_bot B S hS X.1
    exact (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hW₀.1).2 inferInstance
  have key := qcqs_induction_on_enlargement B S hS X hXqc hXqs _ hW₀ hW₀qc
    (fun D => ∀ hD : IsOpenSubspace B S hS D, CoheratorClaim B S hS X hD →
      CoheratorClaim B S hS X hW₀)
    (fun _ h => h)
    (fun W₁ W₂ hW₁ hW₂ _ _ hle _ _ f hV hsq hP _ h₂ =>
      hP hW₁ (coheratorClaim_step B S hS X hXqs hcrit hW₁ hW₂ hle f hV hsq h₂))
  exact key (isOpenSubspace_top X.2) (coheratorClaim_top B S hS X _)

/-- Every complex vanishes on the empty open subspace. -/
lemma vanishesOn_sheafify_bot (M : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    VanishesOn B S hS X (isOpenSubspace_sheafify_bot B S hS X.1 X.2) M :=
  isZero_derivedCategory_of_isEmpty_points B S hS _ (isEmpty_points_sheafify_bot B S hS X.1) _

/-- Let `X` be a quasi-compact quasi-separated algebraic space. Suppose that for every étale `g : V
⟶ X` with `V` affine, some right derived functor of the direct image is computed by `g_*` on
K-injective complexes of quasi-coherent modules. Then `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an
equivalence.

By `DCAG.DerivedCoherator.isIso_pushforwardSquareComparison_iff` the condition means that the
derived direct images of quasi-coherent modules and of all modules agree. The Stacks Project asks
this for the étale maps from affine `V` to every quasi-compact open subspace of `X`, here it is
asked for `X` only. The condition is weaker, and the statement implies the printed one. -/
@[stacks 09TG "equivalence clause"]
theorem quasicoherentDerivedComparison_isEquivalence_of_forall_affineEtale
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hcrit : AffineEtaleChartsDerivedPushforwardComputedOnKInjectives B S hS X) :
    (quasicoherentDerivedComparison B S hS X.1 X.2).IsEquivalence :=
  quasicoherentDerivedComparison_isEquivalence_of_isIso_counit B S hS X fun M hM =>
    coheratorClaim_sheafify_bot B S hS X hXqc hXqs hcrit M hM
      (vanishesOn_sheafify_bot B S hS X M)

end Induction

end AlgebraicGeometry.Space

end

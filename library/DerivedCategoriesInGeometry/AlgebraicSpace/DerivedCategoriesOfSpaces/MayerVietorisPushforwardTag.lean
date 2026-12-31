/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisPushforwardTag.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisPushforward
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# The Mayer–Vietoris triangle of direct images

Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme `S`,
let `P = U ×_X V`, and let `(-)|_Y` and `j_{Y,*}` be restriction and direct image of modules along
`j_Y : Y ⟶ X`.  An `𝒪_X`-module `F` has a short exact sequence

`0 ⟶ F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P ⟶ 0`,

and an object `E` of `D(𝒪_X)` has a distinguished triangle

`E ⟶ Rj_{U,*}E|_U ⊕ Rj_{V,*}E|_V ⟶ Rj_{P,*}E|_P ⟶ E[1]`.

## Main definitions

* `CategoryTheory.PushforwardMayerVietoris.rightDerivedCochainComparison`: the comparison
  `Q(Φ K) ⟶ RΦ(Q K)`, natural in the complex `K`
* `CategoryTheory.PushforwardMayerVietoris.derivedUnitOfNatTrans`: the map `𝟭 ⟶ RΦ` that a natural
  map `𝟭 ⟶ Φ` induces, for an additive functor `Φ` that need not be exact
* `AlgebraicGeometry.Space.edsDerivedRestrictPushOpen`,
  `AlgebraicGeometry.Space.edsDerivedRestrictPushEtale`,
  `AlgebraicGeometry.Space.edsDerivedRestrictPushInter`: the functors `Rj_{Y,*}((-)|_Y)`

## Main results

* `CategoryTheory.PushforwardMayerVietoris.exists_mem_distTriang_derivedUnitBiprod`
* `AlgebraicGeometry.Space.shortExact_edsRestrictPushMayerVietorisLowerShriek`
* `AlgebraicGeometry.Space.exists_mem_distTriang_edsDerivedRestrictPushMayerVietorisLowerShriek`

## Implementation notes

The maps in the statements are written out: a definition for them makes unification exceed the
heartbeat limit.

## References

* [Stacks Project, Tag 08GW](https://stacks.math.columbia.edu/tag/08GW)
* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Pretriangulated

universe w v u

namespace CategoryTheory.PushforwardMayerVietoris

/-! ### The comparison `Q(Φ K) ⟶ RΦ(Q K)` -/

section Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {Φ Ψ : A ⥤ A} [Φ.Additive] [Ψ.Additive]

/-- For a right derived functor `RΦ` of an additive functor `Φ`, the comparison `Q(Φ K) ⟶ RΦ(Q K)`,
natural in the complex `K`. -/
def rightDerivedCochainComparison (Φ : A ⥤ A) [Φ.Additive]
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) :
    Φ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RΦ :=
  Functor.whiskerLeft (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
      (DerivedCategory.quotientCompQhIso A).inv ≫
    Functor.whiskerRight (Φ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv
      DerivedCategory.Qh ≫
    Functor.whiskerLeft (HomotopyCategory.quotient A (ComplexShape.up ℤ)) α ≫
    Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).hom RΦ

/-- The component of `rightDerivedCochainComparison` at a complex `K`, in terms of `α`. -/
lemma rightDerivedCochainComparison_app (Φ : A ⥤ A) [Φ.Additive]
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) (K : CochainComplex A ℤ) :
    (rightDerivedCochainComparison Φ RΦ α).app K =
      (DerivedCategory.quotientCompQhIso A).inv.app
          ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
            ((Φ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) ≫
          α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) ≫
            RΦ.map ((DerivedCategory.quotientCompQhIso A).hom.app K) :=
  rfl

/-- The isomorphism `Q(Φ I) ≅ RΦ(Q I)` at a complex `I` where the comparison `α` is an isomorphism,
for example a K-injective one. -/
def rightDerivedCochainComparisonIso (Φ : A ⥤ A) [Φ.Additive]
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) (I : CochainComplex A ℤ)
    (hI : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) :
    DerivedCategory.Q.obj ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      RΦ.obj (DerivedCategory.Q.obj I) :=
  (DerivedCategory.quotientCompQhIso A).symm.app
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≪≫
    DerivedCategory.Qh.mapIso
      ((Φ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app I) ≪≫
    @asIso _ _ _ _ (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) hI ≪≫
    RΦ.mapIso ((DerivedCategory.quotientCompQhIso A).app I)

/-- The forward map of `rightDerivedCochainComparisonIso` is the component of
`rightDerivedCochainComparison`. -/
lemma rightDerivedCochainComparisonIso_hom (Φ : A ⥤ A) [Φ.Additive]
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) (I : CochainComplex A ℤ)
    (hI : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) :
    (rightDerivedCochainComparisonIso Φ RΦ α I hI).hom =
      (rightDerivedCochainComparison Φ RΦ α).app I :=
  rfl

/-- If K-injective resolutions exist, the comparison of a right derived functor is an isomorphism at
a K-injective complex. -/
lemma isIso_rightDerivedComparison_app_of_isKInjective
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (J : CochainComplex A ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (Φ : A ⥤ A) [Φ.Additive] (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ)
    (hRΦ : RΦ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) := by
  have := hRΦ
  have := hI
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
    DerivedCategory.Qh RΦ α I inferInstance

omit [HasDerivedCategory A] in
/-- The functors that `Φ` and `Ψ` induce on complexes and on the homotopy category are compatible
with a natural transformation `Φ ⟶ Ψ`. -/
lemma comp_mapHomotopyCategoryFactors_inv_app (d : Φ ⟶ Ψ) (K : CochainComplex A ℤ) :
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex d (ComplexShape.up ℤ)).app K) ≫
      (Ψ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K =
      (Φ.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K ≫
        (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ)).app
          ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparisons `Q(Φ K) ⟶ RΦ(Q K)` and `Q(Ψ K) ⟶ RΨ(Q K)` are compatible with a natural
transformation `Φ ⟶ Ψ`. -/
lemma rightDerivedCochainComparison_comp_rightDerivedNatTrans (d : Φ ⟶ Ψ)
    (RΦ RΨ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ)
    (β : Ψ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΨ)
    [RΦ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (K : CochainComplex A ℤ) :
    (rightDerivedCochainComparison Φ RΦ α).app K ≫
        (Functor.rightDerivedNatTrans RΦ RΨ α β
          (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
          (Functor.whiskerRight (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ))
            DerivedCategory.Qh)).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex d (ComplexShape.up ℤ)).app K) ≫
        (rightDerivedCochainComparison Ψ RΨ β).app K := by
  have hfac := Functor.rightDerivedNatTrans_app RΦ RΨ α β
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ))
      DerivedCategory.Qh) ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)
  have hnat := (Functor.rightDerivedNatTrans RΦ RΨ α β
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ))
      DerivedCategory.Qh)).naturality ((DerivedCategory.quotientCompQhIso A).hom.app K)
  simp only [rightDerivedCochainComparison_app, Category.assoc]
  rw [reassoc_of% (DerivedCategory.quotientCompQhIso_inv_naturality
      ((NatTrans.mapHomologicalComplex d (ComplexShape.up ℤ)).app K)),
    ← Functor.map_comp_assoc, comp_mapHomotopyCategoryFactors_inv_app,
    Functor.map_comp_assoc, hnat]
  simp only [Functor.comp_obj]
  rw [reassoc_of% hfac]
  simp only [Functor.whiskerRight_app]

end Comparison

/-! ### The unit a natural map `𝟭 ⟶ Φ` induces on the derived category -/

section DerivedUnit

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {Φ : A ⥤ A} [Φ.Additive]

/-- The natural map `K ⟶ Φ K` of cochain complexes that `η : 𝟭 ⟶ Φ` induces degreewise. -/
def unitCochainNatTrans (η : 𝟭 A ⟶ Φ) :
    𝟭 (CochainComplex A ℤ) ⟶ Φ.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K := unitCochainMap η K
  naturality _ _ f := by ext i; exact η.naturality (f.f i)

omit [HasDerivedCategory A] in
/-- The component of `unitCochainNatTrans η` at a complex `K` is `unitCochainMap η K`. -/
@[simp]
lemma unitCochainNatTrans_app (η : 𝟭 A ⟶ Φ) (K : CochainComplex A ℤ) :
    (unitCochainNatTrans η).app K = unitCochainMap η K :=
  rfl

/-- The natural map `𝟭 ⟶ RΦ` on the derived category that a natural map `η : 𝟭 ⟶ Φ` induces, for a
right derived functor `RΦ` of an additive functor `Φ`. -/
def derivedUnitOfNatTrans (η : 𝟭 A ⟶ Φ) (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) :
    𝟭 (DerivedCategory A) ⟶ RΦ :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) DerivedCategory.Q
    (DerivedCategory.Q ⋙ RΦ) (𝟭 (DerivedCategory A)) RΦ
    (Functor.whiskerRight (unitCochainNatTrans η) DerivedCategory.Q ≫
      rightDerivedCochainComparison Φ RΦ α)

/-- At the image of a complex `K`, `derivedUnitOfNatTrans` is the degreewise map `K ⟶ Φ K` followed
by the comparison `Q(Φ K) ⟶ RΦ(Q K)`. -/
lemma derivedUnitOfNatTrans_app_Q (η : 𝟭 A ⟶ Φ)
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) (K : CochainComplex A ℤ) :
    (derivedUnitOfNatTrans η RΦ α).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map (unitCochainMap η K) ≫
        (rightDerivedCochainComparison Φ RΦ α).app K := by
  simp [derivedUnitOfNatTrans, Localization.liftNatTrans_app, Localization.Lifting.iso]

/-- The value of `derivedUnitOfNatTrans` at `E`, for an isomorphism `Q(I) ≅ E`. -/
lemma derivedUnitOfNatTrans_app_eq (η : 𝟭 A ⟶ Φ)
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) {I : CochainComplex A ℤ} {E : DerivedCategory A}
    (e : DerivedCategory.Q.obj I ≅ E) :
    e.hom ≫ (derivedUnitOfNatTrans η RΦ α).app E =
      DerivedCategory.Q.map (unitCochainMap η I) ≫
        (rightDerivedCochainComparison Φ RΦ α).app I ≫ RΦ.map e.hom := by
  have hnat : e.hom ≫ (derivedUnitOfNatTrans η RΦ α).app E =
      (derivedUnitOfNatTrans η RΦ α).app (DerivedCategory.Q.obj I) ≫ RΦ.map e.hom :=
    (derivedUnitOfNatTrans η RΦ α).naturality e.hom
  rw [hnat, derivedUnitOfNatTrans_app_Q, Category.assoc]

end DerivedUnit

/-! ### The canonical Mayer–Vietoris triangle -/

section MayerVietoris

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {ΦU ΦV ΦP : A ⥤ A} [ΦU.Additive] [ΦV.Additive] [ΦP.Additive]

/-- The value of `derivedUnitOfNatTrans` at `E`, for an isomorphism `Q(I) ≅ E` such that the
comparison is an isomorphism at `I`. -/
private theorem derivedUnitOfNatTrans_app_eq_comp_iso {Φ : A ⥤ A} [Φ.Additive] (η : 𝟭 A ⟶ Φ)
    (RΦ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ) {I : CochainComplex A ℤ} {E : DerivedCategory A}
    (e : DerivedCategory.Q.obj I ≅ E)
    (hα : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) :
    (derivedUnitOfNatTrans η RΦ α).app E =
      e.inv ≫ DerivedCategory.Q.map (unitCochainMap η I) ≫
        (rightDerivedCochainComparisonIso Φ RΦ α I hα ≪≫ RΦ.mapIso e).hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, rightDerivedCochainComparisonIso_hom]
  rw [← derivedUnitOfNatTrans_app_eq η RΦ α e]
  simp

/-- The value at `E` of the derived transformation of `Φ ⟶ Ψ`, for an isomorphism `Q(I) ≅ E` such
that both comparisons are isomorphisms at `I`. -/
private theorem rightDerivedNatTrans_app_eq_comp_iso {Φ Ψ : A ⥤ A} [Φ.Additive] [Ψ.Additive]
    (d : Φ ⟶ Ψ) (RΦ RΨ : DerivedCategory A ⥤ DerivedCategory A)
    (α : Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΦ)
    (β : Ψ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RΨ)
    [RΦ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    {I : CochainComplex A ℤ} {E : DerivedCategory A} (e : DerivedCategory.Q.obj I ≅ E)
    (hα : IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))
    (hβ : IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I))) :
    (Functor.rightDerivedNatTrans RΦ RΨ α β
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
        (Functor.whiskerRight (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ))
          DerivedCategory.Qh)).app E =
      (rightDerivedCochainComparisonIso Φ RΦ α I hα ≪≫ RΦ.mapIso e).inv ≫
        DerivedCategory.Q.map
            ((NatTrans.mapHomologicalComplex d (ComplexShape.up ℤ)).app I) ≫
          (rightDerivedCochainComparisonIso Ψ RΨ β I hβ ≪≫ RΨ.mapIso e).hom := by
  have hnat := (Functor.rightDerivedNatTrans RΦ RΨ α β
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (Functor.whiskerRight (NatTrans.mapHomotopyCategory d (ComplexShape.up ℤ))
      DerivedCategory.Qh)).naturality e.hom
  refine (cancel_epi (rightDerivedCochainComparisonIso Φ RΦ α I hα ≪≫ RΦ.mapIso e).hom).mp ?_
  rw [Iso.hom_inv_id_assoc]
  simp only [Iso.trans_hom, Functor.mapIso_hom, rightDerivedCochainComparisonIso_hom,
    Category.assoc]
  rw [hnat, reassoc_of% rightDerivedCochainComparison_comp_rightDerivedNatTrans d RΦ RΨ α β I]

/-- Let `Φ_U, Φ_V, Φ_P` be additive endofunctors of an abelian category in which every complex has a
K-injective resolution, with right derived functors `R_U, R_V, R_P`, and suppose that natural maps
`𝟭 ⟶ Φ_U, Φ_V` and `Φ_U, Φ_V ⟶ Φ_P` give a short exact sequence

`0 ⟶ M ⟶ Φ_U M ⊕ Φ_V M ⟶ Φ_P M ⟶ 0`

at every object `M`.  Then the derived maps give a distinguished triangle

`E ⟶ R_U E ⊕ R_V E ⟶ R_P E ⟶ E[1]`

at every object `E` of the derived category. -/
theorem exists_mem_distTriang_derivedUnitBiprod
    (hres : ∀ K : CochainComplex A ℤ,
      ∃ (J : CochainComplex A ℤ) (i : K ⟶ J), J.IsKInjective ∧ QuasiIso i)
    (ηU : 𝟭 A ⟶ ΦU) (ηV : 𝟭 A ⟶ ΦV) (dU : ΦU ⟶ ΦP) (dV : ΦV ⟶ ΦP)
    (hzero : ∀ M, biprod.lift (ηU.app M) (ηV.app M) ≫
      biprod.desc (dU.app M) (-(dV.app M)) = 0)
    (hMV : ∀ M, (ShortComplex.mk (biprod.lift (ηU.app M) (ηV.app M))
      (biprod.desc (dU.app M) (-(dV.app M))) (hzero M)).ShortExact)
    (RU RV RP : DerivedCategory A ⥤ DerivedCategory A)
    (αU : ΦU.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RU)
    (αV : ΦV.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RV)
    (αP : ΦP.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RP)
    [hRU : RU.IsRightDerivedFunctor αU (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    [hRV : RV.IsRightDerivedFunctor αV (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    [hRP : RP.IsRightDerivedFunctor αP (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (E : DerivedCategory A) :
    ∃ δ, Triangle.mk
        (biprod.lift ((derivedUnitOfNatTrans ηU RU αU).app E)
          ((derivedUnitOfNatTrans ηV RV αV).app E))
        (biprod.desc
          ((Functor.rightDerivedNatTrans RU RP αU αP
            (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
            (Functor.whiskerRight (NatTrans.mapHomotopyCategory dU (ComplexShape.up ℤ))
              DerivedCategory.Qh)).app E)
          (-((Functor.rightDerivedNatTrans RV RP αV αP
            (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
            (Functor.whiskerRight (NatTrans.mapHomotopyCategory dV (ComplexShape.up ℤ))
              DerivedCategory.Qh)).app E))) δ ∈
      distTriang (DerivedCategory A) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_representative_of_universe hres E
  obtain ⟨δ, hδ⟩ := mem_distTriang_unitBiprod_of_natural_shortExact ηU ηV dU dV hzero hMV I
  have hαU := isIso_rightDerivedComparison_app_of_isKInjective hres ΦU RU αU hRU I hI
  have hαV := isIso_rightDerivedComparison_app_of_isKInjective hres ΦV RV αV hRV I hI
  have hαP := isIso_rightDerivedComparison_app_of_isKInjective hres ΦP RP αP hRP I hI
  have hU := derivedUnitOfNatTrans_app_eq_comp_iso ηU RU αU e hαU
  have hV := derivedUnitOfNatTrans_app_eq_comp_iso ηV RV αV e hαV
  have hgU := rightDerivedNatTrans_app_eq_comp_iso dU RU RP αU αP e hαU hαP
  have hgV := rightDerivedNatTrans_app_eq_comp_iso dV RV RP αV αP e hαV hαP
  rw [hU, hV, hgU, hgV]
  refine ⟨(rightDerivedCochainComparisonIso ΦP RP αP I hαP ≪≫ RP.mapIso e).inv ≫ δ ≫
      (shiftFunctor (DerivedCategory A) (1 : ℤ)).map e.hom,
    isomorphic_distinguished _ hδ _ (Triangle.isoMk _ _ e.symm
      (biprod.mapIso (rightDerivedCochainComparisonIso ΦU RU αU I hαU ≪≫ RU.mapIso e).symm
        (rightDerivedCochainComparisonIso ΦV RV αV I hαV ≪≫ RV.mapIso e).symm)
      (rightDerivedCochainComparisonIso ΦP RP αP I hαP ≪≫ RP.mapIso e).symm ?_ ?_ ?_)⟩
  · refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  · refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  · simp

end MayerVietoris

end CategoryTheory.PushforwardMayerVietoris

namespace AlgebraicGeometry.Space

open CategoryTheory.PushforwardMayerVietoris

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

section LowerShriek

attribute [local instance] HasDerivedCategory.standard
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat
  hasRightDerivedFunctor_mapHomotopyCategory_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-! #### The library's extension by zero at the three morphisms of the square -/

/-- The adjunction `j_{U!} ⊣ (-)|_U` at the open immersion of an elementary distinguished
square, for the extension by zero the library constructs. -/
def edsLowerShriekAdjOpen :
    etaleModuleLowerShriek B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq) ⊣
      etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq) :=
  etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)

/-- The adjunction `j_{V!} ⊣ (-)|_V` for the étale morphism of an elementary distinguished square.
-/
def edsLowerShriekAdjEtale :
    etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) ⊣
      etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq) :=
  etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq)

/-- The adjunction `j_{P!} ⊣ (-)|_P` for the intersection of an elementary distinguished square. -/
def edsLowerShriekAdjInter :
    etaleModuleLowerShriek B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) ⊣
      etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
        (isEtale_edsInterHom B S hS hsq) :=
  etaleModuleLowerShriekAdjunction B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq)

/-! #### The short exact sequence -/

/-- The maps `F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P` of an elementary distinguished square
compose to zero. -/
theorem zero_edsRestrictPushMayerVietorisLowerShriek (F : Modules.{u, u} B S hS W.1 W.2) :
    biprod.lift ((edsAdjOpen B S hS hsq).unit.app F)
        ((edsAdjEtale B S hS hsq).unit.app F) ≫
      biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp
            (edsLowerShriekAdjOpen B S hS hsq))
          ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
          (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
            (edsLowerShriekAdjInter B S hS hsq))).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp
            (edsLowerShriekAdjEtale B S hS hsq))
          ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
          (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
            (edsLowerShriekAdjInter B S hS hsq))).app F)) = 0 :=
  zero_edsRestrictPushMayerVietoris B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
    (edsLowerShriekAdjEtale B S hS hsq) (edsLowerShriekAdjInter B S hS hsq)
    (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
      (edsLowerShriekAdjInter B S hS hsq))
    (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
      (edsLowerShriekAdjInter B S hS hsq))
    (zero_edsShriekMayerVietoris B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
      (edsLowerShriekAdjEtale B S hS hsq) (edsLowerShriekAdjInter B S hS hsq)) F

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme
`S`, and let `P = U ×_X V`.  For every `𝒪_X`-module `F` the sequence

`0 ⟶ F ⟶ j_{U,*}F|_U ⊕ j_{V,*}F|_V ⟶ j_{P,*}F|_P ⟶ 0`

is short exact. -/
@[stacks 08GW "part (1)"]
theorem shortExact_edsRestrictPushMayerVietorisLowerShriek
    (F : Modules.{u, u} B S hS W.1 W.2) :
    (ShortComplex.mk
      (biprod.lift ((edsAdjOpen B S hS hsq).unit.app F)
        ((edsAdjEtale B S hS hsq).unit.app F))
      (biprod.desc ((conjugateEquiv ((edsAdjOpen B S hS hsq).comp
            (edsLowerShriekAdjOpen B S hS hsq))
          ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
          (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
            (edsLowerShriekAdjInter B S hS hsq))).app F)
        (-((conjugateEquiv ((edsAdjEtale B S hS hsq).comp
            (edsLowerShriekAdjEtale B S hS hsq))
          ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
          (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
            (edsLowerShriekAdjInter B S hS hsq))).app F)))
      (zero_edsRestrictPushMayerVietorisLowerShriek B S hS hsq F)).ShortExact :=
  shortExact_edsRestrictPushMayerVietorisComparison B S hS hsq
    (edsLowerShriekAdjOpen B S hS hsq) (edsLowerShriekAdjEtale B S hS hsq)
    (edsLowerShriekAdjInter B S hS hsq) F

/-! #### The three derived direct images -/

/-- The functor `Rj_{U,*}((-)|_U)`, the total right derived functor of `j_{U,*}((-)|_U)`. -/
abbrev edsDerivedRestrictPushOpen :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS W.1 W.2) :=
  ((edsRestrictPushOpen B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The functor `Rj_{V,*}((-)|_V)`, the total right derived functor of `j_{V,*}((-)|_V)`. -/
abbrev edsDerivedRestrictPushEtale :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS W.1 W.2) :=
  ((edsRestrictPushEtale B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The functor `Rj_{P,*}((-)|_P)`, the total right derived functor of `j_{P,*}((-)|_P)`. -/
abbrev edsDerivedRestrictPushInter :
    DerivedCategory (Modules.{u, u} B S hS W.1 W.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS W.1 W.2) :=
  ((edsRestrictPushInter B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The comparison of `j_{U,*}((-)|_U)` with its right derived functor. -/
abbrev edsTotalRightDerivedUnitOpen :
    (edsRestrictPushOpen B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ edsDerivedRestrictPushOpen B S hS hsq :=
  ((edsRestrictPushOpen B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The comparison of `j_{V,*}((-)|_V)` with its right derived functor. -/
abbrev edsTotalRightDerivedUnitEtale :
    (edsRestrictPushEtale B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ edsDerivedRestrictPushEtale B S hS hsq :=
  ((edsRestrictPushEtale B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-- The comparison of `j_{P,*}((-)|_P)` with its right derived functor. -/
abbrev edsTotalRightDerivedUnitInter :
    (edsRestrictPushInter B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ edsDerivedRestrictPushInter B S hS hsq :=
  ((edsRestrictPushInter B S hS hsq).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))

/-! #### The distinguished triangle -/

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme
`S`, and let `P = U ×_X V`.  Every object `E` of `D(𝒪_X)` has a distinguished triangle

`E ⟶ Rj_{U,*}E|_U ⊕ Rj_{V,*}E|_V ⟶ Rj_{P,*}E|_P ⟶ E[1]`

whose first map is given by the derived units, and whose second is the difference of the derived
comparison maps. -/
@[stacks 08GW "part (2)"]
theorem exists_mem_distTriang_edsDerivedRestrictPushMayerVietorisLowerShriek
    (E : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ δ, Triangle.mk
        (biprod.lift
          ((derivedUnitOfNatTrans (edsAdjOpen B S hS hsq).unit
            (edsDerivedRestrictPushOpen B S hS hsq)
            (edsTotalRightDerivedUnitOpen B S hS hsq)).app E)
          ((derivedUnitOfNatTrans (edsAdjEtale B S hS hsq).unit
            (edsDerivedRestrictPushEtale B S hS hsq)
            (edsTotalRightDerivedUnitEtale B S hS hsq)).app E))
        (biprod.desc
          ((Functor.rightDerivedNatTrans (edsDerivedRestrictPushOpen B S hS hsq)
            (edsDerivedRestrictPushInter B S hS hsq)
            (edsTotalRightDerivedUnitOpen B S hS hsq)
            (edsTotalRightDerivedUnitInter B S hS hsq)
            (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
            (Functor.whiskerRight (NatTrans.mapHomotopyCategory
              (conjugateEquiv ((edsAdjOpen B S hS hsq).comp
                  (edsLowerShriekAdjOpen B S hS hsq))
                ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
                (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
                  (edsLowerShriekAdjInter B S hS hsq)))
              (ComplexShape.up ℤ)) DerivedCategory.Qh)).app E)
          (-((Functor.rightDerivedNatTrans (edsDerivedRestrictPushEtale B S hS hsq)
            (edsDerivedRestrictPushInter B S hS hsq)
            (edsTotalRightDerivedUnitEtale B S hS hsq)
            (edsTotalRightDerivedUnitInter B S hS hsq)
            (HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ))
            (Functor.whiskerRight (NatTrans.mapHomotopyCategory
              (conjugateEquiv ((edsAdjEtale B S hS hsq).comp
                  (edsLowerShriekAdjEtale B S hS hsq))
                ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
                (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
                  (edsLowerShriekAdjInter B S hS hsq)))
              (ComplexShape.up ℤ)) DerivedCategory.Qh)).app E))) δ ∈
      distTriang (DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :=
  exists_mem_distTriang_derivedUnitBiprod
    (exists_quasiIso_isKInjective_modules B S hS W.1 W.2)
    (edsAdjOpen B S hS hsq).unit (edsAdjEtale B S hS hsq).unit
    (conjugateEquiv ((edsAdjOpen B S hS hsq).comp (edsLowerShriekAdjOpen B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (zero_edsRestrictPushMayerVietorisLowerShriek B S hS hsq)
    (shortExact_edsRestrictPushMayerVietorisLowerShriek B S hS hsq)
    (edsDerivedRestrictPushOpen B S hS hsq) (edsDerivedRestrictPushEtale B S hS hsq)
    (edsDerivedRestrictPushInter B S hS hsq) (edsTotalRightDerivedUnitOpen B S hS hsq)
    (edsTotalRightDerivedUnitEtale B S hS hsq) (edsTotalRightDerivedUnitInter B S hS hsq) E

end LowerShriek

end AlgebraicGeometry.Space

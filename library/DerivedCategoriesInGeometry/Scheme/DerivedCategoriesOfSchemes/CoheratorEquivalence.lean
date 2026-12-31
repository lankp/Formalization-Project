/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/CoheratorEquivalence.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ComparisonEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedDerivedModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero

/-!
# The comparison functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an equivalence

Let `X` be a quasi-compact quasi-separated scheme such that for every affine open `U ⊆ X` the right
derived functor `Φ` of `j_* : QCoh(𝒪_U) ⥤ QCoh(𝒪_X)` satisfies `i_X ∘ Φ ≅ Rj_* ∘ i_U`. Then the
comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of [Stacks, Tag 06VT] is an equivalence. This
is the first clause of [Stacks, Tag 09T6].

The functor `i_X` is conservative and left adjoint to the derived coherator `RQ_X`. It is an
equivalence once the counit is invertible on `D_QCoh(𝒪_X)`, which follows by induction on the
number of affine opens that cover the support.

## Main definitions

* `DCAG.DerivedQCoh.schemeDerivedCoherator`: the derived coherator of a scheme.
* `DCAG.DerivedQCoh.mapDerivedCategoryCoheratorAdjunction`: the derived coherator adjunction
  `ι_* ⊣ RQ_X`.
* `DCAG.DerivedQCoh.homotopyUnitOfCochainUnit`: a derivation unit on the cochain complexes read on
  the homotopy category.

## Main results

* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_affineOpenCompatible`: the
  comparison functor of [Stacks, Tag 06VT] is an equivalence.
* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_reflectsIsomorphisms_atModel`: the comparison
  functor is conservative, for every scheme.
* `DCAG.DerivedQCoh.isRightDerivedFunctor_homotopyUnitOfCochainUnit`: a total right derived functor
  along the localization of the cochain complexes is one along the localization of the homotopy
  category.
* `DCAG.DerivedQCoh.derivedPushforwardFullyFaithful`: its quasi-coherent analogue — a total right
  derived functor of direct image along the inclusion of an open subscheme is fully faithful.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe w w' v u

namespace DCAG.DerivedQCoh

section Conservativity

variable (X : Scheme.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]

/-- A complex of quasi-coherent modules is zero in `D(QCoh(𝒪_X))` if its image in `D(𝒪_X)` is zero.
-/
theorem isZero_of_isZero_mapDerivedCategory_ι
    (A : DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
    (hA : IsZero ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.obj A)) :
    IsZero A := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro n
  have hz : IsZero ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.obj
      ((DerivedCategory.homologyFunctor _ n).obj A)) :=
    (Functor.map_isZero (DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n)
      hA).of_iso ((Functor.mapDerivedCategoryHomologyIso
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι n).app A).symm
  refine (IsZero.iff_id_eq_zero _).2
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.map_injective ?_)
  simpa using (IsZero.iff_id_eq_zero _).1 hz

/-- The comparison functor of [Stacks, Tag 06VT] is conservative, for every choice of the derived
categories. -/
instance derivedQuasicoherentComparison_reflectsIsomorphisms_atModel :
    (derivedQuasicoherentComparison.{w} X).ReflectsIsomorphisms := by
  constructor
  intro A B f hf
  obtain ⟨D, g, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  have hD : IsZero ((derivedQuasicoherentComparison.{w} X).obj D) :=
    Pretriangulated.Triangle.isZero₃_of_isIso₁
      ((derivedQuasicoherentComparison.{w} X).mapTriangle.obj (Pretriangulated.Triangle.mk f g δ))
      ((derivedQuasicoherentComparison.{w} X).map_distinguished _ hT) hf
  have hID : IsZero ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.obj D) :=
    (Functor.map_isZero (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι hD).of_iso
        ((derivedQuasicoherentComparisonCompι.{w} X).app D).symm
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ (Pretriangulated.Triangle.mk f g δ) hT).1
    (isZero_of_isZero_mapDerivedCategory_ι X D hID)

end Conservativity

section Shim

open DCAG.Injectives.KInjectiveResolution (InvertsQuasiIsoOfIsKInjective
  isRightDerivedFunctor_of_isIso_app_quotient_isKInjective
    isRightDerivedFunctor_iff_isIso_app_of_isKInjective isIso_app_of_isKInjective
      quasiIso_mapHomologicalComplex_map_of_isKInjective)

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
  (G : A ⥤ B) [G.Additive] (R : DerivedCategory A ⥤ DerivedCategory B)

omit [HasDerivedCategory.{w} A] in
/-- An additive functor, applied degreewise and followed by the localization, inverts the
quasi-isomorphisms between K-injective complexes. -/
theorem invertsQuasiIsoOfIsKInjective_mapHomologicalComplex :
    InvertsQuasiIsoOfIsKInjective
      (G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B)) :=
  fun s hK hL hs ↦
    Localization.inverts (DerivedCategory.Q (C := B))
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2
        (quasiIso_mapHomologicalComplex_map_of_isKInjective G s hK hL hs))

/-- Restricting the degreewise functor on homotopy categories along
`CategoryTheory.HomotopyCategory.quotient` gives back the degreewise functor on cochain complexes
followed by the localization `CategoryTheory.DerivedCategory.Q`. -/
def quotientCompMapHomotopyCategoryCompQhIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ≅
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso B)

/-- Restricting `Qh ⋙ R` along `CategoryTheory.HomotopyCategory.quotient` gives back `Q ⋙ R`. -/
def quotientCompQhCompIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ (DerivedCategory.Qh ⋙ R) ≅
      DerivedCategory.Q (C := A) ⋙ R :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A) R

/-- A derivation unit on cochain complexes read on the homotopy category. A natural transformation
`G(−) ⋙ Q ⟶ Q ⋙ R` out of the cochain complexes descends to the homotopy category, the two sides
being restrictions along `CategoryTheory.HomotopyCategory.quotient` of functors on the homotopy
category and that functor being a quotient. -/
def homotopyUnitOfCochainUnit
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B) ⟶
      DerivedCategory.Q (C := A) ⋙ R) :
    G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R :=
  Quotient.natTransLift _
    ((quotientCompMapHomotopyCategoryCompQhIso G).hom ≫ α ≫ (quotientCompQhCompIso R).inv)

/-- A total right derived functor along the localization of the cochain complexes is one along the
localization of the homotopy category. Both are detected by the invertibility of the derivation unit
at the K-injective complexes, and the two units agree there by construction. -/
theorem isRightDerivedFunctor_homotopyUnitOfCochainUnit [IsGrothendieckAbelian.{w'} A]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B) ⟶
      DerivedCategory.Q (C := A) ⋙ R)
    [R.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))] :
    R.IsRightDerivedFunctor (homotopyUnitOfCochainUnit G R α)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  refine isRightDerivedFunctor_of_isIso_app_quotient_isKInjective hA _ R _ fun I hI ↦ ?_
  have hα : IsIso (α.app I) :=
    isIso_app_of_isKInjective.{w'} (DerivedCategory.Q (C := A)) R α
      (invertsQuasiIsoOfIsKInjective_mapHomologicalComplex G) I hI
  have happ : (homotopyUnitOfCochainUnit G R α).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) =
      ((quotientCompMapHomotopyCategoryCompQhIso G).hom ≫ α ≫
        (quotientCompQhCompIso R).inv).app I := rfl
  rw [happ]
  dsimp only [NatTrans.comp_app]
  infer_instance

/-- The derived adjunction `L_* ⊣ R` for an adjunction `L ⊣ G` with `L` exact and `R` any total
right derived functor of `G` along the cochain complexes. -/
private def derivedAdjunctionOfCochainUnit [IsGrothendieckAbelian.{w'} A] {L : B ⥤ A}
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ G)
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B) ⟶
      DerivedCategory.Q (C := A) ⋙ R)
    [R.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    L.mapDerivedCategory ⊣ R :=
  haveI := isRightDerivedFunctor_homotopyUnitOfCochainUnit G R hA α
  DCAG.SmallDerivedCategory.derivedAdjunction adj (Iso.refl _)
    (homotopyUnitOfCochainUnit G R α) hA

/-- Total right derived functors of `G` are fully faithful when the counit of `L ⊣ G` is invertible
and `L` is exact, as the counit of the derived adjunction is then invertible. -/
private def fullyFaithfulOfIsIsoCounit [IsGrothendieckAbelian.{w'} A] {L : B ⥤ A}
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L] (adj : L ⊣ G)
    [IsIso adj.counit]
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B) ⟶
      DerivedCategory.Q (C := A) ⋙ R)
    [R.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    R.FullyFaithful :=
  haveI := isRightDerivedFunctor_homotopyUnitOfCochainUnit G R hA α
  haveI : IsIso (derivedAdjunctionOfCochainUnit G R adj α hA).counit :=
    DCAG.SmallDerivedCategory.isIso_derivedAdjunction_counit adj (Iso.refl _)
      (homotopyUnitOfCochainUnit G R α) hA
  (derivedAdjunctionOfCochainUnit G R adj α hA).fullyFaithfulROfIsIsoCounit

end Shim

section Coherator

open DCAG.Injectives.KInjectiveResolution (hasRightDerivedFunctor_mapHomologicalComplex_comp_Q)

variable (X : Scheme.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]

/-- The derived coherator of a scheme: the total right derived functor of the coherator
`Q_X : Mod(𝒪_X) ⥤ QCoh(𝒪_X)` of [Stacks, Tag 077P]. -/
def schemeDerivedCoherator :
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  ((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The derivation unit of `DCAG.DerivedQCoh.schemeDerivedCoherator`: the canonical comparison
from degreewise application of the coherator to its derived functor. -/
def schemeDerivedCoheratorUnit :
    (modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q
          (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⋙ schemeDerivedCoherator.{w} X :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  ((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- `DCAG.DerivedQCoh.schemeDerivedCoherator` is a total right derived functor of the coherator,
which is the universal property characterising it. -/
instance schemeDerivedCoherator_isRightDerivedFunctor :
    (schemeDerivedCoherator.{w} X).IsRightDerivedFunctor (schemeDerivedCoheratorUnit.{w} X)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  haveI := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q (modulesCoherator X)
  inferInstanceAs ((((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ))).IsRightDerivedFunctor
    (((modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf)
        (ComplexShape.up ℤ)))
    (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)))

/-- The derived functor of the inclusion `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is left adjoint to the derived
coherator ([Stacks, Tag 09T5]). -/
def mapDerivedCategoryCoheratorAdjunction :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⊣
      schemeDerivedCoherator.{w} X :=
  (derivedCoheratorAdjunction X (schemeDerivedCoherator.{w} X)
      (schemeDerivedCoheratorUnit.{w} X)).ofNatIsoLeft
    (derivedFunctorOfExactIsoMapDerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- The comparison functor is an equivalence if the counit of the derived coherator adjunction is
invertible on the complexes with quasi-coherent cohomology. -/
private theorem isEquivalence_of_isIso_counit_app_of_derivedCategoryB
    (hcounit : ∀ E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf),
      DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf) E →
        IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app E)) :
    (derivedQuasicoherentComparison.{w} X).IsEquivalence := by
  let J := (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι
  let a : derivedQuasicoherentComparison.{w} X ⊣ J ⋙ schemeDerivedCoherator.{w} X :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).restrictFullyFaithful
      (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful J)
      (Functor.leftUnitor _ ≪≫ (derivedQuasicoherentComparisonCompι.{w} X).symm)
      (Functor.rightUnitor _).symm
  have hc (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory) :
      IsIso (a.counit.app E) := by
    have h₁ : IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app (J.obj E)) :=
      hcounit E.obj E.property
    have h₂ : IsIso (J.map (a.counit.app E)) := by
      dsimp only [a]
      rw [Adjunction.map_restrictFullyFaithful_counit_app]
      infer_instance
    exact isIso_of_reflects_iso _ J
  have := NatIso.isIso_of_isIso_app a.counit
  exact isEquivalence_of_reflectsIsomorphisms_of_isIso_counit a

/-- The counit of the derived coherator adjunction is invertible at a zero object: both of its
sides are then zero objects, and every morphism between zero objects is invertible. -/
private theorem isIso_coheratorCounit_app_of_isZero
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) (hE : IsZero E) :
    IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app E) :=
  let : (schemeDerivedCoherator.{w} X).Additive :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).right_adjoint_additive
  ((schemeDerivedCoherator.{w} X ⋙
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory).map_isZero hE).isIso hE _

/-- The counit of the derived coherator adjunction is invertible at the first vertex of a
distinguished triangle if it is invertible at the other two. -/
private theorem isIso_coheratorCounit_app₁_of_app₂₃
    (T : Pretriangulated.Triangle (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)))
    (hT : T ∈ distTriang (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)))
    (h₂ : IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app T.obj₂))
    (h₃ : IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app T.obj₃)) :
    IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app T.obj₁) := by
  let : (schemeDerivedCoherator.{w} X).CommShift ℤ :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).rightAdjointCommShift ℤ
  let : (mapDerivedCategoryCoheratorAdjunction.{w} X).CommShift ℤ :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).commShift_of_leftAdjoint ℤ
  let : (schemeDerivedCoherator.{w} X).IsTriangulated :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).isTriangulated_rightAdjoint
  let : (schemeDerivedCoherator.{w} X).Additive :=
    (mapDerivedCategoryCoheratorAdjunction.{w} X).right_adjoint_additive
  exact isIso_app₁_of_isIso_app₂₃ (schemeDerivedCoherator.{w} X ⋙
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory) (𝟭 _)
    (mapDerivedCategoryCoheratorAdjunction.{w} X).counit T hT h₂ h₃

end Coherator

section AffineOpen

variable {X : Scheme.{u}} (U : X.Opens)

/-- Restriction to an open subscheme is left adjoint to the direct image along its inclusion. -/
private def modulesRestrictAdjunction : modulesRestrict U ⊣ modulesPushforward U.ι :=
  Scheme.Modules.restrictAdjunction U.ι

/-- The counit of the restriction–direct image adjunction along the inclusion of an open
subscheme is invertible: restricting a direct image from an open subscheme to that subscheme
recovers the module. -/
private instance isIso_modulesRestrictAdjunction_counit :
    IsIso (modulesRestrictAdjunction U).counit :=
  inferInstanceAs (IsIso (Scheme.Modules.restrictAdjunction U.ι).counit)

/-- Direct image along the inclusion of an open subscheme is full. -/
private instance modulesPushforward_full : (modulesPushforward U.ι).Full :=
  inferInstanceAs ((Scheme.Modules.pushforward U.ι).Full)

/-- Direct image along the inclusion of an open subscheme is faithful. -/
private instance modulesPushforward_faithful : (modulesPushforward U.ι).Faithful :=
  inferInstanceAs ((Scheme.Modules.pushforward U.ι).Faithful)

variable [QuasiCompact U.ι] [QuasiSeparated U.ι]

/-- The counit of `DCAG.DerivedQCoh.quasicoherentRestrictPushforwardAdjunction` is invertible,
its right adjoint being fully faithful. -/
private instance isIso_quasicoherentRestrictAdjunction_counit :
    IsIso (quasicoherentRestrictPushforwardAdjunction U).counit :=
  haveI := (fullyFaithful_quasicoherentPushforward U.ι).some.full
  haveI := (fullyFaithful_quasicoherentPushforward U.ι).some.faithful
  Adjunction.counit_isIso_of_R_fully_faithful _

section Counit

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
  [HasDerivedCategory.{w} (SheafOfModules.{u} U.toScheme.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory]
  (Rj : DerivedCategory (SheafOfModules.{u} U.toScheme.ringCatSheaf) ⥤
    DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
  (ηj : (modulesPushforward U.ι).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⟶
    DerivedCategory.Q (C := SheafOfModules.{u} U.toScheme.ringCatSheaf) ⋙ Rj)
  [Rj.IsRightDerivedFunctor ηj
    (HomologicalComplex.quasiIso (SheafOfModules.{u} U.toScheme.ringCatSheaf)
      (ComplexShape.up ℤ))]
  (Φ : DerivedCategory (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory ⥤
    DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
  (ηΦ : (quasicoherentPushforward U.ι).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q
        (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
    DerivedCategory.Q
        (C := (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory) ⋙ Φ)
  [Φ.IsRightDerivedFunctor ηΦ
    (HomologicalComplex.quasiIso
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory
      (ComplexShape.up ℤ))]

/-- The derived adjunction `j^* ⊣ Rj_*` of all modules along the inclusion of an open subscheme,
for an arbitrary total right derived functor `Rj_*` of direct image. -/
private def derivedModulesRestrictAdjunction :
    (modulesRestrict U).mapDerivedCategory ⊣ Rj :=
  derivedAdjunctionOfCochainUnit _ Rj (modulesRestrictAdjunction U) ηj
    (exists_quasiIso_isKInjective_ringCatSheaf U.toScheme)

/-- An arbitrary total right derived functor of direct image along the inclusion of an open
subscheme is fully faithful. The counit of the underived adjunction is invertible and restriction is
exact, so the counit of the derived adjunction is invertible. -/
private def derivedPushforwardFullyFaithful : Rj.FullyFaithful :=
  fullyFaithfulOfIsIsoCounit _ Rj (modulesRestrictAdjunction U) ηj
    (exists_quasiIso_isKInjective_ringCatSheaf U.toScheme)

/-- The derived adjunction `j^* ⊣ Φ` on quasi-coherent modules along the inclusion of an open
subscheme, for an arbitrary total right derived functor `Φ` of direct image of quasi-coherent
modules. -/
private def derivedQuasicoherentRestrictAdjunction :
    (quasicoherentRestrict U).mapDerivedCategory ⊣ Φ :=
  derivedAdjunctionOfCochainUnit _ Φ (quasicoherentRestrictPushforwardAdjunction U) ηΦ
    (exists_quasiIso_isKInjective_quasicoherentModules U.toScheme)

/-- An arbitrary total right derived functor of direct image of quasi-coherent modules along the
inclusion of an open subscheme is fully faithful, by the argument of
`DCAG.DerivedQCoh.derivedPushforwardFullyFaithful` on the quasi-coherent side. -/
private def derivedQuasicoherentPushforwardFullyFaithful : Φ.FullyFaithful :=
  fullyFaithfulOfIsIsoCounit _ Φ (quasicoherentRestrictPushforwardAdjunction U) ηΦ
    (exists_quasiIso_isKInjective_quasicoherentModules U.toScheme)

/-- Derived restriction of quasi-coherent modules, followed by the derived inclusion, is the
derived inclusion followed by derived restriction of all modules. -/
private def derivedQuasicoherentRestrictCompιIso :
    (quasicoherentRestrict U).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).ι.mapDerivedCategory ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⋙
        (modulesRestrict U).mapDerivedCategory :=
  DCAG.DerivedFunctor.mapDerivedCategoryCompIso _ _ ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (quasicoherentRestrictCompι U)
      ≪≫
    (DCAG.DerivedFunctor.mapDerivedCategoryCompIso _ _).symm

/-- The derived coherator commutes with derived direct image from an open subscheme. Both
`Rj_* ∘ RQ_X` and `RQ_U ∘ Φ` are right adjoint to the derived inclusion of the quasi-coherent
modules followed by derived restriction, and a right adjoint is unique up to a unique natural
isomorphism. -/
private def derivedCoheratorPushforwardIso :
    Rj ⋙ schemeDerivedCoherator.{w} X ≅ schemeDerivedCoherator.{w} U.toScheme ⋙ Φ :=
  ((mapDerivedCategoryCoheratorAdjunction.{w} X).comp
      (derivedModulesRestrictAdjunction U Rj ηj)).rightAdjointUniq
    (((derivedQuasicoherentRestrictAdjunction U Φ ηΦ).comp
      (mapDerivedCategoryCoheratorAdjunction.{w} U.toScheme)).ofNatIsoLeft
        (derivedQuasicoherentRestrictCompιIso U))

include ηj ηΦ in
/-- The counit of the derived coherator adjunction is invertible at the derived direct image of a
complex with quasi-coherent cohomology on an affine open. -/
private theorem isIso_coheratorCounit_derivedPushforward (hU : IsAffineOpen U)
    (e : Φ ⋙ derivedQuasicoherentComparison.{w} X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{w} U.toScheme ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙ Rj)
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).FullSubcategory) :
    IsIso ((mapDerivedCategoryCoheratorAdjunction.{w} X).counit.app (Rj.obj E.obj)) := by
  have : IsAffine U.toScheme := hU
  have := derivedQuasicoherentComparison_isEquivalence_of_isAffine_atModel.{w} U.toScheme
  let ffRj := derivedPushforwardFullyFaithful U Rj ηj
  have := ffRj.full
  have := ffRj.faithful
  let JU := (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι
  exact isIso_counit_app_of_restrictFullyFaithful (mapDerivedCategoryCoheratorAdjunction.{w} X)
    (derivedQuasicoherentPushforwardFullyFaithful U Φ ηΦ)
    (Functor.FullyFaithful.ofFullyFaithful (JU ⋙ Rj))
    (Functor.isoWhiskerLeft Φ (derivedQuasicoherentComparisonCompι.{w} X).symm ≪≫ e)
    (Functor.associator JU Rj (schemeDerivedCoherator.{w} X) ≪≫
      Functor.isoWhiskerLeft JU (derivedCoheratorPushforwardIso U Rj ηj Φ ηΦ) ≪≫
      (Functor.associator JU (schemeDerivedCoherator.{w} U.toScheme) Φ).symm) E

end Counit

end AffineOpen

section Main

attribute [local instance 10000] HasDerivedCategory.standard

/-- The complexes with quasi-coherent cohomology are closed under isomorphisms in `D(𝒪_X)`. -/
private theorem isClosedUnderIsomorphisms_derivedCategoryB_isQuasicoherent (X : Scheme.{u}) :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)

/-- Suppose that the right derived functor `Φ` of the direct image of quasi-coherent modules along
an affine open `U ⊆ X` is compatible with the derived direct image `Rj_*`. Then `Rj_*` sends
complexes with quasi-coherent cohomology to complexes with quasi-coherent cohomology. -/
private theorem derivedCategoryB_obj_of_compatible {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U)
    {Rj : DerivedCategory (SheafOfModules.{u} U.toScheme.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)}
    {Φ : DerivedCategory (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory}
    (e : Φ ⋙ derivedQuasicoherentComparison.{u + 1} X ⋙
        (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{u + 1} U.toScheme ⋙ (DerivedCategoryB.derivedCategoryB
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙ Rj)
    (E : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).FullSubcategory) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      (Rj.obj E.obj) := by
  have := isClosedUnderIsomorphisms_derivedCategoryB_isQuasicoherent X
  have : IsAffine U.toScheme := hU
  have := derivedQuasicoherentComparison_isEquivalence_of_isAffine_atModel.{u + 1} U.toScheme
  let F := derivedQuasicoherentComparison.{u + 1} U.toScheme
  exact (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).prop_of_iso
    (e.app (F.objPreimage E) ≪≫ Rj.mapIso ((DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι.mapIso (F.objObjPreimageIso E)))
    ((derivedQuasicoherentComparison.{u + 1} X).obj (Φ.obj (F.objPreimage E))).property

/-- Let `X` be a quasi-compact quasi-separated scheme such that for every affine open the right
derived functor of the direct image of quasi-coherent modules is compatible with the derived direct
image. Then the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of [Stacks, Tag 06VT] is an
equivalence. -/
@[stacks 09T6 "equivalence"]
theorem derivedQuasicoherentComparison_isEquivalence_of_affineOpenCompatible
    (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (hcompat : IsAffineOpenPushforwardCompatible.{u + 1} X) :
    (derivedQuasicoherentComparison.{u + 1} X).IsEquivalence := by
  have := isClosedUnderIsomorphisms_derivedCategoryB_isQuasicoherent X
  refine isEquivalence_of_isIso_counit_app_of_derivedCategoryB X ?_
  refine property_of_finite_affine_support_standard X
    (fun E ↦ IsIso ((mapDerivedCategoryCoheratorAdjunction.{u + 1} X).counit.app E))
    (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf))
    (isIso_coheratorCounit_app_of_isZero.{u + 1} X)
    (isIso_coheratorCounit_app₁_of_app₂₃.{u + 1} X) ?_
  intro U hU S hS E hE hSupp
  have hUaff : IsAffine U.toScheme := hU
  obtain ⟨Rj, ηj, Φ, ηΦ, hRj, hΦ, ⟨e⟩⟩ := hcompat U hU
  have hRjQh := isRightDerivedFunctor_homotopyUnitOfCochainUnit (modulesPushforward U.ι) Rj
    (exists_quasiIso_isKInjective_ringCatSheaf U.toScheme) ηj
  obtain ⟨T, hT₁, hT₂, hTdist, hTsupp⟩ := @exists_derivedRestrict_triangle X U S hS Rj
    (homotopyUnitOfCochainUnit (modulesPushforward U.ι) Rj ηj) hRjQh E hSupp
  have hEU := isQuasicoherent_derivedRestrict U E hE
  have hcomp : IsIso ((mapDerivedCategoryCoheratorAdjunction.{u + 1} X).counit.app T.obj₂) := by
    rw [hT₂]
    exact isIso_coheratorCounit_derivedPushforward U Rj ηj Φ ηΦ hU e ⟨_, hEU⟩
  refine ⟨T, hT₁, hTdist, hcomp, ?_, hTsupp⟩
  let T' : Pretriangulated.Triangle (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) := T
  have hdist' : T' ∈ distTriang (DerivedCategory (SheafOfModules.{u} X.ringCatSheaf)) := hTdist
  exact (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ext_of_isTriangulatedClosed₃ T' hdist'
    (hT₁ ▸ hE) (hT₂ ▸ derivedCategoryB_obj_of_compatible hU e ⟨_, hEU⟩)

end Main

end DCAG.DerivedQCoh

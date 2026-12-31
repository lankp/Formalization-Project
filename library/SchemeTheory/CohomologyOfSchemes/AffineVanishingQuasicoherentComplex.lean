/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishingQuasicoherentComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import Preliminaries.CohomologyOfSheaves.GlobalSectionsOverRingCatSheaf
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingBoundedBelow
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingUnbounded.Tower
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Derived global sections of a complex with quasi-coherent cohomology on an affine scheme

Let `R` be a ring and `X = Spec R`.  The derived global sections of a complex are the global
sections of a K-injective resolution.

## Main results

* `AlgebraicGeometry.quasiIso_globalSectionsOver_map_tilde`: for a complex `M` of `R`-modules, the
  global sections of `M̃` compute its derived global sections.
* `AlgebraicGeometry.isZero_homology_of_isZero_homology_globalSectionsOver`: a complex with
  quasi-coherent cohomology whose derived global sections are zero is acyclic.
* `DCAG.SmallDerivedCategory.isIso_homologyFunctor_map_Q_map_iff`,
  `DCAG.SmallDerivedCategory.isIso_homologyFunctor_map_Qh_quot_map_iff`: a morphism of complexes is
  a quasi-isomorphism in degree `i` if and only if its image in the derived category induces an
  isomorphism on `Hⁱ`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.SmallDerivedCategory

/-! ### Model-independent reformulations -/

/-- A morphism of complexes is a quasi-isomorphism in degree `i` if and only if its image in the
derived category induces an isomorphism on `Hⁱ`. -/
public theorem isIso_homologyFunctor_map_Q_map_iff {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (φ : K ⟶ L) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map φ)) ↔
      QuasiIsoAt φ i := by
  rw [show (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Q.map φ) =
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C i).map φ from rfl,
    NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C i),
    quasiIsoAt_iff_isIso_homologyMap]
  rfl

/-- A morphism of complexes is a quasi-isomorphism in degree `i` if and only if the image of its
homotopy class in the derived category induces an isomorphism on `Hⁱ`. -/
public theorem isIso_homologyFunctor_map_Qh_quot_map_iff {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} (φ : K ⟶ L) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor C i).map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ))) ↔ QuasiIsoAt φ i := by
  rw [show (DerivedCategory.homologyFunctor C i).map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map φ)) =
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor C i).map φ from rfl,
    NatIso.isIso_map_iff (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso C)
      (DerivedCategory.homologyFunctor C i))]
  exact isIso_homologyFunctor_map_Q_map_iff φ i

/-- An object of the derived category whose cohomology vanishes is zero. -/
public theorem isZero_of_isZero_homologyFunctor_obj {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (X : DerivedCategory C)
    (h : ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj X)) : IsZero X := by
  have hiso : IsIso (0 : X ⟶ X) := by
    rw [DerivedCategory.isIso_iff]
    intro n
    rw [Functor.map_zero]
    exact ⟨⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.inv_hom_id (0 : X ⟶ X), comp_zero]

/-- The cohomology of a zero object of the derived category vanishes. -/
public theorem isZero_homologyFunctor_obj_of_isZero {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {X : DerivedCategory C} (h : IsZero X) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor C n).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (DerivedCategory.homologyFunctor C n).map_id,
    h.eq_of_src (𝟙 X) 0, Functor.map_zero]

end DCAG.SmallDerivedCategory

namespace AlgebraicGeometry

open DCAG.SmallDerivedCategory

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- `secsOver f` preserves finite limits, being `globalSectionsOver f` (whose definition and
`Additive` instance live in `Preliminaries.CohomologyOfSheaves.GlobalSectionsOverRingCatSheaf`). -/
public instance : PreservesFiniteLimits (secsOver f) :=
  inferInstanceAs (PreservesFiniteLimits (globalSectionsOver f))
/-- `secsOver f` preserves products indexed by `ℕ`, being `globalSectionsOver f`. -/
public instance : PreservesLimitsOfShape (Discrete ℕ) (secsOver f) :=
  inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ) (globalSectionsOver f))
/-- `secsOver f` has a pointwise right derived functor on the bounded-below homotopy category,
read in `D⁺(A)`. -/
public instance : ((secsOver f).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules.{u} X.ringCatSheaf)) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).hasPointwiseRightDerivedFunctor

/-- Termwise global sections over `Spec A` on the homotopy category of complexes of
`𝒪_X`-modules, followed by the localization functor to `D(A)`. -/
public abbrev homSecs : HomotopyCategory (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⥤
    DerivedCategory (ModuleCat.{u} A) :=
  (secsOver f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- `homSecs f` has a total right derived functor along the quasi-isomorphisms. -/
public instance : (homSecs f).HasRightDerivedFunctor
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  Scheme.Modules.hasRightDerivedFunctor X _

/-- The unbounded derived global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(A)`, at the standard model of
the derived category: the total right derived functor of `homSecs f`. -/
public abbrev derSecs : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
    DerivedCategory (ModuleCat.{u} A) :=
  (homSecs f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- The structure map `homSecs f ⟶ Qh ⋙ derSecs f` of the total right derived functor. -/
public abbrev derSecsUnit : homSecs f ⟶ DerivedCategory.Qh ⋙ derSecs f :=
  (homSecs f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))

/-- Termwise global sections on the homotopy category, read in `D(A)`, is termwise global
sections followed by localization. -/
private def secsFactors :
    HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⋙
        homSecs f ≅
      (secsOver f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((secsOver f).mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso (ModuleCat.{u} A))

variable {K L : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ}

private theorem isIso_homSecs_map_quot_map_iff (φ : K ⟶ L) :
    IsIso ((homSecs f).map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map φ)) ↔
      QuasiIso (((secsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  rw [show (homSecs f).map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map φ) =
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ homSecs f).map φ from rfl,
    NatIso.isIso_map_iff (secsFactors f)]
  exact DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} A) _

private theorem isIso_homologyFunctor_homSecs_map_quot_map_iff (φ : K ⟶ L) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
        ((homSecs f).map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map φ))) ↔
      QuasiIsoAt (((secsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) i := by
  rw [show (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
        ((homSecs f).map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map φ)) =
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ) ⋙ homSecs f) ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map φ from rfl,
    NatIso.isIso_map_iff (Functor.isoWhiskerRight (secsFactors f)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i))]
  exact isIso_homologyFunctor_map_Q_map_iff _ i

/-! ### Vanishing of the higher cohomology on an affine scheme -/

/-- On an affine scheme, the higher right derived functors of the global sections with values in
`A`-modules vanish on quasi-coherent modules. -/
public theorem isZero_rightDerivedPlus_secsOver [IsAffine X] (M : SheafOfModules.{u} X.ringCatSheaf)
    (hM : M.IsQuasicoherent) (p : ℤ) (hp : 0 < p) :
    IsZero (((secsOver f).rightDerivedPlus p).obj M) := by
  have hac : (secsOver f).rightAcyclic M := by
    refine (CategoryTheory.rightAcyclic_iff_isZero_rightDerived (secsOver f) M).2 fun q hq => ?_
    have := hM
    exact isZero_rightDerived_globalSectionsOver_of_isQuasicoherent f M q hq
  exact ((CategoryTheory.Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus
    (secsOver f) M).2 inferInstance).1 hac p hp

private theorem isIso_derSecsUnit_app_isKInjective
    (I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (hI : I.IsKInjective) :
    IsIso ((derSecsUnit f).app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) :=
  CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective (secsOver f) (derSecs f)
    (derSecsUnit f) (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) I hI

private theorem isIso_homologyFunctor_derSecs_map_truncGEπ [IsAffine X]
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      ((derSecs f).map ((DerivedCategory.TStructure.t.truncGEπ i).app E))) := by
  have h := isIso_homologyFunctor_map_rightDerivedFunctor_truncGEπ_of_isZero_rightDerivedPlus
    X (secsOver f) (derSecs f) (derSecsUnit f) 1
    (fun M hM p hp => isZero_rightDerivedPlus_secsOver f M hM p (by exact_mod_cast hp))
    E hE i i le_rfl
  have e : i - ((1 : ℕ) : ℤ) + 1 = i := by push_cast; ring
  rw [e] at h
  exact h

private theorem isIso_homologyFunctor_derSecs_map_truncLEι
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      ((derSecs f).map ((DerivedCategory.TStructure.t.truncLEι i).app E))) :=
  -- `secsOver f` is spelled with source `SheafOfModules X.ringCatSheaf`, whose `Preadditive`
  -- instance is declared separately from that of the definitionally equal `X.Modules` the
  -- library statement uses, so the additivity instance is transferred across by ascription.
  @isIso_homologyFunctor_map_rightDerivedFunctor_truncLEι X _ _ _ _ _ (secsOver f)
    (inferInstanceAs (secsOver f).Additive) (derSecs f) (derSecsUnit f)
    (inferInstanceAs ((derSecs f).IsRightDerivedFunctor (derSecsUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))))
    E hE i i le_rfl

/-! ### The bounded below case -/

private theorem quasiIso_secsOver_map_of_plus [IsAffine X]
    (M : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hM : CochainComplex.plus _ M) (hqc : ∀ n : ℤ, (M.X n).IsQuasicoherent)
    {I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ} (s : M ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s) :
    QuasiIso (((secsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map s) :=
  (isIso_globalSectionsComplexComparison_iff f s hI hs).1
    (isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent f M hM hqc)

private theorem isIso_derSecsUnit_app_of_plus [IsAffine X]
    (M : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hM : CochainComplex.plus _ M) (hqc : ∀ n : ℤ, (M.X n).IsQuasicoherent) :
    IsIso ((derSecsUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj M)) := by
  obtain ⟨I, s, hI, hs⟩ :=
    DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian
      (SheafOfModules.{u} X.ringCatSheaf) M
  refine (DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
    (A := SheafOfModules.{u} X.ringCatSheaf)
    (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) (homSecs f)
      (derSecs f)
    (derSecsUnit f) s hI hs).2 ?_
  exact (isIso_homSecs_map_quot_map_iff f s).2 (quasiIso_secsOver_map_of_plus f M hM hqc s hI hs)

/-! ### The factorization through the truncation -/

/-- The cohomology of a complex, read in the derived category. -/
private def homologyFunctorObjQhQuotIso (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≅
      K.homology n :=
  (DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) n).mapIso
      ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf)).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors (SheafOfModules.{u} X.ringCatSheaf) n).app K

/-- Let `u : E ⟶ E'` be a morphism of the derived category to an object in degrees `≥ i` which is an
isomorphism on the cohomology in degrees `≥ i`.  Then the induced morphism `τ_{≥i} E ⟶ E'` is an
isomorphism. -/
private theorem isIso_descTruncGE {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {E E' : DerivedCategory C} (u : E ⟶ E') (i : ℤ) [E'.IsGE i]
    (h : ∀ j : ℤ, i ≤ j → IsIso ((DerivedCategory.homologyFunctor C j).map u)) :
    IsIso (DerivedCategory.TStructure.t.descTruncGE u i) := by
  rw [DerivedCategory.isIso_iff]
  intro j
  rcases le_or_gt i j with hj | hj
  · have := DerivedCategory.isIso_homologyMap_truncGEπ_app i j hj E
    have : IsIso ((DerivedCategory.homologyFunctor C j).map
        ((DerivedCategory.TStructure.t.truncGEπ i).app E) ≫
          (DerivedCategory.homologyFunctor C j).map
            (DerivedCategory.TStructure.t.descTruncGE u i)) := by
      rw [← Functor.map_comp, DerivedCategory.TStructure.t.π_descTruncGE]
      exact h j hj
    exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor C j).map
      ((DerivedCategory.TStructure.t.truncGEπ i).app E)) _
  · exact ⟨⟨0, (((DerivedCategory.TStructure.t.truncGE i).obj E).isZero_of_isGE i j hj).eq_of_src
      _ _, (E'.isZero_of_isGE i j hj).eq_of_src _ _⟩⟩

private theorem isIso_homologyFunctor_derSecs_map_Qh_quot_map [IsAffine X]
    {K L : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ} (i : ℤ)
    (hK : ∀ n : ℤ, (K.homology n).IsQuasicoherent) (hL : L.IsStrictlyGE i)
    (π : K ⟶ L) (hπ : ∀ j : ℤ, i ≤ j → QuasiIsoAt π j) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map
      ((derSecs f).map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map π)))) := by
  let E := DerivedCategory.Qh.obj ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
    (ComplexShape.up ℤ)).obj K)
  let E' := DerivedCategory.Qh.obj ((HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
    (ComplexShape.up ℤ)).obj L)
  let u : E ⟶ E' := DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map π)
  have hGE : E'.IsGE i := DerivedCategory.TStructure.t.isGE_of_iso
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf)).app L).symm i
  have := isIso_descTruncGE u i fun j hj =>
    (isIso_homologyFunctor_map_Qh_quot_map_iff π j).2 (hπ j hj)
  have := isIso_homologyFunctor_derSecs_map_truncGEπ f E (fun n =>
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (homologyFunctorObjQhQuotIso K n).symm (hK n)) i
  change IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map ((derSecs f).map u))
  rw [← DerivedCategory.TStructure.t.π_descTruncGE u i, Functor.map_comp, Functor.map_comp]
  infer_instance

/-! ### Unbounded affine vanishing -/

private theorem isIso_derSecsUnit_app_of_truncations [IsAffine X]
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
    (hK : ∀ n : ℤ, (K.homology n).IsQuasicoherent)
    (hdata : ∀ i : ℤ, ∃ (L : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ)
      (π : K ⟶ L), L.IsStrictlyGE i ∧ (∀ n : ℤ, (L.X n).IsQuasicoherent) ∧
      (∀ j : ℤ, i ≤ j → QuasiIsoAt π j) ∧
      QuasiIsoAt (((secsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map π) i) :
    IsIso ((derSecsUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) := by
  rw [DerivedCategory.isIso_iff]
  intro i
  obtain ⟨L, π, hL, hLqc, hπ, hΓπ⟩ := hdata i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) i
  let p := (HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf)
    (ComplexShape.up ℤ)).map π
  have ha : IsIso (H.map ((homSecs f).map p)) :=
    (isIso_homologyFunctor_homSecs_map_quot_map_iff f π i).2 hΓπ
  have hb : IsIso ((derSecsUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj L)) :=
    isIso_derSecsUnit_app_of_plus f L ⟨i, hL⟩ hLqc
  have hd : IsIso (H.map ((DerivedCategory.Qh ⋙ derSecs f).map p)) :=
    isIso_homologyFunctor_derSecs_map_Qh_quot_map f i hK hL π hπ
  have key : IsIso (H.map ((derSecsUnit f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≫
      H.map ((DerivedCategory.Qh ⋙ derSecs f).map p)) := by
    rw [← Functor.map_comp, ← (derSecsUnit f).naturality p, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map ((DerivedCategory.Qh ⋙ derSecs f).map p))

/-! ### The affine case -/

/-- The terms of the degreewise sheafification of a complex of `R`-modules are quasi-coherent. -/
private theorem isQuasicoherent_X_tilde (R : CommRingCat.{u})
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).X n).IsQuasicoherent :=
  inferInstanceAs ((tilde.functor R).obj (M.X n)).IsQuasicoherent

/-- The cohomology sheaves of the degreewise sheafification of a complex of `R`-modules are
quasi-coherent: the terms are, and quasi-coherence is closed under kernels and cokernels. -/
private theorem isQuasicoherent_homology_tilde (R : CommRingCat.{u})
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℤ) :
    ((((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homology
      n).IsQuasicoherent :=
  CategoryTheory.ObjectProperty.prop_homology_of_prop_X
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
    (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
    (isQuasicoherent_X_tilde R M) n

/-- Let `M` be a complex of `R`-modules and `s : M̃ ⟶ I` a quasi-isomorphism to a K-injective
complex of modules on `Spec R`.  Then `Γ(Spec R, s)` is a quasi-isomorphism. -/
public theorem quasiIso_globalSectionsOver_map_tilde (R : CommRingCat.{u})
    (M : CochainComplex (ModuleCat.{u} R) ℤ)
    {I : CochainComplex (Spec R).Modules ℤ}
    (s : ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s) :
    QuasiIso (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map s) := by
  have hunit : IsIso ((derSecsUnit (𝟙 (Spec R))).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))) := by
    refine isIso_derSecsUnit_app_of_truncations (𝟙 (Spec R)) _
      (fun n => isQuasicoherent_homology_tilde R M n) fun i => ?_
    have h1 : CochainComplex.IsStrictlyGE
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj (M.truncGE i)) i :=
      inferInstance
    have h2 : ∀ n : ℤ, ((((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (M.truncGE i)).X n).IsQuasicoherent :=
      isQuasicoherent_X_tilde R _
    have h3 : ∀ j : ℤ, i ≤ j → QuasiIsoAt
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (M.πTruncGE i)) j := by
      intro j hj
      have := M.quasiIsoAt_πTruncGE i j hj
      infer_instance
    exact ⟨_, _, h1, h2, h3,
      quasiIsoAt_globalSectionsOver_map_tilde_map_πTruncGE R M i i le_rfl⟩
  exact (isIso_homSecs_map_quot_map_iff (𝟙 (Spec R)) s).1
    ((DCAG.SmallDerivedCategory.isIso_rightDerivedUnit_app_quotient_iff
      (A := SheafOfModules.{u} (Spec R).ringCatSheaf)
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)
      (homSecs (𝟙 (Spec R))) (derSecs (𝟙 (Spec R))) (derSecsUnit (𝟙 (Spec R))) s hI hs).1 hunit)

/-! ### Derived global sections detects the zero object -/

/-- The derived global sections of a complex are the global sections of a K-injective resolution. -/
private def derSecsObjIso {K I : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ} (s : K ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s) :
    (derSecs f).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj (((secsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  haveI := isIso_Qh_map_quotient_map_of_quasiIso s
  haveI := isIso_derSecsUnit_app_isKInjective f I hI
  (derSecs f).mapIso (asIso (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map s))) ≪≫
    (asIso ((derSecsUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I))).symm ≪≫
    (secsFactors f).app I

/-- The complex of modules on `Spec R` with the term `Ñ` in degree `i`, as the object `Ñ[-i]` of the
derived category. -/
private def singleTildeIso (R : CommRingCat.{u}) (i : ℤ) (N : ModuleCat.{u} R) :
    (DerivedCategory.singleFunctor (SheafOfModules.{u} (Spec R).ringCatSheaf) i).obj
        ((tilde.functor R).obj N) ≅
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor (ModuleCat.{u} R) i).obj N))) :=
  (DerivedCategory.singleFunctorIsoCompQ (SheafOfModules.{u} (Spec R).ringCatSheaf) i).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex (tilde.functor R)
      (ComplexShape.up ℤ) i).app N).symm ≪≫
    ((DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (Spec R).ringCatSheaf)).app _).symm

/-- The `i`-th cohomology of the derived global sections of `Ñ[-i]` on `Spec R` is `N`. -/
private def homologySecsSingleIso (R : CommRingCat.{u}) (i : ℤ) (N : ModuleCat.{u} R) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((derSecs (𝟙 (Spec R))).obj ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (Spec R).ringCatSheaf) i).obj ((tilde.functor R).obj N))) ≅ N := by
  let M := (CochainComplex.singleFunctor (ModuleCat.{u} R) i).obj N
  let S : CochainComplex (SheafOfModules.{u} (Spec R).ringCatSheaf) ℤ :=
    ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  have h : M.IsStrictlyGE i := inferInstanceAs
    (((CochainComplex.singleFunctor (ModuleCat.{u} R) i).obj N).IsStrictlyGE i)
  have hS : S.IsStrictlyGE i :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (tilde.functor R) i).2 h
  have := isIso_derSecsUnit_app_of_plus (𝟙 (Spec R)) S ⟨i, hS⟩ (isQuasicoherent_X_tilde R _)
  have : IsIso ((tildeGlobalSectionsComplexUnit R).app M) := NatIso.isIso_app_of_isIso _ _
  let e₂ : (derSecs (𝟙 (Spec R))).obj (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj S)) ≅
      DerivedCategory.Q.obj
        (((secsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj S) :=
    (asIso ((derSecsUnit (𝟙 (Spec R))).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj S))).symm ≪≫
      (secsFactors (𝟙 (Spec R))).app S
  let e₃ : ((secsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj S ≅ M :=
    (asIso ((tildeGlobalSectionsComplexUnit R).app M)).symm
  exact (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
      ((derSecs (𝟙 (Spec R))).mapIso (singleTildeIso R i N) ≪≫ e₂ ≪≫
        DerivedCategory.Q.mapIso e₃ ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} R) i).app N).symm) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) i).app N

/-- The truncation `τ_{≥i} τ_{≤i} E` is `Y[-i]` for an object `Y` isomorphic to `Hⁱ(E)`. -/
private theorem exists_truncGE_truncLE_iso_single {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (E : DerivedCategory C) (i : ℤ) :
    ∃ Y : C, Nonempty ((DerivedCategory.TStructure.t.truncGE i).obj
      ((DerivedCategory.TStructure.t.truncLE i).obj E) ≅
        (DerivedCategory.singleFunctor C i).obj Y) ∧
      Nonempty (Y ≅ (DerivedCategory.homologyFunctor C i).obj E) := by
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((DerivedCategory.TStructure.t.truncGE i).obj
      ((DerivedCategory.TStructure.t.truncLE i).obj E)) i
  have := DerivedCategory.isIso_homologyMap_truncGEπ_app i i le_rfl
    ((DerivedCategory.TStructure.t.truncLE i).obj E)
  have := DerivedCategory.isIso_homologyMap_truncLEι_app i i le_rfl E
  exact ⟨Y, ⟨e⟩, ⟨((DerivedCategory.singleFunctorCompHomologyFunctorIso C i).app Y).symm ≪≫
    (DerivedCategory.homologyFunctor C i).mapIso e.symm ≪≫
    (asIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ i).app
        ((DerivedCategory.TStructure.t.truncLE i).obj E)))).symm ≪≫
    asIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLEι i).app E))⟩⟩

/-- The `i`-th cohomology of the derived global sections of an object with quasi-coherent cohomology
on `Spec R` is that of its truncation `τ_{≥i} τ_{≤i}`. -/
private theorem nonempty_homology_derSecs_iso_truncGE_truncLE (R : CommRingCat.{u})
    (E : DerivedCategory (SheafOfModules.{u} (Spec R).ringCatSheaf))
    (hE : ∀ n : ℤ, SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u} (Spec R).ringCatSheaf) n).obj E))
    (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((derSecs (𝟙 (Spec R))).obj E) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj ((derSecs (𝟙 (Spec R))).obj
        ((DerivedCategory.TStructure.t.truncGE i).obj
          ((DerivedCategory.TStructure.t.truncLE i).obj E)))) := by
  have := isIso_homologyFunctor_derSecs_map_truncLEι (𝟙 (Spec R)) E hE i
  have := isIso_homologyFunctor_derSecs_map_truncGEπ (𝟙 (Spec R))
    ((DerivedCategory.TStructure.t.truncLE i).obj E)
    (DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj _ E hE i) i
  exact ⟨(asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
      ((derSecs (𝟙 (Spec R))).map ((DerivedCategory.TStructure.t.truncLEι i).app E)))).symm ≪≫
    asIso ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).map
      ((derSecs (𝟙 (Spec R))).map ((DerivedCategory.TStructure.t.truncGEπ i).app
        ((DerivedCategory.TStructure.t.truncLE i).obj E))))⟩

/-- Let `K` be a complex of modules on `Spec R` with quasi-coherent cohomology and `s : K ⟶ I` a
quasi-isomorphism to a K-injective complex.  If `Γ(Spec R, I)` is acyclic, then `K` is acyclic. -/
public theorem isZero_homology_of_isZero_homology_globalSectionsOver (R : CommRingCat.{u})
    (K : CochainComplex (SheafOfModules.{u} (Spec R).ringCatSheaf) ℤ)
    (hK : ∀ n : ℤ, (K.homology n).IsQuasicoherent)
    {I : CochainComplex (SheafOfModules.{u} (Spec R).ringCatSheaf) ℤ} (s : K ⟶ I)
    (hI : I.IsKInjective) (hs : QuasiIso s)
    (hac : ∀ n : ℤ, IsZero ((((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I).homology n)) (i : ℤ) :
    IsZero (K.homology i) := by
  let E := DerivedCategory.Qh.obj
    ((HomotopyCategory.quotient (SheafOfModules.{u} (Spec R).ringCatSheaf)
      (ComplexShape.up ℤ)).obj K)
  have hE (n : ℤ) := (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (homologyFunctorObjQhQuotIso K n).symm (hK n)
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
      ((derSecs (𝟙 (Spec R))).obj E)) :=
    ((hac i).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) i).app _)).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
        (derSecsObjIso (𝟙 (Spec R)) s hI hs))
  obtain ⟨Y, ⟨e⟩, ⟨eY⟩⟩ := exists_truncGE_truncLE_iso_single E i
  have eY := eY ≪≫ homologyFunctorObjQhQuotIso K i
  obtain ⟨N, ⟨eN⟩⟩ : (tilde.functor R).essImage Y := by
    rw [essImage_tilde]
    exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso eY.symm (hK i)
  obtain ⟨t⟩ := nonempty_homology_derSecs_iso_truncGE_truncLE R E hE i
  have hN : IsZero N := hz.of_iso ((homologySecsSingleIso R i N).symm ≪≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
      ((derSecs (𝟙 (Spec R))).mapIso ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (Spec R).ringCatSheaf) i).mapIso eN ≪≫ e.symm)) ≪≫ t.symm)
  exact (Functor.map_isZero (tilde.functor R) hN).of_iso (eN ≪≫ eY).symm

end AlgebraicGeometry

end

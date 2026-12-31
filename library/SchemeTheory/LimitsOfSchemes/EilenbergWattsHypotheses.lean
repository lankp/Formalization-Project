/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/EilenbergWattsHypotheses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.TopDegreeBaseChange.CohomologyDirectSums
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.LimitsOfSchemes.BaseChangeVanishing
public import SchemeTheory.LimitsOfSchemes.CohomologyLinear
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.LimitsOfSchemes.TopDegreeRightExact
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels

/-!
# Exactness and direct sums for cohomology of quasi-coherent modules in top degree

On a quasi-compact quasi-separated scheme `X`, cohomology of quasi-coherent modules commutes with
direct sums, and `H^d` is right exact if `H^{d+1}` vanishes.

## Main definitions

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.qcohCohomology`: cohomology in degree `d`, from
  quasi-coherent modules to `Γ(X, ⊤)`-modules.

## Main results

* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.preservesFiniteColimits_qcohCohomology`: right
  exactness.
* `DCAG.AlgebraicGeometry.TopDegreeBaseChange.preservesColimitsOfShape_discrete_qcohCohomology`:
  direct sums.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### The quasi-coherent subcategory and the exactness of its inclusion -/

/-- The inclusion of the quasi-coherent modules is additive. -/
instance additive_ι_isQuasicoherent (X : Scheme.{u}) :
    (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)).Additive :=
  ⟨by intros; rfl⟩

/-- The inclusion of the quasi-coherent modules is left exact. -/
noncomputable instance preservesFiniteLimits_ι_isQuasicoherent (X : Scheme.{u}) :
    PreservesFiniteLimits (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)) :=
  have : ∀ {A B : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0)
        (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)) :=
    fun f ↦ ObjectProperty.preservesKernels_ι _ f
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The inclusion of the quasi-coherent modules is right exact. -/
noncomputable instance preservesFiniteColimits_ι_isQuasicoherent (X : Scheme.{u}) :
    PreservesFiniteColimits (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)) :=
  have : ∀ {A B : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory} (f : A ⟶ B),
      PreservesColimit (parallelPair f 0)
        (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf)) :=
    fun f ↦ ObjectProperty.preservesCokernels_ι _ f
  have : HasFiniteCoproducts (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
    have := @Abelian.hasFiniteBiproducts _ _ (instAbelianQuasicoherentModules X)
    hasFiniteCoproducts_of_hasFiniteBiproducts _
  Functor.preservesFiniteColimits_of_preservesCokernels _

/-- A short exact sequence of quasi-coherent modules is a short exact sequence of sheaves of
modules. -/
theorem shortExact_map_ι_isQuasicoherent (X : Scheme.{u})
    {S : ShortComplex (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory}
    (hS : S.ShortExact) :
    (S.map (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf))).ShortExact :=
  (show ∀ T : ShortComplex (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory,
      T.ShortExact →
        (T.map (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf))).ShortExact from
    ((Functor.exact_tfae
      (ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf))).out 4 1).mp
        (And.intro (preservesFiniteLimits_ι_isQuasicoherent X)
          (preservesFiniteColimits_ι_isQuasicoherent X))) S hS

/-! ### Right exactness -/

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- For an additive functor `F` and a short exact sequence, `R^d F(X₁) ⟶ R^d F(X₂) ⟶ R^d F(X₃) ⟶ 0`
is exact if `R^{d+1} F(X₁)` vanishes. -/
theorem exact_and_epi_map_rightDerived_of_isZero (F : C ⥤ D) [F.Additive]
    {S : ShortComplex C} (hS : S.ShortExact) (d : ℕ)
    (h₁ : IsZero ((F.rightDerivedPlus ((d : ℤ) + 1)).obj S.X₁)) :
    (S.map (F.rightDerived d)).Exact ∧ Epi ((F.rightDerived d).map S.g) := by
  obtain ⟨hex, hepi⟩ :=
    exact_and_epi_map_rightDerivedPlus_of_isZero F hS (d : ℤ) ((d : ℤ) + 1) rfl h₁
  set e := DCAG.DerivedIndexing.rightDerivedIso F d
  have iso : (S.map (F.rightDerived d)) ≅
      ShortComplex.mk ((F.rightDerivedPlus (d : ℤ)).map S.f)
        ((F.rightDerivedPlus (d : ℤ)).map S.g)
        (rightDerivedPlus_map_f_comp_map_g F hS (d : ℤ)) :=
    ShortComplex.isoMk (e.app S.X₁) (e.app S.X₂) (e.app S.X₃)
      (e.hom.naturality S.f).symm (e.hom.naturality S.g).symm
  refine ⟨ShortComplex.exact_of_iso iso.symm hex, ?_⟩
  have h2 : Epi ((F.rightDerived d).map S.g ≫ (e.app S.X₃).hom) := by
    rw [show (e.app S.X₃).hom = e.hom.app S.X₃ from rfl, e.hom.naturality S.g]
    infer_instance
  exact (epi_comp_iff_of_isIso _ _).mp h2

end General

/-! ### Quasi-compact opens of a scheme -/

/-- On a quasi-separated scheme two quasi-compact opens meet in a quasi-compact open. -/
theorem interCompactOpenIsCompact_scheme (X : Scheme.{u}) [QuasiSeparatedSpace (X : Type u)] :
    QuasiSeparatedSpace (X : Type u) :=
  ⟨fun U V hU hUc hV hVc ↦ QuasiSeparatedSpace.inter_isCompact U V hU hUc hV hVc⟩

/-! ### Direct sums -/

/-- Cohomology of a quasi-compact quasi-separated scheme commutes with arbitrary direct sums, as a
functor valued in `Γ(X, ⊤)`-modules. -/
theorem preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections (X : Scheme.{u})
    [CompactSpace (X : Type u)] [QuasiSeparatedSpace (X : Type u)] (q : ℕ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((moduleGlobalSections X).rightDerived q) := by
  have h1 : PreservesColimitsOfShape (Discrete J) (Hfunctor X.ringCatSheaf ⊤ q) :=
    DCAG.Cohomology.DirectSum.preservesColimitsOfShape_discrete_Hfunctor X.ringCatSheaf
      inferInstance (interCompactOpenIsCompact_scheme X) ⊤
      (by simpa using CompactSpace.isCompact_univ) q J
  have h2 : PreservesColimitsOfShape (Discrete J)
      ((moduleGlobalSections X).rightDerived q ⋙
        forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}) :=
    @preservesColimitsOfShape_of_natIso _ _ _ _ _ _ _ _
      (DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf ⊤ q).symm h1
  exact preservesColimitsOfShape_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u})

/-! ### Cohomology of quasi-coherent modules -/

/-- The degree-`d` cohomology of a scheme, restricted to quasi-coherent modules, as a functor from
the quasi-coherent modules on `X` to `Γ(X, ⊤)`-modules. -/
noncomputable def qcohCohomology (X : Scheme.{u}) (d : ℕ) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  ObjectProperty.ι (SheafOfModules.isQuasicoherent X.ringCatSheaf) ⋙
    (moduleGlobalSections X).rightDerived d

/-- `qcohCohomology` is additive. -/
instance additive_qcohCohomology (X : Scheme.{u}) (d : ℕ) : (qcohCohomology X d).Additive where
  map_add := ((moduleGlobalSections X).rightDerived d).map_add

/-- If `H^{d+1}(X, F) = 0` for every quasi-coherent `F`, then `qcohCohomology X d` preserves finite
colimits. -/
theorem preservesFiniteColimits_qcohCohomology (X : Scheme.{u}) (d : ℕ)
    (hvan : ∀ F : X.Modules, F.IsQuasicoherent →
      IsZero (((moduleGlobalSections X).rightDerivedPlus ((d : ℤ) + 1)).obj F)) :
    PreservesFiniteColimits (qcohCohomology X d) := by
  rw [Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi]
  intro S hS
  exact exact_and_epi_map_rightDerived_of_isZero (moduleGlobalSections X)
    (shortExact_map_ι_isQuasicoherent X hS) d (hvan _ S.X₁.property)

/-- On a quasi-compact quasi-separated scheme, cohomology of quasi-coherent modules commutes with
direct sums. -/
theorem preservesColimitsOfShape_discrete_qcohCohomology (X : Scheme.{u})
    [CompactSpace (X : Type u)] [QuasiSeparatedSpace (X : Type u)] (d : ℕ) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (qcohCohomology X d) := by
  let P := SheafOfModules.isQuasicoherent X.ringCatSheaf
  let _ : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape
      (K := Discrete J) X
  let _ : HasColimitsOfShape (Discrete J) P.FullSubcategory :=
    Limits.hasColimitsOfShape_of_closedUnderColimits (J := Discrete J) (P := P)
  let _ : CreatesColimitsOfShape (Discrete J) (ObjectProperty.ι P) := inferInstance
  let iotaP : P.FullSubcategory ⥤ X.Modules := ObjectProperty.ι P
  let H : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) := (moduleGlobalSections X).rightDerived d
  let hι : PreservesColimitsOfShape (Discrete J) iotaP :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) (ObjectProperty.ι P))
  let hH : PreservesColimitsOfShape (Discrete J) H :=
    preservesColimitsOfShape_discrete_rightDerived_moduleGlobalSections X d J
  exact inferInstanceAs (PreservesColimitsOfShape (Discrete J) (iotaP ⋙ H))

end DCAG.AlgebraicGeometry.TopDegreeBaseChange

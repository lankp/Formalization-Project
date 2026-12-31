/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/FilteredComplexSpectralSequence/
FilteredKInjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Tactic.ENatToNat
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.FilteredDerivedCategory.InjectiveResolutions
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.HomologicalAlgebra.FilteredComplex.PageInfinity
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.Injectives.FilteredComplex.KInjectiveResolution
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The spectral sequence of a filtered complex of sheaves

Let `(X, O_X)` be a ringed space and `K` a filtered complex of `O_X`-modules. The global sections of
a filtered K-injective resolution of `K` are a filtered complex of `Γ(X, O_X)`-modules. Its spectral
sequence has differentials `d_r` of bidegree `(r, -r + 1)` and first page

`E_1^{p, q} = H^{p + q}(X, gr^p K)`.

If for every `n` the map `H^n(X, F^p K) ⟶ H^n(X, K)` is an isomorphism for `p ≪ 0` and its source is
zero for `p ≫ 0`, then the spectral sequence is bounded and converges to `H^*(X, K)`.

## Main definitions

* `DCAG.Cohomology.FilteredComplex.hypercohomology`,
  `DCAG.Cohomology.FilteredComplex.hypercohomologyMap`: the cohomology of the derived global
  sections of a complex of modules.
* `DCAG.Cohomology.FilteredComplex.globalSectionsToHypercohomology`: the comparison from the
  cohomology of the complex of global sections to hypercohomology.
* `DCAG.Cohomology.FilteredComplex.globalSectionsFilteredComplex`: the global sections of a filtered
  complex of modules.
* `DCAG.Cohomology.FilteredComplex.FilteredKInjectiveResolution`: a filtered K-injective resolution.

## Main results

* `DCAG.Cohomology.FilteredComplex.isIso_globalSectionsToHypercohomology_app`: the comparison is an
  isomorphism at a K-injective complex.
* `DCAG.Cohomology.FilteredComplex.exists_filteredKInjectiveResolution`: every filtered complex has
  a filtered K-injective resolution.
* `DCAG.Cohomology.FilteredComplex.spectralSequence_of_filteredKInjectiveResolution`: the first page
  and the convergence for a given resolution.
* `DCAG.Cohomology.FilteredComplex.exists_spectralSequence_of_filteredComplex`: the spectral
  sequence of a filtered complex.

## References

* [Stacks Project, Tag 0BKK](https://stacks.math.columbia.edu/tag/0BKK)
* [Stacks Project, Tag 0BKI](https://stacks.math.columbia.edu/tag/0BKI)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HypercohomologyEdge.HomologyComparison

universe u

namespace DCAG.Cohomology.FilteredComplex

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSpace.{u, u})

/-- The hypercohomology `H^n(X, K)` of a complex of modules, for a derived functor `RΓ` of global
sections. It is reducible since it only abbreviates a composite. -/
abbrev hypercohomology
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (n : ℤ) :
    ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤)) :=
  (DerivedCategory.homologyFunctor
    (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).obj
      (RΓ.obj (DerivedCategory.Q.obj K))

/-- The map on hypercohomology induced by a map of complexes. It is reducible since it only
abbreviates a composite. -/
abbrev hypercohomologyMap
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    {K L : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ} (f : K ⟶ L) (n : ℤ) :
    hypercohomology X RΓ K n ⟶ hypercohomology X RΓ L n :=
  (DerivedCategory.homologyFunctor
    (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).map
      (RΓ.map (DerivedCategory.Q.map f))

/-- The global sections of a complex of modules, in each degree. It is reducible since it only
abbreviates a functor. -/
abbrev globalSectionsComplexFunctor :
    CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ ⥤
      CochainComplex (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) ℤ :=
  (SheafOfModules.evaluation (structureSheafRing X) (op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- The comparison from the cohomology of the complex of global sections to hypercohomology that the
unit `α` of the derived functor induces. -/
def globalSectionsToHypercohomology
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    (n : ℤ) :
    globalSectionsComplexFunctor X ⋙
        HomologicalComplex.homologyFunctor
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (ComplexShape.up ℤ) n ⟶
      DerivedCategory.Q ⋙ RΓ ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n :=
  Functor.whiskerLeft (globalSectionsComplexFunctor X)
      (HomotopyCategory.homologyFunctorFactors
        (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (ComplexShape.up ℤ) n).inv ≫
    Functor.whiskerLeft (globalSectionsComplexFunctor X ⋙
        HomotopyCategory.quotient (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤)))
          (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh
        (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).inv ≫
    Functor.whiskerRight
      ((SheafOfModules.evaluation (structureSheafRing X) (op ⊤)).mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).inv
      (DerivedCategory.Qh ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n) ≫
    Functor.whiskerRight
      (Functor.whiskerLeft
        (HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
        α)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n) ≫
    Functor.whiskerRight
      (Functor.whiskerRight
        (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).hom RΓ)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n)

/-- The unit of a derived functor of global sections is an isomorphism at a K-injective complex. -/
lemma isIso_unit_app_of_isKInjective
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective) :
    IsIso (α.app ((HomotopyCategory.quotient
      (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)).obj I)) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X)) := inferInstance
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (homotopySections (structureSheafRing X) (⊤ : Opens X.carrier))
    (fun L ↦ ⟨(DCAG.Injectives.kInjectiveResolutionFunctor
        (SheafOfModules.{u} (structureSheafRing X))).obj L,
      (DCAG.Injectives.kInjectiveResolutionInclusion
        (SheafOfModules.{u} (structureSheafRing X))).app L, inferInstance, inferInstance⟩)).2
    DerivedCategory.Qh RΓ α I hI

/-- The comparison with hypercohomology is an isomorphism at a K-injective complex. -/
instance isIso_globalSectionsToHypercohomology_app
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) [I.IsKInjective] (n : ℤ) :
    IsIso ((globalSectionsToHypercohomology X RΓ α n).app I) := by
  have := isIso_unit_app_of_isKInjective X RΓ α I inferInstance
  dsimp only [globalSectionsToHypercohomology]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

/-- The hypercohomology of a K-injective complex is the cohomology of its complex of global
sections. -/
def hypercohomologyIsoGlobalSectionsHomology
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) [I.IsKInjective] (n : ℤ) :
    hypercohomology X RΓ I n ≅ ((globalSectionsComplexFunctor X).obj I).homology n :=
  (asIso ((globalSectionsToHypercohomology X RΓ α n).app I)).symm

/-- The isomorphism `hypercohomologyIsoGlobalSectionsHomology` is natural. -/
lemma hypercohomologyIsoGlobalSectionsHomology_naturality
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    {I J : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ}
    [I.IsKInjective] [J.IsKInjective] (f : I ⟶ J) (n : ℤ) :
    hypercohomologyMap X RΓ f n ≫
        (hypercohomologyIsoGlobalSectionsHomology X RΓ α J n).hom =
      (hypercohomologyIsoGlobalSectionsHomology X RΓ α I n).hom ≫
        HomologicalComplex.homologyMap ((globalSectionsComplexFunctor X).map f) n := by
  have h : CommSq (HomologicalComplex.homologyMap ((globalSectionsComplexFunctor X).map f) n)
      (asIso ((globalSectionsToHypercohomology X RΓ α n).app I)).hom
      (asIso ((globalSectionsToHypercohomology X RΓ α n).app J)).hom
      (hypercohomologyMap X RΓ f n) :=
    ⟨(globalSectionsToHypercohomology X RΓ α n).naturality f⟩
  exact h.vert_inv.w

/-- The map on hypercohomology is compatible with composition. -/
private lemma hypercohomologyMap_comp
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    {K L M : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ}
    (f : K ⟶ L) (g : L ⟶ M) (n : ℤ) :
    hypercohomologyMap X RΓ (f ≫ g) n =
      hypercohomologyMap X RΓ f n ≫ hypercohomologyMap X RΓ g n := by
  simp only [hypercohomologyMap, Functor.map_comp]

/-- The global sections of a filtered complex of modules, a filtered complex. -/
def globalSectionsFilteredComplex
    (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) :
    CochainComplex.Filtered (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) :=
  J.mapOfMono (globalSectionsComplexFunctor X) (fun _ ↦ inferInstance)

/-- The complex underlying the global sections of `J` consists of the global sections of the complex
underlying `J`. -/
@[simp]
lemma globalSectionsFilteredComplex_X
    (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) :
    (globalSectionsFilteredComplex X J).X = (globalSectionsComplexFunctor X).obj J.X :=
  rfl

/-- The inclusion of a filtration step of the global sections of `J` consists of the global sections
of the inclusion for `J`. -/
@[simp]
lemma globalSectionsFilteredComplex_filtration_ι_app
    (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) (p : ℤᵒᵖ) :
    (globalSectionsFilteredComplex X J).filtration.ι.app p =
      (globalSectionsComplexFunctor X).map (J.filtration.ι.app p) :=
  rfl

/-- A filtered K-injective resolution of a filtered complex `K`: a filtered quasi-isomorphism from
`K` to a filtered complex that is K-injective, with K-injective graded pieces and with K-injective
and termwise injective filtration steps. -/
structure FilteredKInjectiveResolution
    (K : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) where
  /-- The filtered complex resolving `K`. -/
  obj : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))
  /-- The filtered quasi-isomorphism from `K` to the resolution. -/
  map : K ⟶ obj
  /-- The map is a quasi-isomorphism on the ambient complexes. -/
  quasiIso : QuasiIso map.hom
  /-- The map is a quasi-isomorphism on every filtration step. -/
  quasiIso_step (p : ℤ) : QuasiIso (map.natTrans.app (op p))
  /-- The map is a quasi-isomorphism on every graded piece. -/
  quasiIso_gr (p : ℤ) : QuasiIso ((FilteredObject.gr p).map map)
  /-- Every filtration step of the resolution is termwise injective. -/
  injective_step (p n : ℤ) : Injective ((obj.filtration.obj (op p)).X n)
  /-- The ambient complex of the resolution is K-injective. -/
  isKInjective : obj.X.IsKInjective
  /-- Every filtration step of the resolution is K-injective. -/
  isKInjective_step (p : ℤ) : (obj.filtration.obj (op p)).IsKInjective
  /-- Every graded piece of the resolution is K-injective. -/
  isKInjective_gr (p : ℤ) : ((FilteredObject.gr p).obj obj).IsKInjective

namespace FilteredKInjectiveResolution

variable
    {X}
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    [RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))]
    {K : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))}
    (R : FilteredKInjectiveResolution X K)

include α in
/-- The hypercohomology of a filtration step of `K` is the cohomology of the global sections of the
filtration step of the resolution. -/
def cmpStep (p n : ℤ) :
    hypercohomology X RΓ (K.filtration.obj (op p)) n ≅
      ((globalSectionsFilteredComplex X R.obj).filtration.obj (op p)).homology n := by
  letI := R.isKInjective_step p
  letI : QuasiIso (R.map.natTrans.app (op p)) := R.quasiIso_step p
  exact (DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).mapIso
      (RΓ.mapIso (asIso (DerivedCategory.Q.map (R.map.natTrans.app (op p))))) ≪≫
    hypercohomologyIsoGlobalSectionsHomology X RΓ α (R.obj.filtration.obj (op p)) n

include α in
/-- The hypercohomology of `K` is the cohomology of the global sections of the resolution. -/
def cmpTotal (n : ℤ) :
    hypercohomology X RΓ K.X n ≅ (globalSectionsFilteredComplex X R.obj).X.homology n := by
  letI := R.isKInjective
  letI : QuasiIso R.map.hom := R.quasiIso
  exact (DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) n).mapIso
      (RΓ.mapIso (asIso (DerivedCategory.Q.map R.map.hom))) ≪≫
    hypercohomologyIsoGlobalSectionsHomology X RΓ α R.obj.X n

/-- The isomorphisms `cmpStep` and `cmpTotal` are compatible with the inclusion of a filtration
step. -/
lemma cmp_square (p n : ℤ) :
    (R.cmpStep RΓ α p n).hom ≫
        HomologicalComplex.homologyMap
          ((globalSectionsFilteredComplex X R.obj).filtration.ι.app (op p)) n =
      hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n ≫ (R.cmpTotal RΓ α n).hom := by
  have := R.isKInjective
  have := R.isKInjective_step p
  have : QuasiIso (R.map.natTrans.app (op p)) := R.quasiIso_step p
  have : QuasiIso R.map.hom := R.quasiIso
  have hnat := hypercohomologyIsoGlobalSectionsHomology_naturality X RΓ α
    (I := R.obj.filtration.obj (op p)) (J := R.obj.X)
    (R.obj.filtration.ι.app (op p) : R.obj.filtration.obj (op p) ⟶ R.obj.X) n
  have hmapComm : hypercohomologyMap X RΓ (R.map.natTrans.app (op p)) n ≫
      hypercohomologyMap X RΓ (R.obj.filtration.ι.app (op p)) n =
      hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n ≫
        hypercohomologyMap X RΓ R.map.hom n := by
    rw [← hypercohomologyMap_comp, ← hypercohomologyMap_comp, R.map.comm (op p)]
  change (hypercohomologyMap X RΓ (R.map.natTrans.app (op p)) n ≫
        (hypercohomologyIsoGlobalSectionsHomology X RΓ α
          (R.obj.filtration.obj (op p)) n).hom) ≫
      HomologicalComplex.homologyMap
        ((globalSectionsComplexFunctor X).map (R.obj.filtration.ι.app (op p))) n =
    hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n ≫
      hypercohomologyMap X RΓ R.map.hom n ≫
        (hypercohomologyIsoGlobalSectionsHomology X RΓ α R.obj.X n).hom
  rw [Category.assoc, ← hnat, ← Category.assoc, hmapComm]
  simp only [Category.assoc]

include α in
/-- If the hypercohomology of the filtration steps of `K` is zero for `p ≥ p₀`, then so is the
cohomology of the filtration steps of the global sections of the resolution. -/
lemma eventually_isZero_homology {n p₀ : ℤ}
    (h : ∀ p : ℤ, p₀ ≤ p → IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n)) (p : ℤ)
    (hp : p₀ ≤ p) :
    IsZero (((globalSectionsFilteredComplex X R.obj).filtration.obj (op p)).homology n) :=
  IsZero.of_iso (h p hp) (R.cmpStep RΓ α p n).symm

include α in
/-- If the hypercohomology of the filtration steps of `K` maps isomorphically to that of `K` for
`p ≤ p₁`, then the same holds for the cohomology of the global sections of the resolution. -/
lemma eventually_isIso_homologyMap {n p₁ : ℤ}
    (h : ∀ p : ℤ, p ≤ p₁ → IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n))
    (p : ℤ) (hp : p ≤ p₁) :
    IsIso (HomologicalComplex.homologyMap
      ((globalSectionsFilteredComplex X R.obj).filtration.ι.app (op p)) n) := by
  have := h p hp
  have hformula : HomologicalComplex.homologyMap
      ((globalSectionsFilteredComplex X R.obj).filtration.ι.app (op p)) n =
      (R.cmpStep RΓ α p n).inv ≫
        hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n ≫ (R.cmpTotal RΓ α n).hom := by
    rw [← R.cmp_square RΓ α p n]
    simp
  rw [hformula]
  infer_instance

include α in
/-- The first page of the spectral sequence of the global sections of the resolution is the
hypercohomology of the graded pieces of `K`. -/
lemma nonempty_firstPageIso (p q : ℤ) :
    Nonempty
      (((CochainComplex.Filtered.spectralSequenceFunctor.obj
          (globalSectionsFilteredComplex X R.obj)).page 1 (by lia)).X (p, q) ≅
        hypercohomology X RΓ ((FilteredObject.gr p).obj K) (p + q)) := by
  obtain ⟨_, _, _, hgr⟩ := FilteredComplexSpectralSequence.exists_iso_gradedPiece_zeroPage
    (globalSectionsFilteredComplex X R.obj)
    (CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X R.obj))
    (fun _ _ ↦ rfl)
    (CochainComplex.filtrationSubobject_antitone (globalSectionsFilteredComplex X R.obj))
  obtain ⟨ePage⟩ := hgr p q (p + q) rfl
  have := R.isKInjective_gr p
  have : QuasiIso ((FilteredObject.gr p).map R.map) := R.quasiIso_gr p
  have hq : IsIso (DerivedCategory.Q.map ((FilteredObject.gr p).map R.map)) := inferInstance
  let egr : (FilteredObject.gr p).obj (globalSectionsFilteredComplex X R.obj) ≅
      (globalSectionsComplexFunctor X).obj ((FilteredObject.gr p).obj R.obj) := by
    change cokernel ((globalSectionsComplexFunctor X).map
        (R.obj.filtration.step (FilteredObject.succHom p))) ≅
      (globalSectionsComplexFunctor X).obj
        (cokernel (R.obj.filtration.step (FilteredObject.succHom p)))
    exact CochainComplex.cokernelMapIsoOfInjective
      (SheafOfModules.evaluation (structureSheafRing X) (op ⊤))
      (R.obj.filtration.step (FilteredObject.succHom p))
      (fun n ↦ R.injective_step (p + 1) n)
  exact ⟨ePage ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) (p + q)).mapIso egr ≪≫
    (hypercohomologyIsoGlobalSectionsHomology X RΓ α
      ((FilteredObject.gr p).obj R.obj) (p + q)).symm ≪≫
    ((DerivedCategory.homologyFunctor
      (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) (p + q)).mapIso
      (RΓ.mapIso (asIso (DerivedCategory.Q.map ((FilteredObject.gr p).map R.map))))).symm⟩

include α in
/-- The two boundedness conditions on the hypercohomology of the filtration steps of `K` pass to the
cohomology of the global sections of the resolution. -/
lemma eventually_homology_bounds
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) :
    (∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p → IsZero
      (((globalSectionsFilteredComplex X R.obj).filtration.obj (op p)).homology n)) ∧
      ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ → IsIso (HomologicalComplex.homologyMap
        ((globalSectionsFilteredComplex X R.obj).filtration.ι.app (op p)) n) :=
  ⟨fun n ↦ ⟨(hzero n).choose, R.eventually_isZero_homology RΓ α (hzero n).choose_spec⟩,
    fun n ↦ ⟨(hiso n).choose, R.eventually_isIso_homologyMap RΓ α (hiso n).choose_spec⟩⟩

omit [RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))] in
/-- The images of the hypercohomology of the filtration steps in the hypercohomology of `K`
decrease. -/
private lemma antitone_imageSubobject_hypercohomologyMap (n : ℤ) :
    Antitone fun p : ℤ ↦ (imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n) :
      Subobject (hypercohomology X RΓ K.X n)) := by
  intro p p' hpp'
  have hcomp : K.filtration.diagram.map (homOfLE hpp').op ≫ K.filtration.ι.app (op p) =
      K.filtration.ι.app (op p') := K.filtration.diagram_map_comp_ι_app _
  apply imageSubobject_le (hypercohomologyMap X RΓ (K.filtration.ι.app (op p')) n)
    (hypercohomologyMap X RΓ (K.filtration.diagram.map (homOfLE hpp').op) n ≫
      factorThruImageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n))
  rw [Category.assoc, imageSubobject_arrow_comp, ← hypercohomologyMap_comp, hcomp]

omit [RΓ.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))] in
/-- Under the two boundedness conditions the filtration of the hypercohomology of `K` is finite. -/
private lemma exists_imageSubobject_eq_top_and_eq_bot {n p₀ p₁ : ℤ}
    (hiso : ∀ p : ℤ, p ≤ p₀ → IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n))
    (hzero : ∀ p : ℤ, p₁ ≤ p → IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n)) :
    ∃ a b : ℤ, a ≤ b ∧
      (imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op a)) n) :
        Subobject (hypercohomology X RΓ K.X n)) = ⊤ ∧
      (imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op b)) n) :
        Subobject (hypercohomology X RΓ K.X n)) = ⊥ := by
  have := hiso p₀ le_rfl
  refine ⟨p₀, max p₀ p₁, le_max_left _ _, Subobject.imageSubobject_eq_top_of_epi _, ?_⟩
  rw [(hzero _ (le_max_right p₀ p₁)).eq_of_src
    (hypercohomologyMap X RΓ (K.filtration.ι.app (op (max p₀ p₁))) n) 0, imageSubobject_zero]

/-- The filtration of the cohomology of the global sections of the resolution is the filtration of
the hypercohomology of `K`. -/
private lemma mapIso_inducedFiltrationStep (n s : ℤ) :
    Subobject.mapIsoToOrderIso (R.cmpTotal RΓ α n).symm
        ((globalSectionsFilteredComplex X R.obj).inducedFiltrationStep n s) =
      imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op s)) n) := by
  have h₀ : (Subobject.map (R.cmpTotal RΓ α n).hom).obj
      (imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op s)) n)) =
        (globalSectionsFilteredComplex X R.obj).inducedFiltrationStep n s := by
    rw [Subobject.map_imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op s)) n)
      (R.cmpTotal RΓ α n)]
    exact (congrArg (fun f ↦ imageSubobject f) (R.cmp_square RΓ α s n).symm).trans
      (imageSubobject_iso_comp (R.cmpStep RΓ α s n).hom _)
  have h : (Subobject.map (R.cmpTotal RΓ α n).inv).obj
      ((globalSectionsFilteredComplex X R.obj).inducedFiltrationStep n s) =
        imageSubobject (hypercohomologyMap X RΓ (K.filtration.ι.app (op s)) n) := by
    rw [← h₀]
    simp_rw [← Subobject.map_comp, Iso.hom_inv_id, Subobject.map_id]
  exact h

include α in
/-- If for every `n` the hypercohomology `H^n(X, F^p K)` is zero for `p ≫ 0` and maps isomorphically
to `H^n(X, K)` for `p ≪ 0`, then the spectral sequence of the global sections of the resolution is
bounded, the induced filtration of the hypercohomology of `K` is finite, and the infinity page is
its associated graded. -/
lemma converges
    (hzero : ∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
      IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n))
    (hiso : ∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
      IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) :
    (∀ n : ℤ, {p : ℤ | ¬ IsZero
      (((CochainComplex.Filtered.spectralSequenceFunctor.obj
        (globalSectionsFilteredComplex X R.obj)).page 1 (by lia)).X (p, n - p))}.Finite) ∧
      ∃ (F : ∀ n : ℤ, ℤ → Subobject (hypercohomology X RΓ K.X n))
        (hF : ∀ n : ℤ, Antitone (F n)),
        (∀ n p : ℤ, F n p = imageSubobject
          (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) ∧
        (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ F n a = ⊤ ∧ F n b = ⊥) ∧
        (∀ p q : ℤ, (CochainComplex.Filtered.spectralSequenceFunctor.obj
          (globalSectionsFilteredComplex X R.obj)).HasPageInfinityAt (p, q)) ∧
        ∀ p q : ℤ, Nonempty
          ((CochainComplex.Filtered.spectralSequenceFunctor.obj
              (globalSectionsFilteredComplex X R.obj)).pageInfinity (p, q) ≅
            cokernel (Subobject.ofLE (F (p + q) (p + 1)) (F (p + q) p)
              (hF (p + q) (by lia)))) := by
  classical
  obtain ⟨hzeroP, hisoP⟩ := R.eventually_homology_bounds RΓ α hzero hiso
  refine ⟨CochainComplex.Filtered.finite_not_isZero_page_one _ hzeroP hisoP, _,
    antitone_imageSubobject_hypercohomologyMap RΓ, fun _ _ ↦ rfl,
    fun n ↦ exists_imageSubobject_eq_top_and_eq_bot RΓ (hiso n).choose_spec (hzero n).choose_spec,
    fun p q ↦ CochainComplex.Filtered.hasPageInfinityAt_of_eventually _ hzeroP hisoP (p, q), ?_⟩
  intro p q
  obtain ⟨eGr⟩ := CochainComplex.Filtered.nonempty_pageInfinityIso_inducedFiltrationStep
    (globalSectionsFilteredComplex X R.obj) hzeroP hisoP p q
  have hle : (globalSectionsFilteredComplex X R.obj).inducedFiltrationStep (p + q) (p + 1) ≤
      (globalSectionsFilteredComplex X R.obj).inducedFiltrationStep (p + q) p :=
    (globalSectionsFilteredComplex X R.obj).inducedFiltrationStep_antitone (p + q) (by lia)
  exact ⟨eGr ≪≫ Subobject.cokernelMapIso (R.cmpTotal RΓ α (p + q)).symm _ _ hle ≪≫
    Subobject.cokernelOfLEIsoOfEq
      ((Subobject.mapIsoToOrderIso (R.cmpTotal RΓ α (p + q)).symm).map_rel_iff'.2 hle)
      (antitone_imageSubobject_hypercohomologyMap RΓ (p + q) (show p ≤ p + 1 by lia))
      (R.mapIso_inducedFiltrationStep RΓ α (p + q) (p + 1))
      (R.mapIso_inducedFiltrationStep RΓ α (p + q) p)⟩

end FilteredKInjectiveResolution

/-- A filtered complex of modules on a ringed space has a filtered K-injective resolution whose
underlying complex and graded pieces are termwise injective ([Stacks, Tag 0BKI]). -/
theorem exists_filteredKInjectiveResolution
    (K : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) :
    ∃ R : FilteredKInjectiveResolution X K, (∀ n : ℤ, Injective (R.obj.X.X n)) ∧
      ∀ p n : ℤ, Injective (((FilteredObject.gr p).obj R.obj).X n) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} (structureSheafRing X)) := inferInstance
  obtain ⟨J, j, hI, hIStep, _, hISubquot, hKI, hKIStep, _, hKISubquot, hj, hjStep, _, hjSubquot⟩ :=
    DCAG.Injectives.exists_filtered_quasiIso_isKInjective K
  exact ⟨⟨J, j, hj, hjStep, fun p ↦ hjSubquot p (p + 1) (by lia), hIStep, hKI, hKIStep,
    fun p ↦ hKISubquot p (p + 1) (by lia)⟩, hI, fun p n ↦ hISubquot p (p + 1) (by lia) n⟩

section Statement

attribute [local irreducible] globalSectionsFilteredComplex

variable
    (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
    (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ)
    (K J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X)))

/-- The spectral sequence of a filtered complex `K` for a given filtered K-injective resolution `J`.
Its pages are given by the cycles and boundaries of the filtered complex of global sections, its
first page is the hypercohomology of the graded pieces, and it converges to the hypercohomology of
`K` under the two boundedness conditions. -/
@[stacks 0BKK "computation by a supplied filtered K-injective resolution"]
theorem spectralSequence_of_filteredKInjectiveResolution
    (hRΓ : RΓ.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)))
    (j : K ⟶ J)
    (hj : QuasiIso j.hom)
    (hjStep : ∀ p : ℤ, QuasiIso (j.natTrans.app (op p)))
    (hjGraded : ∀ p : ℤ, QuasiIso ((FilteredObject.gr p).map j))
    (hStepInjective : ∀ p n : ℤ, Injective ((J.filtration.obj (op p)).X n))
    (hKInjective : J.X.IsKInjective)
    (hStepKInjective : ∀ p : ℤ, (J.filtration.obj (op p)).IsKInjective)
    (hGradedKInjective : ∀ p : ℤ, ((FilteredObject.gr p).obj J).IsKInjective) :
    let E := CochainComplex.Filtered.spectralSequenceFunctor.obj
      (globalSectionsFilteredComplex X J)
    ∃ (F : ∀ (_p n : ℤ), Subobject ((globalSectionsFilteredComplex X J).X.X n))
        (Z D : ∀ (_r _p n : ℤ),
          Subobject ((globalSectionsFilteredComplex X J).X.X n)),
        (∀ p n : ℤ, F p n = Subobject.mk
          (((globalSectionsFilteredComplex X J).filtration.ι.app (op p)).f n)) ∧
        (∀ r p n : ℤ, Z r p n = F p n ⊓
          (Subobject.pullback ((globalSectionsFilteredComplex X J).X.d n (n + 1))).obj
            (F (p + r) (n + 1))) ∧
        (∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
          (Subobject.«exists» ((globalSectionsFilteredComplex X J).X.d (n - 1) n)).obj
            (Z (r - 1) (p - r + 1) (n - 1))) ∧
        (∃ e : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q),
            (E.page r hr).X (p, q) ≅ cokernel
              (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)),
          ∀ (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q),
            ∃ δ : (Z r p n : ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) ⟶
                (Z r (p + r) (n + 1) : ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))),
              δ ≫ (Z r (p + r) (n + 1)).arrow =
                  (Z r p n).arrow ≫ (globalSectionsFilteredComplex X J).X.d n (n + 1) ∧
              cokernel.π (Subobject.ofLE _ _
                  (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)) ≫
                    (e r p q n hr hn).inv ≫
                    (E.page r hr).d (p, q) (p + r, q - r + 1) =
                δ ≫ cokernel.π (Subobject.ofLE _ _
                    (inf_le_right : D r (p + r) (n + 1) ⊓ Z r (p + r) (n + 1) ≤
                      Z r (p + r) (n + 1))) ≫
                  (e r (p + r) (q - r + 1) (n + 1) hr (by lia)).inv) ∧
        (∀ p q : ℤ, Nonempty
          ((E.page 1 (by lia)).X (p, q) ≅
            hypercohomology X RΓ ((FilteredObject.gr p).obj K) (p + q))) ∧
        ((∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
            IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n)) →
          (∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
            IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) →
          (∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page 1 (by lia)).X (p, n - p))}.Finite) ∧
            ∃ (F : ∀ n : ℤ, ℤ → Subobject (hypercohomology X RΓ K.X n))
              (hF : ∀ n : ℤ, Antitone (F n)),
              (∀ n p : ℤ, F n p = imageSubobject
                (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) ∧
              (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ F n a = ⊤ ∧ F n b = ⊥) ∧
              (∀ p q : ℤ, E.HasPageInfinityAt (p, q)) ∧
              ∀ p q : ℤ, Nonempty
                (E.pageInfinity (p, q) ≅
                  cokernel (Subobject.ofLE (F (p + q) (p + 1)) (F (p + q) p)
                    (hF (p + q) (by lia))))) := by
  have := hRΓ
  let R : FilteredKInjectiveResolution X K :=
    { obj := J, map := j, quasiIso := hj, quasiIso_step := hjStep, quasiIso_gr := hjGraded
      injective_step := hStepInjective, isKInjective := hKInjective
      isKInjective_step := hStepKInjective, isKInjective_gr := hGradedKInjective }
  exact ⟨CochainComplex.filtrationSubobject (globalSectionsFilteredComplex X J),
    FilteredComplexSpectralSequence.cycles _ _,
    FilteredComplexSpectralSequence.boundaries _ _,
    fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    CochainComplex.Filtered.exists_pageIso_d (globalSectionsFilteredComplex X J),
    R.nonempty_firstPageIso RΓ α, R.converges RΓ α⟩

/-- A filtered complex of modules on a ringed space has a spectral sequence whose first page is the
hypercohomology of its graded pieces. If for every `n` the hypercohomology `H^n(X, F^p K)` is zero
for `p ≫ 0` and maps isomorphically to `H^n(X, K)` for `p ≪ 0`, the spectral sequence is bounded and
converges to the hypercohomology of `K`. -/
@[stacks 0BKK]
theorem exists_spectralSequence_of_filteredComplex :
    ∃ (RΓ : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
        DerivedCategory (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))))
      (α : homotopySections (structureSheafRing X) (⊤ : Opens X.carrier) ⟶ DerivedCategory.Qh ⋙ RΓ),
      RΓ.IsRightDerivedFunctor α
          (HomotopyCategory.quasiIso
            (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) ∧
      ∃ (J : CochainComplex.Filtered (SheafOfModules.{u} (structureSheafRing X))) (j : K ⟶ J),
      QuasiIso j.hom ∧
      (∀ p : ℤ, QuasiIso (j.natTrans.app (op p))) ∧
      (∀ p : ℤ, QuasiIso ((FilteredObject.gr p).map j)) ∧
      (∀ n : ℤ, Injective (J.X.X n)) ∧
      (∀ p n : ℤ, Injective ((J.filtration.obj (op p)).X n)) ∧
      (∀ p n : ℤ, Injective (((FilteredObject.gr p).obj J).X n)) ∧
      ∃ (E : CohomologicalSpectralSequence
          (ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) 0)
        (F : ∀ (_p n : ℤ), Subobject ((globalSectionsFilteredComplex X J).X.X n))
        (Z D : ∀ (_r _p n : ℤ),
          Subobject ((globalSectionsFilteredComplex X J).X.X n)),
        (∀ p n : ℤ, F p n = Subobject.mk
          (((globalSectionsFilteredComplex X J).filtration.ι.app (op p)).f n)) ∧
        (∀ r p n : ℤ, Z r p n = F p n ⊓
          (Subobject.pullback ((globalSectionsFilteredComplex X J).X.d n (n + 1))).obj
            (F (p + r) (n + 1))) ∧
        (∀ r p n : ℤ, D r p n = Z (r - 1) (p + 1) n ⊔
          (Subobject.«exists» ((globalSectionsFilteredComplex X J).X.d (n - 1) n)).obj
            (Z (r - 1) (p - r + 1) (n - 1))) ∧
        (∃ e : ∀ (r p q n : ℤ) (hr : 0 ≤ r) (_ : n = p + q),
            (E.page r hr).X (p, q) ≅ cokernel
              (Subobject.ofLE _ _ (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)),
          ∀ (r p q n : ℤ) (hr : 0 ≤ r) (hn : n = p + q),
            ∃ δ : (Z r p n : ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))) ⟶
                (Z r (p + r) (n + 1) : ModuleCat.{u} ((structureSheafRing X).obj.obj (op ⊤))),
              δ ≫ (Z r (p + r) (n + 1)).arrow =
                  (Z r p n).arrow ≫ (globalSectionsFilteredComplex X J).X.d n (n + 1) ∧
              cokernel.π (Subobject.ofLE _ _
                  (inf_le_right : D r p n ⊓ Z r p n ≤ Z r p n)) ≫
                    (e r p q n hr hn).inv ≫
                    (E.page r hr).d (p, q) (p + r, q - r + 1) =
                δ ≫ cokernel.π (Subobject.ofLE _ _
                    (inf_le_right : D r (p + r) (n + 1) ⊓ Z r (p + r) (n + 1) ≤
                      Z r (p + r) (n + 1))) ≫
                  (e r (p + r) (q - r + 1) (n + 1) hr (by lia)).inv) ∧
        (∀ p q : ℤ, Nonempty
          ((E.page 1 (by lia)).X (p, q) ≅
            hypercohomology X RΓ ((FilteredObject.gr p).obj K) (p + q))) ∧
        ((∀ n : ℤ, ∃ p₀ : ℤ, ∀ p : ℤ, p₀ ≤ p →
            IsZero (hypercohomology X RΓ (K.filtration.obj (op p)) n)) →
          (∀ n : ℤ, ∃ p₁ : ℤ, ∀ p : ℤ, p ≤ p₁ →
            IsIso (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) →
          (∀ n : ℤ, {p : ℤ | ¬ IsZero ((E.page 1 (by lia)).X (p, n - p))}.Finite) ∧
            ∃ (F : ∀ n : ℤ, ℤ → Subobject (hypercohomology X RΓ K.X n))
              (hF : ∀ n : ℤ, Antitone (F n)),
              (∀ n p : ℤ, F n p = imageSubobject
                (hypercohomologyMap X RΓ (K.filtration.ι.app (op p)) n)) ∧
              (∀ n : ℤ, ∃ a b : ℤ, a ≤ b ∧ F n a = ⊤ ∧ F n b = ⊥) ∧
              (∀ p q : ℤ, E.HasPageInfinityAt (p, q)) ∧
              ∀ p q : ℤ, Nonempty
                (E.pageInfinity (p, q) ≅
                  cokernel (Subobject.ofLE (F (p + q) (p + 1)) (F (p + q) p)
                    (hF (p + q) (by lia))))) := by
  let R := (exists_filteredKInjectiveResolution X K).choose
  have h := (exists_filteredKInjectiveResolution X K).choose_spec
  have hRΓ : (derivedSections (structureSheafRing X) (⊤ : Opens X.carrier)).IsRightDerivedFunctor
      ((homotopySections (structureSheafRing X) (⊤ : Opens X.carrier)).totalRightDerivedUnit
        DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :=
    inferInstance
  exact ⟨_, _, hRΓ, R.obj, R.map, R.quasiIso, R.quasiIso_step, R.quasiIso_gr, h.1, R.injective_step,
    h.2,
    CochainComplex.Filtered.spectralSequenceFunctor.obj (globalSectionsFilteredComplex X R.obj),
    spectralSequence_of_filteredKInjectiveResolution X _ _ K R.obj hRΓ R.map R.quasiIso
      R.quasiIso_step R.quasiIso_gr R.injective_step R.isKInjective R.isKInjective_step
      R.isKInjective_gr⟩

end Statement

end DCAG.Cohomology.FilteredComplex

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CohomologyOnAnOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.SheavesOfModules.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of an open subspace

For $K \in D(\mathcal O_X)$ and an open subset $U \subseteq X$ there is an isomorphism $H^p(U, K)
\cong H^p(U, K|_U)$, functorial in $K$.  The sections over $U$ are the restriction to $U$ followed
by the global sections, and restriction to $U$ preserves K-injective complexes.

## Main definitions

* `DCAG.Cohomology.OpenSubspace.derivedSectionsOnOpen`: the functor $R\Gamma(U, -)$ on $D(\mathcal
  O_X)$.
* `DCAG.Cohomology.OpenSubspace.derivedRestriction`: the restriction $D(\mathcal O_X) \to D(\mathcal
  O_U)$.
* `DCAG.Cohomology.OpenSubspace.derivedSectionsOnOpenSubspace`: the functor $R\Gamma(U, -)$ on
  $D(\mathcal O_U)$.
* `DCAG.Cohomology.OpenSubspace.cohomologyOnOpenIsoRestriction`: the isomorphism $H^p(U, K) \cong
  H^p(U, K|_U)$.

## Main results

* `DCAG.Cohomology.OpenSubspace.hasRightDerivedFunctor_of_moduleKInjectives`: every functor on the
  homotopy category of sheaves of modules has a right derived functor.

## References

* [Stacks Project, Tag 0D5V](https://stacks.math.columbia.edu/tag/0D5V)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open DCAG.Topology (openSubspace)
open ExtensionByZeroModules

universe wX wU wG u v₁ v₂

namespace DCAG.Cohomology.OpenSubspace

/-- The abelian group of sections over $U$ of a sheaf of modules.  It is reducible, as are the
functors below, so that the instances for composites of functors apply. -/
abbrev sectionsOnOpen {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    SheafOfModules.{u} O ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation O (op U) ⋙
    forget₂ (ModuleCat.{u} (O.obj.obj (op U))) AddCommGrpCat.{u}

/-- The abelian group of global sections of a sheaf of modules on $U$. -/
abbrev sectionsOnOpenSubspace {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    SheafOfModules.{u} (resRing U O) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.evaluation (resRing U O) (op ⊤) ⋙
    forget₂ (ModuleCat.{u} ((resRing U O).obj.obj (op ⊤))) AddCommGrpCat.{u}

/-- The functor of sections over $U$ is additive. -/
instance sectionsOnOpen_additive {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (sectionsOnOpen O U).Additive where
  map_add := rfl

/-- The functor of global sections on $U$ is additive. -/
instance sectionsOnOpenSubspace_additive {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (sectionsOnOpenSubspace O U).Additive where
  map_add := rfl

/-- The functor $K \mapsto \Gamma(U, K)$ from the homotopy category of $\mathcal O_X$-modules to
$D(\mathrm{Ab})$. -/
abbrev homotopySectionsOnOpen {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wG} AddCommGrpCat.{u}] :
    HomotopyCategory (SheafOfModules.{u} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (sectionsOnOpen O U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The functor $K \mapsto K|_U$ from the homotopy category of $\mathcal O_X$-modules to $D(\mathcal
O_U)$. -/
abbrev homotopyRestriction {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wU} (SheafOfModules.{u} (resRing U O))] :
    HomotopyCategory (SheafOfModules.{u} O) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{u} (resRing U O)) :=
  (jStar U O).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The functor $K \mapsto \Gamma(U, K)$ from the homotopy category of $\mathcal O_U$-modules to
$D(\mathrm{Ab})$. -/
abbrev homotopySectionsOnOpenSubspace {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wG} AddCommGrpCat.{u}] :
    HomotopyCategory (SheafOfModules.{u} (resRing U O)) (ComplexShape.up ℤ) ⥤
      DerivedCategory AddCommGrpCat.{u} :=
  (sectionsOnOpenSubspace O U).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- Every functor on the homotopy category of sheaves of modules has a right derived functor with
respect to the quasi-isomorphisms: there are enough K-injective complexes. -/
theorem hasRightDerivedFunctor_of_moduleKInjectives {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    {C : Type v₁} [Category.{v₂} C]
    (S : HomotopyCategory (SheafOfModules.{u} O) (ComplexShape.up ℤ) ⥤ C) :
    S.HasRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) := by
  have : IsGrothendieckAbelian.{u} (SheafOfModules.{u} O) :=
    DCAG.SheafOfModules.sheafModulesGrothendieck _ O
  have : S.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, v₂, v₁, u + 1, v₁, u + 1} S
      (DCAG.Cohomology.Localization.enoughKInjectives (C := SheafOfModules.{u} O))).1
  exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor S _

/-- The functor $R\Gamma(U, -)$ on $D(\mathcal O_X)$. -/
abbrev derivedSectionsOnOpen {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wX} (SheafOfModules.{u} O)]
    [HasDerivedCategory.{wG} AddCommGrpCat.{u}] :
    DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (homotopySectionsOnOpen O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))

/-- The restriction $D(\mathcal O_X) \to D(\mathcal O_U)$. -/
abbrev derivedRestriction {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wX} (SheafOfModules.{u} O)]
    [HasDerivedCategory.{wU} (SheafOfModules.{u} (resRing U O))] :
    DerivedCategory (SheafOfModules.{u} O) ⥤
      DerivedCategory (SheafOfModules.{u} (resRing U O)) :=
  (homotopyRestriction O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ))

/-- The functor $R\Gamma(U, -)$ on $D(\mathcal O_U)$. -/
abbrev derivedSectionsOnOpenSubspace {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
    [HasDerivedCategory.{wU} (SheafOfModules.{u} (resRing U O))]
    [HasDerivedCategory.{wG} AddCommGrpCat.{u}] :
    DerivedCategory (SheafOfModules.{u} (resRing U O)) ⥤ DerivedCategory AddCommGrpCat.{u} :=
  (homotopySectionsOnOpenSubspace O U).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (resRing U O)) (ComplexShape.up ℤ))

/-- The sections over $U$ are the global sections of the restriction to $U$. -/
def sectionsRestrictionIso {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    sectionsOnOpen O U ≅ jStar U O ⋙ sectionsOnOpenSubspace O U := by
  have hU : (TopCat.Presheaf.imF U).obj (⊤ : Opens (openSubspace U)) = U := by
    apply Opens.ext
    change (Subtype.val '' Set.univ : Set X) = (U : Set X)
    rw [Set.image_univ, Subtype.range_coe]
  refine NatIso.ofComponents (fun M ↦ eqToIso (congrArg (fun W : Opens X ↦
    (forget₂ (ModuleCat.{u} (O.obj.obj (op W))) AddCommGrpCat.{u}).obj (M.val.obj (op W)))
      hU.symm)) (fun {M N} f ↦ ?_)
  exact eqToHom_naturality (fun V : Opens X ↦ (forget₂ (ModuleCat.{u} (O.obj.obj (op V)))
    AddCommGrpCat.{u}).map (f.val.app (op V))) hU.symm

open DCAG.Cohomology.Localization (derivedUnit_isIsoOnKInjective rightDerived_of_kInjectives)

section Comparison

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)
  [HasDerivedCategory.{wX} (SheafOfModules.{u} O)]
  [HasDerivedCategory.{wU} (SheafOfModules.{u} (resRing U O))]
  [HasDerivedCategory.{wG} AddCommGrpCat.{u}]

/-- The morphism $\Gamma(U, K) \to R\Gamma(U, K|_U)$, for $K$ in the homotopy category. -/
def sectionsOnOpenToDerivedRestriction :
    homotopySectionsOnOpen O U ⟶
      DerivedCategory.Qh ⋙ derivedRestriction O U ⋙ derivedSectionsOnOpenSubspace O U :=
  (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (sectionsRestrictionIso O U).symm
      (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫ Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((jStar U O).mapHomotopyCategory (ComplexShape.up ℤ))
      ((homotopySectionsOnOpenSubspace O U).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} (resRing U O)) (ComplexShape.up ℤ))) ≫
    (Functor.associator _ DerivedCategory.Qh (derivedSectionsOnOpenSubspace O U)).inv ≫
    Functor.whiskerRight ((homotopyRestriction O U).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)))
        (derivedSectionsOnOpenSubspace O U) ≫
    (Functor.associator _ _ _).hom

/-- For a K-injective complex $I$ the morphism $\Gamma(U, I) \to R\Gamma(U, I|_U)$ is an
isomorphism. -/
theorem isIso_sectionsOnOpenToDerivedRestriction_app (I : CochainComplex (SheafOfModules.{u} O) ℤ)
    [I.IsKInjective] :
    IsIso ((sectionsOnOpenToDerivedRestriction O U).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} O) (ComplexShape.up ℤ)).obj I)) := by
  let I' : CochainComplex (SheafOfModules.{u} (resRing U O)) ℤ :=
    ((jStar U O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  have : I'.IsKInjective := inferInstance
  have := derivedUnit_isIsoOnKInjective (homotopyRestriction O U) (derivedRestriction O U)
    ((homotopyRestriction O U).totalRightDerivedUnit DerivedCategory.Qh _) I
  have : IsIso (((homotopySectionsOnOpenSubspace O U).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (resRing U O)) (ComplexShape.up ℤ))).app
        (((jStar U O).mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient (SheafOfModules.{u} O) (ComplexShape.up ℤ)).obj I))) :=
    derivedUnit_isIsoOnKInjective (homotopySectionsOnOpenSubspace O U)
      (derivedSectionsOnOpenSubspace O U) _ I'
  dsimp [sectionsOnOpenToDerivedRestriction]
  infer_instance

/-- For $K \in D(\mathcal O_X)$ there is an isomorphism $H^p(U, K) \cong H^p(U, K|_U)$, functorial
in $K$. -/
@[stacks 0D5V]
def cohomologyOnOpenIsoRestriction (p : ℤ) :
    derivedSectionsOnOpen O U ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} p ≅
      derivedRestriction O U ⋙ derivedSectionsOnOpenSubspace O U ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} p :=
  haveI := rightDerived_of_kInjectives (homotopySectionsOnOpen O U)
    (derivedRestriction O U ⋙ derivedSectionsOnOpenSubspace O U)
    (sectionsOnOpenToDerivedRestriction O U)
    fun I _ ↦ isIso_sectionsOnOpenToDerivedRestriction_app O U I
  Functor.isoWhiskerRight
    (Functor.rightDerivedNatIso (derivedSectionsOnOpen O U)
      (derivedRestriction O U ⋙ derivedSectionsOnOpenSubspace O U)
      ((homotopySectionsOnOpen O U).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)))
      (sectionsOnOpenToDerivedRestriction O U)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) (Iso.refl _))
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} p)

end Comparison

end DCAG.Cohomology.OpenSubspace

end

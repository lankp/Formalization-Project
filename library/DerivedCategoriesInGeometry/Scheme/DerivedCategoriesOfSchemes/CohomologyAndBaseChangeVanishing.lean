/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/CohomologyAndBaseChangeVanishing.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.FlatComplexBaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
public import SchemeTheory.CohomologyOfSchemes.Perfect.ProperFlatGlobalSections
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseChange
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleDegreeZero

/-!
# Cohomology and base change when the higher cohomology of a fibre vanishes

Let `A` be a Noetherian ring, `f : X ⟶ Spec A` a proper morphism and `F` a coherent `𝒪_X`-module
flat over `A`. If the fibre `X_p` over a prime `p` has no cohomology of `F` in positive degrees,
then over a principal open `D(g) ∋ p` the formation of `Γ(X, F)` commutes with every base change
and the higher cohomology of every base change vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

section Universal

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  {I : Type u} [Fintype I] (U : I → X.Opens) (F : X.Modules)

/-- Exactness of a base-changed complex of modules is exactness of the base-changed linear
maps. -/
theorem exactAt_extendScalars_iff {B : Type u} [CommRing B] (φ : A →+* B)
    (K : CochainComplex (ModuleCat.{u} A) ℕ) (n : ℕ) :
    letI : Algebra A B := φ.toAlgebra
    (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).ExactAt (n + 1) ↔
      Function.Exact ((K.d n (n + 1)).hom.baseChange B)
        ((K.d (n + 1) (n + 2)).hom.baseChange B) := by
  let : Algebra A B := φ.toAlgebra
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker, LinearMap.exact_iff]
  exact eq_comm

end Universal

section FieldBridge

/-- The pullback of sections in `exists_away_cohomologyBaseChange` is the canonical pullback of
sections `AlgebraicGeometry.pullbackSectionHom`, at `⊤` and its preimage. -/
theorem pullbackSectionsBaseₗ_top_apply {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of B)) (g' : X' ⟶ X)
    (F : X.Modules)
    (hbase : ∀ W : X.Opens,
      DCAG.Cech.baseRingHom f W ≫ g'.app W =
        CommRingCat.ofHom φ ≫ DCAG.Cech.baseRingHom f' (g' ⁻¹ᵁ W)) (s : Γ(F, ⊤)) :
    DCAG.Cech.pullbackSectionsBaseₗ g' F φ f f' hbase ⊤ s =
      AlgebraicGeometry.pullbackSectionHom g' F ⊤ (g' ⁻¹ᵁ ⊤) le_rfl s := by
  have key : ∀ (V : X'.Opens) (x : ((Scheme.Modules.pullback g').obj F).presheaf.obj (op V)),
      ((Scheme.Modules.pullback g').obj F).presheaf.map (𝟙 (op V)) x = x := fun V x ↦
    ConcreteCategory.congr_hom (CategoryTheory.Functor.map_id _ _) x
  rw [AlgebraicGeometry.pullbackSectionHom,
    show (homOfLE (le_rfl : g' ⁻¹ᵁ (⊤ : X.Opens) ≤ g' ⁻¹ᵁ ⊤)).op = 𝟙 _ from rfl]
  exact (key (g' ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F).app ⊤ s)).symm

end FieldBridge

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections

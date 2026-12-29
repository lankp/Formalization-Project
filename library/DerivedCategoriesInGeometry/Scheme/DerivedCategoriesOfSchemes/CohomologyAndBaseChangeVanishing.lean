/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/CohomologyAndBaseChangeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleDegreeZero
public import Preliminaries.MoreOnAlgebra.FlatComplexBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsAdjunctionComp
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology and base change when the higher cohomology of a fibre vanishes

Let `A` be a Noetherian ring, `f : X ⟶ Spec A` a proper morphism and `F` a coherent `𝒪_X`-module
flat over `A`. If the fibre `X_p` over a prime `p` has no cohomology of `F` in positive degrees,
then over a principal open `D(g) ∋ p` the formation of `Γ(X, F)` commutes with every base change
and the higher cohomology of every base change vanishes.

## Implementation notes

The vanishing near `p` comes from the derived category: the Čech model of a finite affine cover
with affine intersections computes `RΓ(X, F)`, which is perfect by [Stacks, Tag 07VK] (1), and
whose derived fibre at `p` is the Čech model of the fibre, termwise and hence derivedly because
the model is termwise flat. A perfect complex whose derived fibre is concentrated in degree `0`
is, near `p`, a free module in degree `0`
(`DCAG.Perfect.exists_away_iso_singleFunctor_free_of_fibre_concentrated`). The base
change statement is then module theory: an exact bounded complex of flat modules stays exact
after any tensor product and the kernel of its first differential commutes with it
(`DCAG.FlatComplex.universallyExact`), and the kernel of the first Čech differential is
the module of global sections (`DCAG.Cech.range_sectionsToAlternatingₗ`), compatibly with the
base-change isomorphism of Čech cochains.

## References

* [Stacks Project, Tag 07VK](https://stacks.math.columbia.edu/tag/07VK)
* [Stacks Project, Tag 0BDK](https://stacks.math.columbia.edu/tag/0BDK)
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

/-- **The pullback of sections in `exists_away_cohomologyBaseChange` is the canonical pullback of
sections** `AlgebraicGeometry.pullbackSectionHom`, at `⊤` and its preimage. -/
theorem pullbackSectionsBaseₗ_top_apply {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {X X' : Scheme.{u}} (f : X ⟶ Spec (.of A)) (f' : X' ⟶ Spec (.of B)) (g' : X' ⟶ X)
    (F : X.Modules)
    (hbase : ∀ W : X.Opens,
      DCAG.Cech.baseRingHom f W ≫ g'.app W =
        CommRingCat.ofHom φ ≫ DCAG.Cech.baseRingHom f' (g' ⁻¹ᵁ W)) (s : Γ(F, ⊤)) :
    DCAG.Cech.pullbackSectionsBaseₗ g' F φ f f' hbase ⊤ s =
      AlgebraicGeometry.pullbackSectionHom g' F ⊤ (g' ⁻¹ᵁ ⊤) le_rfl s := by
  have key : ∀ (V : X'.Opens) (x : ((Scheme.Modules.pullback g').obj F).presheaf.obj (op V)),
      ((Scheme.Modules.pullback g').obj F).presheaf.map (𝟙 (op V)) x = x := fun V x => by
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [AlgebraicGeometry.pullbackSectionHom,
    show (homOfLE (le_rfl : g' ⁻¹ᵁ (⊤ : X.Opens) ≤ g' ⁻¹ᵁ ⊤)).op = 𝟙 _ from rfl]
  exact (key (g' ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction g').unit.app F).app ⊤ s)).symm

end FieldBridge

end DCAG.AlgebraicGeometry.ProperFlatGlobalSections

end

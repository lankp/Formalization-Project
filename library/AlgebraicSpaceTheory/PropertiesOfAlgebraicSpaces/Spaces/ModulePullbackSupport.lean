/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubsetBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusOnCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteFromGeneratingSections
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# The support of the inverse image of a module

Let `g : X' ⟶ X` be a morphism of algebraic spaces and `F` an `𝒪_X`-module of finite type. Then
`g^*F` is of finite type (Stacks 03DO), so its support is closed. For an étale morphism the support
of `g^*F` is the inverse image of the support of `F`.

## Main results

* `AlgebraicGeometry.Space.isFiniteTypeOnSite_modulePullback`: `g^*F` is of finite type.
* `AlgebraicGeometry.Space.isClosed_supportOfSheaf_modulePullback`: its support is closed.
* `AlgebraicGeometry.Space.supportOfSheaf_modulePullback_of_isEtale`: the support for `g` étale.

## References

* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 07TY](https://stacks.math.columbia.edu/tag/07TY)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The support is an invariant of the isomorphism class -/

/-- Isomorphic abelian sheaves have the same support. -/
theorem supportOfSheaf_eq_of_isoSheaf (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X)
    {A C : Sheaf (SmallEtale.topology B S hS X) AddCommGrpCat.{m}} (e : A ≅ C) :
    supportOfSheaf B S hS X A = supportOfSheaf B S hS X C := by
  exact subset_antisymm (supportOfSheaf_subset_of_mono B S hS X hX e.hom)
    (supportOfSheaf_subset_of_mono B S hS X hX e.inv)

/-- Isomorphic modules have the same support. -/
theorem supportOfSheaf_eq_of_iso (X : AlgebraicSpaces B S hS)
    {F G : Modules.{u, m} B S hS X.1 X.2} (e : F ≅ G) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) =
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj G) :=
  supportOfSheaf_eq_of_isoSheaf B S hS X.1 X.property ((SheafOfModules.toSheaf _).mapIso e)

/-! ### Pullback preserves finite type -/

variable {X' X : AlgebraicSpaces B S hS}

/-- The inverse image of a module of finite type is of finite type (Stacks 03DO). -/
@[stacks 05VR "consequences (1) and (2), property 'finite type': for a morphism f of algebraic
spaces, in particular an étale one, the pullback f^*𝓕 of a module of finite type is of finite
type"]
theorem isFiniteTypeOnSite_modulePullback (g : X' ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : SheafOfModules.IsFiniteTypeOnSite F) :
    SheafOfModules.IsFiniteTypeOnSite ((modulePullback B S hS g).obj F) :=
  DCAG.Sheaves.FiniteType.pullbackModules_isFiniteTypeOnSite
    (smallEtaleRingedToposModulesHom B S hS g) F hF

/-! ### The support of a pullback along an étale morphism -/

/-- The support of `g^*F`, for `g` étale, is the inverse image of the support of `F`. -/
theorem supportOfSheaf_modulePullback_of_isEtale (g : X' ⟶ X) (hg : IsEtale B S hS g.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    supportOfSheaf B S hS X'.1
        ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g).obj F)) =
      pointsMap B S hS X'.1 g.hom ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) := by
  rw [supportOfSheaf_eq_of_iso B S hS X'
    ((modulePullbackIsoEtaleModulePullback B S hS g hg).app F)]
  exact supportOfSheaf_toSheaf_etaleModulePullback B S hS g hg F

/-- The support of the inverse image of a module of finite type is closed. -/
theorem isClosed_supportOfSheaf_modulePullback (g : X' ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : SheafOfModules.IsFiniteTypeOnSite F) :
    IsClosed (supportOfSheaf B S hS X'.1
      ((SheafOfModules.toSheaf _).obj ((modulePullback B S hS g).obj F))) :=
  have := isFiniteTypeOnSite_modulePullback B S hS g F hF
  isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X'.1 X'.property _


end AlgebraicGeometry.Space

end

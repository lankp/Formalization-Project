/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Preliminaries.SetTheory.EssentiallySmallSchemes
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.ChosenCoverings

/-!
# The small étale site of an algebraic space

The small étale site of a presheaf `F` on the big fppf site over `S` consists of the étale charts of
`F`: the representable étale morphisms `yoneda.obj U ⟶ F`.  Its morphisms are the morphisms over
`F`, and its coverings are the families whose morphisms of schemes form a chosen étale covering.

## Main definitions

* `AlgebraicGeometry.Space.SmallEtale`: the small étale site of `F`, as a category.
* `AlgebraicGeometry.Space.SmallEtale.IsCovering`, `AlgebraicGeometry.Space.SmallEtale.topology`:
  its coverings and its topology.
* `AlgebraicGeometry.Space.chartScheme`: the scheme of an étale chart.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.instEssentiallySmall`: the small étale site is essentially
  small in the universe of its schemes.
* `AlgebraicGeometry.Space.SmallEtale.instHasSheafify`: presheaves on it with values in a concrete
  category have sheafifications; `AlgebraicGeometry.Space.SmallEtale.instHasSheafifyModuleCat` for
  modules over a ring in any universe.

## Implementation notes

The instances for sheafification have low priority.  They fix the universe of the morphisms of the
coefficients to `u`, and tried first on larger coefficients they fail on a universe constraint
without backtracking.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- An étale chart of a presheaf `F` on the big fppf site over `S` is a representable étale morphism
`yoneda.obj U ⟶ F`. -/
abbrev IsEtaleChart : ObjectProperty (CostructuredArrow yoneda F) :=
  fun X ↦ (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) X.hom

/-- The small étale site of a presheaf `F` on the big fppf site over `S`, as a category: the étale
charts of `F` and the morphisms over `F`. -/
@[stacks 03ED "objects and morphisms", sga "4½ Arcata 2.1.4" "étale X-schemes"]
abbrev SmallEtale := (IsEtaleChart B S hS F).FullSubcategory

namespace SmallEtale

/-- The inclusion of the étale charts of `F` into all morphisms from representable presheaves to
`F`. -/
abbrev inclusion : SmallEtale B S hS F ⥤ CostructuredArrow yoneda F :=
  (IsEtaleChart B S hS F).ι

/-- The object of the big fppf site over `S` of an étale chart. -/
abbrev toOver : SmallEtale B S hS F ⥤ BigFppfOver B S hS :=
  inclusion B S hS F ⋙ CostructuredArrow.proj yoneda F

/-- The object of the site of schemes of an étale chart. -/
abbrev toSchemes : SmallEtale B S hS F ⥤ B.Schemes :=
  toOver B S hS F ⋙ BigFppfOver.forget B S hS

/-- A family of étale charts of `F` is a covering if its morphisms of schemes form a chosen étale
covering. -/
@[stacks 03ED "coverings", sga "4½ Arcata 2.1.4" "étale topology"]
abbrev IsCovering (E : Covering (SmallEtale B S hS F)) : Prop :=
  B.etaleCovering ⟨(toSchemes B S hS F).obj E.1, E.2.map (toSchemes B S hS F)⟩

/-- The precoverage given by the coverings of the small étale site. -/
def precoverage : Precoverage (SmallEtale B S hS F) where
  coverings X := {R | ∃ E : PreZeroHypercover.{u + 1} X,
    R = E.presieve₀ ∧ IsCovering B S hS F ⟨X, E⟩}

/-- A presieve lies in the small étale precoverage exactly when it is given by a covering. -/
theorem mem_precoverage_iff {X : SmallEtale B S hS F} {R : Presieve X} :
    R ∈ precoverage B S hS F X ↔ ∃ E : PreZeroHypercover.{u + 1} X,
      R = E.presieve₀ ∧ IsCovering B S hS F ⟨X, E⟩ := Iff.rfl

/-- The topology of the small étale site of `F`. -/
abbrev topology : GrothendieckTopology (SmallEtale B S hS F) :=
  (precoverage B S hS F).toGrothendieck

/-- The small étale site is essentially small in the universe of its schemes. -/
instance instEssentiallySmall : EssentiallySmall.{u} (SmallEtale B S hS F) := by
  have : EssentiallySmall.{u} (BigFppfOver B S hS) :=
    inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 B.Schemes) (B.obj hS)))
  have : LocallySmall.{u} ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
    locallySmall_of_faithful
      ((Functor.whiskeringLeft _ _ (Type u)).obj
        (equivSmallModel.{u} (BigFppfOver B S hS)).inverse.op)
  exact essentiallySmall_of_fully_faithful (inclusion B S hS F)

/-- Every slice of the small étale site is essentially small in the universe of its schemes. -/
instance instEssentiallySmallOver (U : SmallEtale B S hS F) : EssentiallySmall.{u} (Over U) :=
  inferInstanceAs (EssentiallySmall.{u} (CostructuredArrow (𝟭 (SmallEtale B S hS F)) U))

section ConcreteSheafification

variable (A : Type v) [Category.{u} A]
  {FA : A → A → Type*} {CA : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- Presheaves on the small étale site with values in a concrete category have sheafifications. -/
instance (priority := low) instHasSheafify : HasSheafify (topology B S hS F) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- Presheaves on a slice of the small étale site with values in a concrete category have
sheafifications. -/
instance (priority := low) instHasSheafifyOver (U : SmallEtale B S hS F) :
    HasSheafify ((topology B S hS F).over U) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

/-- The local equivalences of presheaves on the small étale site with values in a concrete category
are the locally bijective morphisms. -/
instance (priority := low) instWEqualsLocallyBijective :
    (topology B S hS F).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} _

/-- The local equivalences of presheaves on a slice of the small étale site with values in a
concrete category are the locally bijective morphisms. -/
instance (priority := low) instWEqualsLocallyBijectiveOver (U : SmallEtale B S hS F) :
    ((topology B S hS F).over U).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} _

end ConcreteSheafification

section ModuleCoefficients

variable (R : Type v) [Ring R]

/-- The forgetful functor from modules to types preserves filtered colimits.  The universe of the
ring is independent of that of the modules, unlike in Mathlib's instance. -/
local instance moduleCatForget_preservesFilteredColimits :
    PreservesFilteredColimits (CategoryTheory.forget (ModuleCat.{u} R)) := by
  have : PreservesColimitsOfSize.{u, u} (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u, v, u, u} R
  exact comp_preservesFilteredColimits (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
    (CategoryTheory.forget AddCommGrpCat.{u})

/-- Presheaves of modules over a ring in any universe on the small étale site have sheafifications.
-/
instance (priority := low) instHasSheafifyModuleCat :
    HasSheafify (topology B S hS F) (ModuleCat.{u} R) :=
  instHasSheafify B S hS F _

/-- Presheaves of modules over a ring in any universe on a slice of the small étale site have
sheafifications. -/
instance (priority := low) instHasSheafifyOverModuleCat (U : SmallEtale B S hS F) :
    HasSheafify ((topology B S hS F).over U) (ModuleCat.{u} R) :=
  instHasSheafifyOver B S hS F _ U

/-- The local equivalences of presheaves of modules on the small étale site are the locally
bijective morphisms. -/
instance (priority := low) instWEqualsLocallyBijectiveModuleCat :
    (topology B S hS F).WEqualsLocallyBijective (ModuleCat.{u} R) :=
  instWEqualsLocallyBijective B S hS F _

/-- The local equivalences of presheaves of modules on a slice of the small étale site are the
locally bijective morphisms. -/
instance (priority := low) instWEqualsLocallyBijectiveOverModuleCat
    (U : SmallEtale B S hS F) :
    ((topology B S hS F).over U).WEqualsLocallyBijective (ModuleCat.{u} R) :=
  instWEqualsLocallyBijectiveOver B S hS F _ U

end ModuleCoefficients

end SmallEtale

/-- The scheme of an étale chart. -/
abbrev chartScheme {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : SmallEtale B S hS F) : Scheme.{u} :=
  (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)

end AlgebraicGeometry.Space

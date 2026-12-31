/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/CohomologyOfModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SitesAndSheaves.GlobalSections
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of sheaves of modules on a site

Let `O` be a sheaf of rings on a site `C`. The global sections of a sheaf of `O`-modules `M` are the
compatible families of sections of `M`; they form a module over the ring `Γ(C, O)`. This needs no
final object of `C`. The cohomology `H^n(C, M)` is the `n`-th right derived functor of the global
sections.

The objects and morphisms of `C`, the rings and the modules have independent universes. For the
cohomology the universe of the modules contains the others, so that sheaves of `O`-modules have
enough injective objects.

## Main definitions

* `DCAG.Cohomology.SiteModules.globalSectionsFunctor`: the global sections, as a module over
  `Γ(C, O)`.
* `DCAG.Cohomology.SiteModules.globalModuleCohomology`: the cohomology of sheaves of `O`-modules.
* `DCAG.Cohomology.SiteModules.cohomologyFunctor`: the cohomology on a small site, with modules in
  its universe.

## Main results

* `DCAG.Cohomology.SiteModules.moduleSheavesEnoughInjectives`: sheaves of `O`-modules have enough
  injective objects.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 071I](https://stacks.math.columbia.edu/tag/071I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasDerivedCategory.standard

universe t u v r w w'

namespace DCAG.Cohomology.SiteModules

section GlobalSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w'} R)

/-- The global sections of a sheaf of modules form an abelian group. -/
instance sectionsAddCommGroup : AddCommGroup M.sections :=
  let S : AddSubgroup (∀ X, M.val.obj X) := AddGrpCat.sectionsAddSubgroup
    (M.val.presheaf ⋙ forget₂ AddCommGrpCat AddGrpCat)
  S.toAddCommGroup

/-- The global sections of a sheaf of `R`-modules form a module over the ring of global sections of
`R`. -/
instance sectionsModule : Module (RingCat.sectionsSubring R.obj) M.sections where
  smul r s := M.val.sectionsMk (fun X ↦ r.1 X • s.eval X) (by
    intro X Y f
    rw [M.val.map_smul, M.val.sections_property s f]
    exact congrArg (fun r ↦ r • s.eval Y) (r.2 f))
  one_smul s := Subtype.ext <| funext fun X ↦ one_smul (R.obj.obj X) (s.eval X)
  mul_smul r t s := Subtype.ext <| funext fun X ↦ mul_smul (r.1 X) (t.1 X) (s.eval X)
  smul_zero r := Subtype.ext <| funext fun X ↦ (show r.1 X • (0 : M.val.obj X) = 0 from smul_zero _)
  smul_add r s t := Subtype.ext <| funext fun X ↦ smul_add (r.1 X) (s.eval X) (t.eval X)
  add_smul r t s := Subtype.ext <| funext fun X ↦ add_smul (r.1 X) (t.1 X) (s.eval X)
  zero_smul s := Subtype.ext <| funext fun X ↦ zero_smul (R.obj.obj X) (s.eval X)

/-- The value of the zero section at an object. -/
@[simp]
lemma sections_zero_eval (X : Cᵒᵖ) : (0 : M.sections).eval X = 0 := rfl

/-- The value of a sum of global sections at an object. -/
@[simp]
lemma sections_add_eval (s t : M.sections) (X : Cᵒᵖ) :
    (s + t).eval X = s.eval X + t.eval X := rfl

/-- The value of a multiple of a global section at an object. -/
@[simp]
lemma sections_smul_eval (r : RingCat.sectionsSubring R.obj) (s : M.sections) (X : Cᵒᵖ) :
    (r • s).eval X = r.1 X • s.eval X := rfl

/-- The functor of global sections from sheaves of `R`-modules to modules over the ring of global
sections of `R`. -/
def globalSectionsFunctor : SheafOfModules.{w'} R ⥤
    ModuleCat.{max u w'} (RingCat.sectionsSubring R.obj) where
  obj M := ModuleCat.of _ M.sections
  map f := ModuleCat.ofHom
    { toFun := SheafOfModules.sectionsMap f
      map_add' s t := Subtype.ext <| funext fun X ↦ (f.val.app X).hom.map_add _ _
      map_smul' r s := Subtype.ext <| funext fun X ↦ (f.val.app X).hom.map_smul (r.1 X) (s.eval X) }
  map_id M := by
    ext s X
    rfl
  map_comp f g := by
    ext s X
    rfl

/-- The functor of global sections is additive. -/
instance globalSectionsFunctor_additive : (globalSectionsFunctor.{u, v, w, w'} R).Additive where
  map_add {X Y} f g := by
    ext s
    rfl

/-- The value at an object of the image of a global section under a morphism. -/
@[simp]
lemma globalSectionsFunctor_map_eval {M N : SheafOfModules.{w'} R} (f : M ⟶ N)
    (s : M.sections) (X : Cᵒᵖ) :
    ((globalSectionsFunctor R).map f s).eval X = f.val.app X (s.eval X) := rfl

end GlobalSections

/-- The cohomology of sheaves of modules on a small site, as a module over the ring of global
sections of the sheaf of rings. -/
@[stacks 071H "cohomology of modules on the whole site", ega "0 12.1.2" "more general"]
abbrev cohomologyFunctor {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (i : ℕ) :
    SheafOfModules.{u} R ⥤ ModuleCat.{u} (RingCat.sectionsSubring R.obj) :=
  (globalSectionsFunctor R).rightDerived i

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J RingCat.{r})

/-- The ring `Γ(C, O)` of compatible families of sections of `O`. -/
abbrev GlobalSectionRing := RingCat.sectionsSubring O.obj

/-- The global sections of a sheaf of `O`-modules, as compatible families. -/
abbrev GlobalSections (M : SheafOfModules.{w} O) := M.sections

/-- The value of a global section of `O` at an object, as a homomorphism of rings. -/
def globalSectionEval (X : Cᵒᵖ) : GlobalSectionRing O →+* O.obj.obj X where
  toFun a := a.val X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The ring `Γ(C, O)` acts on global sections by its values at each object. -/
@[simp] theorem globalSections_smul_apply (M : SheafOfModules.{w} O)
    (a : GlobalSectionRing O) (s : GlobalSections O M) (X : Cᵒᵖ) :
    (a • s).eval X = globalSectionEval O X a • s.eval X := rfl

/-- Sheaves of abelian groups in a universe that contains the site form a Grothendieck abelian
category. -/
@[sga "4 II 6.7" "special case"]
theorem site_isGrothendieckAbelian_addCommGrp :
    IsGrothendieckAbelian.{max u v w} (Sheaf J AddCommGrpCat.{max u v w}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u v w} J AddCommGrpCat.{max u v w}

attribute [local instance] site_isGrothendieckAbelian_addCommGrp in
/-- Sheaves of abelian groups in a universe that contains the site have enough injective objects. -/
@[ega "0 12.2.1" "partial",
  sga "4 I 7.13" "special case",
  sga "4 II 6.9" "Remark 6.9, special case",
  sga "4 V 0.2.1" "abelian sheaves on sites",
  sga "4½ Arcata 1.6.3",
  sga "4½ Etat_0 6.2" "special case"]
theorem site_enoughInjectives_addCommGrp :
    EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w}) :=
  IsGrothendieckAbelian.enoughInjectives

attribute [local instance] site_isGrothendieckAbelian_addCommGrp in
/-- Sheaves of abelian groups in a universe that contains the site have `Ext` groups in this
universe. -/
theorem site_hasExt_addCommGrp : HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w}) :=
  inferInstance

/-- Sheaves of `O`-modules in a universe that contains the site and the rings have enough injective
objects. -/
@[ega "0 12.2.1" "partial", sga "4 II 6.9" "more general", sga "4 V 0.2.1" "special case"]
theorem moduleSheavesEnoughInjectives : EnoughInjectives (SheafOfModules.{max u v r w} O) :=
  inferInstance

/-- The cohomology `H^n(C, M)` of sheaves of `O`-modules, as a module over `Γ(C, O)`. The universe
of the modules contains the site and the rings. -/
@[stacks 071H]
def globalModuleCohomology (n : ℕ) :
    SheafOfModules.{max u v r w} O ⥤ ModuleCat.{max u v r w} (GlobalSectionRing O) :=
  (globalSectionsFunctor.{u, v, r, max u v r w} O).rightDerived n

add_to_stacks 071H "The canonical computation from a chosen injective resolution."
  CategoryTheory.InjectiveResolution.isoRightDerivedObj

add_to_stacks 071H "Naturality of the canonical computation, including change of resolution."
  CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality

add_to_stacks 071I "the higher direct image functors" CategoryTheory.Functor.rightDerived
add_to_sga "1 XI 4.8" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "2 VIII 1.2" CategoryTheory.Functor.rightDerived
add_to_sga "3 I 5.2" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4 V 2.4.2" CategoryTheory.Functor.rightDerived
add_to_sga "4 V 6.0" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Arcata 1.6.5" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Arcata 2.3.3" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Etat_0 4.1.5" "special case" CategoryTheory.Functor.rightDerived
add_to_ega "0 11.4.3" "partial" CategoryTheory.Functor.rightDerived
add_to_ega "0 12.2.1" "more general" CategoryTheory.Functor.rightDerived
add_to_ega "0 13.2.4" "more general" CategoryTheory.Functor.rightDerived
add_to_ega "0 13.6.1" CategoryTheory.Functor.rightDerived

add_to_stacks 071I "computation using an injective resolution"
  CategoryTheory.InjectiveResolution.isoRightDerivedObj

add_to_stacks 071I "naturality of the injective-resolution computation"
  CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality

end DCAG.Cohomology.SiteModules

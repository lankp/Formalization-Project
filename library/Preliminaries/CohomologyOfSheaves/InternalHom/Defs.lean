/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex of complexes of modules on a ringed space

Let `(X, O_X)` be a ringed space and let `K` and `I` be complexes of `O_X`-modules. The internal Hom
complex is the complex of `O_X`-modules whose sections over an open `U` are the Hom complex of
`K|_U` and `I|_U`, compatibly with restriction and with the action of `O_X`. These data determine it
up to a canonical isomorphism.

## Main definitions

* `DCAG.SheafOfModules.SheafHomComplex`: an internal Hom complex of `K` and `I`.
* `DCAG.SheafOfModules.SheafHomComplex.IsInducedMap`: the morphisms of internal Hom complexes that
  morphisms of `K` and `I` induce.
* `DCAG.SheafOfModules.SheafHomComplexConstruction`: a functorial choice of internal Hom complexes.

## References

* [Stacks Project, Tag 0A8S](https://stacks.math.columbia.edu/tag/0A8S)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The modules over the structure sheaf of a ringed space. It is reducible since it only
abbreviates a category of sheaves of modules. -/
abbrev StructureSheafModules := SheafOfModules.{u} (structureSheaf Rc)

/-- Restriction of sheaves of modules to the slice site over `U` preserves zero morphisms. -/
noncomputable local instance (U : Opens X) :
    (SheafOfModules.overFunctor (structureSheaf Rc) U).PreservesZeroMorphisms where
  map_zero {A B} := by
    ext V x
    rfl

/-- Taking sections over `U`, as an abelian group, preserves zero morphisms. -/
noncomputable local instance (U : Opens X) :
    ((SheafOfModules.evaluation (structureSheaf Rc) (op U)) ⋙
      forget₂ (ModuleCat.{u} ((structureSheaf Rc).obj.obj (op U)))
        AddCommGrpCat.{u}).PreservesZeroMorphisms where
  map_zero {A B} := by
    ext x
    rfl

/-- The restriction of a complex of modules to the slice site over an open `U`. It is reducible
since it only abbreviates the image under a functor. -/
noncomputable abbrev restrictComplex
    (K : CochainComplex (StructureSheafModules Rc) ℤ) (U : Opens X) :
    CochainComplex (SheafOfModules.{u} ((structureSheaf Rc).over U)) ℤ :=
  ((SheafOfModules.overFunctor (structureSheaf Rc) U).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K

/-- The complex of abelian groups of sections over `U` of a complex of sheaves of modules. It is
reducible since it only abbreviates the image under a functor. -/
noncomputable abbrev sectionComplex
    (K : CochainComplex (StructureSheafModules Rc) ℤ) (U : Opens X) :
    CochainComplex AddCommGrpCat.{u} ℤ :=
  (((SheafOfModules.evaluation (structureSheaf Rc) (op U)) ⋙
      forget₂ (ModuleCat.{u} ((structureSheaf Rc).obj.obj (op U)))
        AddCommGrpCat.{u}).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- An internal Hom complex of `K` and `I`: a complex of modules whose sections over `U` are the Hom
complex of `K|_U` and `I|_U`, compatibly with restriction and with the action of the structure
sheaf. -/
structure SheafHomComplex (K I : CochainComplex (StructureSheafModules Rc) ℤ) where
  /-- The underlying complex of sheaves of modules. -/
  obj : CochainComplex (StructureSheafModules Rc) ℤ
  /-- The canonical identification of sections with the Hom complex of the
  restrictions. -/
  sectionsIso : ∀ U : Opens X,
    sectionComplex Rc obj U ≅ (restrictComplex Rc K U).HomComplex (restrictComplex Rc I U)
  /-- The section identifications commute with restriction to smaller opens. -/
  restrict_natural : ∀ {U V : Opens X} (hVU : V ≤ U) (n p q : ℤ)
      (hpq : p + n = q) (s : (obj.X n).val.obj (op U))
      {W : Opens X} (hWV : W ≤ V) (x : (K.X p).val.obj (op W)),
    (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) s).v p q hpq).val.app
        (op (Over.mk (homOfLE (le_trans hWV hVU)))) x) =
      (((AddCommGrpCat.Hom.hom ((sectionsIso V).hom.f n)
        ((obj.X n).val.map (homOfLE hVU).op s)).v p q hpq).val.app
          (op (Over.mk (homOfLE hWV))) x)
  /-- The section identifications respect scalar multiplication by local
  sections of the structure sheaf. -/
  smul_natural : ∀ (U : Opens X) (r : (structureSheaf Rc).obj.obj (op U))
      (n p q : ℤ) (hpq : p + n = q) (s : (obj.X n).val.obj (op U))
      {W : Opens X} (hWU : W ≤ U) (x : (K.X p).val.obj (op W)),
    (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) (r • s)).v p q hpq).val.app
        (op (Over.mk (homOfLE hWU))) x) =
      ((structureSheaf Rc).obj.map (homOfLE hWU).op r) •
        (show (I.X q).val.obj (op W) from
          (((AddCommGrpCat.Hom.hom ((sectionsIso U).hom.f n) s).v p q hpq).val.app
            (op (Over.mk (homOfLE hWU))) x))

namespace SheafHomComplex

/-- A morphism between internal Hom complexes is induced by `g : K' ⟶ K` and `f : I' ⟶ I` if over
every open it sends a cochain `z` to the cochain with components `g ≫ z ≫ f`. -/
def IsInducedMap {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ}
    (g : K' ⟶ K) (f : I' ⟶ I)
    (H : SheafHomComplex Rc K I') (H' : SheafHomComplex Rc K' I)
    (h : H.obj ⟶ H'.obj) : Prop :=
  ∀ (U : Opens X) (n p q : ℤ) (hpq : p + n = q)
    (s : (H.obj.X n).val.obj (op U)),
    (AddCommGrpCat.Hom.hom ((H'.sectionsIso U).hom.f n)
      ((h.f n).val.app (op U) s)).v p q hpq =
      (g.f p).over U ≫
        (AddCommGrpCat.Hom.hom ((H.sectionsIso U).hom.f n) s).v p q hpq ≫
          (f.f q).over U

end SheafHomComplex

/-- A choice of internal Hom complexes for all pairs of complexes that is functorial in both
variables. -/
structure SheafHomComplexConstruction where
  /-- The internal Hom complex attached to a pair of complexes. -/
  complex : (K I : CochainComplex (StructureSheafModules Rc) ℤ) → SheafHomComplex Rc K I
  /-- Simultaneous precomposition and postcomposition on internal Hom complexes. -/
  map : {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ} →
    (K' ⟶ K) → (I' ⟶ I) → ((complex K I').obj ⟶ (complex K' I).obj)
  /-- On sections, `map g f` sends a cochain `z` to `g ≫ z ≫ f`. -/
  map_isInduced : ∀ {K K' I I' : CochainComplex (StructureSheafModules Rc) ℤ}
    (g : K' ⟶ K) (f : I' ⟶ I),
    SheafHomComplex.IsInducedMap Rc g f (complex K I') (complex K' I) (map g f)
  /-- The map induced by two identity morphisms is the identity. -/
  map_id : ∀ (K I : CochainComplex (StructureSheafModules Rc) ℤ),
    map (𝟙 K) (𝟙 I) = 𝟙 (complex K I).obj
  /-- Induced maps respect simultaneous composition in the two variables. -/
  map_comp : ∀ {K₀ K₁ K₂ I₀ I₁ I₂ : CochainComplex (StructureSheafModules Rc) ℤ}
    (g₁ : K₁ ⟶ K₀) (g₂ : K₂ ⟶ K₁) (f₁ : I₀ ⟶ I₁) (f₂ : I₁ ⟶ I₂),
    map g₁ f₁ ≫ map g₂ f₂ = map (g₂ ≫ g₁) (f₁ ≫ f₂)

end DCAG.SheafOfModules

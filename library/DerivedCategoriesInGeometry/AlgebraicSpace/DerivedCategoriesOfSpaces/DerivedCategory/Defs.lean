/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.InverseSystemSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSheafify
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.LimitPerfectObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardHigherDirectImages
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.Categories.Limits.AddCommGrp
public import Preliminaries.Categories.Limits.FunctorToTypes
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory

/-!
# The definitions on the derived category of an algebraic space

The vocabulary on derived categories of the results of [GL26] and [GL26b] stated in `preprints/`:
for an algebraic space `X` over a scheme, the derived category `D(X)` of the modules on its small
étale site, the full subcategories used in the statements, the derived pullback and direct image of
a morphism, and the derived tensor product.  It holds definitions only; their API is in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Categories.lean` and
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Functors.lean`, which
import this file.

## Main definitions

* `DCAG.AlgebraicSpace.D`: the derived category `D(X)`.
* `DCAG.AlgebraicSpace.Dqc`, `DCAG.AlgebraicSpace.Dbqc`,
  `DCAG.AlgebraicSpace.DminusQc`, `DCAG.AlgebraicSpace.DplusQc`: the objects with
  quasi-coherent cohomology, and the bounded, bounded above and bounded below ones among them;
  `DCAG.AlgebraicSpace.DqcSupported`: those supported on a set of points.
* `DCAG.AlgebraicSpace.DbCoh`, `DCAG.AlgebraicSpace.DminusCoh`,
  `DCAG.AlgebraicSpace.Perf`, `DCAG.AlgebraicSpace.IsPseudoCoherent`: coherent,
  perfect and pseudo-coherent objects; `DCAG.AlgebraicSpace.DplusCoh`: the objects bounded
  below with coherent cohomology.
* `DCAG.AlgebraicSpace.IsCompactGeneratorQc`: compact generators of `D_qc(X)`.
* `DCAG.AlgebraicSpace.supp`: the support of an object;
  `DCAG.AlgebraicSpace.DbCohSupported`: the objects of `D^b_coh(X)` supported on a set of
  points.
* `DCAG.AlgebraicSpace.pull`, `DCAG.AlgebraicSpace.push`,
  `DCAG.AlgebraicSpace.pullPushAdj`, `DCAG.AlgebraicSpace.tensor`: the functors
  `Lf^*` and `Rf_*`, their adjunction, and `⊗^L`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [GL26b] E. Guisado Villalgordo, P. Lank, *Remarks on Fourier–Mukai invariances*.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Categories

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- `D(X) = D(𝒪_X)`: the unbounded derived category of `𝒪_X`-modules on the small étale
site of the algebraic space `X` (GL26 §2.2, `sec:prelim_stacks_categories`), in
AxiomMath's canonical model.  An abbreviation, so that the
triangulated structure of a derived category, its shift and its homology functors apply. -/
abbrev D (X : AlgebraicSpaces B S hS) : Type (u + 1) :=
  DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))

variable {B S hS}

/-- Quasi-coherence of a module on the small étale site of `X` (Stacks 03DL(6), as
AxiomMath's `SheafOfModules.isQuasicoherentOnSite` at the scheme universe).  An abbreviation, so
that the closure properties of the quasi-coherent modules, those of a weak Serre class, apply. -/
abbrev qcoh (X : AlgebraicSpaces B S hS) :
    ObjectProperty (Space.Modules.{u, u} B S hS X.1 X.2) :=
  SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)

/-- Coherence of a module on the small étale site of `X`: quasi-coherent and coherent in
the sense of Stacks 03DL(8).  These are the two fields of AxiomMath's class
`AlgebraicGeometry.Space.IsCoherent` (Stacks 07UA). -/
def coh (X : AlgebraicSpaces B S hS) : ObjectProperty (Space.Modules.{u, u} B S hS X.1 X.2) :=
  fun M ↦ SheafOfModules.IsQuasicoherentOnSite M ∧ SheafOfModules.IsCoherentOnSite M

/-- **`D_qc(X)`** (GL26 §2.2, `sec:prelim_stacks_categories`): the objects of `D(𝒪_X)`
all of whose cohomology sheaves are quasi-coherent.  Definitionally AxiomMath's
`QcohDerived B S hS X` (Stacks 071X).  An abbreviation, so that the closure under shifts and cones
of the complexes with cohomology in a weak Serre class applies. -/
abbrev Dqc (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryB (qcoh X)

/-- **`D^b_qc(X)`**: cohomologically bounded objects of `D_qc(X)`.  An abbreviation, so that the
closure under shifts and cones of the bounded complexes with cohomology in a weak Serre class
applies. -/
abbrev Dbqc (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBBounded (qcoh X)

/-- **`D^-_qc(X)`**: cohomologically bounded-above objects of `D_qc(X)`. -/
abbrev DminusQc (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBMinus (qcoh X)

/-- **`D^+_qc(X)`**: cohomologically bounded-below objects of `D_qc(X)`. -/
abbrev DplusQc (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBPlus (qcoh X)

/-- **`D^-_coh(X)`**: bounded-above objects of `D(𝒪_X)` all of whose cohomology sheaves
are coherent (in particular quasi-coherent, so these lie in `D_qc(X)`). -/
abbrev DminusCoh (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBMinus (coh X)

/-- **Pseudo-coherence** (Stacks 08FT) of an object of `D(𝒪_X)`, AxiomMath's
`RingedSite.IsPseudoCoherent` on the small étale ringed site.  An abbreviation: it writes
AxiomMath's property for the space `X` instead of its ringed site. -/
abbrev IsPseudoCoherent (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  fun E ↦ (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E

/-- **`D^b_coh(X)`** (GL26 §2.2): the bounded pseudo-coherent objects of `D_qc(X)`.  For Noetherian
`X` it is also `D^b_qc(X) ∩ D^-_coh(X)` (Stacks 08IK). -/
def DbCoh (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  fun E ↦ Dbqc X E ∧ IsPseudoCoherent X E

/-- **`Perf(X)`** (GL26 §2.2, Stacks 08G5): the perfect objects of `D(𝒪_X)`, AxiomMath's
`perfectProperty`.  An abbreviation, so that the closure of the perfect complexes under shifts and
cones applies. -/
abbrev Perf (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  perfectProperty B S hS X

/-- **The support** of `E ∈ D(𝒪_X)` (GL26 `sec:preliminaries_stacks_support`): the union
over `j` of the supports `Supp Hʲ(E) ⊆ |X|` of its cohomology sheaves, each the support
of an abelian sheaf on the small étale site (AxiomMath's `supportOfSheaf`). -/
def supp (X : AlgebraicSpaces B S hS) (E : D B S hS X) : Set (points B S hS X.1) :=
  ⋃ j : ℤ, supportOfSheaf B S hS X.1
    ((SheafOfModules.toSheaf
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))


/-- **`D_{qc,T}(X)`** (GL26 §2.2, `sec:prelim_stacks_perfects`): objects of `D_qc(X)`
supported on `T ⊆ |X|`.  The property is defined for every `T`; in GL26 `T` is closed with
quasi-compact complement. -/
def DqcSupported (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    ObjectProperty (D B S hS X) :=
  fun E ↦ Dqc X E ∧ Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T E

end Categories

section Functors

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- **`Lf^*`** (GL26 `sec:prelim_stacks_functors`): the derived pullback
`D(Y) ⥤ D(X)` along `f : X ⟶ Y`, AxiomMath's `smallEtaleDerivedModulePullback` (Stacks
06YY for the morphism of small étale ringed topoi of 03G8).  An abbreviation, so that the exactness,
the shift and the additivity of AxiomMath's functor apply. -/
abbrev pull (f : X ⟶ Y) : D B S hS Y ⥤ D B S hS X :=
  smallEtaleDerivedModulePullback B S hS f

/-- **`Rf_*`** (GL26 `sec:prelim_stacks_functors`): the derived direct image
`D(X) ⥤ D(Y)` along `f : X ⟶ Y`, AxiomMath's `smallEtaleDerivedModulePushforward`.  An abbreviation,
so that the exactness, the shift and the additivity of AxiomMath's functor apply. -/
abbrev push (f : X ⟶ Y) : D B S hS X ⥤ D B S hS Y :=
  smallEtaleDerivedModulePushforward B S hS f

/-- **`Lf^* ⊣ Rf_*`** on `D(𝒪)` (Stacks 07A6), AxiomMath's `smallEtaleDerivedAdjunction`. -/
def pullPushAdj (f : X ⟶ Y) : pull f ⊣ push f :=
  smallEtaleDerivedAdjunction B S hS f

/-- **`⊗^L`** on `D(X)` (GL26 `sec:prelim_stacks_functors`, Stacks 06YU): AxiomMath's
`smallEtaleDerivedTensor`; `((tensor X).obj E).obj F = E ⊗^L F`.  An abbreviation: it is the
notation of the statements for AxiomMath's functor. -/
abbrev tensor (X : AlgebraicSpaces B S hS) : D B S hS X ⥤ D B S hS X ⥤ D B S hS X :=
  smallEtaleDerivedTensor B S hS X

/-- `E ⊗^L F`.  An abbreviation, so that morphisms induced by isomorphisms of `E` or of `F` are
isomorphisms. -/
abbrev tensorObj {X : AlgebraicSpaces B S hS} (E F : D B S hS X) : D B S hS X :=
  ((tensor X).obj E).obj F

end Functors

end DCAG.AlgebraicSpace

namespace DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`D^b_{coh,Z}(X)`** (GL26 §2.2): the objects of `D^b_coh(X)` supported on `Z ⊆ |X|`. -/
def DbCohSupported (X : AlgebraicSpaces B S hS) (Z : Set (Pts X)) :
    ObjectProperty (D B S hS X) :=
  fun E ↦ DbCoh X E ∧ supp X E ⊆ Z


end DCAG.AlgebraicSpace

namespace DCAG

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace AlgebraicSpace

/-- **`D^+_coh(X)`**: the objects of `D(𝒪_X)` that are cohomologically bounded below and whose
cohomology sheaves are coherent (`AlgebraicSpace.coh`: quasi-coherent and coherent, Stacks 07UA). -/
abbrev DplusCoh (X : AlgebraicSpaces B S hS) : ObjectProperty (D B S hS X) :=
  DerivedCategoryB.derivedCategoryBPlus (coh X)

end AlgebraicSpace

namespace AlgebraicSpace

/-- The underlying object of `D(Y)` of an object of `D_qc(Y)`, typed in the spelling `D B S hS Y`
(so that shifts and zero morphisms are those of `D(Y)`; see "Spelling" in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Supported/Basic.lean`). -/
abbrev qcObj {Y : AlgebraicSpaces B S hS}
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) : D B S hS Y :=
  P.obj

/-- **`P` compactly generates `D_qc(Y)`** (GL26 §2.1): `P` is a compact object of `D_qc(Y)` and
every object of `D_qc(Y)` receiving only zero maps from the shifts of `P` is zero. -/
def IsCompactGeneratorQc {Y : AlgebraicSpaces B S hS}
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) : Prop :=
  IsCompactObject.{u} P ∧
    ∀ E : D B S hS Y, Dqc Y E → (∀ (n : ℤ) (g : (qcObj P)⟦n⟧ ⟶ E), g = 0) → Limits.IsZero E

end AlgebraicSpace

end DCAG

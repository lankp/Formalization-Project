/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PresentationUnderFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Preliminaries.ModulesOnSites.Sheaf.DirectImage
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Preliminaries.ModulesOnSites.Presheaf.PullbackUnivLE

/-!
# Presentations and generating sections across a fully faithful functor

Let `Φ : Mod(R₁) ⥤ Mod(R₂)` be a functor between categories of sheaves of modules which preserves
colimits and carries the structure sheaf to the structure sheaf.  Such a functor carries a
presentation of a module `M` — a cokernel presentation by free modules, Mathlib's
`SheafOfModules.Presentation` — to a presentation of `Φ M` with the same index types; this is
Mathlib's `SheafOfModules.Presentation.map`.  This file proves the converse when `Φ` is moreover
fully faithful: a presentation of `Φ M` comes from a presentation of `M`, again with the same
index types, so finiteness of a presentation is reflected as well as preserved.  It is the
presentation counterpart of `DCAG.Sheaves.GlobalTypeComparison`, which does the same for the
global types of Modules on Sites, Definition 03DE.

It also records that restriction of sheaves of modules along `Over.map f`, Mathlib's
`SheafOfModules.overMap`, preserves colimits over an essentially small site, at the universe of
the coefficient rings; `DCAG.SheafOfModules.overMap_preservesColimits` proves the same when the
universe of the module sections dominates the universes of the site.

## Main results

* `DCAG.SheafOfModules.presentation_map_isFinite`: `Presentation.map` keeps a presentation
  finite.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v₁ u₁ v₂ u₂

namespace DCAG.SheafOfModules

section Presentation

variable {C₁ : Type u₁} [Category.{v₁} C₁] {J₁ : GrothendieckTopology C₁}
  {R₁ : Sheaf J₁ RingCat.{w}}
  {C₂ : Type u₂} [Category.{v₂} C₂] {J₂ : GrothendieckTopology C₂}
  {R₂ : Sheaf J₂ RingCat.{w}}
  [HasSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (Φ : _root_.SheafOfModules.{w} R₁ ⥤ _root_.SheafOfModules.{w} R₂)
  [PreservesColimitsOfSize.{w, w} Φ]
  (η : _root_.SheafOfModules.unit R₂ ≅ Φ.obj (_root_.SheafOfModules.unit R₁))

/-- A presentation whose two index types are finite is finite. -/
private theorem presentation_isFinite_of_finite {M : _root_.SheafOfModules.{w} R₁}
    (P : M.Presentation) (h₁ : Finite P.generators.I) (h₂ : Finite P.relations.I) :
    P.IsFinite :=
  ⟨⟨h₁⟩, ⟨h₂⟩⟩

include η

/-- `SheafOfModules.Presentation.map` keeps a finite presentation finite: it leaves the two index
types unchanged. -/
theorem presentation_map_isFinite {M : _root_.SheafOfModules.{w} R₁} (P : M.Presentation)
    [P.IsFinite] : (P.map Φ η).IsFinite :=
  presentation_isFinite_of_finite _ (inferInstanceAs (Finite P.generators.I))
    (inferInstanceAs (Finite P.relations.I))

end Presentation

end DCAG.SheafOfModules

end

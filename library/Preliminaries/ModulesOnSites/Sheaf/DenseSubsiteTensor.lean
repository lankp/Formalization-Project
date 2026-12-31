/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsiteModules
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of presheaves of modules along a functor
-/

@[expose] public section

open CategoryTheory Functor Opposite

universe w u₁ v₁ u₂ v₂

namespace DCAG.DenseSubsiteModules

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (v : C ⥤ C') (O : C'ᵒᵖ ⥤ CommRingCat.{w})

/-- The restriction of presheaves of `O`-modules along `v`, for a presheaf `O` of commutative rings.
-/
noncomputable abbrev presheafRestrict :
    PresheafOfModules.{w} (DCAG.ringPresheaf O) ⥤
      PresheafOfModules.{w} (DCAG.ringPresheaf (v.op ⋙ O)) :=
  PresheafOfModules.pushforward₀ v (DCAG.ringPresheaf O)

end DCAG.DenseSubsiteModules

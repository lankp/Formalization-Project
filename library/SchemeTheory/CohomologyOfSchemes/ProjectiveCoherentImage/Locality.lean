/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCoherentImage/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal

/-!
# Coherence of higher direct images is local on the base

## Main results

* `AlgebraicGeometry.ProjectiveCoherentImage.isCoherent_higherDirectImage_of_cover`: a higher direct
  image is coherent if its restrictions to the members of an open covering of the base are.

## References

* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
* [Stacks Project, Tag 02O4](https://stacks.math.columbia.edu/tag/02O4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.ProjectiveCoherentImage

attribute [local instance] HasDerivedCategory.standard

variable {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (p : ℕ)

/-- If the `p`-th higher direct image along `f ∣_ V` of the restriction of `F` to `f⁻¹(V)` is
coherent, then so is the restriction to `V` of the `p`-th higher direct image of `F`. -/
theorem isCoherent_restrict_higherDirectImage (V : S.Opens)
    (h : (((Scheme.Modules.pushforward (f ∣_ V)).rightDerivedPlus (p : ℤ)).obj
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj F)).IsCoherent) :
    ((Scheme.Modules.restrictFunctor V.ι).obj
      (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj F)).IsCoherent :=
  ObjectProperty.prop_of_iso
    (P := fun M : SheafOfModules.{u} V.toScheme.ringCatSheaf => M.IsCoherent)
    ((AlgebraicGeometry.Scheme.Modules.higherDirectImagePlusRestrictIso f V p).app F) h

/-- Let the opens `V i` cover `S`.  If the `p`-th higher direct images along `f ∣_ V i` of the
restrictions of `F` are coherent, then so is that of `F` along `f`. -/
theorem isCoherent_higherDirectImage_of_cover {I : Type u} (V : I → S.Opens)
    (hV : iSup V = ⊤)
    (h : ∀ i, (((Scheme.Modules.pushforward (f ∣_ V i)).rightDerivedPlus (p : ℤ)).obj
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V i).ι).obj F)).IsCoherent) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj F).IsCoherent :=
  Modules.isCoherent_of_restrict _ V hV fun i =>
    isCoherent_restrict_higherDirectImage f F p (V i) (h i)

end AlgebraicGeometry.ProjectiveCoherentImage

end

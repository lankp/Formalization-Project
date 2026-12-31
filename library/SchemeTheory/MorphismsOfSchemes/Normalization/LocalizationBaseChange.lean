/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/LocalizationBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MorphismsOfSchemes.Normalization.FlatCodimensionZero
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Preliminaries.Topology.Sober.Generization
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Normality and flat preimmersions

* `AlgebraicGeometry.isNormal_of_flat_preimmersion`: the source of a flat preimmersion to a normal
  scheme is normal.

## References

* [Stacks Project, Tag 033I](https://stacks.math.columbia.edu/tag/033I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Flat preimmersions -/

/-- The source of a flat preimmersion to a normal scheme is normal. -/
theorem isNormal_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f]
    [IsNormal Y] : IsNormal X := by
  refine (isNormal_iff_stalk_normal X).2 fun x => ?_
  have : IsIso (f.stalkMap x) := isIso_stalkMap_of_flat_preimmersion f x
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (Y.presheaf.stalk (f x)) := IsNormal.stalk_normal (f x)
  have : IsDomain (X.presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩

end AlgebraicGeometry

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/ProjectiveAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Criteria
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Smooth.Local
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Module.Shrink
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.CategoryTheory.Triangulated.Yoneda
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories

@[expose] public section

/-!
# Projective amplitude in the derived category of a ring

Let `R` be a ring and let `D(R)` be the derived category of `R`-modules. An object of `D(R)` has
*projective amplitude in `[a, b]`* when it is represented by a complex of projective `R`-modules
whose terms vanish outside the degrees `a, …, b`. This module records the consequences of
projective amplitude for morphisms out of such an object, the splittings of a bounded above object
into two canonical truncations that Ext vanishing in a single degree produces, and the recognition
of perfect objects of bounded Tor amplitude among pseudo-coherent objects.

## Main definitions

* `DCAG.ProjectiveAmplitude.HasProjectiveAmplitude`: projective amplitude in `[a, b]`.

## Implementation notes

A representative of an object of `D(R)` is recorded by an isomorphism from the image of a cochain
complex under the localization functor `DerivedCategory.Q`; since `Iso` is data rather than a
proposition, the existential records `Nonempty` of it. Support in `[a, b]` is expressed by the
strict bounds `CochainComplex.IsStrictlyGE` and `CochainComplex.IsStrictlyLE`. Tor amplitude in
`[a, b]` is recorded by `DCAG.Perfect.HasFlatRepresentative`, which by [stacks 0654] is
precisely Tor amplitude and, unlike the derived-tensor formulation, makes sense when the carrier
universe of the modules is independent of the universe of the ring. Vanishing of an Ext group is
expressed by its underlying type being a subsingleton, and a module is placed in degree zero
before being fed to Ext.

Two auxiliary developments are carried out here as private lemmas, because the tagged results above
rest on them:

* the Ext characterization of projective amplitude, [stacks 0A5P], as
  `hasProjectiveAmplitude_iff_ext_vanishing`;
* the compatibility of Ext out of a pseudo-coherent object with filtered colimits,
  [stacks 0G8W], as `colimit_ext_comparison_isIso_of_lt_and_mono`, together with the presenting
  system realizing an arbitrary module as a filtered colimit of finitely presented modules.

`HasProjectiveAmplitude` is the definition of [stacks 0A5N]; it is stated here at source strength
but deliberately left untagged, since that tag is not realized by this module.

## References

* [Stacks Project, Tag 0A5N](https://stacks.math.columbia.edu/tag/0A5N)
* [Stacks Project, Tag 0A5P](https://stacks.math.columbia.edu/tag/0A5P)
* [Stacks Project, Tag 0BCG](https://stacks.math.columbia.edu/tag/0BCG)
* [Stacks Project, Tag 0G8W](https://stacks.math.columbia.edu/tag/0G8W)
* [Stacks Project, Tag 0G97](https://stacks.math.columbia.edu/tag/0G97)
* [Stacks Project, Tag 0G98](https://stacks.math.columbia.edu/tag/0G98)
* [Stacks Project, Tag 0G9A](https://stacks.math.columbia.edu/tag/0G9A)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DCAG.HomologyColimit

namespace DCAG.ProjectiveAmplitude

universe w v u

/-- An object of `D(R)` has **projective amplitude in `[a, b]`** if it is represented by a
complex of projective `R`-modules whose terms vanish outside the degrees `a, …, b`. -/
def HasProjectiveAmplitude {R : Type u} [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (K : DerivedCategory (ModuleCat.{v} R)) (a b : ℤ) : Prop :=
  ∃ P : CochainComplex (ModuleCat.{v} R) ℤ,
    Nonempty (DerivedCategory.Q.obj P ≅ K) ∧
      (∀ i : ℤ, Module.Projective R (P.X i)) ∧
      P.IsStrictlyGE a ∧ P.IsStrictlyLE b

/-!
### Detecting projective amplitude by Ext vanishing

The results of this section are [stacks 0A5P]. They are proved here as private lemmas because
the splitting lemmas below rest on them; see the module documentation.
-/

/-! ### Splitting off a truncation -/

/-!
### Ext out of a pseudo-coherent object and filtered colimits

The results of this section are [stacks 0G8W]. They are proved here as private lemmas because
the recognition theorem below rests on them; see the module documentation.
-/

/-!
### Every module is a filtered colimit of finitely presented modules

The system below is indexed by pairs consisting of a finite set of generators and a finite set of
relations among them; it realizes an arbitrary module as a filtered colimit of finitely presented
modules. Together with [stacks 0G8W] this reduces Ext vanishing against all modules to Ext
vanishing against finitely presented ones.
-/

end DCAG.ProjectiveAmplitude

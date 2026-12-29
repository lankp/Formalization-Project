/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/FlatPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Injectives.DerivedCategory.ArbitraryModel
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback

/-!
# Flat pushforward and the coherator

Let `f : X ⟶ Y` be a quasi-compact, quasi-separated and flat morphism of schemes.  Pushforward
preserves quasi-coherence, so it restricts to `f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)`, whose total right
derived functor is written `Φ`; and the inclusion of the quasi-coherent modules has a right
adjoint, the coherator `Q_X`, whose total right derived functor is written `RQ_X`.  [Stacks, Tag
08D8] identifies the two composites: `RQ_Y ∘ Rf_* = Φ ∘ RQ_X`.

## Implementation notes

The derived categories are instance arguments and the three total right derived functors are
*hypotheses*: each is an arbitrary functor equipped with its derivation unit relative to an
arbitrary chosen localization of the cochain complexes of quasi-coherent modules.  So the
statement says nothing about any particular model of `D(QCoh(𝒪_X))` nor about any particular
choice of K-injective resolutions, and the source's equality of functors becomes a natural
isomorphism.

## References

* [Stacks Project, Tag 08D8](https://stacks.math.columbia.edu/tag/08D8)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe w w' u

/-! ### The inclusion of the quasi-coherent modules, in the `Scheme.Modules` spelling -/

/-- The inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)` of the quasi-coherent modules, with codomain spelled
`AlgebraicGeometry.Scheme.Modules X`. -/
public noncomputable def quasicoherentModulesι (X : Scheme.{u}) :
    Scheme.QuasicoherentModules X ⥤ X.Modules :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- `AlgebraicGeometry.quasicoherentModulesι` is additive. -/
public instance quasicoherentModulesι_additive (X : Scheme.{u}) :
    (quasicoherentModulesι X).Additive :=
  inferInstanceAs ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.Additive)

/-- `AlgebraicGeometry.quasicoherentModulesι` is left exact, the quasi-coherent modules being a
weak Serre subcategory. -/
public instance quasicoherentModulesι_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits (quasicoherentModulesι X) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- `AlgebraicGeometry.quasicoherentModulesι` is right exact, the quasi-coherent modules being a
weak Serre subcategory. -/
public instance quasicoherentModulesι_preservesFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (quasicoherentModulesι X) :=
  inferInstanceAs (PreservesFiniteColimits (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)

/-- **The coherator adjunction.**  The inclusion of the quasi-coherent modules is left adjoint to
the coherator ([Stacks, Tag 077P]). -/
public noncomputable def coheratorAdjunction (X : Scheme.{u}) :
    quasicoherentModulesι X ⊣ coherator X :=
  have := quasicoherentInclusion_isLeftAdjoint X
  Adjunction.ofIsLeftAdjoint (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

end AlgebraicGeometry

end

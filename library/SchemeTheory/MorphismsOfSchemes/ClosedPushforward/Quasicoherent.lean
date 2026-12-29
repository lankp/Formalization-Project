/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedPushforward/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.AffineBaseChange
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Direct image along a closed immersion, on quasi-coherent modules

Let `i : Z ⟶ X` be a closed immersion of schemes and let `ℐ = ker(i^♯) ⊆ 𝒪_X` be the
quasi-coherent sheaf of ideals cutting out `Z`. Direct image carries quasi-coherent
`𝒪_Z`-modules to quasi-coherent `𝒪_X`-modules, because a closed immersion is an affine
morphism, and the resulting functor

  `i_* : QCoh(𝒪_Z) ⟶ QCoh(𝒪_X)`

is exact and fully faithful, with essential image the quasi-coherent `𝒪_X`-modules annihilated
by `ℐ`.

## Main results

* `DCAG.ClosedImmersion.fullyFaithfulPushforwardQcoh`, with
  `DCAG.ClosedImmersion.pushforwardQcoh_full` and
  `DCAG.ClosedImmersion.pushforwardQcoh_faithful`: full faithfulness.
* `DCAG.ClosedImmersion.pushforwardQcoh_essImage_iff`: the essential image consists of the
  quasi-coherent modules annihilated section by section by the kernel of the comorphism.

## Implementation notes

The functor is `DCAG.Modules.pushforwardQcoh i`, the lift of `Scheme.Modules.pushforward i`
to the full subcategories of quasi-coherent modules along the affine-morphism quasi-coherence
statement; a closed immersion is an affine morphism, so no hypothesis beyond
`IsClosedImmersion i` is needed.

All three clauses are deduced from the corresponding statements for *all* modules, which is the
generality of the ringed-space result on direct image along a closed quotient morphism. The
bridge is that `DCAG.Modules.pushforwardQcoh i ⋙ ι = ι ⋙ Scheme.Modules.pushforward i` holds
by definition, together with the inclusion `ι` of quasi-coherent modules being exact (quasi-
coherence is a weak Serre subcategory) and fully faithful, hence reflecting finite limits and
colimits.

For the essential image the module obtained at the level of all modules has to be seen to be
quasi-coherent. Rather than argue about an arbitrary preimage, the pullback `i^*𝒢` is used: the
unit `𝒢 ⟶ i_* i^* 𝒢` of the pullback–pushforward adjunction is an isomorphism as soon as the
kernel of the comorphism annihilates `𝒢`, and a pullback of a quasi-coherent module is
quasi-coherent.

Right exactness of `Scheme.Modules.pushforward i` is recorded here as an instance; what the
tree already had was the ringed-space form, for the morphism of ringed spaces underlying `i`,
and the two functors are equal by definition.

## References

* [Stacks Project, Tag 01QY](https://stacks.math.columbia.edu/tag/01QY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ClosedImmersion

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]

/-- Direct image of quasi-coherent modules along a closed immersion is left exact. -/
instance preservesFiniteLimits_pushforwardQcoh :
    PreservesFiniteLimits (DCAG.Modules.pushforwardQcoh i) := by
  have : PreservesFiniteLimits (DCAG.Modules.pushforwardQcoh i ⋙
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι) :=
    show PreservesFiniteLimits ((SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι ⋙
      Scheme.Modules.pushforward i) from @comp_preservesFiniteLimits _ _ _ _ _ _ _ _
        (DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteLimits Z)
        (DCAG.SchemeCohomology.pushforward_preservesFiniteLimits i)
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- Direct image of quasi-coherent modules along a closed immersion is right exact. -/
instance preservesFiniteColimits_pushforwardQcoh :
    PreservesFiniteColimits (DCAG.Modules.pushforwardQcoh i) := by
  have hι : PreservesFiniteColimits (SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι :=
    DCAG.AlgebraicGeometry.QuasicoherentDerived.isQuasicoherent_ι_preservesFiniteColimits Z
  have hpush : PreservesFiniteColimits (Scheme.Modules.pushforward i) := inferInstance
  have hcomp : PreservesFiniteColimits (DCAG.Modules.pushforwardQcoh i ⋙
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι) :=
    show PreservesFiniteColimits ((SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι ⋙
      Scheme.Modules.pushforward i) from @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ hι hpush
  exact preservesFiniteColimits_of_reflects_of_preserves _
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι

/-- **[Stacks, Tag 01QY], full faithfulness.** Direct image along a closed immersion is fully
faithful on quasi-coherent modules: it is fully faithful on all modules, and the inclusion of
the quasi-coherent modules is faithful. -/
@[stacks 01QY "full faithfulness"]
def fullyFaithfulPushforwardQcoh : (DCAG.Modules.pushforwardQcoh i).FullyFaithful :=
  Functor.FullyFaithful.ofCompFaithful
    (G := (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι)
    (show (DCAG.Modules.pushforwardQcoh i ⋙
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι).FullyFaithful from
      (Functor.FullyFaithful.ofFullyFaithful
        (SheafOfModules.isQuasicoherent Z.ringCatSheaf).ι).comp (fullyFaithfulPushforward i))

/-- **[Stacks, Tag 01QY], fullness.** Direct image along a closed immersion is full on
quasi-coherent modules. -/
@[stacks 01QY "fullness"]
instance pushforwardQcoh_full : (DCAG.Modules.pushforwardQcoh i).Full :=
  (fullyFaithfulPushforwardQcoh i).full

/-- **[Stacks, Tag 01QY], faithfulness.** Direct image along a closed immersion is faithful on
quasi-coherent modules. -/
@[stacks 01QY "faithfulness"]
instance pushforwardQcoh_faithful : (DCAG.Modules.pushforwardQcoh i).Faithful :=
  (fullyFaithfulPushforwardQcoh i).faithful

/-- **[Stacks, Tag 01QY], the essential image.** A quasi-coherent `𝒪_X`-module is a direct image
of a quasi-coherent `𝒪_Z`-module exactly when the kernel of the comorphism of `i` annihilates it
section by section, that is, when the ideal cutting out `Z` kills it. -/
@[stacks 01QY "essential image"]
theorem pushforwardQcoh_essImage_iff (G : X.Modules) (hG : G.IsQuasicoherent) :
    (DCAG.Modules.pushforwardQcoh i).essImage ⟨G, hG⟩ ↔
      ∀ (U : X.Opens) (a : Γ(X, U)), (i.app U).hom a = 0 → ∀ m : Γ(G, U), a • m = 0 := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact (pushforward_essImage_iff i G).mp
      ⟨M.obj, ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapIso e⟩⟩
  · intro h
    have hiso := isIso_unit_app_of_smul_eq_zero i G h
    exact ⟨⟨(Scheme.Modules.pullback i).obj G, DCAG.Modules.isQuasicoherent_pullback i G hG⟩,
      ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.preimageIso
        (asIso ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app G)).symm⟩⟩

end DCAG.ClosedImmersion

end

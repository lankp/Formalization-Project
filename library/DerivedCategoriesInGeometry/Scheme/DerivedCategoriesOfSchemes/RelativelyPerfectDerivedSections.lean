/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffineSectionsComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import Preliminaries.Tags.StacksAttribute

/-!
# Pseudo-coherence of an object of `D_QCoh(𝒪_X)` and of its derived sections

Let `X` be a scheme and let `E` be an object of the derived category of `𝒪_X`-modules all of whose
cohomology sheaves are quasi-coherent. Then `E` is pseudo-coherent, that is, for each `m` there is
locally a map to `E` from a bounded complex of direct summands of finite free modules that is an
isomorphism on cohomology in degrees `> m` and surjective in degree `m` ([Stacks, Tag 08CB]),
exactly when the complex of `Γ(X, U)`-modules `RΓ(U, E)` is pseudo-coherent for every affine open
`U` of `X`, and it is enough to test this on an affine open covering.

An object perfect relative to a base is a pseudo-coherent one that locally has finite Tor dimension
over the base (`AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo`); this file treats the first
clause ([Stacks, Tag 0DI2]).

## Main results

* `AlgebraicGeometry.isPseudoCoherent_derivedRestrictModules_iff_derivedSections`: on an affine
  open `U`, pseudo-coherence of `E|_U` is pseudo-coherence of the complex of `Γ(X, U)`-modules
  `RΓ(U, E)`.
* `AlgebraicGeometry.pseudoCoherent_derivedSections_tfae`: `E` is pseudo-coherent, `RΓ(U, E)` is for
  every affine open `U`, and `RΓ(U, E)` is for the members of an affine open covering are
  equivalent.

## References

* [The Stacks Project, Lemma 36.35.3 (0DI2)](https://stacks.math.columbia.edu/tag/0DI2)
* [The Stacks Project, Definition 36.35.1 (0DI0)](https://stacks.math.columbia.edu/tag/0DI0)
* [The Stacks Project, Lemma 36.10.2 (08E7)](https://stacks.math.columbia.edu/tag/08E7)
* [The Stacks Project, Lemma 36.3.5 (06Z0)](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

namespace AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- Let `E` be an object of the derived category of `𝒪_X`-modules with quasi-coherent cohomology
sheaves and let `U` be an affine open of `X`. Then `E|_U` is `m`-pseudo-coherent exactly when the
complex of `Γ(X, U)`-modules `RΓ(U, E)` is. -/
theorem isPseudoCoherentFrom_derivedRestrictModules_iff_derivedSections
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    {U : X.Opens} (hU : IsAffineOpen U) (m : ℤ) :
    RingedSpace.IsPseudoCoherentFrom
        ((RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E) m ↔
      DCAG.PseudoCoherence.IsPseudoCoherentFrom
        ((derivedSectionsUnbounded X U).obj E) m := by
  obtain ⟨K, ⟨e₁⟩, ⟨e₂⟩⟩ := affineDerivedSectionsPresentation E hE U hU
  have e₀ : (RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E ≅
      (Scheme.Modules.pushforward hU.isoSpec.inv).mapDerivedCategory.obj
        ((tilde.functor Γ(X, U)).mapDerivedCategory.obj K) :=
    (RingedSpace.derivedRestrictModulesIsoRestrictFunctor X U).app E ≪≫ e₁
  refine Iff.trans ⟨fun h ↦ h.of_iso e₀, fun h ↦ h.of_iso e₀.symm⟩ ?_
  refine Iff.trans (Scheme.Modules.isPseudoCoherentFrom_pushforward_isIso_iff
    hU.isoSpec.inv _ m) ?_
  refine Iff.trans (RingedSpace.isPseudoCoherentFrom_mapDerivedCategory_tilde_iff K m) ?_
  exact ⟨fun h ↦ h.of_iso e₂, fun h ↦ h.of_iso e₂.symm⟩

/-- Pseudo-coherence of `E|_U` is `m`-pseudo-coherence for every `m`. -/
private theorem isPseudoCoherent_derivedRestrictModules_iff_forall
    (E : DerivedCategory X.Modules) (U : X.Opens) :
    RingedSpace.IsPseudoCoherent
        ((RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E) ↔
      ∀ m : ℤ, RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace.restrict U.isOpenEmbedding)
        ((RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E) m :=
  RingedSpace.isPseudoCoherent_iff_forall (X := X.toRingedSpace.restrict U.isOpenEmbedding) _

/-- On an affine open `U` of `X`, the restriction `E|_U` of an object with quasi-coherent
cohomology sheaves is pseudo-coherent exactly when the complex of `Γ(X, U)`-modules `RΓ(U, E)`
is. -/
theorem isPseudoCoherent_derivedRestrictModules_iff_derivedSections
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent)
    {U : X.Opens} (hU : IsAffineOpen U) :
    RingedSpace.IsPseudoCoherent
        ((RingedSpace.derivedRestrictModules X.toRingedSpace U).obj E) ↔
      DCAG.PseudoCoherence.IsPseudoCoherent ((derivedSectionsUnbounded X U).obj E) :=
  (isPseudoCoherent_derivedRestrictModules_iff_forall E U).trans <|
    (forall_congr' fun m ↦
      isPseudoCoherentFrom_derivedRestrictModules_iff_derivedSections E hE hU m).trans
    (DCAG.PseudoCoherence.pseudoCoherent_iff_all
      ((derivedSectionsUnbounded X U).obj E)).symm

/-- Let `f : X ⟶ S` be a morphism of schemes and let `E` be an object of the derived category of
`𝒪_X`-modules all of whose cohomology sheaves are quasi-coherent. Then the following are
equivalent:

1. `E` is a pseudo-coherent object of `D(𝒪_X)`;
2. for every affine open `U ⊆ X` whose image lies in an affine open `V ⊆ S`, the complex of
   `Γ(X, U)`-modules `RΓ(U, E)` is pseudo-coherent;
3. there are an affine open covering of `S` and, over each of its members `V i`, an affine open
   covering of `f ⁻¹ᵁ V i` such that `RΓ(U, E)` is pseudo-coherent for each member `U` of the
   latter. -/
@[stacks 0DI2 "the pseudo-coherence clause"]
theorem pseudoCoherent_derivedSections_tfae (f : X ⟶ S)
    (E : DerivedCategory X.Modules)
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) :
    List.TFAE
      [RingedSpace.IsPseudoCoherent (X := X.toRingedSpace) E,
        ∀ (U : X.Opens), IsAffineOpen U → ∀ (V : S.Opens), IsAffineOpen V → U ≤ f ⁻¹ᵁ V →
          DCAG.PseudoCoherence.IsPseudoCoherent ((derivedSectionsUnbounded X U).obj E),
        ∃ (ι : Type u) (V : ι → S.affineOpens),
          (⨆ i, (V i : S.Opens)) = ⊤ ∧
            ∀ i, ∃ (κ : Type u) (U : κ → X.affineOpens),
              (⨆ j, (U j : X.Opens)) = f ⁻¹ᵁ (V i).1 ∧
                ∀ j, DCAG.PseudoCoherence.IsPseudoCoherent
                  ((derivedSectionsUnbounded X (U j).1).obj E)] := by
  tfae_have 1 → 2 := by
    intro h U hU _V _hV _e
    refine (isPseudoCoherent_derivedRestrictModules_iff_derivedSections E hE hU).1
      ((isPseudoCoherent_derivedRestrictModules_iff_forall E U).2 fun m ↦ ?_)
    exact RingedSpace.isPseudoCoherentFrom_derivedRestrictModules E m
      ((RingedSpace.isPseudoCoherent_iff_forall (X := X.toRingedSpace) E).1 h m) U
  tfae_have 2 → 3 := by
    intro h
    refine ⟨S.affineOpens, id, iSup_affineOpens_eq_top S, fun V ↦ ?_⟩
    exact ⟨{U : X.affineOpens // U.1 ≤ f ⁻¹ᵁ (V : S.Opens)}, fun U ↦ U.1,
      iSup_affineOpens_subtype_eq _, fun U ↦ h _ U.1.2 _ V.2 U.2⟩
  tfae_have 3 → 1 := by
    rintro ⟨ι, V, hVtop, hcov⟩
    refine (RingedSpace.isPseudoCoherent_iff_forall (X := X.toRingedSpace) E).2 fun m ↦
      RingedSpace.isPseudoCoherentFrom_of_local_restrict E m fun x ↦ ?_
    have hx : f.base x ∈ (⨆ i, (V i : S.Opens)) := by rw [hVtop]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    obtain ⟨κ, U, hUtop, hU⟩ := hcov i
    have hx' : x ∈ (⨆ j, (U j : X.Opens)) := by rw [hUtop]; exact hi
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx'
    refine ⟨(U j).1, hj, (isPseudoCoherent_derivedRestrictModules_iff_forall E (U j).1).1 ?_ m⟩
    exact (isPseudoCoherent_derivedRestrictModules_iff_derivedSections E hE (U j).2).2 (hU j)
  tfae_finish

end AlgebraicGeometry

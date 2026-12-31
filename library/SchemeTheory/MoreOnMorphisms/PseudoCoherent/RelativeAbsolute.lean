/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/RelativeAbsolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.CohomologyOfSheaves.RestrictTarget
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.AffinePairStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation

/-!
# Relative and absolute pseudo-coherence over a pseudo-coherent morphism

Let `p : P ⟶ S` be a pseudo-coherent morphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPseudoCoherent_pushforward_unit_of_pseudoCoherent`: for a
  closed immersion `j` of an affine open of `P` into an affine space over an affine open of `S`, the
  module `j_* 𝒪` is pseudo-coherent.
* `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_iff_of_pseudoCoherent`: an object of `D(𝒪_P)`
  is `m`-pseudo-coherent relative to `S` if and only if it is `m`-pseudo-coherent.
* `AlgebraicGeometry.Scheme.Hom.derivedPushforwardRelative_iff_pseudoCoherentFrom`: this for `R i_*
  E` and `p` flat and locally of finite presentation.

## References

* [Stacks Project, Tag 09UU](https://stacks.math.columbia.edu/tag/09UU)
* [Stacks Project, Tag 09UT](https://stacks.math.columbia.edu/tag/09UT)
* [Stacks Project, Tag 0695](https://stacks.math.columbia.edu/tag/0695)
* [Stacks Project, Tag 067Y](https://stacks.math.columbia.edu/tag/067Y)
* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

namespace Scheme.Modules

/-- Let `p : P ⟶ S` be pseudo-coherent, `U ⊆ p⁻¹ V` affine opens, and `j : U ⟶ 𝔸ⁿ_V` a closed
immersion over `V`.  Then `j_* 𝒪_U` is a pseudo-coherent object of `D(𝒪_{𝔸ⁿ_V})`. -/
public theorem isPseudoCoherent_pushforward_unit_of_pseudoCoherent {P S : Scheme.{u}} (p : P ⟶ S)
    [PseudoCoherent p] {U : P.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (e : U ≤ p ⁻¹ᵁ V) {n : ℕ}
    (j : U.toScheme ⟶ AffineSpace (ULift.{u} (Fin n)) V.toScheme) [IsClosedImmersion j]
    (hj : j ≫ (AffineSpace.over (ULift.{u} (Fin n)) V.toScheme).hom = p.resLE V U e) :
    RingedSpace.IsPseudoCoherent
      (X := (AffineSpace (ULift.{u} (Fin n)) V.toScheme).toRingedSpace)
      ((DerivedCategory.singleFunctor
            (AffineSpace (ULift.{u} (Fin n)) V.toScheme).Modules 0).obj
        ((pushforward j).obj (SheafOfModules.unit U.toScheme.ringCatSheaf))) := by
  let : Algebra Γ(S, V) Γ(P, U) := (p.appLE V U e).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, V) Γ(P, U) := algebraFiniteType_appLE p U hU V hV e
  have hrel : PseudoCoherence.IsModuleRelativelyPseudoCoherent
      (R := Γ(S, V)) (A := Γ(P, U)) Γ(P, U) :=
    (algebraPseudoCoherent_appLE_iff p U hU V hV e).mp
      (PseudoCoherent.pseudoCoherent_appLE p hV hU e)
  refine RingedSpace.isPseudoCoherent_of_forall.{u} _ fun m ↦ ?_
  obtain ⟨α, hα, hiff⟩ :=
    exists_algHom_isPseudoCoherentFromAfterPushforward_iff p hU hV e rfl j hj m
  have eU := (Functor.mapDerivedCategorySingleFunctor (restrictFunctor U.ι) 0).app
      (SheafOfModules.unit P.ringCatSheaf) ≪≫
    (DerivedCategory.singleFunctor U.toScheme.Modules 0).mapIso (restrictUnitIso U.ι)
  exact RingedSpace.IsPseudoCoherentFrom.of_iso
    (X := (AffineSpace (ULift.{u} (Fin n)) V.toScheme).toRingedSpace)
    ((isPseudoCoherentFromAfterPushforward_iff j _ m).mp
      ((isPseudoCoherentFromAfterPushforward_iff_of_iso j eU m).mp (hiff.mpr (hrel m n α hα))))
    (((pushforward j).mapDerivedCategorySingleFunctor 0).app _)

end Scheme.Modules

namespace Scheme.Hom

/-- Let `p : P ⟶ S` be pseudo-coherent.  An object of `D(𝒪_P)` is `m`-pseudo-coherent relative to
`S` if and only if it is `m`-pseudo-coherent on `P`.  See also [SGA 6, III 1.11]. -/
public theorem isPseudoCoherentFrom_iff_of_pseudoCoherent {P S : Scheme.{u}} (p : P ⟶ S)
    [PseudoCoherent p] (F : DerivedCategory P.Modules) (m : ℤ) :
    p.IsPseudoCoherentFrom F m ↔
      RingedSpace.IsPseudoCoherentFrom (X := P.toRingedSpace) F m := by
  constructor
  · rintro ⟨ι, V, hVcov, hV⟩
    refine RingedSpace.isPseudoCoherentFrom_of_local_restrict
      (X := P.toRingedSpace) F m fun x ↦ ?_
    have hxS : p.base x ∈ (⨆ a, ((V a).1 : S.Opens)) := hVcov ▸ Opens.mem_top _
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hxS
    obtain ⟨κ, U, hUcov, hU⟩ := hV a
    have hxP : x ∈ (⨆ b, ((U b).1 : P.Opens)) := hUcov ▸ ha
    obtain ⟨b, hb⟩ := Opens.mem_iSup.mp hxP
    obtain ⟨hle, n, j, _, hjo, hpc⟩ := hU b
    refine ⟨(U b).1, hb, ?_⟩
    have hside := Scheme.Modules.isPseudoCoherent_pushforward_unit_of_pseudoCoherent
      p (U b).2 (V a).2 hle j hjo
    have hres := Scheme.Modules.isPseudoCoherentFrom_of_pushforward_mapDerivedCategory j hside m _
      ((Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff j _ m).mp hpc)
    exact hres.of_iso
      (((RingedSpace.derivedRestrictModulesIsoRestrictFunctor P (U b).1).app F).symm)
  · intro hF
    refine isPseudoCoherentFrom_of_forall_affinePair p F m fun U V hUV ↦ ?_
    obtain ⟨n, j, hcj, hjo⟩ := exists_isClosedImmersion_affineSpace_resLE p V U hUV
    refine ⟨n, j, hcj, hjo, ?_⟩
    have hside := Scheme.Modules.isPseudoCoherent_pushforward_unit_of_pseudoCoherent
      p U.2 V.2 hUV j hjo
    have hres := (RingedSpace.isPseudoCoherentFrom_derivedRestrictModules
        (X := P.toRingedSpace) F m hF U.1).of_iso
      ((RingedSpace.derivedRestrictModulesIsoRestrictFunctor P U.1).app F)
    exact (Scheme.Modules.isPseudoCoherentFromAfterPushforward_iff j _ m).mpr
      (Scheme.Modules.isPseudoCoherentFrom_pushforward_mapDerivedCategory j hside m _ hres)

/-- Let `i : X ⟶ P` be a morphism, and `p : P ⟶ S` flat and locally of finite presentation.  For `E`
in `D(𝒪_X)`, the object `R i_* E` is `m`-pseudo-coherent relative to `S` if and only if it is
`m`-pseudo-coherent on `P`. -/
@[stacks 09UU "the equivalence of clauses (2) and (3)"]
public theorem derivedPushforwardRelative_iff_pseudoCoherentFrom {X P S : Scheme.{u}} (i : X ⟶ P)
    (p : P ⟶ S) [Flat p] [LocallyOfFinitePresentation p] (E : DerivedCategory X.Modules)
    (m : ℤ) :
    p.IsPseudoCoherentFrom
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          i.toLRSHom.toShHom).obj E) m ↔
      RingedSpace.IsPseudoCoherentFrom (X := P.toRingedSpace)
        ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
          i.toLRSHom.toShHom).obj E) m :=
  isPseudoCoherentFrom_iff_of_pseudoCoherent p _ m

end Scheme.Hom

end AlgebraicGeometry

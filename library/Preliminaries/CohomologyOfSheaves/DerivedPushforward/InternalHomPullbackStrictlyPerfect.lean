/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/InternalHomPullbackStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackHomComplexStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackModels
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors

/-!
# The comparison of derived pullback and internal hom for strictly perfect complexes

Let `h : X ⟶ Y` be a morphism of ringed spaces. If `K` is a strictly perfect complex of
`O_Y`-modules, then `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)` is an isomorphism for every
`M` in `D(O_Y)`.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.derivedPullbackSheafHomMap_naturality_target`: the
  morphism is natural in `M`. *
  `DCAG.Cohomology.DerivedInternalHomPullback.isIso_derivedPullbackSheafHomMap_of_isStrictlyPerfect`:
  the statement.

## References

* [Stacks Project, Tag 0GM7](https://stacks.math.columbia.edu/tag/0GM7)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedPullbackTensor

namespace DCAG.Cohomology.DerivedInternalHomPullback

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] AlgebraicGeometry.SheafedSpace.sheaf TopCat.Sheaf
  TopCat.Presheaf.IsSheaf

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

attribute [local instance] DCAG.AssociatedSheaf.hasModuleSheafify
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective

/-- A direct summand of a finite free `O_Z`-module is a retract of `O_Z^{⊕r}` for some `r`. -/
theorem isFiniteFreeSummand_of_isDirectSummandOfFiniteFree (Z : RingedSpace.{u, u})
    {A : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z}
    (hA : StrictlyPerfect.IsDirectSummandOfFiniteFree A) :
    AlgebraicGeometry.RingedSite.IsFiniteFreeSummand
      (AlgebraicGeometry.RingedSpace.toRingedSite Z) A := by
  obtain ⟨n, ⟨ρ⟩⟩ := (StrictlyPerfect.isDirectSummandOfFiniteFree_iff_retract A).1 hA
  exact AlgebraicGeometry.RingedSite.isFiniteFreeSummand_of_retract_free
    (AlgebraicGeometry.RingedSpace.toRingedSite Z) (ULift.{u} (Fin n))
    (ρ.trans (StrictlyPerfect.finiteFreeIsoFree Z n).retract)

variable {X Y : RingedSpace.{u, u}}

/-- The comparison map `homComplexComparison` is invertible at a strictly perfect source. -/
private theorem isIso_homComplexComparison_of_isStrictlyPerfect (Z : RingedSpace.{u, u})
    (E F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ)
    (hE : StrictlyPerfect.IsStrictlyPerfect E) : IsIso (homComplexComparison Z E F) :=
  AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison_isIso
    (DCAG.SheafOfModules.ringedSite Z.sheaf)
    (RingedSite.derivedInternalHomOfBifunctor (DCAG.SheafOfModules.ringedSite Z.sheaf))
    E F hE.bounded fun i ↦
      isFiniteFreeSummand_of_isDirectSummandOfFiniteFree Z (hE.directSummand i)

/-- For a strictly perfect complex `E` and a K-flat complex `F` of `O_Y`-modules, the morphism
`Lh^* RSheafHom(E, F) ⟶ RSheafHom(Lh^* E, Lh^* F)` is an isomorphism. -/
theorem isIso_derivedPullbackSheafHomMap_of_isStrictlyPerfect_of_kFlat (h : X ⟶ Y)
    (E F : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hE : StrictlyPerfect.IsStrictlyPerfect E)
    (hF : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y F) :
    IsIso (derivedPullbackSheafHomMap h (DerivedCategory.Q.obj E) (DerivedCategory.Q.obj F)) := by
  have hterm (i : ℤ) : AlgebraicGeometry.RingedSite.IsFiniteFreeSummand
      (AlgebraicGeometry.RingedSpace.toRingedSite Y) (E.X i) :=
    isFiniteFreeSummand_of_isDirectSummandOfFiniteFree Y (hE.directSummand i)
  have hpE := StrictlyPerfect.isStrictlyPerfect_modulePullback h E hE
  have hkE := AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_of_isStrictlyPerfect E hE
  have := isIso_homComplexComparison_of_isStrictlyPerfect Y E F hE
  have := isIso_homComplexComparison_of_isStrictlyPerfect X ((pullbackComplex h).obj E)
    ((pullbackComplex h).obj F) hpE
  have : IsIso (pullbackHomComplexMapSite h E F) :=
    isIso_pullbackHomComplexMap_of_isFiniteFreeSummand h E hE.bounded hterm F
  exact isIso_derivedPullbackSheafHomMap_of_models h E F hkE hF
    (AlgebraicGeometry.RingedSite.isKFlat_sheafHomComplex_of_isKFlat
      (DCAG.SheafOfModules.ringedSite Y.sheaf) E F hE.bounded hterm hF)

/-- Invertibility transported across a commutative square whose other three sides are
isomorphisms. -/
private lemma isIso_of_square {C : Type*} [Category C] {a b c d : C} (l : a ≅ b) (φ : a ⟶ c)
    (r : c ≅ d) (φ' : b ⟶ d) (hφ : IsIso φ) (hsq : l.hom ≫ φ' = φ ≫ r.hom) : IsIso φ' := by
  rw [show φ' = l.inv ≫ φ ≫ r.hom by rw [← hsq, Iso.inv_hom_id_assoc]]
  infer_instance

/-- The morphism `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)` is natural in `M`. -/
theorem derivedPullbackSheafHomMap_naturality_target (h : X ⟶ Y)
    (K : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))
    {M M' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)}
    (k : M ⟶ M') :
    (derivedPullbackFunctor h).map (((AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite Y.sheaf)).obj
        (op K)).map k) ≫ derivedPullbackSheafHomMap h K M' =
      derivedPullbackSheafHomMap h K M ≫
        ((AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
          (DCAG.SheafOfModules.ringedSite X.sheaf)).obj
        (op ((derivedPullbackFunctor h).obj K))).map ((derivedPullbackFunctor h).map k) :=
  Transpose.homComparison_naturality_target (derivedPullbackFunctor h)
    (AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
      (DCAG.SheafOfModules.ringedSite Y.sheaf))
    (AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
      (DCAG.SheafOfModules.ringedSite X.sheaf))
    (internalHomTensorUncurried Y) (internalHomTensorUncurried X) (tensorHomBijection Y)
    (tensorHomBijection X) (pullbackTensorIso h) (tensorHomEquivNaturalLeft_ringedSpace Y)
    (curriedTargetNatural_ringedSpace Y) (tensorHomEquivNaturalLeft_ringedSpace X)
    (curriedTargetNatural_ringedSpace X) K k

/-- The canonical map of Tag 08I3 at `(K, M)` is invertible as soon as it is at `(K, M')` for
some `M'` isomorphic to `M`. -/
theorem isIso_derivedPullbackSheafHomMap_of_iso_target (h : X ⟶ Y)
    (K : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y))
    {M M' : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)}
    (k : M ≅ M') [hM : IsIso (derivedPullbackSheafHomMap h K M)] :
    IsIso (derivedPullbackSheafHomMap h K M') :=
  isIso_of_square
    ((derivedPullbackFunctor h).mapIso
      (((AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite Y.sheaf)).obj (op K)).mapIso k))
    (derivedPullbackSheafHomMap h K M)
    (((AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor
        (DCAG.SheafOfModules.ringedSite X.sheaf)).obj
      (op ((derivedPullbackFunctor h).obj K))).mapIso ((derivedPullbackFunctor h).mapIso k))
    _ hM (derivedPullbackSheafHomMap_naturality_target h K k.hom)

/-- Let `h : X ⟶ Y` be a morphism of ringed spaces. For a strictly perfect complex `K` of
`O_Y`-modules and `M` in `D(O_Y)`, the morphism `Lh^* RSheafHom(K, M) ⟶ RSheafHom(Lh^* K, Lh^* M)`
is an isomorphism. -/
theorem isIso_derivedPullbackSheafHomMap_of_isStrictlyPerfect (h : X ⟶ Y)
    (E : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hE : StrictlyPerfect.IsStrictlyPerfect E)
    (M : DerivedCategory (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)) :
    IsIso (derivedPullbackSheafHomMap h (DerivedCategory.Q.obj E) M) := by
  obtain ⟨F, p, hF, -, hq, -⟩ :=
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.exists_kFlatResolution Y
      (DerivedCategory.Q.objPreimage M)
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  have := isIso_derivedPullbackSheafHomMap_of_isStrictlyPerfect_of_kFlat h E F hE hF
  exact isIso_derivedPullbackSheafHomMap_of_iso_target h _
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso M)

end DCAG.Cohomology.DerivedInternalHomPullback

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardReflectPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.InstanceIndependence
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.PushforwardFiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.HomFromSingleOfCycles
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pushforward along a closed embedding reflects pseudo-coherence

Let `i : Z ⟶ X` be a morphism of ringed spaces that is a closed embedding of topological spaces,
with `i_*𝒪_Z` pseudo-coherent. If `Ri_*E` is `m`-pseudo-coherent, then so is `E`. The statement is
local, so `E` may be taken bounded above; the proof is by induction on the length of the range
between `m` and the top degree of its cohomology.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_derivedPushforwardOXMod`

## Implementation notes

The induction runs over all ringed spaces with one choice of the derived categories. The lemmas on
transfer make the result independent of the choice.

## References

* [Stacks Project, Tag 09VA](https://stacks.math.columbia.edu/tag/09VA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
  StrictlyPerfect

universe w w' d u

namespace AlgebraicGeometry.RingedSpace

/-! ### The induction, under a `HasDerivedCategory` instance for every ringed space -/

/-- If `E` is represented by `K`, the cohomology of `K` is that of `E`. -/
private def homologyIsoOfQObjIso {Z : RingedSpace.{u, u}} [HasDerivedCategory.{w} (OXMod.{u, u} Z)]
    {E : DerivedCategory (OXMod.{u, u} Z)} (K : CochainComplex (OXMod.{u, u} Z) ℤ)
    (e : DerivedCategory.Q.obj K ≅ E) (j : ℤ) :
    K.homology j ≅ (DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E :=
  ((DerivedCategory.homologyFunctorFactors _ j).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ j).mapIso e

/-- If `Ri_*E` is `m`-pseudo-coherent, then so is the pushforward to an open `W` of `X` of every
object isomorphic to the restriction of `E` to `i⁻¹(W)`. -/
private theorem isPseudoCoherentFrom_derivedPushforward_restrict_of_iso
    {Z X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} Z)]
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    [∀ V : Opens X.carrier, HasDerivedCategory.{w} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    [∀ V : Opens Z.carrier, HasDerivedCategory.{w} (OXMod.{u, u} (Z.restrict V.isOpenEmbedding))]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base) (m : ℤ)
    {E : DerivedCategory (OXMod.{u, u} Z)}
    (hE : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m) (W : Opens X.carrier)
    {F : DerivedCategory
      (OXMod.{u, u} (Z.restrict ((Opens.map i.hom.base).obj W).isOpenEmbedding))}
    (e : F ≅ (derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).obj E) :
    IsPseudoCoherentFrom ((derivedPushforwardOXMod (restrictHom i W)
      (isClosedEmbedding_restrictHom i W hi)).obj F) m :=
  ((isPseudoCoherentFrom_derivedRestrictModules _ m hE W).of_iso
    (derivedRestrictPushforwardObjIso i W hi E)).of_iso
    ((derivedPushforwardOXMod (restrictHom i W)
      (isClosedEmbedding_restrictHom i W hi)).mapIso e).symm

section Universal

variable [hd : ∀ Y : RingedSpace.{u, u}, HasDerivedCategory.{w} (OXMod.{u, u} Y)]

/-- If `i_*𝒪_Z` is `j`-pseudo-coherent for every `j`, then so is `(i|_U)_*𝒪_{i⁻¹(U)}` for every open
`U` of `X`. -/
public theorem isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrict
    {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (hO : ∀ j : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
      (pushforwardStructureModule i)) j)
    (U : Opens X.carrier) (j : ℤ) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor
      (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) 0).obj
        (pushforwardStructureModule (restrictHom i U))) j :=
  ((isPseudoCoherentFrom_derivedRestrictModules _ j (hO j) U).of_iso
    (derivedRestrictSingleFunctorIso U 0 (pushforwardStructureModule i))).of_iso
    ((DerivedCategory.singleFunctor (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) 0).mapIso
      (restrictPushforwardStructureModuleIso i U))

/-- Let `i : Z ⟶ X` be a closed embedding of ringed spaces with `i_*𝒪_Z` pseudo-coherent. Let
`φ : P ⟶ B` be a morphism from a strictly perfect complex that is an isomorphism on cohomology above
degree `p` and surjective in degree `p`, and let `Ri_*B` be `m`-pseudo-coherent. If the result is
known for objects without cohomology in degrees `≥ p`, then `B` is `m`-pseudo-coherent. -/
public theorem isPseudoCoherentFrom_of_cone_reflect {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hO : ∀ j : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
      (pushforwardStructureModule i)) j)
    (m p : ℤ) {P : CochainComplex (OXMod.{u, u} Z) ℤ} (hP : IsStrictlyPerfect P)
    {B : DerivedCategory (OXMod.{u, u} Z)} (φ : DerivedCategory.Q.obj P ⟶ B)
    (hiso : ∀ j : ℤ, p < j → IsIso ((DerivedCategory.homologyFunctor _ j).map φ))
    (hepi : Epi ((DerivedCategory.homologyFunctor _ p).map φ))
    (hRiB : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj B) m)
    (hstep : ∀ C : DerivedCategory (OXMod.{u, u} Z),
      IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj C) m →
      (∀ j : ℤ, p ≤ j → IsZero ((DerivedCategory.homologyFunctor _ j).obj C)) →
      IsPseudoCoherentFrom C m) :
    IsPseudoCoherentFrom B m := by
  obtain ⟨Cn, g, h₃, hT⟩ := distinguished_cocone_triangle φ
  set T := Triangle.mk φ g h₃ with hTdef
  have hCvanish : ∀ j : ℤ, p ≤ j → IsZero ((DerivedCategory.homologyFunctor _ j).obj Cn) :=
    fun j hj ↦ (DerivedCategory.isLE_iff _ _).1
      (DerivedCategory.triangle_obj₃_isLE_of_approximation T hT p hiso hepi) j (by lia)
  have hRiP : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj
      (DerivedCategory.Q.obj P)) (m + 1) :=
    (isPseudoCoherentFrom_Q_pushforward_isStrictlyPerfect i hO (m + 1) hP).of_iso
      ((derivedPushforwardOXModFactors i hi).app P).symm
  exact isPseudoCoherentFrom_obj₂_of_distinguished m T hT
    ((isPseudoCoherent_Q_obj_of_isStrictlyPerfect hP).isPseudoCoherentFrom m)
    (hstep Cn (isPseudoCoherentFrom_obj₃_of_distinguished m
      ((derivedPushforwardOXMod i hi).mapTriangle.obj T)
      ((derivedPushforwardOXMod i hi).map_distinguished T hT) hRiP hRiB) hCvanish)

/-- Let `Ri_*E` be `m`-pseudo-coherent, and let `n ≥ m` be such that `E` has no cohomology in the
degrees `> n`. Then `E` is `n`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_of_derivedPushforward_of_isZero {Z X : RingedSpace.{u, u}}
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base) (E : DerivedCategory (OXMod.{u, u} Z))
    (m n : ℤ) (hmn : m ≤ n) (hE : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m)
    (hvanish : ∀ j : ℤ, n < j →
      IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E)) :
    IsPseudoCoherentFrom E n := by
  have hft := isFiniteType_homology_of_isPseudoCoherentFrom_derivedPushforward i hi E m n
    hmn hE hvanish
  let K := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj K ≅ E := Functor.objObjPreimageIso DerivedCategory.Q E
  exact ⟨K, isPseudoCoherentComplexFrom_of_isFiniteType_homology K n
    (fun j hj ↦ IsZero.of_iso (hvanish j hj) (homologyIsoOfQObjIso K e j))
    (SheafOfModules.IsFiniteType.of_iso (R := structureSheafOfRings Z) hft
      (homologyIsoOfQObjIso K e n).symm), ⟨e⟩⟩

/-- Let `i : Z ⟶ X` be a closed embedding of ringed spaces with `i_*𝒪_Z` pseudo-coherent. If `Ri_*E`
is `m`-pseudo-coherent and `E` has no cohomology above degree `m + k`, then `E` is
`m`-pseudo-coherent. By induction on `k`. -/
public theorem isPseudoCoherentFrom_of_derivedPushforwardOXMod_ind (k : ℕ) :
    ∀ (Z X : RingedSpace.{u, u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base),
      (∀ j : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
        (pushforwardStructureModule i)) j) →
      ∀ (m : ℤ) (E : DerivedCategory (OXMod.{u, u} Z)),
        IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m →
        (∀ j : ℤ, m + (k : ℤ) < j →
          IsZero ((DerivedCategory.homologyFunctor (OXMod.{u, u} Z) j).obj E)) →
        IsPseudoCoherentFrom E m := by
  induction k with
  | zero =>
    intro Z X i hi hO m E hE hvanish
    exact isPseudoCoherentFrom_of_derivedPushforward_of_isZero i hi E m m le_rfl hE
      fun j hj ↦ hvanish j (by lia)
  | succ k ih =>
    intro Z X i hi hO m E hE hvanish
    refine isPseudoCoherentFrom_of_local_restrict E m fun z ↦ ?_
    obtain ⟨K, hK, ⟨e⟩⟩ := isPseudoCoherentFrom_of_derivedPushforward_of_isZero i hi E m
      (m + (k : ℤ) + 1) (by lia) hE fun j hj ↦ hvanish j (by push_cast; lia)
    obtain ⟨U, hzU, P, hP, α, hα, hαepi⟩ := hK z
    obtain ⟨W, hW⟩ := exists_opens_preimage_eq i hi.toIsInducing U
    subst hW
    refine ⟨_, hzU, ?_⟩
    have hi' := isClosedEmbedding_restrictHom i W hi
    have hO' := isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrict i hO W
    have eE' : DerivedCategory.Q.obj (restrictComplex K ((Opens.map i.hom.base).obj W)) ≅
        (derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).obj E :=
      (derivedRestrictModulesObjQIso Z ((Opens.map i.hom.base).obj W) K).symm ≪≫
        (derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).mapIso e
    exact (isPseudoCoherentFrom_of_cone_reflect (restrictHom i W) hi' hO' m (m + (k : ℤ) + 1) hP
      (DerivedCategory.Q.map α)
      (fun j hj ↦ (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff α j).2 (hα j hj))
      ((DerivedCategory.epi_homologyFunctor_map_Q_map_iff α (m + (k : ℤ) + 1)).2 hαepi)
      (isPseudoCoherentFrom_derivedPushforward_restrict_of_iso i hi m hE W eE')
      (fun C hC hCv ↦ ih _ _ (restrictHom i W) hi' hO' m C hC
        (fun j hj ↦ hCv j (by lia)))).of_iso eE'

/-- Let `i : Z ⟶ X` be a closed embedding of ringed spaces with `i_*𝒪_Z` pseudo-coherent. If `Ri_*K`
is `m`-pseudo-coherent and the complex `K` has no cohomology above some degree, then `K` is
`m`-pseudo-coherent. -/
public theorem isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded
    {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base)
    (hO : ∀ j : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
      (pushforwardStructureModule i)) j)
    (m b : ℤ) (K : CochainComplex (OXMod.{u, u} Z) ℤ)
    (hE : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj
      (DerivedCategory.Q.obj K)) m)
    (hb : ∀ j : ℤ, b < j → IsZero (K.homology j)) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m :=
  isPseudoCoherentFrom_of_derivedPushforwardOXMod_ind (b - m).toNat Z X i hi hO m
    (DerivedCategory.Q.obj K) hE fun j hj ↦
      IsZero.of_iso (hb j (by have := Int.self_le_toNat (b - m); lia))
        ((DerivedCategory.homologyFunctorFactors _ j).app K)

end Universal

/-! ### Transferring the hypothesis and the conclusion between derived categories -/

/-- That a module in degree zero is `j`-pseudo-coherent does not depend on the choice of the derived
category. -/
public theorem isPseudoCoherentFrom_singleFunctor_transfer {Y : RingedSpace.{u, u}}
    (inst₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} Y))
    (inst₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} Y))
    (M : StrictlyPerfect.OXMod.{u, u} Y) (j : ℤ)
    (h : @IsPseudoCoherentFrom Y inst₁
      ((@DerivedCategory.singleFunctor _ _ _ inst₁ 0).obj M) j) :
    @IsPseudoCoherentFrom Y inst₂ ((@DerivedCategory.singleFunctor _ _ _ inst₂ 0).obj M) j := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := h
  obtain ⟨P', hP', ⟨eP'⟩⟩ := isPseudoCoherentFrom_Q_transfer inst₁ inst₂
    ((CochainComplex.singleFunctor (StrictlyPerfect.OXMod.{u, u} Y) 0).obj M) j
    ⟨P, hP, ⟨eP ≪≫ (@DerivedCategory.singleFunctorIsoCompQ _ _ _ inst₁ 0).app M⟩⟩
  exact ⟨P', hP', ⟨eP' ≪≫ ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ inst₂ 0).app M).symm⟩⟩

/-- That `Ri_*K` is `m`-pseudo-coherent does not depend on the choice of the derived categories. -/
public theorem isPseudoCoherentFrom_derivedPushforward_Q_transfer {Z X : RingedSpace.{u, u}}
    (instZ₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} Z))
    (instX₁ : HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X))
    (instZ₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} Z))
    (instX₂ : HasDerivedCategory.{w'} (StrictlyPerfect.OXMod.{u, u} X))
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base)
    (K : CochainComplex (StrictlyPerfect.OXMod.{u, u} Z) ℤ) (m : ℤ)
    (h : @IsPseudoCoherentFrom X instX₁ ((@derivedPushforwardOXMod _ _ i instZ₁ instX₁ hi).obj
      ((@DerivedCategory.Q _ _ _ instZ₁).obj K)) m) :
    @IsPseudoCoherentFrom X instX₂ ((@derivedPushforwardOXMod _ _ i instZ₂ instX₂ hi).obj
      ((@DerivedCategory.Q _ _ _ instZ₂).obj K)) m := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := h
  obtain ⟨P', hP', ⟨eP'⟩⟩ := isPseudoCoherentFrom_Q_transfer instX₁ instX₂
    (((pushforwardOXMod i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) m
    ⟨P, hP, ⟨eP ≪≫ (@derivedPushforwardOXModFactors _ _ i instZ₁ instX₁ hi).app K⟩⟩
  exact ⟨P', hP',
    ⟨eP' ≪≫ ((@derivedPushforwardOXModFactors _ _ i instZ₂ instX₂ hi).app K).symm⟩⟩

/-! ### The result -/

/-- The theorem `isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded` for any choice of the
derived categories of `Z` and `X`. -/
public theorem isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded'
    {Z X : RingedSpace.{u, u}} [instZ : HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} Z)]
    [instX : HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base)
    (hO : ∀ j : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor
      (StrictlyPerfect.OXMod.{u, u} X) 0).obj (pushforwardStructureModule i)) j)
    (m b : ℤ) (K : CochainComplex (StrictlyPerfect.OXMod.{u, u} Z) ℤ)
    (hE : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj
      (DerivedCategory.Q.obj K)) m)
    (hb : ∀ j : ℤ, b < j → IsZero (K.homology j)) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj K) m :=
  isPseudoCoherentFrom_Q_transfer (X := Z)
    (HasDerivedCategory.standard (StrictlyPerfect.OXMod.{u, u} Z)) instZ K m
    (isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded
      (hd := fun Y ↦ HasDerivedCategory.standard (StrictlyPerfect.OXMod.{u, u} Y)) i hi
      (fun j ↦ isPseudoCoherentFrom_singleFunctor_transfer (Y := X) instX
        (HasDerivedCategory.standard (StrictlyPerfect.OXMod.{u, u} X)) _ j (hO j))
      m b K
      (isPseudoCoherentFrom_derivedPushforward_Q_transfer instZ instX
        (HasDerivedCategory.standard (StrictlyPerfect.OXMod.{u, u} Z))
        (HasDerivedCategory.standard (StrictlyPerfect.OXMod.{u, u} X)) i hi K m hE)
      hb)

/-- Let `i : Z ⟶ X` be a closed embedding of ringed spaces with `i_*𝒪_Z` pseudo-coherent. If `Ri_*E`
is `m`-pseudo-coherent, then so is `E`. -/
@[stacks 09VA "Ri_*E m-pseudo-coherent implies E m-pseudo-coherent",
  sga "6 III 1.1.1" "sufficiency: Ri_*E ⇒ E"]
public theorem isPseudoCoherentFrom_of_derivedPushforwardOXMod {Z X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} Z)]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X)]
    [∀ V : Opens X.carrier,
      HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    [∀ V : Opens Z.carrier,
      HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} (Z.restrict V.isOpenEmbedding))]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom.base)
    (hO : IsPseudoCoherent ((DerivedCategory.singleFunctor (StrictlyPerfect.OXMod.{u, u} X) 0).obj
      (pushforwardStructureModule i)))
    (m : ℤ) (E : DerivedCategory (StrictlyPerfect.OXMod.{u, u} Z))
    (hE : IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m) :
    IsPseudoCoherentFrom E m := by
  refine isPseudoCoherentFrom_of_local_restrict E m fun z ↦ ?_
  obtain ⟨W, hzW, b, hb⟩ := exists_isZero_homology_gt_derivedRestrict
    ((derivedPushforwardOXMod i hi).obj E) m hE (i.hom.base z)
  refine ⟨(Opens.map i.hom.base).obj W, hzW, ?_⟩
  have hi' := isClosedEmbedding_restrictHom i W hi
  have hO' := isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrictHom i
    (fun k ↦ hO.isPseudoCoherentFrom k) W
  -- the cohomology of `E|_{i⁻¹W}` vanishes above `b`, because `i_*` reflects zero objects
  have hb' : ∀ j : ℤ, b < j → IsZero ((DerivedCategory.homologyFunctor
      (StrictlyPerfect.OXMod.{u, u} (Z.restrict ((Opens.map i.hom.base).obj W).isOpenEmbedding))
        j).obj ((derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).obj E)) := by
    intro j hj
    refine (RingedSpace.isZero_homology_derivedPushforward_iff (restrictHom i W) hi' _ j).1 ?_
    exact IsZero.of_iso (hb j hj)
      ((DerivedCategory.homologyFunctor _ j).mapIso
        (derivedRestrictPushforwardObjIso i W hi E)).symm
  -- a complex representing `E|_{i⁻¹W}`, and the bound read on its cohomology sheaves
  set K := DerivedCategory.Q.objPreimage
    ((derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).obj E) with hKdef
  have e : DerivedCategory.Q.obj K ≅
      (derivedRestrictModules Z ((Opens.map i.hom.base).obj W)).obj E :=
    Functor.objObjPreimageIso DerivedCategory.Q _
  refine (isPseudoCoherentFrom_Q_of_derivedPushforwardOXMod_of_bounded' (restrictHom i W) hi' hO'
    m b K (isPseudoCoherentFrom_derivedPushforward_restrict_of_iso i hi m hE W e)
    fun j hj ↦ IsZero.of_iso (hb' j hj) (homologyIsoOfQObjIso K e j)).of_iso e

end AlgebraicGeometry.RingedSpace

end

/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardStrictlyPerfect.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPushforwardPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.SheavesOnSpaces.RingedSpace.RestrictMorphism
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# Pushforward of pseudo-coherent objects along a closed embedding

Let `i : Z ⟶ X` be a morphism of ringed spaces whose underlying map is a closed embedding, such that
`i_*O_Z` is pseudo-coherent. If `E` is `m`-pseudo-coherent, then so is `Ri_*E`.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_Q_pushforward_isStrictlyPerfect`: the case of
  a strictly perfect complex, for any morphism `i` with `i_*O_Z` pseudo-coherent.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedPushforwardOXMod`: the general case.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry.RingedSpace

/-- A retract in an abelian category is a direct summand. -/
private theorem exists_iso_biprod_of_retract.{v₁, u₁} {C : Type u₁} [Category.{v₁} C] [Abelian C]
    {A F : C} (h : Retract A F) : ∃ B : C, Nonempty (F ≅ A ⊞ B) :=
  ⟨cokernel h.i, ⟨(ShortComplex.Splitting.ofExactOfRetraction
    (ShortComplex.mk h.i (cokernel.π h.i) (cokernel.condition h.i))
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel h.i)) h.r h.retract
    inferInstance).isoBinaryBiproduct⟩⟩

/-- Let `A` be a retract of `G^{⊕ n}`. If `G` placed in degree `j` is `m`-pseudo-coherent, then so
is `A` placed in degree `j`. -/
private theorem isPseudoCoherentFrom_singleFunctor_of_retract_biproduct {Y : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u} Y)] (m j : ℤ) {A G : OXMod.{u, u} Y} {n : ℕ}
    (h : Retract A (biproduct (fun _ : Fin n ↦ G)))
    (hG : IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) j).obj G) m) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} Y) j).obj A) m := by
  obtain ⟨B, ⟨e⟩⟩ := exists_iso_biprod_of_retract h
  let S := DerivedCategory.singleFunctor (OXMod.{u, u} Y) j
  have := preservesBinaryBiproduct_of_preservesBiproduct S A B
  let eS : S.obj (biproduct (fun _ : Fin n ↦ G)) ≅ S.obj A ⊞ S.obj B :=
    S.mapIso e ≪≫ S.mapBiprod A B
  exact (isPseudoCoherentFrom_of_biprod_of_isZero_homology_gt m j
    ((isPseudoCoherentFrom_biproduct_const m hG n).of_iso ((S.mapBiproduct _).symm ≪≫ eS))
    fun k hk ↦ (DerivedCategory.isZero_of_isLE (S.obj _) j k hk).of_iso
      ((DerivedCategory.homologyFunctor _ k).mapIso eS.symm)).1

section Pushforward

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X) [HasDerivedCategory.{d} (OXMod.{u, u} X)]
  (hO : ∀ k : ℤ, IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
    (pushforwardStructureModule i)) k)

include hO

/-- If `i_*O_Z` is pseudo-coherent, then the pushforward of a direct summand of a finite free
module, placed in one degree, is `m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_singleFunctor_pushforward (m j : ℤ) {A : OXMod.{u, u} Z}
    (hA : IsDirectSummandOfFiniteFree A) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) j).obj
      ((pushforwardOXMod i).obj A)) m := by
  obtain ⟨n, ⟨ret⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract _).mp hA
  exact isPseudoCoherentFrom_singleFunctor_of_retract_biproduct m j
    ((ret.map (pushforwardOXMod i)).trans (pushforwardFiniteFreeIso i n).retract)
    (isPseudoCoherentFrom_singleFunctor_of_singleFunctor_zero _ m j (hO (m - j)))

/-- If `i_*O_Z` is pseudo-coherent, then the pushforward of a strictly perfect complex is
`m`-pseudo-coherent. -/
theorem isPseudoCoherentFrom_Q_pushforward_isStrictlyPerfect (m : ℤ)
    {P : CochainComplex (OXMod.{u, u} Z) ℤ} (hP : IsStrictlyPerfect P) :
    IsPseudoCoherentFrom (DerivedCategory.Q.obj
      (((pushforwardOXMod i).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)) m := by
  obtain ⟨a, ha⟩ := hP.exists_forall_lt_isZero
  obtain ⟨b, hb⟩ := hP.exists_forall_gt_isZero
  exact isPseudoCoherentFrom_Q_of_bounded m _
    ⟨a, b, fun p hp ↦ (pushforwardOXMod i).map_isZero (ha p hp),
      fun p hp ↦ (pushforwardOXMod i).map_isZero (hb p hp)⟩
    fun k ↦ isPseudoCoherentFrom_singleFunctor_pushforward i hO m k (hP.directSummand k)

/-- If `i_*O_Z` is pseudo-coherent, then so is its analogue for the restriction of `i` to an open
subspace of `X`. -/
theorem isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrictHom
    [∀ V : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    (U : Opens X.carrier) (k : ℤ) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor
      (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) 0).obj
        (pushforwardStructureModule (restrictHom i U))) k :=
  (isPseudoCoherentFrom_derivedRestrictModules _ k (hO k) U).of_iso
    (derivedRestrictSingleFunctorIso U 0 (pushforwardStructureModule i) ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (restrictPushforwardStructureModuleIso i U))

variable [HasDerivedCategory.{d} (OXMod.{u, u} Z)] (hi : Topology.IsClosedEmbedding i.hom.base)

/-- If `i_*O_Z` is pseudo-coherent and `K` has a strictly perfect approximation in degrees above
`m`, then its pushforward is `m`-pseudo-coherent. -/
private theorem isPseudoCoherentFrom_derivedPushforward_of_approximation (m : ℤ)
    {P K : CochainComplex (OXMod.{u, u} Z) ℤ} (hP : IsStrictlyPerfect P) (α : P ⟶ K)
    (hα : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hα₀ : Epi (HomologicalComplex.homologyMap α m)) :
    IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj (DerivedCategory.Q.obj K)) m := by
  have := preservesFiniteColimits_pushforwardOXMod i hi
  refine (isPseudoCoherentFrom_of_approximation m
    (isPseudoCoherentFrom_Q_pushforward_isStrictlyPerfect i hO m hP)
    (DerivedCategory.Q.map (((pushforwardOXMod i).mapHomologicalComplex _).map α))
    (fun j hj ↦ ?_) ?_).of_iso ((derivedPushforwardOXModFactors i hi).app K).symm
  · exact (DerivedCategory.isIso_homologyFunctor_map_Q_map_iff _ j).mpr
      (isIso_homologyMap_mapHomologicalComplex _ α j (hα j hj))
  · exact (DerivedCategory.epi_homologyFunctor_map_Q_map_iff _ m).mpr
      (epi_homologyMap_mapHomologicalComplex _ α m hα₀)

end Pushforward

/-- Let `i : Z ⟶ X` be a morphism of ringed spaces whose underlying map is a closed embedding, such
that `i_*O_Z` is pseudo-coherent. If `E` is `m`-pseudo-coherent, then so is `Ri_*E`. -/
@[stacks 09VA "E m-pseudo-coherent implies Ri_*E m-pseudo-coherent",
  sga "6 III 1.1.1" "necessity: E ⇒ Ri_*E"]
theorem isPseudoCoherentFrom_derivedPushforwardOXMod {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)
    [HasDerivedCategory.{d} (OXMod.{u, u} X)]
    [∀ V : Opens X.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (X.restrict V.isOpenEmbedding))]
    [HasDerivedCategory.{d} (OXMod.{u, u} Z)]
    [∀ V : Opens Z.carrier, HasDerivedCategory.{d'} (OXMod.{u, u} (Z.restrict V.isOpenEmbedding))]
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hO : IsPseudoCoherent ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj
      (pushforwardStructureModule i)))
    (m : ℤ) (E : DerivedCategory (OXMod.{u, u} Z)) (hE : IsPseudoCoherentFrom E m) :
    IsPseudoCoherentFrom ((derivedPushforwardOXMod i hi).obj E) m := by
  refine isPseudoCoherentFrom_of_local_restrict _ m fun x ↦ ?_
  by_cases hx : x ∈ Set.range i.hom.base
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨K, hK, ⟨e⟩⟩ := hE
    obtain ⟨V, hzV, P, hP, α, hα, hα₀⟩ := hK z
    obtain ⟨U, rfl⟩ := exists_opens_preimage_eq i hi.toIsInducing V
    exact ⟨U, hzV, (isPseudoCoherentFrom_derivedPushforward_of_approximation (restrictHom i U)
      (isPseudoCoherentFrom_singleFunctor_pushforwardStructureModule_restrictHom i
        hO.isPseudoCoherentFrom U) (isClosedEmbedding_restrictHom i U hi) m hP α hα hα₀).of_iso
      ((derivedPushforwardOXMod (restrictHom i U) _).mapIso
          ((derivedRestrictModulesObjQIso Z _ K).symm ≪≫
            (derivedRestrictModules Z _).mapIso e) ≪≫
        (derivedRestrictPushforwardObjIso i U hi E).symm)⟩
  · refine ⟨⟨(Set.range i.hom.base)ᶜ, hi.isClosed_range.isOpen_compl⟩, hx,
      (isPseudoCoherent_of_isZero
        (isZero_derivedRestrict_derivedPushforward_of_preimage_eq_bot i _ hi ?_ E)
        ).isPseudoCoherentFrom m⟩
    ext z
    simp

end AlgebraicGeometry.RingedSpace

end

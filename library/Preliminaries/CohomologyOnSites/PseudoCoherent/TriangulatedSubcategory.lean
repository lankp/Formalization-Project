/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/TriangulatedSubcategory.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/Summands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the two files in one; a proof for
direct summands on the ringed site itself, without derived categories of its slices; docstrings.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles

/-!
# The triangulated subcategory of the pseudo-coherent objects

Let `(C, O)` be a ringed site. The pseudo-coherent objects of `D(O)` form a triangulated subcategory
that is stable under direct summands.

## Main definitions

* `AlgebraicGeometry.RingedSite.isPseudoCoherentObject`: pseudo-coherence as a property of the
  objects.

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherent_of_distinguished`: Tag 08FV without a degree.
* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_left_of_biprod`,
  `AlgebraicGeometry.RingedSite.isPseudoCoherent_left_of_biprod`: a direct summand of an
  `m`-pseudo-coherent (pseudo-coherent) object is so ([Stacks, Tag 08FW]).

## References

* [Stacks Project, Tag 08FV](https://stacks.math.columbia.edu/tag/08FV)
* [Stacks Project, Tag 08FW](https://stacks.math.columbia.edu/tag/08FW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CochainComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)
open scoped ZeroObject

universe u v w d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
  [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

attribute [local instance] ovFunctorLimits ovFunctorColimits

/-! ### Direct summands -/

section Summands

variable {X} {K L : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} {m : ℤ} {U : X.C}

/-- If the sieve of approximations of `K` in the degrees `≥ m + 1` and the one of `K ⊞ L` in the
degrees `≥ m` are coverings, then so is the one of `L` in the degrees `≥ m`. -/
theorem approximationSieve_right_mem_of_biprod (hK : X.approximationSieve K (m + 1) U ∈ X.J U)
    (hKL : X.approximationSieve (K ⊞ L) m U ∈ X.J U) : X.approximationSieve L m U ∈ X.J U := by
  have hS : (ShortComplex.mk (biprod.inl : K ⟶ K ⊞ L) biprod.snd biprod.inl_snd).ShortExact :=
    (ShortComplex.Splitting.ofHasBinaryBiproduct K L).shortExact
  have := mappingCone.quasiIso_descShortComplex hS
  exact X.approximationSieve_mem_of_locally L m _
    (approximationSieve_mappingCone_mem (biprod.inl : K ⟶ K ⊞ L) hK hKL) fun V _ hg ↦
      approximationSieve_mem_of_quasiIso hg
        (mappingCone.descShortComplex (.mk (biprod.inl : K ⟶ K ⊞ L) biprod.snd biprod.inl_snd))
          (𝟙 L)

/-- If the sieves of approximations of `K` and `L` in some degree `N ≥ m` and the one of `K ⊞ L` in
the degree `m` are coverings, then so is the one of `K` in the degree `m`. -/
theorem approximationSieve_left_mem_of_biprod {N : ℤ} (hN : m ≤ N)
    (hK : X.approximationSieve K N U ∈ X.J U) (hL : X.approximationSieve L N U ∈ X.J U)
    (hKL : X.approximationSieve (K ⊞ L) m U ∈ X.J U) : X.approximationSieve K m U ∈ X.J U := by
  have h (i : ℤ) (hi : i ≤ N) : m ≤ i →
      X.approximationSieve K i U ∈ X.J U ∧ X.approximationSieve L i U ∈ X.J U := by
    induction i, hi using Int.leInductionDown with
    | base => exact fun _ ↦ ⟨hK, hL⟩
    | pred i _ ih =>
      intro hi
      obtain ⟨hK, hL⟩ := ih (by lia)
      rw [← sub_add_cancel i 1] at hK hL
      have h : X.approximationSieve (K ⊞ L) (i - 1) U ∈ X.J U :=
        X.J.superset_covering (X.approximationSieve_mono _ hi U) hKL
      refine ⟨approximationSieve_right_mem_of_biprod hL ?_, approximationSieve_right_mem_of_biprod
          hK h⟩
      exact X.approximationSieve_mem_of_locally _ _ _ h fun V _ hg ↦
        approximationSieve_mem_of_quasiIso hg (biprod.braiding K L).hom (𝟙 _)
  exact (h m hN le_rfl).1

omit [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- If the cohomology of `K|_U` vanishes in the degrees `≥ m`, then `K` has a strictly perfect
approximation over `U` in the degrees `≥ m`. -/
theorem hasStrictlyPerfectApproximation_of_isZero
    (h : ∀ j, m ≤ j → IsZero ((X.restrictComplex K U).homology j)) :
    X.HasStrictlyPerfectApproximation K m U := by
  have h0 (i : ℤ) := Functor.map_isZero (HomologicalComplex.homologyFunctor
    (SheafOfModules.{w} ((ringSheaf X.O).over U)) (ComplexShape.up ℤ) i) (isZero_zero _)
  exact ⟨0, isStrictlyPerfect_of_isZero_X fun i ↦ (HomologicalComplex.eval _ _ i).map_isZero
    (isZero_zero _), 0, fun j hj ↦ (h0 j).isIso (h j hj.le) _, (h m le_rfl).epi _⟩

/-- If `K ⊞ L` has a strictly perfect approximation over `U`, then the sieve of approximations of
`K` is a covering of `U`. -/
theorem HasStrictlyPerfectApproximation.approximationSieve_left_mem
    (h : X.HasStrictlyPerfectApproximation (K ⊞ L) m U) : X.approximationSieve K m U ∈ X.J U := by
  obtain ⟨P, hP, α, hα⟩ := id h
  obtain ⟨_, b, hb⟩ := hP.exists_isZero_X
  let F := (SheafOfModules.overFunctor.{w} (ringSheaf X.O) U).mapHomologicalComplex
      (ComplexShape.up ℤ)
  have h0 (j : ℤ) (hj : max m b + 1 ≤ j) : IsZero ((F.obj (K ⊞ L)).homology j) := by
    have := hα.1 j (by lia)
    exact (ShortComplex.isZero_homology_of_isZero_X₂ (P.sc j) (hb j (.inr (by lia)))).of_iso
      (asIso (HomologicalComplex.homologyMap α j)).symm
  have hr {M : CochainComplex (SheafOfModules.{w} (ringSheaf X.O)) ℤ} (r : Retract M (K ⊞ L)) :
      X.approximationSieve M (max m b + 1) U ∈ X.J U :=
    X.J.superset_covering (S := ⊤)
        (fun V g _ ↦ (hasStrictlyPerfectApproximation_of_isZero fun j hj ↦
      show IsZero ((F ⋙ HomologicalComplex.homologyFunctor _ _ j).obj M) from
        .of_mono (r.map (F ⋙ HomologicalComplex.homologyFunctor _ _ j)).i (h0 j hj)).of_hom X g)
            (X.J.top_mem U)
  exact approximationSieve_left_mem_of_biprod (by lia) (hr ⟨biprod.inl, biprod.fst, by simp⟩)
    (hr ⟨biprod.inr, biprod.snd, by simp⟩)
    (X.J.superset_covering (S := ⊤) (fun V g _ ↦ h.of_hom X g) (X.J.top_mem U))

end Summands

/-! ### Objects of the derived category -/

variable [HasDerivedCategory.{d} (SheafOfModules.{w} (ringSheaf X.O))]

/-- **Tag 08FW.**  If `K ⊞ L` is `m`-pseudo-coherent, then so is `K`. -/
@[stacks 08FW "m-pseudo-coherent"]
theorem isPseudoCoherentFrom_left_of_biprod
    (K L : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) (m : ℤ)
    (h : X.IsPseudoCoherentFrom (K ⊞ L) m) : X.IsPseudoCoherentFrom K m := by
  let e := DerivedCategory.Q.objObjPreimageIso K
  have : PreservesBinaryBiproducts (DerivedCategory.Q (C := SheafOfModules.{w} (ringSheaf X.O))) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  have h := X.isPseudoCoherentComplexFrom_of_iso _ m h
    (DerivedCategory.Q.objPreimage K ⊞ DerivedCategory.Q.objPreimage L)
    (DerivedCategory.Q.mapBiprod _ _ ≪≫ biprod.mapIso e (DerivedCategory.Q.objObjPreimageIso L))
  exact ⟨_, (X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).2 fun U ↦
    X.approximationSieve_mem_of_locally _ m _
      ((X.isPseudoCoherentComplexFrom_iff_approximationSieve_mem _ m).1 h U) fun _ _ hg ↦
        hg.approximationSieve_left_mem, ⟨e⟩⟩

/-- **Tag 08FW.**  If `K ⊞ L` is pseudo-coherent, then so is `K`. -/
@[stacks 08FW "pseudo-coherent"]
theorem isPseudoCoherent_left_of_biprod (K L : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O)))
    (h : X.IsPseudoCoherent (K ⊞ L)) : X.IsPseudoCoherent K :=
  (X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom K).2 fun m ↦
    X.isPseudoCoherentFrom_left_of_biprod K L m
      ((X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _).1 h m)

/-- **Tag 08FV without a degree.** If two objects of a distinguished triangle are pseudo-coherent,
then so is the third. -/
theorem isPseudoCoherent_of_distinguished
    (T : Triangle (DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))))
    (hT : T ∈ distinguishedTriangles) :
    (X.IsPseudoCoherent T.obj₁ → X.IsPseudoCoherent T.obj₂ → X.IsPseudoCoherent T.obj₃) ∧
      (X.IsPseudoCoherent T.obj₁ → X.IsPseudoCoherent T.obj₃ → X.IsPseudoCoherent T.obj₂) ∧
      (X.IsPseudoCoherent T.obj₂ → X.IsPseudoCoherent T.obj₃ → X.IsPseudoCoherent T.obj₁) := by
  simp only [isPseudoCoherent_iff_forall_isPseudoCoherentFrom]
  refine ⟨fun h₁ h₂ m ↦ X.isPseudoCoherentFrom_of_distinguished_one m T hT (h₁ _) (h₂ m),
    fun h₁ h₃ m ↦ X.isPseudoCoherentFrom_of_distinguished_two m T hT (h₁ m) (h₃ m), fun h₂ h₃ m ↦
        ?_⟩
  simpa using X.isPseudoCoherentFrom_of_distinguished_three (m - 1) T hT (h₂ _) (h₃ _)

/-- Pseudo-coherence as a property of the objects of `D(O)`. -/
def isPseudoCoherentObject :
    ObjectProperty (DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))) :=
  fun E ↦ X.IsPseudoCoherent E

/-- An object isomorphic to a pseudo-coherent one is pseudo-coherent. -/
instance isPseudoCoherentObject_isClosedUnderIsomorphisms :
    X.isPseudoCoherentObject.IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨K, hK, ⟨e'⟩⟩ ↦ ⟨K, hK, ⟨e' ≪≫ e⟩⟩

/-- The shift of a pseudo-coherent object is pseudo-coherent. -/
theorem isPseudoCoherentObject_shift {E : DerivedCategory (SheafOfModules.{w} (ringSheaf X.O))}
    (h : X.isPseudoCoherentObject E) (n : ℤ) : X.isPseudoCoherentObject (E⟦n⟧) :=
  (X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom _).2 fun m ↦ by
    simpa using (X.isPseudoCoherentFrom_shift_iff (m + n) n E).2
      ((X.isPseudoCoherent_iff_forall_isPseudoCoherentFrom E).1 h _)

/-- The pseudo-coherent objects of `D(O)` form a triangulated subcategory. -/
instance isPseudoCoherentObject_isTriangulated : X.isPseudoCoherentObject.IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, X.isPseudoCoherent_of_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun _ hE ↦ X.isPseudoCoherentObject_shift hE n⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
    ((X.isPseudoCoherent_of_distinguished T hT).2.1 h₁ h₃)

/-- A retract of a pseudo-coherent object is pseudo-coherent. -/
instance isPseudoCoherentObject_isStableUnderRetracts :
    X.isPseudoCoherentObject.IsStableUnderRetracts where
  of_retract {A _} r h := by
    obtain ⟨C, g, k, hT⟩ := distinguished_cocone_triangle r.i
    obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT
      (Triangle.mor₃_eq_zero_of_mono₁ _ hT (inferInstanceAs (Mono r.i)))
    exact X.isPseudoCoherent_left_of_biprod A C (X.isPseudoCoherentObject.prop_of_iso e h)

end AlgebraicGeometry.RingedSite

end
